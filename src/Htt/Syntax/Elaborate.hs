{-# LANGUAGE OverloadedStrings #-}

-- | Elaboration of surface syntax into the core grammar: alias merging,
-- @where@ lambda lifting, bare-word disambiguation, binder/default-template
-- synthesis and the static checks required by the design.
module Htt.Syntax.Elaborate ( ElabLabelKind(..), ElabError(..), elaborate, elaborateDiag ) where

import           Control.Monad                    ( foldM, foldM_, forM, forM_, unless, when )
import           Control.Monad.Trans.State.Strict ( StateT(..), modify, runStateT )

import           Data.Graph                       ( SCC(..), stronglyConnComp )
import qualified Data.IntMap.Strict               as IntMap
import           Data.List                        ( find, sortBy )
import           Data.Map.Strict                  ( Map )
import qualified Data.Map.Strict                  as Map
import           Data.Maybe                       ( fromMaybe, isJust )
import           Data.Ord                         ( Down(..), comparing )
import           Data.Set                         ( Set )
import qualified Data.Set                         as Set
import           Data.Text                        ( Text )
import qualified Data.Text                        as T

import           Htt.Syntax.AST

-- Elaboration diagnostics ---------------------------------------------------

data ElabLabelKind = LabelThis | LabelWhere
  deriving ( Eq, Show )

data ElabError
  = ElabError
  { eeMessage :: Text, eeLabels :: [ ( Span, ElabLabelKind, Text ) ], eeNotes :: [ Text ] }
  deriving ( Eq, Show )

type Elab a = StateT [ ElabError ] (Either [ ElabError ]) a

reportErr :: ElabError -> Elab ()
reportErr err = modify (err :)

reportAt :: Span -> Text -> Text -> Elab ()
reportAt sp msg label = reportErr (ElabError msg [ ( sp, LabelThis, label ) ] [])

fatalErr :: ElabError -> Elab a
fatalErr err = StateT $ \es -> Left (reverse (err : es))

fatalAt :: Span -> Text -> Text -> Elab a
fatalAt sp msg label = fatalErr (ElabError msg [ ( sp, LabelThis, label ) ] [])

finish :: Elab a -> Either [ ElabError ] a
finish action = case runStateT action [] of
  Left es         -> Left es
  Right ( a, es )
    | null es -> Right a
    | otherwise -> Left (reverse es)

-- Symbol tables -------------------------------------------------------------

data Symtab
  = Symtab { stAliasToEntity :: Map Name Name
           , stAliasSpans    :: Map Name Span
           , stEntityDecls   :: Map Name EntityDecl
           , stEntityOrder   :: [ Name ]
           , stFamilies      :: Map Name FamilyDecl
           , stTopDecls      :: [ TopEntry ]
           , stCapabilities  :: Set Name
           }

buildSymtab :: SurfaceFile -> Elab Symtab
buildSymtab (SurfaceFile decls) = foldM addDecl initial decls
  where
    initial
      = Symtab { stAliasToEntity = Map.empty
               , stAliasSpans    = Map.empty
               , stEntityDecls   = Map.empty
               , stEntityOrder   = []
               , stFamilies      = Map.empty
               , stTopDecls      = []
               , stCapabilities  = Set.empty
               }

    addDecl tab (TdEntity ed) = addEntity tab ed
    addDecl tab (TdFamily fd) = addFamily tab fd

    addEntity tab ed = do
      let aliases = map adName (edAliases ed)
      case aliases of
        [] -> fatalAt (edSpan ed) "entity declaration has no names" "missing entity name"
        (L _ canonical : _) -> do
          ( aliasMap, spanMap )
            <- foldM (insertAlias canonical) ( stAliasToEntity tab, stAliasSpans tab ) aliases
          pure
            tab { stAliasToEntity = aliasMap
                , stAliasSpans    = spanMap
                , stEntityDecls   = Map.insert canonical ed (stEntityDecls tab)
                , stEntityOrder   = stEntityOrder tab ++ [ canonical ]
                , stTopDecls      = stTopDecls tab ++ [ TopEntity canonical ]
                }
      where
        insertAlias canonical ( amap, smap ) (L sp n) = do
          case Map.lookup n smap of
            Just prev -> fatalErr
              $ ElabError
                ("duplicate alias '" <> n <> "'")
                [ ( sp, LabelThis, "redeclared here" )
                , ( prev, LabelWhere, "first declared here" )
                ]
                []
            Nothing   -> pure ()
          case Map.lookup n (stFamilies tab) of
            Just fd -> fatalErr
              $ ElabError
                ("'" <> n <> "' is already declared as a family")
                [ ( sp, LabelThis, "conflicts with existing family" )
                , ( locSpan (fdName fd), LabelWhere, "family declared here" )
                ]
                []
            Nothing -> pure ()
          pure ( Map.insert n canonical amap, Map.insert n sp smap )

    addFamily tab fd = do
      let L sp name = fdName fd
      case Map.lookup name (stFamilies tab) of
        Just prev -> fatalErr
          $ ElabError
            ("duplicate declaration of family '" <> name <> "'")
            [ ( sp, LabelThis, "redeclared here" )
            , ( locSpan (fdName prev), LabelWhere, "first declared here" )
            ]
            []
        Nothing   -> pure ()
      case Map.lookup name (stAliasSpans tab) of
        Just prev -> fatalErr
          $ ElabError
            ("'" <> name <> "' is already declared as an entity")
            [ ( sp, LabelThis, "conflicts with existing entity" )
            , ( prev, LabelWhere, "entity alias declared here" )
            ]
            []
        Nothing   -> pure ()
      let caps' = case fdKind fd of
            FamilyDerive  -> Set.insert name (stCapabilities tab)
            FamilyGrammar -> stCapabilities tab
      pure
        tab { stFamilies     = Map.insert name fd (stFamilies tab)
            , stCapabilities = caps'
            , stTopDecls     = stTopDecls tab ++ [ TopFamily name ]
            }

-- Context for elaborating one production -----------------------------------

data Ctx
  = Ctx
  { cxParams :: Map Name Int, cxLocals :: Map Name Name, cxArity :: Int, cxMetas :: Map Name Int }

emptyCtx :: Ctx
emptyCtx = Ctx Map.empty Map.empty 0 Map.empty

-- Entry points --------------------------------------------------------------

elaborate :: Target -> SurfaceFile -> Either [ Text ] CoreGrammar
elaborate target = either (Left . map eeMessage) Right . elaborateDiag target

elaborateDiag :: Target -> SurfaceFile -> Either [ ElabError ] CoreGrammar
elaborateDiag target file = finish $ do
  tab <- buildSymtab file
  checkCapabilities tab
  entityRaw <- forM (stEntityOrder tab) $ \canonical -> entityProds target tab canonical
  familyRaw <- forM (Map.toList (stFamilies tab)) (uncurry (familyProds target tab))
  let allRaw    = concat entityRaw ++ concatMap fst familyRaw
      numbered  = zip [ 0 :: Int .. ] allRaw
      prodMap   = IntMap.fromList [ ( i, p ) | ( i, RawProd _ _ p ) <- numbered ]
      byHead    = Map.fromListWith (flip (++)) [ ( rpHead r, [ i ] ) | ( i, r ) <- numbered ]
      entityIds = Map.fromList (zip (stEntityOrder tab) [ 0 :: Int .. ])
      entityMap
        = IntMap.fromList
          [ ( eid
            , CoreEntity { ceId    = eid
                         , ceName  = name
                         , ceProds = [ i | ( i, RawProd h _ _ ) <- numbered, h == name ]
                         }
            )
          | ( name, eid ) <- Map.toList entityIds
          ]
      familyMap
        = Map.fromList
          [ ( cfName fam
            , fam { cfProds = [ i | ( i, RawProd h _ _ ) <- numbered, h == cfName fam ] }
            )
          | fam <- concatMap snd familyRaw
          ]
  checkIncreasingRecursion familyMap numbered
  deriveTable <- buildDeriveTable tab
  let atomicAliases
        = sortBy
          (comparing (Down . T.length . fst))
          [ ( locVal (adName a), base )
          | canonical <- stEntityOrder tab
          , Just ed <- [ Map.lookup canonical (stEntityDecls tab) ]
          , a <- edAliases ed
          , not (null (adTemplates a))
          , let base
                  = fromMaybe
                    (locVal (adName a))
                    (lookupTemplate target (adTemplates a) >>= constantTemplate)
          ]
      literalWords
        = Set.fromList [ txt | ( _, raw ) <- numbered, RELitWord txt <- cpRhs (rpProd raw) ]
      declared
        = literalWords
        `Set.union` Set.fromList
          (Map.keys (stAliasToEntity tab) ++ Map.keys (stFamilies tab) ++ Map.keys familyMap)
  pure
    CoreGrammar
    { cgProds           = prodMap
    , cgProdsByHead     = byHead
    , cgEntities        = entityMap
    , cgEntityByName    = entityIds
        `Map.union` Map.fromList
          [ ( alias, cid )
          | ( alias, canonical ) <- Map.toList (stAliasToEntity tab)
          , Just cid <- [ Map.lookup canonical entityIds ]
          ]
    , cgFamilies        = familyMap
    , cgVisibleFamilies = Set.fromList (Map.keys (stFamilies tab))
    , cgVisibleEntities = Map.keys entityIds
    , cgDeriveTable     = deriveTable
    , cgCapabilities    = stCapabilities tab
    , cgTopEntries      = stTopDecls tab
    , cgDeclaredNames   = declared
    , cgAtomicAliases   = atomicAliases
    }

data RawProd
  = RawProd { rpHead :: Name, rpAppSpans :: [ ( Name, Bool, Span ) ], rpProd :: CoreProd }

-- Entities ------------------------------------------------------------------

entityProds :: Target -> Symtab -> Name -> Elab [ RawProd ]
entityProds target tab canonical = do
  let ed
        = fromMaybe
          (error "internal: missing entity declaration")
          (Map.lookup canonical (stEntityDecls tab))
      aliases = edAliases ed
  forM_ aliases $ \a -> do
    let L aliasSp aliasName = adName a
    checkDupTemplates ("alias '" <> aliasName <> "'") (adTemplates a)
    forM_ (adTemplates a) $ \tmpl -> unless (null (stRefs tmpl))
      $ reportErr
      $ ElabError
        ("template of atomic alias '" <> aliasName <> "' cannot use [[...]] references")
        ([ ( locSpan r, LabelThis, "reference not allowed in atomic alias template" )
         | r <- stRefs tmpl
         ]
         ++ [ ( aliasSp, LabelWhere, "declared as an atomic alias here" ) ])
        []
  let atomic
        = [ ( locVal (adName a)
            , fromMaybe
                (locVal (adName a))
                (lookupTemplate target (adTemplates a) >>= constantTemplate)
            )
          | a <- aliases
          , not (null (adTemplates a))
          ]
      atomicProds
        = [ RawProd
            canonical
            []
            CoreProd { cpHead      = canonical
                     , cpArity     = 0
                     , cpMetaCount = 0
                     , cpRhs       = [ REMetavar "$mv" aliasName base ]
                     , cpTemplate  = Template [ TpRef "$mv" ]
                     }
          | ( aliasName, base ) <- atomic
          ]
  explicit <- forM (edProds ed) $ \pd -> do
    ( p, apps ) <- elabProd tab emptyCtx target canonical 0 pd
    pure (RawProd canonical apps p)
  pure (atomicProds ++ explicit)

-- Families ------------------------------------------------------------------

familyProds :: Target -> Symtab -> Name -> FamilyDecl -> Elab ( [ RawProd ], [ CoreFamily ] )
familyProds target tab name fd = do
  let params     = fdParams fd
      arity      = length params
      baseCaps   = [ map locVal (pdCaps p) | p <- params ]
      caps       = case fdKind fd of
        FamilyDerive  -> [ if i == (0 :: Int)
                           then name : c
                           else c
                         | ( i, c ) <- zip [ 0 .. ] baseCaps
                         ]
        FamilyGrammar -> baseCaps
      paramMap   = Map.fromList (zip (map (locVal . pdName) params) [ 0 .. ])
      paramSpans = Map.fromList [ ( locVal (pdName p), locSpan (pdName p) ) | p <- params ]
      localNames = map (locVal . lrName) (fdWhere fd)
      localMap   = Map.fromList [ ( n, name <> "/" <> n ) | n <- localNames ]
      visibleCtx = Ctx paramMap localMap arity Map.empty
      localCtx   = Ctx paramMap localMap arity Map.empty
  when (fdKind fd == FamilyDerive && arity /= 1)
    $ reportAt
      (fdParamsSpan fd)
      ("derive family '" <> name <> "' must take exactly one parameter")
      ("expected 1 parameter, found " <> T.pack (show arity))
  foldM_ checkDupParam Map.empty params
  foldM_ checkDupLocal Map.empty (fdWhere fd)
  forM_ (fdWhere fd) $ \lr -> do
    let L lSp lName = lrName lr
    case Map.lookup lName paramSpans of
      Just pSp -> reportErr
        $ ElabError
          ("local rule '" <> lName <> "' shadows a parameter of '" <> name <> "'")
          [ ( lSp, LabelThis, "shadows family parameter" )
          , ( pSp, LabelWhere, "parameter declared here" )
          ]
          []
      Nothing  -> pure ()
  visibleProds <- forM (fdProds fd) $ \pd -> do
    ( p, apps ) <- elabProd tab visibleCtx target name arity pd
    pure (RawProd name apps p)
  localProds <- fmap concat $ forM (fdWhere fd) $ \lr -> do
    let lName  = locVal (lrName lr)
        hidden = fromMaybe (name <> "/" <> lName) (Map.lookup lName localMap)
    forM (lrProds lr) $ \pd -> do
      ( p, apps ) <- elabProd tab localCtx target hidden arity pd
      pure (RawProd hidden apps p)
  let visibleFamily
        = CoreFamily
        { cfName = name, cfArity = arity, cfKind = fdKind fd, cfParamCaps = caps, cfProds = [] }
      hiddenFamilies
        = [ CoreFamily { cfName      = hidden
                       , cfArity     = arity
                       , cfKind      = FamilyGrammar
                       , cfParamCaps = caps
                       , cfProds     = []
                       }
          | hidden <- Map.elems localMap
          ]
  pure ( visibleProds ++ localProds, visibleFamily : hiddenFamilies )
  where
    checkDupParam seen param = do
      let L sp pName = pdName param
      case Map.lookup pName seen of
        Just prev -> do
          reportErr
            $ ElabError
              ("duplicate parameter '" <> pName <> "' in family '" <> name <> "'")
              [ ( sp, LabelThis, "duplicate parameter" )
              , ( prev, LabelWhere, "first declared here" )
              ]
              []
          pure seen
        Nothing   -> pure (Map.insert pName sp seen)

    checkDupLocal seen lr = do
      let L sp lName = lrName lr
      case Map.lookup lName seen of
        Just prev -> do
          reportErr
            $ ElabError
              ("duplicate local rule in 'where' block of '" <> name <> "'")
              [ ( sp, LabelThis, "redeclared here" ), ( prev, LabelWhere, "first declared here" ) ]
              []
          pure seen
        Nothing   -> pure (Map.insert lName sp seen)

-- Production elaboration ----------------------------------------------------

data Atom = AtomTok RhsTok | AtomApp RhsTok RhsTok [ RhsTok ] RhsTok | AtomBinder RhsTok Atom

atomSpan :: Atom -> Span
atomSpan (AtomTok t) = rtSpan t
atomSpan (AtomApp w _ _ close) = rtSpan w <> rtSpan close
atomSpan (AtomBinder tok inner) = rtSpan tok <> atomSpan inner

data VKind = VNonTerm Term | VFamily Term | VMeta Text Text | VMetaSlot Term

data Flat
  = FlatLit !Span Bool Text Bool
  | FlatVal !Span Bool VKind (Maybe (Located Name)) (Maybe Name)

structure :: Symtab -> [ RhsTok ] -> Elab [ Atom ]
structure _ []         = pure []
structure tab (t : ts)
  | RkWord _ <- rtKind t
    , at : rest <- ts
    , RkSym "@" <- rtKind at
    , not (rtSpace at)
    , (u : us) <- rest
    , not (rtSpace u)
    = do
      parsed <- atomAt tab (u : us)
      case parsed of
        Nothing -> fatalAt
          (rtSpan u)
          "unbalanced parentheses in production right-hand side"
          "unbalanced parentheses"
        Just ( inner, remaining ) -> do
          more <- structure tab remaining
          pure (AtomBinder t inner : more)
structure tab (t : ts) = do
  parsed <- atomAt tab (t : ts)
  case parsed of
    Just ( a, rest ) -> (a :) <$> structure tab rest
    Nothing          -> fatalAt
      (rtSpan t)
      "unbalanced parentheses in production right-hand side"
      "unbalanced parentheses"

-- | A declared family followed immediately by an unmatched '(' is a compile
-- error rather than a silent literal fallback.  Other bare parentheses (for
-- example half-open intervals) remain ordinary literal tokens.
atomAt :: Symtab -> [ RhsTok ] -> Elab (Maybe ( Atom, [ RhsTok ] ))
atomAt _ []         = pure Nothing
atomAt tab (t : ts)
  | RkWord name <- rtKind t, (o : rest) <- ts, RkSym "(" <- rtKind o, not (rtSpace o)
    = case parenGroup rest of
      Just ( inner, close, remaining ) -> pure (Just ( AtomApp t o inner close, remaining ))
      Nothing
        | Map.member name (stFamilies tab) -> fatalAt
          (rtSpan t <> rtSpan o)
          ("unclosed family application '" <> name <> "('")
          "missing closing ')'"
        | otherwise -> pure (Just ( AtomTok t, ts ))
atomAt _ (t : ts)   = pure (Just ( AtomTok t, ts ))

parenGroup :: [ RhsTok ] -> Maybe ( [ RhsTok ], RhsTok, [ RhsTok ] )
parenGroup = go (0 :: Int) []
  where
    go _ _ [] = Nothing
    go depth acc (t : ts)
      | RkSym "(" <- rtKind t = go (depth + 1) (t : acc) ts
      | RkSym ")" <- rtKind t
        = if depth == 0
          then Just ( reverse acc, t, ts )
          else go (depth - 1) (t : acc) ts
      | otherwise = go depth (t : acc) ts

elabProd :: Symtab
         -> Ctx
         -> Target
         -> Name
         -> Int
         -> ProdDecl
         -> Elab ( CoreProd, [ ( Name, Bool, Span ) ] )
elabProd tab ctx target headName arity pd = do
  atoms <- structure tab (pdRhs pd)
  let metaNames = collectMetas atoms
      metaMap   = Map.fromList (zip metaNames [ arity .. ])
      ctx'      = ctx { cxMetas = metaMap }
  flat <- concat <$> mapM (flattenAtom tab ctx') atoms
  let suggestions
        = Map.fromListWith (flip (++)) [ ( n, [ sp ] ) | FlatVal sp _ _ _ (Just n) <- flat ]
  ( elemsRev, piecesRev, binders )
    <- foldM (assign headName suggestions) ( [], [], Map.empty ) (zip [ 0 :: Int .. ] flat)
  let elems         = reverse elemsRev
      defaultPieces = reverse piecesRev
      template      = case lookupTemplate target (pdTemplates pd) of
        Just t  -> t
        Nothing -> Template defaultPieces
      apps          = flatApps arity flat
  checkDupTemplates ("production of '" <> headName <> "'") (pdTemplates pd)
  forM_ (pdTemplates pd) $ \tmpl -> checkTemplateRefs suggestions binders tmpl
  pure
    ( CoreProd { cpHead      = headName
               , cpArity     = arity
               , cpMetaCount = Map.size metaMap
               , cpRhs       = elems
               , cpTemplate  = template
               }
    , apps
    )

assign :: Name
       -> Map Name [ Span ]
       -> ( [ RhsElem ], [ TemplatePiece ], Map Name Span )
       -> ( Int, Flat )
       -> Elab ( [ RhsElem ], [ TemplatePiece ], Map Name Span )
assign headName suggestions ( elemsRev, piecesRev, binders ) ( idx, item ) = case item of
  FlatLit _ space txt isWord -> do
    let elemKind
          = if isWord
            then RELitWord txt
            else RELitSym txt
    pure
      ( elemKind : guardedSpace (not (null elemsRev) && space) elemsRev
      , TpLit txt : guardedPieceSpace (not (null piecesRev) && space) piecesRev
      , binders
      )
  FlatVal sp space kind explicitBinder suggested -> do
    let countOf n = length (Map.findWithDefault [] n suggestions)
        ( binder, binderSp ) = case explicitBinder of
          Just (L bsp n) -> ( n, bsp )
          Nothing        -> case suggested of
            Just n
              | countOf n == 1 -> ( n, sp )
            _      -> ( "$" <> T.pack (show idx), sp )
    case ( Map.lookup binder binders, explicitBinder ) of
      ( Just prev, Just (L bsp _) ) -> reportErr
        $ ElabError
          ("duplicate binder '" <> binder <> "' in a production of '" <> headName <> "'")
          [ ( bsp, LabelThis, "duplicate binder" ), ( prev, LabelWhere, "first bound here" ) ]
          []
      _ -> pure ()
    let referenceable = isJust explicitBinder || countOf binder == 1
        binders'
          = if referenceable
            then Map.insertWith (\_ old -> old) binder binderSp binders
            else binders
    pure
      ( toElem binder kind : guardedSpace (not (null elemsRev) && space) elemsRev
      , TpRef binder : guardedPieceSpace (not (null piecesRev) && space) piecesRev
      , binders'
      )
  where
    guardedSpace True xs  = REOptSpace : xs
    guardedSpace False xs = xs

    guardedPieceSpace True xs  = TpLit " " : xs
    guardedPieceSpace False xs = xs

toElem :: Name -> VKind -> RhsElem
toElem binder (VNonTerm term)        = RENonTerm binder term
toElem binder (VFamily term)         = RENonTerm binder term
toElem binder (VMetaSlot term)       = RENonTerm binder term
toElem binder (VMeta aliasName base) = REMetavar binder aliasName base

checkTemplateRefs :: Map Name [ Span ] -> Map Name Span -> SurfaceTemplate -> Elab ()
checkTemplateRefs suggestions binders tmpl = forM_ (stRefs tmpl) $ \(L refSp ref)
  -> unless (Map.member ref binders) $ case Map.lookup ref suggestions of
    Just spans
      | length spans > 1 -> reportErr
        $ ElabError
          ("template variable '[["
           <> ref
           <> "]]' is ambiguous: the nonterminal appears "
           <> T.pack (show (length spans))
           <> " times; use an explicit binder")
          (( refSp, LabelThis, "ambiguous reference; bind explicitly with name@" <> ref )
           : [ ( occSp, LabelWhere, "occurrence here" ) | occSp <- spans ])
          []
    _          -> reportAt
      refSp
      ("unknown template variable '[[" <> ref <> "]]'")
      "not bound in this production"

-- | Turn an atom into flat literal/value items.  Non-family @word(...)@
-- groups are decomposed into their literal token sequence, exactly as the
-- design requires.
flattenAtom :: Symtab -> Ctx -> Atom -> Elab [ Flat ]
flattenAtom tab ctx (AtomBinder token inner) = do
  flats <- flattenAtom tab ctx inner
  let name = tokenWord token
      sp   = rtSpan token <> atomSpan inner
  case flats of
    [ FlatVal _ _ kind _ suggested ] -> pure
      [ FlatVal sp (rtSpace token) kind (Just (L (rtSpan token) name)) suggested ]
    _ -> fatalAt
      sp
      ("binder '" <> name <> "' must name a single nonterminal, family or metavariable")
      "invalid binder target"

flattenAtom tab ctx (AtomTok t) = pure (flattenTok tab ctx t)

flattenAtom tab ctx (AtomApp w open inner close)
  = case Map.lookup (tokenWord w) (stFamilies tab) of
    Just fd -> do
      let callSp = rtSpan w <> rtSpan close
      args <- parseArgs tab ctx callSp fd inner
      pure
        [ FlatVal callSp (rtSpace w) (VFamily (GCon (locVal (fdName fd)) args)) Nothing Nothing ]
    Nothing -> do
      innerAtoms <- structure tab inner
      innerFlats <- concat <$> mapM (flattenAtom tab ctx) innerAtoms
      pure (flattenTok tab ctx w ++ paren open ++ innerFlats ++ paren close)

paren :: RhsTok -> [ Flat ]
paren t = [ FlatLit (rtSpan t) (rtSpace t) (tokenSym t) False ]

flattenTok :: Symtab -> Ctx -> RhsTok -> [ Flat ]
flattenTok tab ctx t = case rtKind t of
  RkQuoted txt -> [ FlatLit (rtSpan t) (rtSpace t) txt (isWordText txt) ]
  RkSym s      -> [ FlatLit (rtSpan t) (rtSpace t) s False ]
  RkMeta m
    -> [ FlatVal (rtSpan t) (rtSpace t) (VMetaSlot (GVar (metaIndex ctx m))) Nothing Nothing ]
  RkWord w
    | Just i <- Map.lookup w (cxParams ctx)
      -> [ FlatVal (rtSpan t) (rtSpace t) (VNonTerm (GVar i)) Nothing (Just w) ]
    | Just hidden <- Map.lookup w (cxLocals ctx)
      -> [ FlatVal (rtSpan t) (rtSpace t) (VNonTerm (GCon hidden (paramArgs ctx))) Nothing (Just w)
         ]
    | Just canonical <- Map.lookup w (stAliasToEntity tab)
      -> [ FlatVal (rtSpan t) (rtSpace t) (VNonTerm (GCon canonical [])) Nothing (Just w) ]
    | otherwise -> [ FlatLit (rtSpan t) (rtSpace t) w True ]

metaIndex :: Ctx -> Name -> Int
metaIndex ctx name
  = fromMaybe
    (error ("internal: unregistered meta variable " <> T.unpack name))
    (Map.lookup name (cxMetas ctx))

paramArgs :: Ctx -> [ Term ]
paramArgs ctx = [ GVar i | i <- [ 0 .. cxArity ctx - 1 ] ]

tokenWord :: RhsTok -> Name
tokenWord t = case rtKind t of
  RkWord w -> w
  _        -> ""

tokenSym :: RhsTok -> Text
tokenSym t = case rtKind t of
  RkSym s -> s
  _       -> ""

parseArgs :: Symtab -> Ctx -> Span -> FamilyDecl -> [ RhsTok ] -> Elab [ Term ]
parseArgs tab ctx callSp fd toks = do
  let arity = length (fdParams fd)
      parts = splitCommas toks
  when (length parts /= arity)
    $ fatalErr
    $ ElabError
      ("family application has "
       <> T.pack (show (length parts))
       <> " arguments but arity is "
       <> T.pack (show arity))
      [ ( callSp
        , LabelThis
        , "expected "
          <> T.pack (show arity)
          <> " argument(s), found "
          <> T.pack (show (length parts))
        )
      , ( locSpan (fdName fd) <> fdParamsSpan fd, LabelWhere, "family declared here" )
      ]
      []
  mapM (parseTerm tab ctx callSp) parts

splitCommas :: [ RhsTok ] -> [ [ RhsTok ] ]
splitCommas = go (0 :: Int) [] []
  where
    go _ current acc []           = reverse (reverse current : acc)
    go depth current acc (t : ts)
      | RkSym "(" <- rtKind t = go (depth + 1) (t : current) acc ts
      | RkSym ")" <- rtKind t = go (depth - 1) (t : current) acc ts
      | RkSym "," <- rtKind t, depth == 0 = go depth [] (reverse current : acc) ts
      | otherwise = go depth (t : current) acc ts

parseTerm :: Symtab -> Ctx -> Span -> [ RhsTok ] -> Elab Term
parseTerm tab ctx parentSp toks = case toks of
  [ t ] -> parseAtomTerm t
  (w : o : rest)
    | RkWord name <- rtKind w, RkSym "(" <- rtKind o, Just ( inner, close ) <- unsnocList rest
    , RkSym ")" <- rtKind close -> case Map.lookup name (stFamilies tab) of
      Nothing -> fatalAt (rtSpan w) ("'" <> name <> "' is not a family") "not a declared family"
      Just fd -> do
        let callSp = rtSpan w <> rtSpan close
        args <- parseArgs tab ctx callSp fd inner
        pure (GCon (locVal (fdName fd)) args)
  _ -> fatalAt (toksSpan toks) "not a grammar term" "expected a grammar term"
  where
    toksSpan [] = parentSp
    toksSpan xs = foldMap rtSpan xs

    parseAtomTerm t = case rtKind t of
      RkMeta m -> pure (GVar (metaIndex ctx m))
      RkWord w
        | Just i <- Map.lookup w (cxParams ctx) -> pure (GVar i)
        | Just hidden <- Map.lookup w (cxLocals ctx) -> pure (GCon hidden (paramArgs ctx))
        | Just canonical <- Map.lookup w (stAliasToEntity tab) -> pure (GCon canonical [])
        | Just fd <- Map.lookup w (stFamilies tab) -> fatalErr
          $ ElabError
            ("family '" <> w <> "' requires arguments in a grammar term")
            [ ( rtSpan t, LabelThis, "missing family arguments" )
            , ( locSpan (fdName fd) <> fdParamsSpan fd, LabelWhere, "family declared here" )
            ]
            []
        | otherwise
          -> fatalAt (rtSpan t) ("'" <> w <> "' is not a grammar term") "not a grammar term"
      _        -> fatalAt (rtSpan t) "not a grammar term" "expected a grammar term"

collectMetas :: [ Atom ] -> [ Name ]
collectMetas = dedupOrd . concatMap go
  where
    go (AtomTok t) = metaOf t
    go (AtomApp t _ inner close) = metaOf t ++ concatMap metaOf inner ++ metaOf close
    go (AtomBinder _ a) = go a

    metaOf t = case rtKind t of
      RkMeta m -> [ m ]
      _        -> []

    dedupOrd = goDedup Set.empty
      where
        goDedup _ []          = []
        goDedup seen (x : xs)
          | Set.member x seen = goDedup seen xs
          | otherwise = x : goDedup (Set.insert x seen) xs

unsnocList :: [ a ] -> Maybe ( [ a ], a )
unsnocList [] = Nothing
unsnocList (x : xs) = Just (go x xs)
  where
    go cur []       = ( [], cur )
    go cur (y : ys)
      = let
          ( hd, lst ) = go y ys
        in 
          ( cur : hd, lst )

checkDupTemplates :: Text -> [ SurfaceTemplate ] -> Elab ()
checkDupTemplates owner = foldM_ step Map.empty
  where
    step seen tmpl = do
      let tgt = stTarget tmpl
          sp  = stSpan tmpl
      case Map.lookup tgt seen of
        Just prev -> do
          reportErr
            $ ElabError
              ("duplicate template for target '" <> tgt <> "' in " <> owner)
              [ ( sp, LabelThis, "duplicate '" <> tgt <> "' template" )
              , ( prev, LabelWhere, "first '" <> tgt <> "' template here" )
              ]
              []
          pure seen
        Nothing   -> pure (Map.insert tgt sp seen)

-- Static checks -------------------------------------------------------------

checkCapabilities :: Symtab -> Elab ()
checkCapabilities tab = do
  let caps = stCapabilities tab
  forM_ (Map.elems (stEntityDecls tab)) $ \ed -> forM_ (edDeriving ed) $ \dc -> do
    let L capSp capName = dcCap dc
    unless (Set.member capName caps)
      $ reportAt capSp ("unknown capability '" <> capName <> "'") "unknown capability"
    unless (null (dcPrems dc))
      $ reportAt
        (dcSpan dc)
        ("entity deriving clause cannot have 'if' premises (capability '" <> capName <> "')")
        "premises are only allowed on family declarations"
  forM_ (Map.elems (stFamilies tab)) $ \fd -> do
    let fName      = locVal (fdName fd)
        paramNames = Set.fromList (map (locVal . pdName) (fdParams fd))
    forM_ (fdParams fd) $ \p -> forM_ (pdCaps p) $ \(L capSp c) -> unless (Set.member c caps)
      $ reportAt
        capSp
        ("unknown capability '" <> c <> "' in parameter constraint of '" <> fName <> "'")
        "unknown capability"
    forM_ (fdDeriving fd) $ \dc -> do
      let L capSp capName = dcCap dc
      unless (Set.member capName caps)
        $ reportAt capSp ("unknown capability '" <> capName <> "'") "unknown capability"
      forM_ (dcPrems dc) $ \( L pSp p, L cSp c ) -> do
        unless (Set.member p paramNames)
          $ reportAt
            pSp
            ("unknown parameter '" <> p <> "' in deriving clause of '" <> fName <> "'")
            "unknown family parameter"
        unless (Set.member c caps)
          $ reportAt cSp ("unknown capability '" <> c <> "'") "unknown capability"

buildDeriveTable :: Symtab -> Elab DeriveTable
buildDeriveTable tab = do
  entityRules <- fmap concat $ forM (Map.toList (stEntityDecls tab)) $ \( canonical, ed )
    -> forM (edDeriving ed) $ \dc -> pure
      ( dcSpan dc, DeriveRule (locVal (dcCap dc)) ( canonical, 0 ) [] )
  familyRules <- fmap concat $ forM (Map.toList (stFamilies tab)) $ \( name, fd )
    -> forM (fdDeriving fd) $ \dc -> do
      let params = Map.fromList (zip (map (locVal . pdName) (fdParams fd)) [ 0 :: Int .. ])
          prems  = [ ( i, c ) | ( L _ p, L _ c ) <- dcPrems dc, Just i <- [ Map.lookup p params ] ]
      pure ( dcSpan dc, DeriveRule (locVal (dcCap dc)) ( name, length (fdParams fd) ) prems )
  let rules = entityRules ++ familyRules
  ( table, _ ) <- foldM insertRule ( Map.empty, Map.empty ) rules
  pure table
  where
    insertRule ( tbl, spans ) ( sp, r ) = do
      let key = ( drCap r, fst (drHead r), snd (drHead r) )
      case Map.lookup key spans of
        Just prev -> do
          reportErr
            $ ElabError
              "duplicate deriving clause for the same constructor and capability"
              [ ( sp, LabelThis, "duplicate deriving clause" )
              , ( prev, LabelWhere, "first derived here" )
              ]
              []
          pure ( tbl, spans )
        Nothing   -> pure ( Map.insert key (drPrems r) tbl, Map.insert key sp spans )

-- | Reject recursive family calls whose argument grows, e.g.
-- @w(X) ::= w(list(X))@.
checkIncreasingRecursion :: Map Name CoreFamily -> [ ( Int, RawProd ) ] -> Elab ()
checkIncreasingRecursion families numbered = do
  let familyNames = Set.fromList (Map.keys families)
      edges
        = [ ( rpHead r, h, growing, sp )
          | ( _, r ) <- numbered
          , Set.member (rpHead r) familyNames
          , ( h, growing, sp ) <- rpAppSpans r
          , Set.member h familyNames
          ]
      graph       = Map.fromListWith (++) [ ( f, [ h ] ) | ( f, h, _, _ ) <- edges ]
      vertices    = [ ( f, f, Map.findWithDefault [] f graph ) | f <- Set.toList familyNames ]
  forM_ (stronglyConnComp vertices) $ \scc -> do
    let members  = Set.fromList (sccNodes scc)
        internal
          = [ ( f, h, g, sp )
            | ( f, h, g, sp ) <- edges
            , Set.member f members
            , Set.member h members
            ]
        growing  = [ ( f, h, sp ) | ( f, h, True, sp ) <- internal ]
    unless (null growing)
      $ reportErr
      $ ElabError
        ("recursive family call increases its argument: "
         <> T.intercalate ", " [ f <> " -> " <> h | ( f, h, _ ) <- growing ])
        [ ( sp, LabelThis, "recursive argument grows here" ) | ( _, _, sp ) <- growing ]
        []

flatApps :: Int -> [ Flat ] -> [ ( Name, Bool, Span ) ]
flatApps arity = concatMap fromFlat
  where
    fromFlat (FlatVal sp _ (VNonTerm term) _ _) = termApps sp term
    fromFlat (FlatVal sp _ (VFamily term) _ _) = termApps sp term
    fromFlat _ = []

    termApps _ (GVar _)       = []
    termApps sp (GCon h args) = ( h, any argGrows args, sp ) : concatMap (termApps sp) args

    argGrows (GVar _) = False
    argGrows arg      = any (< arity) arg

sccNodes :: SCC a -> [ a ]
sccNodes (AcyclicSCC a) = [ a ]
sccNodes (CyclicSCC as) = as

-- Helpers -------------------------------------------------------------------

lookupTemplate :: Target -> [ SurfaceTemplate ] -> Maybe Template
lookupTemplate target = fmap stBody . find ((== target) . stTarget)

constantTemplate :: Template -> Maybe Text
constantTemplate (Template ps) = case [ n | TpRef n <- ps ] of
  [] -> Just (T.concat [ t | TpLit t <- ps ])
  _  -> Nothing
