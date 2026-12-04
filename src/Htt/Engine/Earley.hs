{-# LANGUAGE OverloadedStrings #-}

-- | Scannerless Earley parser with first-order unification, built as a
-- two-phase SPPF:
--
-- * Phase 1 builds a finite shared packed parse forest (Scott 2008).  Chart
--   items contain no rendering information; every alpha-equivalent item key
--   maps to one 'NodeId', and all derivations are recorded as 'Edge's.
-- * Phase 2 memoizes rendering over the forest.  A visiting stack cuts every
--   cycle (Ott's vacuous parse filter), and caches are only populated when the
--   evaluation did not depend on such a cut.  Output sets are capped at two
--   distinct strings, so top-level ambiguity detection short-circuits.
module Htt.Engine.Earley ( parseEntry, OutSet(..), outToList ) where

import           Control.Monad                    ( forM, forM_, unless, when )
import           Control.Monad.Trans.State.Strict ( State
                                                  , evalState
                                                  , execState
                                                  , get
                                                  , gets
                                                  , modify
                                                  , state
                                                  )

import           Data.Char                        ( isDigit )
import           Data.Foldable                    ( toList )
import           Data.IntMap.Strict               ( IntMap )
import qualified Data.IntMap.Strict               as IntMap
import           Data.Map.Strict                  ( Map )
import qualified Data.Map.Strict                  as Map
import           Data.Maybe                       ( fromMaybe )
import           Data.Set                         ( Set )
import qualified Data.Set                         as Set
import           Data.Text                        ( Text )
import qualified Data.Text                        as T

import           Htt.Engine.Unify                 ( mergeContext, requireCap, resolve, unifyTerms )
import           Htt.Syntax.AST

type NodeId = Int

-- | Truncated output semiring: at most two distinct renderings.
data OutSet = OutZero | OutOne !Text | OutAmbig !Text !Text
  deriving ( Eq, Ord, Show )

-- | Canonical ambiguity constructor: @a < b@ invariant.
mkAmbig :: Text -> Text -> OutSet
mkAmbig a b
  | a == b = OutOne a
  | a < b = OutAmbig a b
  | otherwise = OutAmbig b a

outAdd :: OutSet -> OutSet -> OutSet
outAdd OutZero other = other
outAdd other OutZero = other
outAdd left@(OutAmbig _ _) right@(OutAmbig _ _) = min left right
outAdd left@(OutAmbig _ _) _ = left
outAdd _ right@(OutAmbig _ _) = right
outAdd (OutOne a) (OutOne b)
  | a == b = OutOne a
  | otherwise = mkAmbig a b

outCat :: OutSet -> OutSet -> OutSet
outCat OutZero _ = OutZero
outCat _ OutZero = OutZero
outCat (OutOne "") other = other
outCat other (OutOne "") = other
outCat (OutOne a) (OutOne b) = OutOne (a <> b)
outCat (OutAmbig a b) (OutOne t) = mkAmbig (a <> t) (b <> t)
outCat (OutOne t) (OutAmbig a b) = mkAmbig (t <> a) (t <> b)
outCat (OutAmbig a b) (OutAmbig c d) = twoDistinct [ a <> c, a <> d, b <> c, b <> d ]
  where
    twoDistinct (x : y : rest) = case filter (/= x) (y : rest) of
      (z : _) -> mkAmbig x z
      []      -> OutOne x
    twoDistinct _ = OutZero

isAmbig :: OutSet -> Bool
isAmbig (OutAmbig _ _) = True
isAmbig _ = False

outToList :: OutSet -> [ Text ]
outToList OutZero        = []
outToList (OutOne text)  = [ text ]
outToList (OutAmbig a b) = [ a, b ]

-- Chart items and SPPF ------------------------------------------------------

data Item
  = Item { itProd    :: !Int
         , itDot     :: !Int
         , itPos     :: !Int
         , itStart   :: !Int
         , itVars    :: IntMap GExpr
         , itSubst   :: Subst
         , itConstrs :: Constrs
         }
  deriving ( Eq, Ord, Show )

-- | Alpha-normalized chart key.  Rendering information is deliberately absent:
-- the forest is built purely from grammar/unification states.
data ItemKey
  = ItemKey { ikProd    :: !Int
            , ikDot     :: !Int
            , ikPos     :: !Int
            , ikStart   :: !Int
            , ikVars    :: IntMap GExpr
            , ikSubst   :: Subst
            , ikConstrs :: Constrs
            }
  deriving ( Eq, Ord, Show )

-- | Incoming derivation edges of a packed node.  The 'Maybe' payload of a
-- scan is the metavariable binder and its rendered occurrence.
data Edge
  = EdgeStart
  | EdgeSpace !NodeId
  | EdgeScan !NodeId (Maybe ( Name, Text ))
  | EdgeComplete !NodeId Name !NodeId
  deriving ( Eq, Ord, Show )

-- | Pre-indexed suffixes of the UTF-8 input text.  'T.tails' shares the
-- underlying buffer in O(n) total time, turning every position lookup into
-- O(log n) instead of repeated O(pos) UTF-8 scanning.
data InputView = InputView { ivLen :: !Int, ivSuffixes :: IntMap Text }

mkInputView :: Text -> InputView
mkInputView txt
  = let
      pairs = zip [ 0 :: Int .. ] (T.tails txt)
      len   = max 0 (length pairs - 1)
    in 
      InputView len (IntMap.fromAscList pairs)

dropFrom :: InputView -> Int -> Text
dropFrom iv pos = IntMap.findWithDefault "" pos (ivSuffixes iv)

data St
  = St { stGrammar  :: CoreGrammar
       , stInput    :: InputView
       , stNext     :: !Int
       , stNextNode :: !Int
       , stKeyToId  :: Map ItemKey NodeId
       , stNodes    :: IntMap Item
       , stPacked   :: IntMap (Set Edge)
       , stChart    :: IntMap [ NodeId ]
       , stQueue    :: [ ( NodeId, Item ) ]
       , stCur      :: !Int
       }

type M = State St

freshVar :: M MetaId
freshVar = state $ \s -> ( stNext s, s { stNext = stNext s + 1 } )

-- | Items currently packed at a chart position, paired with their node ids.
itemsAt :: St -> Int -> [ ( NodeId, Item ) ]
itemsAt st pos
  = [ ( nid, item )
    | nid <- IntMap.findWithDefault [] pos (stChart st)
    , Just item <- [ IntMap.lookup nid (stNodes st) ]
    ]

-- | Add an item/edge to the forest.  A duplicate 'ItemKey' reuses the existing
-- node and only records the new incoming edge; it is not enqueued again.
addItem :: Edge -> Item -> M ()
addItem edge rawItem = do
  st <- get
  let grammar = stGrammar st
      item    = trimItem rawItem
      key     = itemKey item
  if itemIsForbidden grammar item
    then pure ()
    else case Map.lookup key (stKeyToId st) of
      Just nid -> modify $ \s -> s
        { stPacked = IntMap.insertWith Set.union nid (Set.singleton edge) (stPacked s) }
      Nothing  -> do
        let nid     = stNextNode st
            pos     = itPos item
            chart'  = IntMap.alter (Just . maybe [ nid ] (nid :)) pos (stChart st)
            nodes'  = IntMap.insert nid item (stNodes st)
            keys'   = Map.insert key nid (stKeyToId st)
            packed' = IntMap.insert nid (Set.singleton edge) (stPacked st)
            queue'
              = if pos == stCur st
                then ( nid, item ) : stQueue st
                else stQueue st
        modify $ \s -> s { stNextNode = nid + 1
                         , stKeyToId  = keys'
                         , stNodes    = nodes'
                         , stPacked   = packed'
                         , stChart    = chart'
                         , stQueue    = queue'
                         }

-- | 0-width / same-span termination guard: a completed vacuous item may not
-- contain the same constructor twice on one root-to-leaf path.
itemIsForbidden :: CoreGrammar -> Item -> Bool
itemIsForbidden grammar item
  = isComplete grammar item
  && itStart item == itPos item
  && hasRepeatedConstructor (itemValueTerm grammar item)

itemValueTerm :: CoreGrammar -> Item -> GExpr
itemValueTerm grammar item
  = let
      prod   = prodOf grammar item
      params
        = [ fromMaybe (GVar (-1)) (IntMap.lookup i (itVars item))
          | i <- [ 0 .. cpArity prod - 1 ]
          ]
    in 
      GCon (cpHead prod) (map (resolve (itSubst item)) params)

-- | Over-approximate may-nullable constructors.  Used by the Shieber-style
-- same-position prediction restriction for nullable nonterminals.
nullableConstructors :: CoreGrammar -> Set Name
nullableConstructors grammar = go Set.empty
  where
    productions = IntMap.elems (cgProds grammar)

    go current
      = let
          next
            = Set.fromList
              [ cpHead prod | prod <- productions, all (nullableElem current) (cpRhs prod) ]
        in 
          if next == current
            then current
            else go next

    nullableElem current elemKind = case elemKind of
      REOptSpace       -> True
      RELitWord _      -> False
      RELitSym txt     -> T.null txt
      REMetavar {}     -> False
      RENonTerm _ term -> nullableTerm current term

    nullableTerm current term = case term of
      GVar _          -> True
      GCon headName _ -> Set.member headName current

hasRepeatedConstructor :: GExpr -> Bool
hasRepeatedConstructor = go Set.empty
  where
    go _ (GVar _) = False
    go path (GCon headName args)
      | Set.member headName path = True
      | otherwise = any (go (Set.insert headName path)) args

isComplete :: CoreGrammar -> Item -> Bool
isComplete grammar item = itDot item >= length (cpRhs (prodOf grammar item))

prodOf :: CoreGrammar -> Item -> CoreProd
prodOf grammar item
  = fromMaybe
    (error "internal: unknown production id")
    (IntMap.lookup (itProd item) (cgProds grammar))

nextElem :: CoreGrammar -> Item -> Maybe RhsElem
nextElem grammar item = case drop (itDot item) (cpRhs (prodOf grammar item)) of
  (e : _) -> Just e
  []      -> Nothing

-- | Drop bindings that are irrelevant to this item.  Variable identities are
-- preserved: items from different parents must still be able to unify.
trimItem :: Item -> Item
trimItem item
  = item { itSubst   = IntMap.filterWithKey (\var _ -> Set.member var keep) (itSubst item)
         , itConstrs = IntMap.filterWithKey (\var _ -> Set.member var keep) (itConstrs item)
         }
  where
    roots = concatMap varsOf (IntMap.elems (itVars item))

    keep  = Set.fromList (reachableVars (itSubst item) roots)

-- | Rename every 'MetaId' in an item to a fresh one.  Chart items are
-- deduplicated up to alpha-equivalence, so a retained representative may share
-- raw ids with an unrelated parent; freshening at completion prevents captures.
freshenItem :: Item -> M Item
freshenItem item = do
  renamings <- forM (Set.toList (itemMetaIds item)) $ \old -> do
    new <- freshVar
    pure ( old, new )
  let renaming = IntMap.fromList renamings
  pure
    item
    { itVars    = IntMap.map (renameExpr renaming) (itVars item)
    , itSubst
        = IntMap.map (renameExpr renaming) (IntMap.mapKeys (renameExprId renaming) (itSubst item))
    , itConstrs = IntMap.mapKeys (renameExprId renaming) (itConstrs item)
    }

itemMetaIds :: Item -> Set MetaId
itemMetaIds item
  = foldMap (foldMap Set.singleton) (itVars item)
  <> Set.fromList (IntMap.keys (itSubst item))
  <> foldMap (foldMap Set.singleton) (itSubst item)
  <> Set.fromList (IntMap.keys (itConstrs item))

renameExprId :: IntMap MetaId -> MetaId -> MetaId
renameExprId renaming var = IntMap.findWithDefault var var renaming

renameExpr :: IntMap MetaId -> GExpr -> GExpr
renameExpr renaming = fmap (\var -> IntMap.findWithDefault var var renaming)

-- | Alpha-normalized chart key.
itemKey :: Item -> ItemKey
itemKey item
  = ItemKey { ikProd    = itProd item
            , ikDot     = itDot item
            , ikPos     = itPos item
            , ikStart   = itStart item
            , ikVars    = IntMap.map rewrite (itVars item)
            , ikSubst   = IntMap.map rewrite (IntMap.mapKeys rename (itSubst item))
            , ikConstrs = IntMap.mapKeys rename (itConstrs item)
            }
  where
    roots      = concatMap varsOf (IntMap.elems (itVars item))

    order      = reachableVars (itSubst item) roots

    renaming   = IntMap.fromList (zip order [ 0 .. ])

    rename var = IntMap.findWithDefault var var renaming

    rewrite    = fmap rename

varsOf :: GExpr -> [ MetaId ]
varsOf = toList

reachableVars :: Subst -> [ MetaId ] -> [ MetaId ]
reachableVars subst = go Set.empty
  where
    go _ [] = []
    go seen (var : rest)
      | Set.member var seen = go seen rest
      | otherwise = var : case IntMap.lookup var subst of
        Nothing   -> go (Set.insert var seen) rest
        Just term -> go (Set.insert var seen) (varsOf term ++ rest)

-- Phase 1 -------------------------------------------------------------------

-- | Parse the whole input as one top-level declaration and return up to two
-- distinct renderings.  An empty result means \"no match\".
parseEntry :: CoreGrammar -> Text -> TopEntry -> OutSet
parseEntry grammar input entry
  = let
      inputLen     = ivLen inputView
      initialState
        = St { stGrammar  = grammar
             , stInput    = inputView
             , stNext     = 0
             , stNextNode = 0
             , stKeyToId  = Map.empty
             , stNodes    = IntMap.empty
             , stPacked   = IntMap.empty
             , stChart    = IntMap.empty
             , stQueue    = []
             , stCur      = 0
             }
      afterSetup   = execState (setup entry) initialState
      final        = runToEnd inputLen afterSetup
      rootIds
        = [ nid
          | nid <- IntMap.findWithDefault [] inputLen (stChart final)
          , Just item <- [ IntMap.lookup nid (stNodes final) ]
          , itStart item == 0
          , isComplete grammar item
          , cpHead (prodOf grammar item) == entryName entry
          ]
      forest       = Sppf grammar (stNodes final) (stPacked final)
    in 
      evalState (evalRoots forest rootIds) emptyEvalState
  where
    inputView = mkInputView input

    entryName (TopEntity name) = name
    entryName (TopFamily name) = name

    nullableNames = nullableConstructors grammar

    setup (TopEntity name) = startGoal 0 (GCon name []) IntMap.empty IntMap.empty
    setup (TopFamily name) = do
      let arity = maybe 0 cfArity (Map.lookup name (cgFamilies grammar))
      args <- mapM (const freshVar) [ 1 .. arity ]
      let goal = GCon name (map GVar args)
      case applyCaps name (map GVar args) IntMap.empty IntMap.empty of
        Nothing -> pure ()
        Just ( subst, constrs ) -> startGoal 0 goal subst constrs

    applyCaps :: Name -> [ GExpr ] -> Subst -> Constrs -> Maybe ( Subst, Constrs )
    applyCaps name args subst constrs = case Map.lookup name (cgFamilies grammar) of
      Nothing     -> Just ( subst, constrs )
      Just family -> foldCaps (zip args (cfParamCaps family)) ( subst, constrs )

    foldCaps [] acc = Just acc
    foldCaps (( arg, caps ) : rest) acc = do
      acc' <- requireAll arg caps acc
      foldCaps rest acc'

    requireAll arg caps acc
      = foldl'
        (\m cap -> m >>= uncurry (requireCap (cgDeriveTable grammar) arg cap))
        (Just acc)
        caps

    startGoal :: Int -> GExpr -> Subst -> Constrs -> M ()
    startGoal pos goal subst constrs = case goal of
      GVar _ -> pure ()
      GCon headName args -> forM_ (productionIds headName) $ \pid -> do
        let prod
              = fromMaybe
                (error "internal: unknown production")
                (IntMap.lookup pid (cgProds grammar))
            arity = cpArity prod
        when (arity == length args) $ do
          metaIds <- mapM (const freshVar) [ 1 .. cpMetaCount prod ]
          let vars
                = IntMap.fromList
                  (zip [ 0 .. arity - 1 ] args ++ zip [ arity .. ] (map GVar metaIds))
          case applyCaps headName args subst constrs of
            Nothing -> pure ()
            Just ( subst', constrs' ) -> addItem
              EdgeStart
              Item { itProd    = pid
                   , itDot     = 0
                   , itPos     = pos
                   , itStart   = pos
                   , itVars    = vars
                   , itSubst   = subst'
                   , itConstrs = constrs'
                   }

    productionIds headName = Map.findWithDefault [] headName (cgProdsByHead grammar)

    runToEnd n st
      | stCur st > n = st
      | otherwise
        = let
            stSeeded = st { stQueue = itemsAt st (stCur st) }
            stFixed  = fixCurrent stSeeded
          in 
            runToEnd n stFixed { stCur = stCur stFixed + 1 }

    -- Scan zero-width terminals can add items at the current position; drain
    -- and scan again before moving on.
    fixCurrent st
      = let
          stDrained = drain st
          stScanned = scanAt (stCur stDrained) stDrained
        in 
          if null (stQueue stScanned)
            then stScanned
            else fixCurrent stScanned

    drain st
      | null (stQueue st) = st
      | otherwise = case stQueue st of
        [] -> st
        (entryItem : rest) -> let
            st' = st { stQueue = rest }
          in 
            drain (handleItem entryItem st')

    handleItem ( nodeId, item ) st
      | isComplete (stGrammar st) item = completeItem st nodeId item
      | otherwise = case nextElem (stGrammar st) item of
        Nothing -> st
        Just REOptSpace -> let
            ( spaces, _ ) = T.span isDesignSpace (dropFrom (stInput st) (itPos item))
          in 
            runOn
              st
              (addItem
                 (EdgeSpace nodeId)
                 item { itDot = itDot item + 1, itPos = itPos item + T.length spaces })
        Just (RENonTerm _ term) -> runOn st $ do
          predict item term
          current <- get
          let children
                = [ ( childNode, child )
                  | ( childNode, child ) <- itemsAt current (itPos item)
                  , itStart child == itPos child
                  , isComplete (stGrammar current) child
                  ]
          forM_ children (uncurry (advance nodeId item))
        _ -> st

    runOn st action = execState action st

    predict item term = do
      let parentHead = cpHead (prodOf grammar item)
          nullableHead = Set.member parentHead nullableNames
          protectConcrete = nullableHead && itStart item == itPos item
          goal = resolve (itSubst item) (buildTerm (itVars item) term)
      case goal of
        GCon headName args
          | protectConcrete && headName == parentHead -> pure ()
          | otherwise
            -> startGoal (itPos item) (GCon headName args) (itSubst item) (itConstrs item)
        GVar var           -> predictVar item var nullableHead parentHead

    predictVar item var protect parentHead = do
      let table = cgDeriveTable grammar
          subst = itSubst item
          constrs = itConstrs item
          pos = itPos item
          candidateAllowed name = not (protect && name == parentHead)
      forM_ (cgVisibleEntities grammar) $ \name -> when (candidateAllowed name)
        $ case unifyTerms table (GVar var) (GCon name []) subst constrs of
          Nothing -> pure ()
          Just ( subst', constrs' ) -> startGoal pos (GCon name []) subst' constrs'
      forM_ (Set.toList (cgVisibleFamilies grammar)) $ \name -> when (candidateAllowed name) $ do
        let family = Map.lookup name (cgFamilies grammar)
            arity  = maybe 0 cfArity family
        args <- mapM (const freshVar) [ 1 .. arity ]
        let term = GCon name (map GVar args)
        case unifyTerms table (GVar var) term subst constrs of
          Nothing -> pure ()
          Just ( subst', constrs' ) -> case applyCaps name (map GVar args) subst' constrs' of
            Nothing -> pure ()
            Just ( subst'', constrs'' ) -> startGoal pos term subst'' constrs''

    completeItem st childNode child
      = foldl'
        (\st' ( parentNode, parent ) -> runOn st' (advance parentNode parent childNode child))
        st
        (itemsAt st (itStart child))

    advance parentNode parent childNode child = do
      grammar' <- gets stGrammar
      case nextElem grammar' parent of
        Just (RENonTerm binder term) -> do
          let parentProd    = prodOf grammar' parent
              childHead     = cpHead (prodOf grammar' child)
              slot          = resolve (itSubst parent) (buildTerm (itVars parent) term)
              selfCandidate = case slot of
                GVar _ -> Set.member (cpHead parentProd) nullableNames
                  && cpHead parentProd == childHead
                _      -> False
              headMatches   = case slot of
                GCon slotHead _ -> slotHead == childHead
                GVar _          -> not selfCandidate
          when headMatches $ do
            freshChild <- freshenItem child
            let endPos = itPos freshChild
                advancedDot = itDot parent + 1
                advancedComplete = advancedDot >= length (cpRhs parentProd)
                sameStart = itStart parent == itStart freshChild
                zeroChild = itStart freshChild == itPos freshChild
                zeroHead = zeroChild && cpHead parentProd == childHead
                childValue = itemValueTerm grammar' freshChild
                table = cgDeriveTable grammar'
                result
                  = mergeContext
                    table
                    (itSubst parent)
                    (itConstrs parent)
                    (itSubst freshChild)
                    (itConstrs freshChild)
                  >>= uncurry (unifyTerms table slot childValue)
            case result of
              Nothing -> pure ()
              Just ( subst', constrs' ) -> do
                let advancedItem
                      = parent { itDot     = advancedDot
                               , itPos     = endPos
                               , itSubst   = subst'
                               , itConstrs = constrs'
                               }
                    forbidden
                      = zeroHead
                      || (advancedComplete
                          && (sameStart || zeroChild)
                          && hasRepeatedConstructor (itemValueTerm grammar' advancedItem))
                unless forbidden $ addItem (EdgeComplete parentNode binder childNode) advancedItem
        _ -> pure ()

    scanAt pos st
      = foldl' (\st' ( nodeId, item ) -> runOn st' (scanOne pos nodeId item)) st (itemsAt st pos)

    scanOne pos nodeId item = case nextElem grammar item of
      Just (RELitWord word) -> case matchWord inputView pos word of
        Nothing  -> pure ()
        Just end -> addItem (EdgeScan nodeId Nothing) item { itDot = itDot item + 1, itPos = end }
      Just (RELitSym sym) -> case matchSymbol inputView pos sym of
        Nothing  -> pure ()
        Just end -> addItem (EdgeScan nodeId Nothing) item { itDot = itDot item + 1, itPos = end }
      Just (REMetavar binder aliasName base)
        -> case scanMetavar grammar inputView pos aliasName base of
          Nothing -> pure ()
          Just ( end, rendered ) -> addItem
            (EdgeScan nodeId (Just ( binder, rendered )))
            item { itDot = itDot item + 1, itPos = end }
      _ -> pure ()

isDesignSpace :: Char -> Bool
isDesignSpace c = c == ' ' || c == '\t' || c == '\r' || c == '\n'

buildTerm :: IntMap GExpr -> Term -> GExpr
buildTerm vars term = term >>= \index -> IntMap.findWithDefault (GCon "" []) index vars

-- Phase 2 -------------------------------------------------------------------

data Sppf
  = Sppf { sppfGrammar :: CoreGrammar, sppfNodes :: IntMap Item, sppfPacked :: IntMap (Set Edge) }

data EvalState
  = EvalState { esCompleted :: IntMap OutSet, esPartial :: IntMap (Set (Map Name OutSet)) }

emptyEvalState :: EvalState
emptyEvalState = EvalState IntMap.empty IntMap.empty

type EM = State EvalState

-- | Render every root, stopping as soon as ambiguity is known.
evalRoots :: Sppf -> [ NodeId ] -> EM OutSet
evalRoots forest = go OutZero
  where
    go acc [] = pure acc
    go acc (node : rest) = do
      ( out, _ ) <- evalCompleted forest Set.empty node
      let acc' = outAdd acc out
      if isAmbig acc'
        then pure acc'
        else go acc' rest

-- | Render a completed node.  A node already on the visiting stack is cut and
-- reports a cycle; results that depended on a cut are never cached.
evalCompleted :: Sppf -> Set NodeId -> NodeId -> EM ( OutSet, Bool )
evalCompleted forest visiting node
  | Set.member node visiting = pure ( OutZero, True )
  | otherwise = do
    cached <- gets (IntMap.lookup node . esCompleted)
    case cached of
      Just out -> pure ( out, False )
      Nothing  -> case IntMap.lookup node (sppfNodes forest) of
        Nothing   -> pure ( OutZero, False )
        Just item -> do
          ( partials, hitCycle ) <- evalPartial forest visiting node
          let template = cpTemplate (prodOf (sppfGrammar forest) item)
              out      = renderPartials template partials
          unless hitCycle $ modify $ \s -> s
            { esCompleted = IntMap.insert node out (esCompleted s) }
          pure ( out, hitCycle )

-- | Reconstruct the possible binder-value assignments of a packed node by
-- walking its incoming edges back to 'EdgeStart'.  Different incoming parents
-- stay as different maps so that correlations between binders are preserved;
-- multiple children under the same (parent, binder) are merged with outAdd.
evalPartial :: Sppf -> Set NodeId -> NodeId -> EM ( Set (Map Name OutSet), Bool )
evalPartial forest visiting node
  | Set.member node visiting = pure ( Set.empty, True )
  | otherwise = do
    cached <- gets (IntMap.lookup node . esPartial)
    case cached of
      Just partials -> pure ( partials, False )
      Nothing       -> case IntMap.lookup node (sppfNodes forest) of
        Nothing   -> pure ( Set.empty, False )
        Just item
          | itDot item == 0 -> do
            cachePartial node (Set.singleton Map.empty)
            pure ( Set.singleton Map.empty, False )
          | otherwise -> do
            let edges = Set.toList (IntMap.findWithDefault Set.empty node (sppfPacked forest))
                ( simpleEdges, completeEdges ) = splitEdges edges
                groups
                  = Map.toList
                    (Map.fromListWith
                       Set.union
                       [ ( ( parent, binder ), Set.singleton child )
                       | EdgeComplete parent binder child <- completeEdges
                       ])
                visiting' = Set.insert node visiting
            simpleResults <- forM simpleEdges (evalSimpleEdge forest visiting')
            groupResults <- forM groups $ \( ( parent, binder ), children ) -> do
              ( parentMaps, hitParent ) <- evalPartial forest visiting' parent
              ( childOutputs, hitChildren ) <- evalChildren forest visiting' (Set.toList children)
              let maps = Set.map (insertBinder binder childOutputs) parentMaps
              pure ( maps, hitParent || hitChildren )
            let results  = simpleResults ++ groupResults
                hitCycle = any snd results
                partials = Set.unions (map fst results)
            unless hitCycle (cachePartial node partials)
            pure ( partials, hitCycle )
  where
    cachePartial nodeId partials = modify $ \s -> s
      { esPartial = IntMap.insert nodeId partials (esPartial s) }

splitEdges :: [ Edge ] -> ( [ Edge ], [ Edge ] )
splitEdges = foldr step ( [], [] )
  where
    step edge@EdgeComplete {} ( simpleEdges, completeEdges )
      = ( simpleEdges, edge : completeEdges )
    step edge ( simpleEdges, completeEdges ) = ( edge : simpleEdges, completeEdges )

evalSimpleEdge :: Sppf -> Set NodeId -> Edge -> EM ( Set (Map Name OutSet), Bool )
evalSimpleEdge forest visiting edge = case edge of
  EdgeStart -> pure ( Set.singleton Map.empty, False )
  EdgeSpace parent -> evalPartial forest visiting parent
  EdgeScan parent Nothing -> evalPartial forest visiting parent
  EdgeScan parent (Just ( binder, rendered )) -> do
    ( partials, hitCycle ) <- evalPartial forest visiting parent
    pure ( Set.map (insertBinder binder (OutOne rendered)) partials, hitCycle )
  EdgeComplete {} -> pure ( Set.empty, False )

evalChildren :: Sppf -> Set NodeId -> [ NodeId ] -> EM ( OutSet, Bool )
evalChildren _ _ [] = pure ( OutZero, False )
evalChildren forest visiting (child : rest) = do
  ( out, hitChild ) <- evalCompleted forest visiting child
  if isAmbig out
    then pure ( out, hitChild )
    else do
      ( restOut, hitRest ) <- evalChildren forest visiting rest
      pure ( outAdd out restOut, hitChild || hitRest )

insertBinder :: Name -> OutSet -> Map Name OutSet -> Map Name OutSet
insertBinder = Map.insertWith outAdd

renderPartials :: Template -> Set (Map Name OutSet) -> OutSet
renderPartials template = go OutZero . Set.toList
  where
    go acc [] = acc
    go acc (partial : rest)
      = let
          acc' = outAdd acc (renderTemplate template partial)
        in 
          if isAmbig acc'
            then acc'
            else go acc' rest

renderTemplate :: Template -> Map Name OutSet -> OutSet
renderTemplate (Template pieces) values = foldl' step (OutOne "") pieces
  where
    step acc (TpLit txt)  = outCat acc (OutOne txt)
    step acc (TpRef name) = outCat acc (Map.findWithDefault OutZero name values)

-- Terminal matching ---------------------------------------------------------

charAt :: InputView -> Int -> Maybe Char
charAt iv index = fst <$> T.uncons (dropFrom iv index)

matchWord :: InputView -> Int -> Text -> Maybe Int
matchWord iv pos word
  | not (T.isPrefixOf word (dropFrom iv pos)) = Nothing
  | not boundaryBefore = Nothing
  | not boundaryAfter = Nothing
  | otherwise = Just (pos + T.length word)
  where
    boundaryBefore = case charAt iv (pos - 1) of
      Nothing -> True
      Just c  -> not (isIdentCont c)

    boundaryAfter  = case charAt iv (pos + T.length word) of
      Nothing -> True
      Just c  -> not (isIdentCont c)

matchSymbol :: InputView -> Int -> Text -> Maybe Int
matchSymbol iv pos sym
  | T.isPrefixOf sym (dropFrom iv pos) = Just (pos + T.length sym)
  | otherwise = Nothing

-- | Match an atomic metavariable occurrence, including its automatically
-- recognized suffix.
scanMetavar :: CoreGrammar -> InputView -> Int -> Name -> Text -> Maybe ( Int, Text )
scanMetavar grammar iv pos aliasName base
  | maybe False isIdentCont (charAt iv (pos - 1)) = Nothing
  | not (T.isPrefixOf aliasName (dropFrom iv pos)) = Nothing
  | otherwise = do
    ( suffixLength, suffixText ) <- parseSuffix grammar (dropFrom iv (pos + T.length aliasName))
    let end      = pos + T.length aliasName + suffixLength
        fullWord = T.take (end - pos) (dropFrom iv pos)
        explicit = Set.member fullWord (cgDeclaredNames grammar)
    if (not (T.null suffixText) && explicit) || not (boundaryAfter end)
      then Nothing
      else Just ( end, base <> suffixText )
  where
    boundaryAfter end = case charAt iv end of
      Nothing -> True
      Just c  -> not (isIdentCont c)

parseSuffix :: CoreGrammar -> Text -> Maybe ( Int, Text )
parseSuffix grammar text = do
  let ( digits, afterDigits )           = T.span isAsciiDigit text
      ( apostrophes, afterApostrophes ) = T.span (== '\'') afterDigits
  case T.uncons afterApostrophes of
    Just ( '_', afterUnderscore )
      | T.null digits -> do
        ( subLength, subText ) <- parseSubscript grammar afterUnderscore
        let rest = T.drop subLength afterUnderscore
            ( apostrophes2, _ ) = T.span (== '\'') rest
            consumed
              = T.length digits + T.length apostrophes + 1 + subLength + T.length apostrophes2
            formatted = apostrophes <> apostrophes2 <> "_{" <> subText <> "}"
        pure ( consumed, formatted )
    _ -> let
        subscript
          = if T.null digits
            then ""
            else "_{" <> digits <> "}"
        consumed  = T.length digits + T.length apostrophes
      in 
        pure ( consumed, apostrophes <> subscript )

parseSubscript :: CoreGrammar -> Text -> Maybe ( Int, Text )
parseSubscript grammar text
  = let
      ( digits, _ ) = T.span isAsciiDigit text
    in 
      if not (T.null digits)
        then Just ( T.length digits, digits )
        else firstJust [ tryAlias aliasName base | ( aliasName, base ) <- cgAtomicAliases grammar ]
  where
    tryAlias aliasName base
      | not (T.isPrefixOf aliasName text) = Nothing
      | otherwise
        = let
            after = T.drop (T.length aliasName) text
            ( digits, afterDigits ) = T.span isAsciiDigit after
          in 
            if not (T.null digits)
              then Just ( T.length aliasName + T.length digits, base <> "_{" <> digits <> "}" )
              else case T.uncons afterDigits of
                Just ( '_', afterUnderscore ) -> do
                  ( subLength, subText ) <- parseSubscript grammar afterUnderscore
                  pure ( T.length aliasName + 1 + subLength, base <> "_{" <> subText <> "}" )
                _ -> Just ( T.length aliasName, base )

isAsciiDigit :: Char -> Bool
isAsciiDigit = isDigit

firstJust :: [ Maybe a ] -> Maybe a
firstJust [] = Nothing
firstJust (Just a : _) = Just a
firstJust (Nothing : rest) = firstJust rest
