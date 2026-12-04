{-# LANGUAGE MultiParamTypeClasses #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Parser for @.syntax@ files.
module Htt.Syntax.Parser ( parseSyntax, parseSyntaxDiag, stripComments, parseTemplate ) where

import           Control.Monad                    ( unless, void, when )

import           Data.Char                        ( isSpace )
import           Data.Text                        ( Text )
import qualified Data.Text                        as T

import qualified Error.Diagnose                   as Diag
import qualified Error.Diagnose.Compat.Megaparsec as MP

import           Htt.Syntax.AST

import           Text.Megaparsec
import           Text.Megaparsec.Char             ( char, newline, string )

data SyntaxError = SyntaxError
  deriving ( Eq, Ord, Show )

instance ShowErrorComponent SyntaxError where
  showErrorComponent _ = ""

instance MP.HasHints SyntaxError Text where
  hints _ = []

type P = Parsec SyntaxError Text

-- | Strip comments while preserving line numbering.  Line comments use
-- Haskell's rule: @--@ only starts a comment when the preceding character is
-- not a symbol character and the following character is whitespace or the end
-- of the line.  Block comments nest; an unclosed block comment returns the
-- 1-based position of its outermost @{-@.  Strings and @{{ ... }}@ templates
-- are copied verbatim.
stripComments :: Text -> Either ( Int, Int ) Text
stripComments src = T.pack . fst <$> go ( 1, 1 ) '\n' (T.unpack src)
  where
    go :: ( Int, Int ) -> Char -> String -> Either ( Int, Int ) ( String, ( Int, Int ) )
    go pos _ [] = Right ( [], pos )
    go pos _ ('"' : rest) = do
      ( body, pos' ) <- str (advance '"' pos) rest
      pure ( '"' : body, pos' )
    go pos _ ('{' : '{' : rest) = do
      ( body, pos' ) <- tmpl (advance '{' (advance '{' pos)) rest
      pure ( '{' : '{' : body, pos' )
    go pos _ ('{' : '-' : rest) = do
      ( body, pos' ) <- block pos (advance '-' (advance '{' pos)) (1 :: Int) rest
      pure ( ' ' : ' ' : body, pos' )
    go pos prev ('-' : '-' : rest)
      | not (isSymbolChar prev), startsLineComment rest = do
        ( body, pos' ) <- lineComment (advance '-' (advance '-' pos)) rest
        pure ( ' ' : ' ' : body, pos' )
    go pos _ (c : rest) = do
      ( body, pos' ) <- go (advance c pos) c rest
      pure ( c : body, pos' )

    startsLineComment []      = True
    startsLineComment (c : _) = isSpace c

    advance :: Char -> ( Int, Int ) -> ( Int, Int )
    advance '\n' ( line, _ ) = ( line + 1, 1 )
    advance _ ( line, col )  = ( line, col + 1 )

    str :: ( Int, Int ) -> String -> Either ( Int, Int ) ( String, ( Int, Int ) )
    str pos [] = Right ( [], pos )
    str pos ('\\' : c : rest) = do
      ( body, pos' ) <- str (advance c (advance '\\' pos)) rest
      pure ( '\\' : c : body, pos' )
    str pos ('"' : rest) = do
      ( body, pos' ) <- go (advance '"' pos) '"' rest
      pure ( '"' : body, pos' )
    str pos (c : rest) = do
      ( body, pos' ) <- str (advance c pos) rest
      pure ( c : body, pos' )

    tmpl :: ( Int, Int ) -> String -> Either ( Int, Int ) ( String, ( Int, Int ) )
    tmpl pos [] = Right ( [], pos )
    tmpl pos ('}' : '}' : rest) = do
      ( body, pos' ) <- go (advance '}' (advance '}' pos)) '}' rest
      pure ( '}' : '}' : body, pos' )
    tmpl pos (c : rest) = do
      ( body, pos' ) <- tmpl (advance c pos) rest
      pure ( c : body, pos' )

    block :: ( Int, Int )
          -> ( Int, Int )
          -> Int
          -> String
          -> Either ( Int, Int ) ( String, ( Int, Int ) )
    block outerPos _ _ [] = Left outerPos
    block outerPos pos d ('{' : '-' : rest) = do
      ( body, pos' ) <- block outerPos (advance '-' (advance '{' pos)) (d + 1) rest
      pure ( ' ' : ' ' : body, pos' )
    block outerPos pos d ('-' : '}' : rest)
      | d <= 1 = do
        ( body, pos' ) <- go (advance '}' (advance '-' pos)) '}' rest
        pure ( ' ' : ' ' : body, pos' )
      | otherwise = do
        ( body, pos' ) <- block outerPos (advance '}' (advance '-' pos)) (d - 1) rest
        pure ( ' ' : ' ' : body, pos' )
    block outerPos pos d (c : rest) = do
      ( body, pos' ) <- block outerPos (advance c pos) d rest
      pure
        ( (if c == '\n'
             then '\n'
             else ' ')
          : body
        , pos'
        )

    lineComment :: ( Int, Int ) -> String -> Either ( Int, Int ) ( String, ( Int, Int ) )
    lineComment pos [] = Right ( [], pos )
    lineComment pos ('\n' : rest) = do
      ( body, pos' ) <- go (advance '\n' pos) '\n' rest
      pure ( '\n' : body, pos' )
    lineComment pos (_ : rest) = do
      ( body, pos' ) <- lineComment (advance ' ' pos) rest
      pure ( ' ' : body, pos' )

parseSyntax :: Text -> Either Text SurfaceFile
parseSyntax src = do
  let norm = T.replace "\r\n" "\n" src
  cleaned <- either (const (Left "unclosed block comment")) Right (stripComments norm)
  case runParser (pFile <* eof) "<syntax>" cleaned of
    Left bundle -> Left (T.pack (errorBundlePretty bundle))
    Right file  -> Right file

-- | Parse a rules file and return a ready-to-print diagnostic on failure.
parseSyntaxDiag :: FilePath -> Text -> Either (Diag.Diagnostic Text) SurfaceFile
parseSyntaxDiag path src = case stripComments norm of
  Left ( line, col ) -> Left
    $ Diag.addFile
      (Diag.addReport
         mempty
         (Diag.Err
            Nothing
            "unclosed block comment"
            [ ( Diag.Position ( line, col ) ( line, col + 2 ) path
              , Diag.This "block comment is never closed"
              )
            ]
            []))
      path
      diagnosticSource
  Right cleaned      -> case runParser (pFile <* eof) path cleaned of
    Left bundle -> Left
      $ Diag.addFile
        (MP.errorDiagnosticFromBundle Nothing "syntax error" Nothing bundle)
        path
        diagnosticSource
    Right file  -> Right file
  where
    norm = T.replace "\r\n" "\n" src

    diagnosticSource = T.unpack norm

-- Whitespace & location helpers ---------------------------------------------

located :: P a -> P (Located a)
located p = (\s a e -> L (Span s e) a) <$> getOffset <*> p <*> getOffset

isHorizontal :: Char -> Bool
isHorizontal c = c == ' ' || c == '\t' || c == '\r'

hspace :: P ()
hspace = void (takeWhileP (Just "horizontal space") isHorizontal)

eol :: P ()
eol = hspace *> (void newline <|> eof)

skipBlankLines :: P ()
skipBlankLines = void (many (try (hspace *> newline)))

pIndent :: P Int
pIndent = hspace *> (unPos . sourceColumn <$> getSourcePos)

kw :: Text -> P ()
kw w = string w *> notFollowedBy (satisfy isIdentCont)

-- File structure ------------------------------------------------------------

pFile :: P SurfaceFile
pFile = do
  skipBlankLines
  decls <- many (pTopDecl <* skipBlankLines)
  pure (SurfaceFile decls)

pTopDecl :: P TopDecl
pTopDecl = do
  col <- pIndent
  if col /= 1
    then fail "top-level declaration must start in column 1"
    else do
      isFamily <- option False (True <$ lookAhead (try pFamilyHeaderPrefix))
      if isFamily
        then TdFamily <$> pFamilyDecl
        else TdEntity <$> pEntityDecl

pFamilyHeaderPrefix :: P ()
pFamilyHeaderPrefix = do
  _ <- (FamilyGrammar <$ kw "grammar") <|> (FamilyDerive <$ kw "derive")
  hspace
  _ <- pIdent
  hspace
  void (char '(')

-- Families ------------------------------------------------------------------

pFamilyDecl :: P FamilyDecl
pFamilyDecl = do
  start <- getOffset
  kind <- (FamilyGrammar <$ try (kw "grammar")) <|> (FamilyDerive <$ try (kw "derive"))
  hspace
  name <- located pIdent
  hspace
  L paramsSpan params <- located pParamList
  headerEnd <- getOffset
  hspace
  _ <- string "::="
  hspace
  ( prods, inlineDers ) <- pProdsAfterColonEq (const True)
  wds <- pOptionalWhere
  lineDers <- pOptionalDeriving
  let ders = inlineDers ++ lineDers
  pure
    FamilyDecl { fdSpan       = Span start headerEnd
               , fdKind       = kind
               , fdName       = name
               , fdParamsSpan = paramsSpan
               , fdParams     = params
               , fdProds      = prods
               , fdWhere      = wds
               , fdDeriving   = ders
               }

pParamList :: P [ ParamDecl ]
pParamList = do
  _ <- char '('
  hspace
  params <- sepBy1 pParam (hspace *> char ',' *> hspace)
  hspace
  _ <- char ')'
  pure params

pParam :: P ParamDecl
pParam = do
  name <- located pIdent
  caps <- many (try (hspace *> kw "derives" *> hspace *> located pIdent))
  pure (ParamDecl name caps)

-- Entities ------------------------------------------------------------------

pEntityDecl :: P EntityDecl
pEntityDecl = do
  aliases <- pAliasList
  let headerSpan = foldMap (locSpan . adName) aliases
  hspace
  hasBody <- option False (True <$ try (string "::="))
  if hasBody
    then do
      hspace
      ( prods, inlineDers ) <- pProdsAfterColonEq (const True)
      lineDers <- pOptionalDeriving
      pure (EntityDecl headerSpan aliases prods (inlineDers ++ lineDers))
    else do
      when (all (null . adTemplates) aliases)
        $ fail "entity declaration without '::=' must have a template annotation"
      inlineDers <- option [] (try (hspace *> pDerivingGroup))
      hspace
      eol
      lineDers <- pOptionalDeriving
      pure (EntityDecl headerSpan aliases [] (inlineDers ++ lineDers))

pAliasList :: P [ AliasDecl ]
pAliasList = do
  first <- pAlias
  rest <- many (try (hspace *> char ',' *> hspace *> pAlias))
  pure (first : rest)

pAlias :: P AliasDecl
pAlias = do
  name <- located pIdent
  templates <- many (try (hspace *> lookAhead (string "{{")) *> pTemplate)
  pure (AliasDecl name templates)

-- Productions ---------------------------------------------------------------

-- | Parse productions after @::=@.  The first production may be written
-- inline on the header line; further productions start with @|@ on their own
-- lines.  The predicate decides which indentation levels may start a
-- production line.
pProdsAfterColonEq :: (Int -> Bool) -> P ( [ ProdDecl ], [ DeriveCond ] )
pProdsAfterColonEq allowed = do
  ( inlineProds, inlineDers ) <- pOptionalInline
  lineParts <- many (pProdLine allowed)
  let lineProds = concatMap fst lineParts
      lineDers  = concatMap snd lineParts
  pure ( inlineProds ++ lineProds, inlineDers ++ lineDers )

pOptionalInline :: P ( [ ProdDecl ], [ DeriveCond ] )
pOptionalInline = do
  hspace
  lineEnded <- option False (True <$ lookAhead (void newline <|> eof))
  if lineEnded
    then pure ( [], [] )
    else do
      _ <- optional (try (char '|' *> hspace))
      first <- pProdRest
      rest <- many (try (hspace *> char '|' *> hspace) *> pProdRest)
      hspace
      ders <- option [] (try pDerivingGroup)
      hspace
      eol
      pure ( first : rest, ders )

pProdLine :: (Int -> Bool) -> P ( [ ProdDecl ], [ DeriveCond ] )
pProdLine allowed = do
  try $ do
    skipBlankLines
    col <- pIndent
    unless (allowed col) (fail "production line is not indented enough")
    void (char '|')
  hspace
  first <- pProdRest
  rest <- many (try (hspace *> char '|' *> hspace) *> pProdRest)
  hspace
  ders <- option [] (try pDerivingGroup)
  hspace
  eol
  pure ( first : rest, ders )

pProdRest :: P ProdDecl
pProdRest = do
  start <- getOffset
  toks <- many pRhsTok
  hspace
  templates <- many (pTemplate <* hspace)
  let sp = case foldMap rtSpan toks <> foldMap stSpan templates of
        NoSpan -> Span start start
        box    -> box
  pure (ProdDecl sp toks templates)

pRhsTok :: P RhsTok
pRhsTok = try $ do
  hadSpace <- option False (True <$ some (satisfy isHorizontal))
  start <- getOffset
  kind <- pRhsAtom
  end <- getOffset
  pure (RhsTok (Span start end) hadSpace kind)

pRhsAtom :: P RhsTokKind
pRhsAtom = (RkQuoted <$> pQuoted) <|> try pMeta <|> try pRhsWord <|> pSymbol

-- | The keyword @deriving@ followed by @(@ terminates a production so that an
-- inline @deriving (...)@ clause is not swallowed as RHS tokens.
pRhsWord :: P RhsTokKind
pRhsWord = do
  notFollowedBy (try (string "deriving" *> hspace *> char '('))
  RkWord <$> pIdent

pMeta :: P RhsTokKind
pMeta = do
  _ <- char '?'
  _ <- lookAhead (satisfy isIdentStart)
  RkMeta <$> pIdent

pSymbol :: P RhsTokKind
pSymbol = do
  notFollowedBy (string "{{")
  -- A lone '|' is the production separator; '--|', '|>', '||' are literals.
  notFollowedBy (char '|' <* notFollowedBy (satisfy isRhsRunChar))
  c <- satisfy isRhsSymbol
  case c of
    '(' -> pure (RkSym "(")
    ')' -> pure (RkSym ")")
    ',' -> pure (RkSym ",")
    '@' -> pure (RkSym "@")
    _   -> RkSym . T.cons c <$> pRhsRun

-- | Consume a symbol run but stop before a template opener.
pRhsRun :: P Text
pRhsRun = do
  next <- optional (try (notFollowedBy (string "{{") *> satisfy isRhsRunChar))
  case next of
    Nothing -> pure ""
    Just c  -> T.cons c <$> pRhsRun

isRhsSymbol :: Char -> Bool
isRhsSymbol c = c `elem` ("(),@" :: String) || isRhsRunChar c

-- | Symbol characters that may form a maximal operator token.  Non-start
-- identifier continuations such as digits (@0@, @1@) and underscores (@_@)
-- are included here so bare literals like @p . 0@ and @]_@ parse without
-- requiring quotes; identifier-start characters still go to 'pRhsWord'.
isRhsRunChar :: Char -> Bool
isRhsRunChar c
  = not (isSpace c) && not (isIdentStart c) && c /= '"' && c `notElem` ("(),@" :: String)

pQuoted :: P Text
pQuoted = do
  _ <- char '"'
  go []
  where
    go :: [ Char ] -> P Text
    go acc = do
      c <- anySingle
      case c of
        '"'  -> pure (T.pack (reverse acc))
        '\\' -> do
          d <- anySingle
          case d of
            '"'  -> go ('"' : acc)
            '\\' -> go ('\\' : acc)
            _    -> go (d : '\\' : acc)
        _    -> go (c : acc)

pIdent :: P Text
pIdent = do
  c <- satisfy isIdentStart <?> "identifier"
  rest <- takeWhileP Nothing isIdentCont
  pure (T.cons c rest)

-- Where blocks --------------------------------------------------------------

pOptionalWhere :: P [ LocalRule ]
pOptionalWhere = do
  skipBlankLines
  fromMaybeList <$> optional (try pWhereBlock)
  where
    fromMaybeList Nothing   = []
    fromMaybeList (Just xs) = xs

pWhereBlock :: P [ LocalRule ]
pWhereBlock = do
  col <- pIndent
  kw "where"
  hspace
  eol
  many (pLocalRule col)

pLocalRule :: Int -> P LocalRule
pLocalRule minCol = do
  name <- try $ do
    skipBlankLines
    col <- pIndent
    unless (col > minCol) (fail "local rule must be indented more than 'where'")
    n <- located pIdent
    hspace
    _ <- string "::="
    pure n
  hspace
  ( prods, ders ) <- pProdsAfterColonEq (> minCol)
  unless (null ders) (fail "local rules cannot have deriving clauses")
  pure (LocalRule name prods)

-- Deriving clauses ----------------------------------------------------------

pOptionalDeriving :: P [ DeriveCond ]
pOptionalDeriving = do
  skipBlankLines
  fromMaybeList <$> optional (try (pIndent *> pDerivingGroup <* eol))
  where
    fromMaybeList Nothing   = []
    fromMaybeList (Just xs) = xs

pDerivingGroup :: P [ DeriveCond ]
pDerivingGroup = do
  kw "deriving"
  hspace
  _ <- char '('
  hspace
  conds <- sepBy1 pDeriveCond (hspace *> char ',' *> hspace)
  hspace
  _ <- char ')'
  pure conds

pDeriveCond :: P DeriveCond
pDeriveCond = do
  start <- getOffset
  cap <- located pIdent
  prems <- option [] $ try $ do
    hspace
    kw "if"
    hspace
    sepBy1 pPremise (hspace *> kw "and" *> hspace)
  end <- getOffset
  pure (DeriveCond (Span start end) cap prems)

pPremise :: P ( Located Name, Located Name )
pPremise = do
  param <- located pIdent
  hspace
  kw "derives"
  hspace
  cap <- located pIdent
  pure ( param, cap )

-- Templates -----------------------------------------------------------------

pTemplate :: P SurfaceTemplate
pTemplate = do
  start <- getOffset
  _ <- try (string "{{")
  bodyStart <- getOffset
  body <- T.pack <$> manyTill anySingle (try (string "}}"))
  end <- getOffset
  case parseTemplateAt (Span start end) bodyStart body of
    Left err   -> fail (T.unpack err)
    Right tmpl -> pure tmpl

-- | Split a raw template body into @(target, template)@.
parseTemplate :: Text -> Either Text ( Target, Template )
parseTemplate raw = do
  st <- parseTemplateAt NoSpan 0 raw
  pure ( stTarget st, stBody st )

parseTemplateAt :: Span -> Int -> Text -> Either Text SurfaceTemplate
parseTemplateAt sp bodyStart raw = do
  let ( leadWs, rest0 ) = T.span isSpace raw
      off0 = bodyStart + T.length leadWs
      ( target, rest1 ) = T.break isSpace rest0
      off1 = off0 + T.length target
      ( midWs, rest2 ) = T.span isSpace rest1
      off2 = off1 + T.length midWs
      content = T.dropWhileEnd isSpace rest2
  if T.null target
    then Left "template requires a target name"
    else let
        ( pieces, refs ) = templatePiecesAt off2 content
      in 
        Right
          SurfaceTemplate
          { stSpan = sp, stTarget = target, stBody = Template pieces, stRefs = refs }

templatePiecesAt :: Int -> Text -> ( [ TemplatePiece ], [ Located Name ] )
templatePiecesAt off t
  | T.null t = ( [], [] )
  | otherwise
    = let
        ( pre, suffix ) = T.breakOn "[[" t
        preLen          = T.length pre
        refOff          = off + preLen
      in 
        if T.null suffix
          then ( lit pre, [] )
          else let
              afterOpen      = T.drop 2 suffix
              ( name, rest ) = T.span isIdentCont afterOpen
            in 
              if isTemplateName name && T.isPrefixOf "]]" rest
                then let
                    refEnd = refOff + 4 + T.length name
                    ( moreP, moreRef ) = templatePiecesAt refEnd (T.drop 2 rest)
                  in 
                    ( lit pre ++ TpRef name : moreP, L (Span refOff refEnd) name : moreRef )
                else let
                    ( moreP, moreRef ) = templatePiecesAt (refOff + 1) (T.drop 1 suffix)
                  in 
                    ( lit pre ++ TpLit "[" : moreP, moreRef )
  where
    lit x = [ TpLit x | not (T.null x) ]

isTemplateName :: Text -> Bool
isTemplateName name = case T.uncons name of
  Just ( c, _ ) -> isIdentStart c
  Nothing       -> False
