{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE OverloadedStrings #-}

-- | Target-file scanning, top-level entry selection, strict error
-- collection and the command-line driver.
module Htt.Filter
  ( Diagnostic(..)
  , compileRules
  , processText
  , scanChunks
  , runCLI
  , compileRulesDiag
  , toDiagnose
  , renderDiagnostic
  , formatDiagnostic
  , Chunk(..)
  ) where

import           Control.Exception         ( IOException, try )

import           Data.Either               ( lefts, rights )
import           Data.IntMap.Strict        ( IntMap )
import qualified Data.IntMap.Strict        as IntMap
import           Data.List                 ( isPrefixOf )
import           Data.Maybe                ( fromMaybe )
import           Data.Text                 ( Text )
import qualified Data.Text                 as T
import qualified Data.Text.IO              as TIO
import           Data.Version              ( showVersion )

import qualified Error.Diagnose            as Diag

import           Htt.Engine.Earley         ( OutSet(..), parseEntry )
import           Htt.Syntax.AST
import           Htt.Syntax.Elaborate      ( ElabError(..)
                                           , ElabLabelKind(..)
                                           , elaborate
                                           , elaborateDiag
                                           )
import           Htt.Syntax.Parser         ( parseSyntax, parseSyntaxDiag )

import           Paths_htt                 ( version )

import           Prettyprinter             ( defaultLayoutOptions, layoutPretty )
import           Prettyprinter.Render.Text ( renderStrict )

import           System.Exit               ( ExitCode(..) )
import           System.IO                 ( hIsTerminalDevice, hPrint, hPutStrLn, stderr )

data Diagnostic
  = Diagnostic { dgLine       :: Int
               , dgCol        :: Int
               , dgEndLine    :: Int
               , dgEndCol     :: Int
               , dgMessage    :: Text
               , dgRegion     :: Text
               , dgCandidates :: [ Text ]
               }
  deriving ( Eq, Show )

data Chunk = Raw Text | Region Int Int Int Int Text
  deriving ( Eq, Show )

-- | Parse and elaborate a rules file for a rendering target.
compileRules :: Target -> Text -> Either Text CoreGrammar
compileRules target source = case parseSyntax source of
  Left err      -> Left ("syntax error: " <> err)
  Right surface -> case elaborate target surface of
    Left errs     -> Left (T.intercalate "\n" errs)
    Right grammar -> Right grammar

-- | Parse/elaborate with a ready-to-print \'diagnose\' diagnostic.
compileRulesDiag :: FilePath -> Target -> Text -> Either (Diag.Diagnostic Text) CoreGrammar
compileRulesDiag path target source = case parseSyntaxDiag path source of
  Left diag     -> Left diag
  Right surface -> case elaborateDiag target surface of
    Left errs     -> Left (elabErrorsToDiagnose path source errs)
    Right grammar -> Right grammar

elabErrorsToDiagnose :: FilePath -> Text -> [ ElabError ] -> Diag.Diagnostic Text
elabErrorsToDiagnose path source errs
  = let
      norm = T.replace "\r\n" "\n" source
      lineStarts = buildLineStarts norm
      toReport e
        = Diag.Err
          Nothing
          (eeMessage e)
          [ ( pos, toMarker kind msg )
          | ( sp, kind, msg ) <- eeLabels e
          , Just pos <- [ spanToPosition lineStarts path sp ]
          ]
          (map Diag.Note (eeNotes e))
      toMarker LabelThis  = Diag.This
      toMarker LabelWhere = Diag.Where
    in 
      foldl' Diag.addReport (Diag.addFile mempty path (T.unpack norm)) (map toReport errs)

buildLineStarts :: Text -> IntMap Int
buildLineStarts src = trd (T.foldl' step ( 0, 1, IntMap.singleton 0 1 ) src)
  where
    step ( !off, !lineNum, !m ) '\n'
      = ( off + 1, lineNum + 1, IntMap.insert (off + 1) (lineNum + 1) m )
    step ( !off, !lineNum, !m ) _    = ( off + 1, lineNum, m )

    trd ( _, _, m ) = m

offsetToLineCol :: IntMap Int -> Int -> ( Int, Int )
offsetToLineCol lineStarts off = case IntMap.lookupLE off lineStarts of
  Just ( startOff, lineNum ) -> ( lineNum, off - startOff + 1 )
  Nothing -> ( 1, 1 )

spanToPosition :: IntMap Int -> FilePath -> Span -> Maybe Diag.Position
spanToPosition _ _ NoSpan = Nothing
spanToPosition lineStarts path (Span s e)
  = let
      startPos@( l1, c1 ) = offsetToLineCol lineStarts s
      endPos
        = if e <= s
          then ( l1, c1 + 1 )
          else offsetToLineCol lineStarts e
    in 
      Just (Diag.Position startPos endPos path)

-- | Scan Lua-style @[=[ ... ]=]@ regions.
scanChunks :: Text -> ( [ Chunk ], [ Diagnostic ] )
scanChunks input = go (T.unpack input) 1 1 [] []
  where
    go [] _ _ rawAcc chunksRev = ( reverse (flushRaw rawAcc chunksRev), [] )
    go ('[' : rest) line col rawAcc chunksRev = case parseOpener ('[' : rest) of
      Just ( equals, afterOpener ) -> let
          close = ']' : replicate equals '=' ++ "]"
        in 
          case findClose close afterOpener of
            Just ( content, afterClose ) -> let
                regionText      = '[' : replicate equals '=' ++ "[" ++ content ++ close
                ( line', col' ) = advanceMany regionText ( line, col )
                chunksRev'
                  = Region line col line' col' (T.strip (T.pack content))
                  : flushRaw rawAcc chunksRev
              in 
                go afterClose line' col' [] chunksRev'
            Nothing -> let
                restText   = T.pack ('[' : rest)
                diagnostic
                  = Diagnostic { dgLine       = line
                               , dgCol        = col
                               , dgEndLine    = line
                               , dgEndCol     = col + equals + 2
                               , dgMessage    = "unclosed region delimiter"
                               , dgRegion     = T.take 200 restText
                               , dgCandidates = []
                               }
              in 
                ( reverse (Raw restText : flushRaw rawAcc chunksRev), [ diagnostic ] )
      Nothing -> let
          ( line', col' ) = advance '[' ( line, col )
        in 
          go rest line' col' ('[' : rawAcc) chunksRev
    go (c : rest) line col rawAcc chunksRev = go rest line' col' (c : rawAcc) chunksRev
      where
        ( line', col' ) = advance c ( line, col )

    flushRaw [] chunksRev       = chunksRev
    flushRaw revChars chunksRev = Raw (T.pack (reverse revChars)) : chunksRev

parseOpener :: String -> Maybe ( Int, String )
parseOpener ('[' : rest)
  = let
      ( equals, afterEquals ) = span (== '=') rest
    in 
      case afterEquals of
        ('[' : after) -> Just ( length equals, after )
        _ -> Nothing
parseOpener _ = Nothing

findClose :: String -> String -> Maybe ( String, String )
findClose close = go []
  where
    go _ [] = Nothing
    go acc rest@(c : cs)
      | close `isPrefixOf` rest = Just ( reverse acc, drop (length close) rest )
      | otherwise = go (c : acc) cs

advance :: Char -> ( Int, Int ) -> ( Int, Int )
advance '\r' pos         = pos
advance '\n' ( line, _ ) = ( line + 1, 1 )
advance _ ( line, col )  = ( line, col + 1 )

advanceMany :: String -> ( Int, Int ) -> ( Int, Int )
advanceMany chars start = foldl' (flip advance) start chars

-- | Replace every region with its rendering.  All errors are collected; when
-- the list is non-empty no output is produced.
processText :: CoreGrammar -> Text -> Either [ Diagnostic ] Text
processText grammar input
  = let
      ( chunks, scanErrors ) = scanChunks input
      results = map renderChunk chunks
      diagnostics = lefts results
      allErrors = diagnostics ++ scanErrors
    in 
      if null allErrors
        then Right (T.concat (rights results))
        else Left allErrors
  where
    renderChunk (Raw txt) = Right txt
    renderChunk (Region line col endLine endCol content) = case parseRegion grammar content of
      Right rendered -> Right rendered
      Left ( message, candidates ) -> Left
        Diagnostic { dgLine       = line
                   , dgCol        = col
                   , dgEndLine    = endLine
                   , dgEndCol     = endCol
                   , dgMessage    = message
                   , dgRegion     = content
                   , dgCandidates = candidates
                   }

parseRegion :: CoreGrammar -> Text -> Either ( Text, [ Text ] ) Text
parseRegion grammar content = go (cgTopEntries grammar)
  where
    go [] = Left ( "no match", [] )
    go (entry : rest) = case parseEntry grammar content entry of
      OutZero -> go rest
      OutOne rendered -> Right rendered
      OutAmbig first second -> Left ( "ambiguity", [ first, second ] )

diagnosticSource :: Text -> String
diagnosticSource = T.unpack . T.replace "\r\n" "\n"

-- | Aggregate all target-region errors into one \'diagnose\' diagnostic.
toDiagnose :: FilePath -> Text -> [ Diagnostic ] -> Diag.Diagnostic Text
toDiagnose path source diagnostics
  = foldl'
    Diag.addReport
    (Diag.addFile mempty path (diagnosticSource source))
    (map reportOf diagnostics)
  where
    reportOf diagnostic
      = let
          position
            = Diag.Position
              ( dgLine diagnostic, dgCol diagnostic )
              ( dgEndLine diagnostic, dgEndCol diagnostic )
              path
          ( marker, notes ) = case dgMessage diagnostic of
            "no match" -> ( Diag.This "could not match any top-level declaration", [] )
            "ambiguity"
              -> ( Diag.This "multiple distinct renderings for this region"
                 , [ Diag.Note ("candidate " <> T.pack (show i) <> ": " <> candidate)
                   | ( i, candidate ) <- zip [ (1 :: Int) .. ] (take 2 (dgCandidates diagnostic))
                   ]
                 )
            "unclosed region delimiter" -> ( Diag.This "region opened here is never closed", [] )
            other -> ( Diag.This other, [] )
        in 
          Diag.Err Nothing (dgMessage diagnostic) [ ( position, marker ) ] notes

-- | Render a \'diagnose\' diagnostic as plain text (no ANSI escapes).
renderDiagnostic :: Diag.Diagnostic Text -> Text
renderDiagnostic diagnostic
  = renderStrict
    (layoutPretty
       defaultLayoutOptions
       (Diag.prettyDiagnostic Diag.WithUnicode (Diag.TabSize 4) diagnostic))

-- | Format one diagnostic for stderr.
formatDiagnostic :: FilePath -> Diagnostic -> Text
formatDiagnostic path diagnostic
  = T.concat
    [ T.pack path
    , ":"
    , T.pack (show (dgLine diagnostic))
    , ":"
    , T.pack (show (dgCol diagnostic))
    , ": "
    , dgMessage diagnostic
    , "\n  region: "
    , dgRegion diagnostic
    , candidates
    ]
  where
    candidates = case dgCandidates diagnostic of
      [] -> ""
      cs -> T.concat
        [ "\n  candidate " <> T.pack (show i) <> ": " <> c | ( i, c ) <- zip [ (1 :: Int) .. ] cs ]

-- CLI -----------------------------------------------------------------------

data Options
  = Options { optRules  :: FilePath
            , optInput  :: Maybe FilePath
            , optOutput :: Maybe FilePath
            , optTarget :: Target
            }

data Command = CmdHelp | CmdVersion | CmdRun Options

parseCommand :: [ String ] -> Either Text Command
parseCommand args
  | any (`elem` [ "-h", "--help" ]) args = Right CmdHelp
  | any (`elem` [ "-V", "--version" ]) args = Right CmdVersion
  | otherwise = CmdRun <$> parseOptions args

parseOptions :: [ String ] -> Either Text Options
parseOptions args = do
  ( positional, flags ) <- go args ( [], [] )
  ( rules, input ) <- case positional of
    [ r ]    -> Right ( r, Nothing )
    [ r, i ] -> Right ( r, Just i )
    []       -> Left "missing rules file"
    _        -> Left "too many positional arguments"
  output <- lookupOutput flags
  target <- lookupTarget flags
  pure (Options rules input output target)
  where
    go :: [ String ]
       -> ( [ String ], [ ( String, String ) ] )
       -> Either Text ( [ String ], [ ( String, String ) ] )
    go [] ( pos, flags ) = Right ( reverse pos, reverse flags )
    go ("-o" : value : rest) ( pos, flags ) = go rest ( pos, ( "-o", value ) : flags )
    go ("-t" : value : rest) ( pos, flags ) = go rest ( pos, ( "-t", value ) : flags )
    go (arg@('-' : _) : _) _ = Left ("unknown option: " <> T.pack arg)
    go (arg : rest) ( pos, flags ) = go rest ( arg : pos, flags )

    lookupOutput flags = case [ v | ( "-o", v ) <- flags ] of
      []    -> Right Nothing
      [ v ] -> Right (Just v)
      _     -> Left "duplicate -o option"

    lookupTarget flags = case [ v | ( "-t", v ) <- flags ] of
      []    -> Right "tex"
      [ v ] -> Right (T.pack v)
      _     -> Left "duplicate -t option"

usage :: Text
usage = "usage: htt <rules.syntax> [input] [-o output] [-t target]"

helpText :: Text
helpText
  = T.unlines
    [ usage
    , ""
    , "Replace [[...]] / [=[...]=] regions in an input document according to a .syntax grammar."
    , ""
    , "Options:"
    , "  -o <file>     Write rendered output to <file> instead of stdout"
    , "  -t <target>   Rendering target name (default: tex)"
    , "  -h, --help    Show this help message"
    , "  -V, --version Show version"
    ]

runCLI :: [ String ] -> IO ExitCode
runCLI args = case parseCommand args of
  Left err -> do
    hPutStrLn stderr (T.unpack err)
    hPutStrLn stderr (T.unpack usage)
    pure (ExitFailure 1)
  Right CmdHelp -> do
    TIO.putStr helpText
    pure ExitSuccess
  Right CmdVersion -> do
    putStrLn ("htt " ++ showVersion version)
    pure ExitSuccess
  Right (CmdRun options) -> do
    rulesResult <- readFileText (optRules options)
    case rulesResult of
      Left err          -> failWith (T.pack err)
      Right rulesSource -> do
        inputResult <- case optInput options of
          Nothing   -> Right <$> TIO.getContents
          Just path -> readFileText path
        case inputResult of
          Left err    -> failWith (T.pack err)
          Right input -> case compileRulesDiag (optRules options) (optTarget options) rulesSource of
            Left diag     -> do
              printDiag diag
              pure (ExitFailure 1)
            Right grammar -> case processText grammar input of
              Left diagnostics -> do
                printDiag (toDiagnose (sourceName options) input diagnostics)
                pure (ExitFailure 1)
              Right output     -> do
                wrote <- case optOutput options of
                  Nothing   -> TIO.putStr output >> pure True
                  Just path -> do
                    writeResult <- try (TIO.writeFile path output) :: IO (Either IOException ())
                    case writeResult of
                      Left err -> do
                        hPrint stderr err
                        pure False
                      Right () -> pure True
                pure
                  (if wrote
                     then ExitSuccess
                     else ExitFailure 1)
  where
    sourceName options = fromMaybe "<stdin>" (optInput options)

    printDiag diagnostic = do
      terminal <- hIsTerminalDevice stderr
      if terminal
        then Diag.printDiagnostic
          stderr
          Diag.WithUnicode
          (Diag.TabSize 4)
          Diag.defaultStyle
          diagnostic
        else TIO.hPutStr stderr (renderDiagnostic diagnostic <> "\n")

    failWith message = do
      hPutStrLn stderr (T.unpack message)
      pure (ExitFailure 1)

readFileText :: FilePath -> IO (Either String Text)
readFileText path = do
  result <- try (TIO.readFile path) :: IO (Either IOException Text)
  pure (either (Left . show) Right result)

