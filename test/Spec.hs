{-# LANGUAGE OverloadedStrings #-}

module Main ( main ) where

import           Control.Exception ( SomeException, evaluate, throwIO, try )
import           Control.Monad     ( forM, forM_, unless )

import           Data.List         ( sort )
import           Data.Text         ( Text )
import qualified Data.Text         as T
import qualified Data.Text.IO      as TIO

import           Htt.Engine.Earley ( outToList, parseEntry )
import           Htt.Filter        ( Diagnostic(..)
                                   , compileRules
                                   , compileRulesDiag
                                   , processText
                                   , renderDiagnostic
                                   , runCLI
                                   , toDiagnose
                                   )
import           Htt.Syntax.AST    ( CoreGrammar, Name, Target, TopEntry(..) )

import           System.Exit       ( ExitCode(..) )
import           System.IO         ( hClose, hFlush, openTempFile, stdout )
import           System.Timeout    ( timeout )

-- Tiny test harness ---------------------------------------------------------

type Test = ( String, IO () )

main :: IO ()
main = do
  results <- forM tests $ \( name, action ) -> do
    outcome <- try action :: IO (Either SomeException ())
    case outcome of
      Right () -> do
        putStrLn ("ok   " ++ name)
        hFlush stdout
        pure True
      Left err -> do
        putStrLn ("FAIL " ++ name)
        putStrLn ("     " ++ show err)
        hFlush stdout
        pure False
  let failures = length (filter not results)
  putStrLn ""
  putStrLn (show (length results - failures) ++ "/" ++ show (length results) ++ " tests passed")
  if failures == 0
    then pure ()
    else throwIO (userError (show failures ++ " test(s) failed"))

assertEq :: ( Eq a, Show a ) => String -> a -> a -> IO ()
assertEq label expected actual
  = unless (expected == actual)
  $ throwIO (userError (label ++ ": expected " ++ show expected ++ " but got " ++ show actual))

assertTrue :: String -> Bool -> IO ()
assertTrue label ok = unless ok (throwIO (userError (label ++ ": expected True")))

assertCompileFails :: String -> Either Text CoreGrammar -> IO ()
assertCompileFails label result = case result of
  Left _  -> pure ()
  Right _ -> throwIO (userError (label ++ ": compilation unexpectedly succeeded"))

assertCompileErrorContains :: String -> Text -> Either Text CoreGrammar -> IO ()
assertCompileErrorContains label needle result = case result of
  Left message
    | needle `T.isInfixOf` message -> pure ()
    | otherwise -> throwIO
      (userError
         (label ++ ": expected error containing " ++ show needle ++ " but got " ++ show message))
  Right _      -> throwIO (userError (label ++ ": compilation unexpectedly succeeded"))

compile :: Target -> Text -> IO CoreGrammar
compile target source = case compileRules target source of
  Left err      -> throwIO (userError ("rule compilation failed: " ++ T.unpack err))
  Right grammar -> pure grammar

entityOutputs :: CoreGrammar -> Name -> Text -> [ Text ]
entityOutputs grammar name input = outToList (parseEntry grammar input (TopEntity name))

familyOutputs :: CoreGrammar -> Name -> Text -> [ Text ]
familyOutputs grammar name input = outToList (parseEntry grammar input (TopFamily name))

assertEntity :: String -> CoreGrammar -> Name -> Text -> [ Text ] -> IO ()
assertEntity label grammar name input expected
  = assertEq label expected (entityOutputs grammar name input)

assertFamily :: String -> CoreGrammar -> Name -> Text -> [ Text ] -> IO ()
assertFamily label grammar name input expected
  = assertEq label expected (familyOutputs grammar name input)

-- Tests ---------------------------------------------------------------------

tests :: [ Test ]
tests
  = [ ( "line comments do not eat --> or --|", testLineComments )
    , ( "nested block comments", testBlockComments )
    , ( "metavariable shorthand and suffixes", testSuffixes )
    , ( "quoted literals and bare backslashes", testQuotedAndBackslash )
    , ( "template closes at first }} and supports targets", testTemplates )
    , ( "explicit metavariable wins over suffix", testVarInit )
    , ( "non-atomic nonterminal is not a metavariable", testNonAtomic )
    , ( "whitespace sensitivity", testWhitespace )
    , ( "word boundaries", testBoundaries )
    , ( "unicode identifiers", testUnicode )
    , ( "binder uniqueness is checked", testBinderErrors )
    , ( "default template synthesis", testDefaultTemplate )
    , ( "list family with where", testListWhere )
    , ( "deeply nested derived family", testDeepDerive )
    , ( "conjunctive capability propagation", testConjunction )
    , ( "repeated ?X imposes equality", testPolyEquality )
    , ( "increasing family recursion is rejected", testIncreasingRecursion )
    , ( "arity and capability static checks", testStaticChecks )
    , ( "pragma slots and alias target fallback", testPragmaAndFallback )
    , ( "left recursion and equal-output ambiguity", testLeftRecursion )
    , ( "different outputs are ambiguous", testAmbiguity )
    , ( "top-level declaration order", testTopLevelOrder )
    , ( "zero-span vacuous productions are filtered", testZeroSpan )
    , ( "Lua-style region delimiters", testLuaDelimiters )
    , ( "strict mode aggregates errors", testStrictErrors )
    , ( "CLI writes -o output and honours -t", testCliOutput )
    , ( "CLI does not write output on errors", testCliNoOutput )
    , ( "independent polymorphic slots stay independent", testPolymorphicIndependence )
    , ( "mutually recursive entities terminate", testMutualEntityRecursion )
    , ( "mutually recursive pass-through families terminate", testMutualFamilyRecursion )
    , ( "plain [ advances the reported column", testBracketColumn )
    , ( "binders inside non-family parentheses", testNonFamilyParenBinders )
    , ( "hidden where recursion and all-target templates are checked", testHiddenAndAllTargets )
    , ( "parser boundary cases", testParserBoundaries )
    , ( "no-prefix 0-width polymorphism terminates", testNoPrefixZeroWidth )
    , ( "literal word beats metavariable suffix", testLiteralPriority )
    , ( "unclosed family application and half-open interval", testUnclosedFamily )
    , ( "zero-width cycles terminate with non-empty templates", testZeroWidthCycles )
    , ( "diagnose renders target errors", testDiagnoseTarget )
    , ( "diagnose renders .syntax errors", testDiagnoseSyntax )
    , ( "diagnose locates elaboration errors with multi-markers", testDiagnoseElaboration )
    , ( "CLI --help, --version and CRLF spans", testCliFlagsAndCrlf )
    , ( "bare digits, underscores and committed production-line errors"
      , testBareDigitsAndLineCommit
      )
    ]

-- A. Lexing and surface syntax ---------------------------------------------

testLineComments :: IO ()
testLineComments = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr --> expr2@expr {{ tex [[expr1]] --> [[expr2]] }} -- trailing comment"
          , "| expr1@expr --| expr2@expr {{ tex [[expr1]] --| [[expr2]] }}"
          ]
  grammar <- compile "tex" source
  assertEntity "arrow" grammar "expr" "expr1 --> expr2" [ "e_{1} --> e_{2}" ]
  assertEntity "bar arrow" grammar "expr" "expr1 --| expr2" [ "e_{1} --| e_{2}" ]

testBlockComments :: IO ()
testBlockComments = do
  let source
        = T.unlines
          [ "{- outer {- inner -} still outer -}"
          , "expr {{ tex e }} ::="
          , "| ( {- inline -} expr ) {{ tex ([[expr]]) }}"
          , "{- another -}"
          ]
  grammar <- compile "tex" source
  assertEntity "block comments" grammar "expr" "(expr)" [ "(e)" ]
  assertEntity "block comments with spaces" grammar "expr" "(  expr  )" [ "(e)" ]

testSuffixes :: IO ()
testSuffixes = do
  let source = T.unlines [ "expr {{ tex e }}", "i {{ tex i }}" ]
  grammar <- compile "tex" source
  let cases
        = [ ( "expr1", "e_{1}" )
          , ( "expr12", "e_{12}" )
          , ( "expr'", "e'" )
          , ( "expr''", "e''" )
          , ( "expr_i", "e_{i}" )
          , ( "expr_i1", "e_{i_{1}}" )
          , ( "expr1'", "e'_{1}" )
          , ( "expr'_1", "e'_{1}" )
          , ( "expr_i'", "e'_{i}" )
          , ( "expr_1", "e_{1}" )
          , ( "expr_1'", "e'_{1}" )
          ]
  forM_ cases $ \( input, expected )
    -> assertEntity ("suffix " ++ T.unpack input) grammar "expr" input [ expected ]
  assertEntity "mixed digits+subscript is rejected" grammar "expr" "expr1_2" []

testQuotedAndBackslash :: IO ()
testQuotedAndBackslash = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr /\\ expr2@expr {{ tex [[expr1]] \\land [[expr2]] }}"
          , "| \\x. e"
          , "| \"|\" expr \"|\" {{ tex \\langle [[expr]] \\rangle }}"
          , "| \"--\" {{ tex \\text{--} }}"
          , "| \"type\""
          ]
  grammar <- compile "tex" source
  assertEntity "logic" grammar "expr" "expr1 /\\ expr2" [ "e_{1} \\land e_{2}" ]
  assertEntity "lambda" grammar "expr" "\\x. e" [ "\\x. e" ]
  assertEntity "bar literal" grammar "expr" "| expr |" [ "\\langle e \\rangle" ]
  assertEntity "double dash literal" grammar "expr" "--" [ "\\text{--}" ]
  assertEntity "type literal" grammar "expr" "type" [ "type" ]

testTemplates :: IO ()
testTemplates = do
  let source
        = T.unlines
          [ "expr {{ tex \\mathit{e} }} {{ typst E }} ::="
          , "| \"f\" e@expr {{ tex \\frac{a}{\\mathsf{[[e]]} } }} {{ typst [[e]] }}"
          ]
  texGrammar <- compile "tex" source
  typstGrammar <- compile "typst" source
  assertEntity
    "template first close (tex)"
    texGrammar
    "expr"
    "f expr1"
    [ "\\frac{a}{\\mathsf{\\mathit{e}_{1}} }" ]
  assertEntity "template target (typst)" typstGrammar "expr" "f expr1" [ "E_{1}" ]

testVarInit :: IO ()
testVarInit = do
  let source = T.unlines [ "var {{ tex v }}", "var_init {{ tex \\mathit{init} }}" ]
  grammar <- compile "tex" source
  assertEntity "explicit var_init" grammar "var_init" "var_init" [ "\\mathit{init}" ]
  assertEntity "var suffix still works" grammar "var" "var1" [ "v_{1}" ]
  let withoutInit = T.unlines [ "var {{ tex v }}" ]
  grammar' <- compile "tex" withoutInit
  assertEntity "var_init not swallowed" grammar' "var" "var_init" []

testNonAtomic :: IO ()
testNonAtomic = do
  let source = T.unlines [ "prop ::= | \"p\"" ]
  grammar <- compile "tex" source
  assertEntity "non-atomic name does not match" grammar "prop" "prop" []
  assertEntity "non-atomic production matches" grammar "prop" "p" [ "p" ]

-- B. Whitespace, boundaries, unicode ---------------------------------------

testWhitespace :: IO ()
testWhitespace = do
  let spaced = T.unlines [ "expr {{ tex e }} ::=", "| if e" ]
  grammar <- compile "tex" spaced
  assertEntity "spaced production allows space" grammar "expr" "if e" [ "if e" ]
  assertEntity "spaced production allows no space" grammar "expr" "if  e" [ "if e" ]
  assertEntity "spaced production rejects run-together" grammar "expr" "ife" []
  let glued = T.unlines [ "expr {{ tex e }} ::=", "| ife" ]
  grammar' <- compile "tex" glued
  assertEntity "glued production matches" grammar' "expr" "ife" [ "ife" ]
  assertEntity "glued production rejects spaced input" grammar' "expr" "if e" []

testBoundaries :: IO ()
testBoundaries = do
  let source = T.unlines [ "expr {{ tex e }} ::= | if" ]
  grammar <- compile "tex" source
  assertEntity "word literal matches" grammar "expr" "if" [ "if" ]
  assertEntity "word literal does not match ifx" grammar "expr" "ifx" []

testUnicode :: IO ()
testUnicode = do
  let source = T.unlines [ "表达 {{ tex E }}" ]
  grammar <- compile "tex" source
  assertEntity "unicode metavariable" grammar "表达" "表达1" [ "E_{1}" ]
  assertEntity "unicode boundary" grammar "表达" "表达x" []

-- C. Binders and templates --------------------------------------------------

testBinderErrors :: IO ()
testBinderErrors = do
  let source = T.unlines [ "expr {{ tex e }} ::=", "| expr + expr {{ tex [[expr]] }}" ]
  assertCompileFails "repeated bare nonterminal with template" (compileRules "tex" source)
  let okSource = T.unlines [ "expr {{ tex e }} ::=", "| a@expr + b@expr {{ tex [[a]] + [[b]] }}" ]
  grammar <- compile "tex" okSource
  assertEntity "explicit binders" grammar "expr" "expr + expr" [ "e + e" ]
  let uniqueSource = T.unlines [ "expr {{ tex e }} ::=", "| \"f\" expr {{ tex f([[expr]]) }}" ]
  uniqueGrammar <- compile "tex" uniqueSource
  assertEntity "unique bare reference" uniqueGrammar "expr" "f expr" [ "f(e)" ]
  let unknownSource = T.unlines [ "expr {{ tex e }} ::=", "| \"x\" {{ tex [[nope]] }}" ]
  assertCompileFails "unknown template variable" (compileRules "tex" unknownSource)

testDefaultTemplate :: IO ()
testDefaultTemplate = do
  let source = T.unlines [ "expr {{ tex e }} ::=", "| \"f\" expr" ]
  grammar <- compile "tex" source
  assertEntity "default template keeps rule spacing" grammar "expr" "f expr" [ "f e" ]

-- D. Families, deriving and where ------------------------------------------

testListWhere :: IO ()
testListWhere = do
  let source
        = T.unlines
          [ "expr {{ tex e }}"
          , "grammar list(X) ::="
          , "| [ ]"
          , "| [ xs@items ]"
          , "where"
          , "  items ::= x@X | x@X , xs@items"
          ]
  grammar <- compile "tex" source
  assertFamily "list literal" grammar "list" "[ expr, expr1 ]" [ "[ e , e_{1} ]" ]
  assertFamily "empty list" grammar "list" "[ ]" [ "[ ]" ]
  -- ''items'' is a hidden family: no top-level entry matches it.
  case processText grammar "[[ items ]]" of
    Left _    -> pure ()
    Right bad -> throwIO (userError ("hidden where rule matched at top level: " ++ T.unpack bad))

testDeepDerive :: IO ()
testDeepDerive = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr + expr2@expr {{ tex [[expr1]] + [[expr2]] }}"
          , "deriving (eqn)"
          , "grammar list(X) ::="
          , "| [ ]"
          , "| [ xs@items ]"
          , "where"
          , "  items ::= x@X | x@X , xs@items"
          , "deriving (eqn if X derives eqn)"
          , "derive eqn(X) ::="
          , "| lhs@X = rhs@X {{ tex [[lhs]] = [[rhs]] }}"
          ]
  grammar <- compile "tex" source
  assertFamily
    "deep eqn(list(list(expr)))"
    grammar
    "eqn"
    "[ [ expr ] ] = [ [ expr ] ]"
    [ "[ [ e ] ] = [ [ e ] ]" ]
  assertFamily "eqn(expr)" grammar "eqn" "expr = expr" [ "e = e" ]

testConjunction :: IO ()
testConjunction = do
  let source
        = T.unlines
          [ "derive eq(X) ::="
          , "| \"eq\" x@X {{ tex eq([[x]]) }}"
          , "expr {{ tex e }} deriving (eq)"
          , "value {{ tex v }} deriving (eq)"
          , "noeq {{ tex n }}"
          , "grammar pair(X, Y) ::="
          , "| \"<\" x@X \",\" y@Y \">\" {{ tex <[[x]],[[y]]> }}"
          , "deriving (eq if X derives eq and Y derives eq)"
          , "prop ::= | \"P\" eq(pair(?X, ?Y))"
          , "grammar box(X derives eq) ::="
          , "| \"box\" x@X {{ tex box([[x]]) }}"
          , "pbox ::= | \"B\" box(?X)"
          ]
  grammar <- compile "tex" source
  assertEntity "conjunction positive" grammar "prop" "P eq < expr , value >" [ "P eq(<e,v>)" ]
  assertEntity "conjunction negative" grammar "prop" "P eq < expr , noeq >" []
  assertEntity "parameter constraint positive" grammar "pbox" "B box expr" [ "B box(e)" ]
  assertEntity "parameter constraint negative" grammar "pbox" "B box noeq" []

testPolyEquality :: IO ()
testPolyEquality = do
  let source
        = T.unlines
          [ "a {{ tex A }}"
          , "b {{ tex B }}"
          , "prop ::= | \"p\" pair(?X, ?X)"
          , "grammar pair(X, Y) ::="
          , "| ( x@X , y@Y ) {{ tex ([[x]], [[y]]) }}"
          ]
  grammar <- compile "tex" source
  assertEntity "same ?X matches" grammar "prop" "p ( a , a )" [ "p (A, A)" ]
  assertEntity "same ?X rejects mismatch" grammar "prop" "p ( a , b )" []

testIncreasingRecursion :: IO ()
testIncreasingRecursion = do
  let source = T.unlines [ "grammar list(X) ::= | \"l\"", "grammar w(X) ::= | w(list(X))" ]
  assertCompileFails "increasing recursion" (compileRules "tex" source)
  let fine = T.unlines [ "grammar list(X) ::=", "| \"nil\"", "| \"cons\" x@X xs@list(X)" ]
  _ <- compile "tex" fine
  pure ()

-- E. Left recursion, ambiguity, order, vacuity -----------------------------

testStaticChecks :: IO ()
testStaticChecks = do
  let arity = T.unlines [ "grammar pair(X, Y) ::= | ( x@X , y@Y )", "expr ::= | pair(expr)" ]
  assertCompileFails "wrong family arity" (compileRules "tex" arity)
  let unknownCap = T.unlines [ "expr {{ tex e }} deriving (nope)" ]
  assertCompileFails "unknown capability" (compileRules "tex" unknownCap)
  let unknownPremise
        = T.unlines
          [ "derive eq(X) ::= | \"q\" x@X"
          , "grammar pair(X) ::= | ( x@X ) deriving (eq if Y derives eq)"
          ]
  assertCompileFails "unknown deriving parameter" (compileRules "tex" unknownPremise)

testPragmaAndFallback :: IO ()
testPragmaAndFallback = do
  let pragmaSource
        = T.unlines [ "{-# FUTURE PRAGMA #-}", "expr {{ tex e }} ::= | {-# INLINE #-} \"x\"" ]
  grammar <- compile "tex" pragmaSource
  assertEntity "pragma is ignored" grammar "expr" "x" [ "x" ]
  let fallbackSource = T.unlines [ "foo {{ typst F }} ::= | \"z\"" ]
  texGrammar <- compile "tex" fallbackSource
  typstGrammar <- compile "typst" fallbackSource
  assertEntity "alias falls back to its text" texGrammar "foo" "foo" [ "foo" ]
  assertEntity "alias target template" typstGrammar "foo" "foo" [ "F" ]

testLeftRecursion :: IO ()
testLeftRecursion = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr + expr2@expr {{ tex [[expr1]] + [[expr2]] }}"
          , "| atom"
          , "atom {{ tex a }} ::= | \"a\""
          ]
  grammar <- compile "tex" source
  assertEntity "left recursion same output" grammar "expr" "a + a + a" [ "a + a + a" ]

testAmbiguity :: IO ()
testAmbiguity = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr + expr2@expr {{ tex ([[expr1]] + [[expr2]]) }}"
          , "| atom"
          , "atom {{ tex a }} ::= | \"a\""
          ]
  grammar <- compile "tex" source
  case processText grammar "[[ a + a + a ]]" of
    Left [ diagnostic ] -> do
      assertEq "ambiguity kind" "ambiguity" (dgMessage diagnostic)
      assertEq "two candidates" 2 (length (dgCandidates diagnostic))
      assertTrue "distinct candidates" (length (sort (dgCandidates diagnostic)) == 2)
    Left other          -> throwIO (userError ("unexpected diagnostics: " ++ show other))
    Right bad           -> throwIO (userError ("expected ambiguity, got " ++ T.unpack bad))

testTopLevelOrder :: IO ()
testTopLevelOrder = do
  let source
        = T.unlines
          [ "one {{ tex 1 }} ::= | \"x\" {{ tex 1 }}", "two {{ tex 2 }} ::= | \"x\" {{ tex 2 }}" ]
  grammar <- compile "tex" source
  case processText grammar "[[ x ]]" of
    Left diagnostics -> throwIO (userError ("unexpected diagnostics: " ++ show diagnostics))
    Right output     -> assertEq "first declaration wins" "1" output

testZeroSpan :: IO ()
testZeroSpan = do
  let source = T.unlines [ "expr {{ tex e }} ::=", "| expr", "| \"a\"" ]
  grammar <- compile "tex" source
  assertEntity "zero-span self production" grammar "expr" "a" [ "a" ]
  let familySource = T.unlines [ "grammar list(X) ::=", "| list(X)", "| [ ]" ]
  grammar' <- compile "tex" familySource
  assertFamily "zero-span family production" grammar' "list" "[ ]" [ "[ ]" ]

-- F. Regions, strict errors and CLI -----------------------------------------

luaRules :: Text
luaRules
  = T.unlines
    [ "term {{ tex t }} ::="
    , "| \"[\" \"]\" {{ tex [\\,] }}"
    , "| \"[\" terms \"]\" {{ tex [ [[terms]] ] }}"
    , "| \"(\" term \")\""
    , "| \"[\" a1@term \",\" a2@term \")\" {{ tex [ [[a1]] , [[a2]] ) }}"
    , "| atom"
    , "atom {{ tex a }} ::="
    , "| \"x\""
    , "| \"y\""
    , "| \"a\""
    , "| \"b\""
    , "| \"e\""
    , "terms ::= term | t1@term \",\" ts@terms {{ tex [[t1]] , [[ts]] }}"
    ]

testLuaDelimiters :: IO ()
testLuaDelimiters = do
  grammar <- compile "tex" luaRules
  let document
        = T.unlines
          [ "A [[ [e] ]] B", "C [=[ [[ e ]] ]=] D", "E [=[ [x, [y]] ]=] F", "G [=[ [a, b) ]=] H" ]
  case processText grammar document of
    Left diagnostics -> throwIO (userError ("unexpected diagnostics: " ++ show diagnostics))
    Right output     -> assertEq
      "lua regions"
      (T.unlines [ "A [ e ] B", "C [ [ e ] ] D", "E [ x , [ y ] ] F", "G [ a , b ) H" ])
      output

testStrictErrors :: IO ()
testStrictErrors = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr + expr2@expr {{ tex ([[expr1]] + [[expr2]]) }}"
          , "| atom"
          , "atom {{ tex a }} ::= | \"a\""
          ]
  grammar <- compile "tex" source
  let document = T.unlines [ "line1 [[ zzz ]]", "line2 [[ a + a + a ]]", "line3 [=[ unclosed" ]
  case processText grammar document of
    Right bad        -> throwIO (userError ("expected errors, got " ++ T.unpack bad))
    Left diagnostics -> do
      assertEq "error count" 3 (length diagnostics)
      assertEq "first error message" "no match" (dgMessage (headDiagnostic diagnostics))
      assertEq "first error line" 1 (dgLine (headDiagnostic diagnostics))
      assertEq "first error column" 7 (dgCol (headDiagnostic diagnostics))
      assertEq "first error end line" 1 (dgEndLine (headDiagnostic diagnostics))
      assertEq "first error end column" 16 (dgEndCol (headDiagnostic diagnostics))
      assertEq "second error end line" 2 (dgEndLine (diagnostics !! 1))
      assertEq "second error end column" 22 (dgEndCol (diagnostics !! 1))
      assertEq "unclosed end line" 3 (dgEndLine (diagnostics !! 2))
      assertEq "unclosed end column" 10 (dgEndCol (diagnostics !! 2))
      assertEq "second error message" "ambiguity" (dgMessage (diagnostics !! 1))
      assertEq "unclosed error" "unclosed region delimiter" (dgMessage (diagnostics !! 2))
  where
    headDiagnostic []      = error "no diagnostics"
    headDiagnostic (d : _) = d

testCliOutput :: IO ()
testCliOutput = do
  let rules
        = T.unlines
          [ "expr {{ tex \\mathit{e} }} {{ typst E }} ::="
          , "| \"f\" e@expr {{ tex \\frac{a}{\\mathsf{[[e]]} } }} {{ typst [[e]] }}"
          ]
  ( rulesPath, rulesHandle ) <- openTempFile "/tmp" "htt-rules.syntax"
  TIO.hPutStr rulesHandle rules
  hClose rulesHandle
  ( inputPath, inputHandle ) <- openTempFile "/tmp" "htt-input.txt"
  TIO.hPutStr inputHandle "X [[ f expr1 ]] Y\n"
  hClose inputHandle
  ( outputPath, outputHandle ) <- openTempFile "/tmp" "htt-output.txt"
  hClose outputHandle
  exitCode <- runCLI [ rulesPath, inputPath, "-o", outputPath, "-t", "tex" ]
  assertEq "cli exit code" ExitSuccess exitCode
  output <- TIO.readFile outputPath
  assertEq "cli tex output" "X \\frac{a}{\\mathsf{\\mathit{e}_{1}} } Y\n" output
  exitTypst <- runCLI [ rulesPath, inputPath, "-o", outputPath, "-t", "typst" ]
  assertEq "cli typst exit code" ExitSuccess exitTypst
  typstOutput <- TIO.readFile outputPath
  assertEq "cli typst output" "X E_{1} Y\n" typstOutput

testCliNoOutput :: IO ()
testCliNoOutput = do
  let rules = T.unlines [ "expr {{ tex e }} ::= | expr" ]
  ( rulesPath, rulesHandle ) <- openTempFile "/tmp" "htt-rules-bad.syntax"
  TIO.hPutStr rulesHandle rules
  hClose rulesHandle
  ( inputPath, inputHandle ) <- openTempFile "/tmp" "htt-input-bad.txt"
  TIO.hPutStr inputHandle "[[ zzz ]]\n"
  hClose inputHandle
  ( outputPath, outputHandle ) <- openTempFile "/tmp" "htt-output-bad.txt"
  hClose outputHandle
  exitCode <- runCLI [ rulesPath, inputPath, "-o", outputPath ]
  assertEq "cli failure exit code" (ExitFailure 1) exitCode
  contents <- TIO.readFile outputPath
  assertEq "no partial output" "" contents

-- New regression tests -----------------------------------------------------

testPolymorphicIndependence :: IO ()
testPolymorphicIndependence = do
  let source
        = T.unlines
          [ "expr {{ tex e }}"
          , "type {{ tex t }}"
          , "grammar empty(X) ::= | {{ tex E }}"
          , "prop ::= | \"P\" a@empty(?X) b@empty(?Y) x@?X y@?Y"
          ]
  grammar <- compile "tex" source
  -- Both 0-width empty slots share the same child item up to alpha-renaming.
  -- ?X and ?Y must remain independent: x binds expr, y binds type.
  assertEntity "independent slots" grammar "prop" "P expr type" [ "P E E e t" ]

testMutualEntityRecursion :: IO ()
testMutualEntityRecursion = do
  let source = T.unlines [ "a {{ tex A }} ::= | b | \"x\" {{ tex A }}", "b {{ tex B }} ::= | a" ]
  grammar <- compile "tex" source
  assertEntity "mutual entity recursion terminates" grammar "a" "x" [ "A" ]

testMutualFamilyRecursion :: IO ()
testMutualFamilyRecursion = do
  let source = T.unlines [ "atom {{ tex a }}", "grammar w1(X) ::= | X", "grammar w2(X) ::= | X" ]
  grammar <- compile "tex" source
  assertFamily "mutual family recursion terminates" grammar "w1" "atom" [ "a" ]

testBracketColumn :: IO ()
testBracketColumn = do
  let source = T.unlines [ "expr {{ tex e }} ::= | \"ok\"" ]
  grammar <- compile "tex" source
  case processText grammar "\\item[a] [[ bad ]]" of
    Right bad           -> throwIO (userError ("expected a no-match error, got " ++ T.unpack bad))
    Left [ diagnostic ] -> do
      assertEq "plain bracket column" 10 (dgCol diagnostic)
      assertEq "plain bracket line" 1 (dgLine diagnostic)
      assertEq "plain bracket end line" 1 (dgEndLine diagnostic)
      assertEq "plain bracket end column" 19 (dgEndCol diagnostic)
      assertEq "plain bracket message" "no match" (dgMessage diagnostic)
    Left other          -> throwIO (userError ("unexpected diagnostics: " ++ show other))

testNonFamilyParenBinders :: IO ()
testNonFamilyParenBinders = do
  let source
        = T.unlines
          [ "expr {{ tex e }}"
          , "grammar list(X) ::= | \"[\" x@X \"]\" {{ tex [ [[x]] ] }}"
          , "fapp ::= | f(x@expr) {{ tex F([[x]]) }}"
          , "gapp ::= | g(xs@list(expr)) {{ tex G([[xs]]) }}"
          ]
  grammar <- compile "tex" source
  assertEntity "non-family paren binder" grammar "fapp" "f(expr)" [ "F(e)" ]
  assertEntity "nested family in non-family paren" grammar "gapp" "g([expr])" [ "G([ e ])" ]

testHiddenAndAllTargets :: IO ()
testHiddenAndAllTargets = do
  let hiddenRecursion
        = T.unlines
          [ "grammar list(X) ::= | \"l\"", "grammar w(X) ::= | h", "where", "  h ::= w(list(X))" ]
  assertCompileErrorContains
    "hidden where increasing recursion"
    "increases"
    (compileRules "tex" hiddenRecursion)
  let otherTargetTemplate
        = T.unlines [ "expr {{ tex e }} ::=", "| \"x\" {{ tex e }} {{ typst [[bad]] }}" ]
  assertCompileErrorContains
    "template checked for non-selected target"
    "unknown template variable"
    (compileRules "tex" otherTargetTemplate)

testParserBoundaries :: IO ()
testParserBoundaries = do
  assertCompileErrorContains
    "unclosed block comment"
    "unclosed block comment"
    (compileRules "tex" "{- unclosed")
  assertCompileFails "bare word declaration without template" (compileRules "tex" "foo\n")
  let bareWithTemplate = T.unlines [ "foo {{ tex f }}" ]
  grammar <- compile "tex" bareWithTemplate
  assertEntity "bare word with template" grammar "foo" "foo" [ "f" ]
  let symbolTemplate = T.unlines [ "expr {{ tex e }} ::=", "| expr +{{ tex plus([[expr]]) }}" ]
  symbolGrammar <- compile "tex" symbolTemplate
  assertEntity "symbol immediately before template" symbolGrammar "expr" "expr+" [ "plus(e)" ]

testNoPrefixZeroWidth :: IO ()
testNoPrefixZeroWidth = do
  let source
        = T.unlines
          [ "expr {{ tex e }}"
          , "type {{ tex t }}"
          , "grammar empty(X) ::= | {{ tex E }}"
          , "prop ::= | a@empty(?X) b@empty(?Y) x@?X y@?Y"
          ]
  grammar <- compile "tex" source
  outcome <- timeout 2000000 $ do
    let outputs = entityOutputs grammar "prop" "expr type"
    _ <- evaluate (length outputs)
    _ <- evaluate (sum (map T.length outputs))
    pure outputs
  assertEq "no-prefix 0-width polymorphism" (Just [ "E E e t" ]) outcome

testLiteralPriority :: IO ()
testLiteralPriority = do
  let source
        = T.unlines
          [ "var {{ tex x }}"
          , "i {{ tex i }}"
          , "stmt ::= | var_i {{ tex \\mathbf{var\\_i} }} | v@var"
          ]
  grammar <- compile "tex" source
  let literal = "\\mathbf{var\\_i}"
  topLevel <- case processText grammar "[[ var_i ]]" of
    Right out        -> pure out
    Left diagnostics -> throwIO (userError ("literal priority failed: " ++ show diagnostics))
  assertEq "literal word wins over var suffix" literal topLevel
  assertEntity "var cannot split the declared literal" grammar "var" "var_i" []
  assertEntity "suffix still works for var_i1" grammar "var" "var_i1" [ "x_{i_{1}}" ]
  suffixed <- case processText grammar "[[ var_i1 ]]" of
    Right out        -> pure out
    Left diagnostics -> throwIO (userError ("var_i1 suffix failed: " ++ show diagnostics))
  assertEq "var_i1 still uses the var suffix" "x_{i_{1}}" suffixed

testUnclosedFamily :: IO ()
testUnclosedFamily = do
  let bad = T.unlines [ "grammar f(X) ::= | \"[\" x@X \"]\"", "bad ::= | f(x" ]
  assertCompileErrorContains
    "unclosed family application"
    "unclosed family application"
    (compileRules "tex" bad)
  let interval
        = T.unlines
          [ "a {{ tex A }}"
          , "b {{ tex B }}"
          , "interval {{ tex I }} ::= | \"[\" x@a \",\" y@b \")\" {{ tex [ [[x]] , [[y]] ) }}"
          ]
  grammar <- compile "tex" interval
  assertEntity "half-open interval still parses" grammar "interval" "[a, b)" [ "[ A , B )" ]

testZeroWidthCycles :: IO ()
testZeroWidthCycles = do
  let mutual = T.unlines [ "a {{ tex A }} ::= | b | \"x\" {{ tex A }}", "b {{ tex B }} ::= | a" ]
  grammar <- compile "tex" mutual
  mutualOutcome <- timeout 2000000 $ do
    let outputs = entityOutputs grammar "a" "x"
    _ <- evaluate (length outputs)
    pure outputs
  assertEq "mutual recursion with templates terminates" (Just [ "A" ]) mutualOutcome
  let emptyLoop = T.unlines [ "z ::= | z {{ tex [[z]] }} | \"\" {{ tex Z }}" ]
  emptyGrammar <- compile "tex" emptyLoop
  emptyOutcome <- timeout 2000000 $ do
    let outputs = entityOutputs emptyGrammar "z" ""
    _ <- evaluate (length outputs)
    _ <- evaluate (sum (map T.length outputs))
    pure outputs
  assertEq "empty zero-width cycle terminates" (Just [ "Z" ]) emptyOutcome

testDiagnoseTarget :: IO ()
testDiagnoseTarget = do
  let source
        = T.unlines
          [ "expr {{ tex e }} ::="
          , "| expr1@expr + expr2@expr {{ tex ([[expr1]] + [[expr2]]) }}"
          , "| atom"
          , "atom {{ tex a }} ::= | \"a\""
          ]
  grammar <- compile "tex" source
  let target = "X [[ a + a + a ]] Y"
  diagnostics <- case processText grammar target of
    Left ds   -> pure ds
    Right bad -> throwIO (userError ("expected target diagnostics, got " ++ T.unpack bad))
  let rendered = renderDiagnostic (toDiagnose "target.txt" target diagnostics)
  assertTrue "diagnose target header" (T.isInfixOf "target.txt@1:3-1:18" rendered)
  assertTrue "diagnose source line" (T.isInfixOf "X [[ a + a + a ]] Y" rendered)
  assertTrue "diagnose underline" (T.isInfixOf "╰╸" rendered)
  assertTrue "diagnose candidate 1" (T.isInfixOf "candidate 1: ((a + a) + a)" rendered)
  assertTrue "diagnose candidate 2" (T.isInfixOf "candidate 2: (a + (a + a))" rendered)

  let multiline = "X [[ a +\n  a + a ]] Y"
  multilineDiagnostics <- case processText grammar multiline of
    Left ds   -> pure ds
    Right bad -> throwIO (userError ("expected multiline diagnostics, got " ++ T.unpack bad))
  case multilineDiagnostics of
    (diagnostic : _) -> assertEq "multiline end line" 2 (dgEndLine diagnostic)
    [] -> throwIO (userError "expected a multiline diagnostic")
  let multilineRendered = renderDiagnostic (toDiagnose "multi.txt" multiline multilineDiagnostics)
  assertTrue "diagnose multiline header" (T.isInfixOf "multi.txt@1:3-2:" multilineRendered)
  assertTrue
    "diagnose multiline source lines"
    (T.isInfixOf "a +" multilineRendered && T.isInfixOf "  a + a ]] Y" multilineRendered)

  let unclosedTarget = "ok [[ a ]]\nbad [=[ a\n"
  unclosedDiagnostics <- case processText grammar unclosedTarget of
    Left ds   -> pure ds
    Right bad -> throwIO (userError ("expected unclosed diagnostics, got " ++ T.unpack bad))
  let unclosedRendered
        = renderDiagnostic (toDiagnose "target.txt" unclosedTarget unclosedDiagnostics)
  assertTrue "diagnose unclosed header" (T.isInfixOf "target.txt@2:5-2:8" unclosedRendered)
  assertTrue
    "diagnose unclosed message"
    (T.isInfixOf "region opened here is never closed" unclosedRendered)

testDiagnoseSyntax :: IO ()
testDiagnoseSyntax = do
  case compileRulesDiag "rules.syntax" "tex" "expr ::= | \"abc\n" of
    Right _         -> throwIO (userError "expected a syntax diagnostic")
    Left diagnostic -> do
      let rendered = renderDiagnostic diagnostic
      assertTrue "megaparsec header" (T.isInfixOf "rules.syntax@1:12-1:13" rendered)
      assertTrue "megaparsec source line" (T.isInfixOf "expr ::= | \"abc" rendered)
      assertTrue "megaparsec underline" (T.isInfixOf "╰╸" rendered)
  case compileRulesDiag "rules.syntax" "tex" "{- unclosed" of
    Right _         -> throwIO (userError "expected an unclosed block diagnostic")
    Left diagnostic -> do
      let rendered = renderDiagnostic diagnostic
      assertTrue "unclosed block header" (T.isInfixOf "rules.syntax@1:1-1:3" rendered)
      assertTrue "unclosed block source" (T.isInfixOf "{- unclosed" rendered)
  case compileRulesDiag "rules.syntax" "tex" "{- outer {- inner" of
    Right _         -> throwIO (userError "expected a nested unclosed block diagnostic")
    Left diagnostic -> assertTrue
      "nested block uses outermost opener"
      (T.isInfixOf "rules.syntax@1:1-1:3" (renderDiagnostic diagnostic))
  case compileRulesDiag "rules.syntax" "tex" "a {{ tex A }}\na {{ tex B }}\n" of
    Right _         -> throwIO (userError "expected an elaboration diagnostic")
    Left diagnostic -> do
      let rendered = renderDiagnostic diagnostic
      assertTrue "elaboration diagnostic" (T.isInfixOf "duplicate alias 'a'" rendered)
      assertTrue "duplicate alias primary span" (T.isInfixOf "rules.syntax@2:1-2:2" rendered)
      assertTrue "duplicate alias secondary label" (T.isInfixOf "first declared here" rendered)

testDiagnoseElaboration :: IO ()
testDiagnoseElaboration = do
  let checkDiag label src checks = case compileRulesDiag "rules.syntax" "tex" src of
        Right _         -> throwIO (userError (label ++ ": expected elaboration diagnostic"))
        Left diagnostic -> do
          let rendered = renderDiagnostic diagnostic
          mapM_ (\( name, needle )
                 -> assertTrue (label ++ " / " ++ name) (T.isInfixOf needle rendered)) checks
  checkDiag
    "ambiguous template ref"
    "expr {{ tex e }} ::=\n  | expr + expr {{ tex [[expr]] + 1 }}\n"
    [ ( "ref span", "rules.syntax@2:24-2:32" )
    , ( "primary label", "ambiguous reference" )
    , ( "occurrence marker", "occurrence here" )
    ]
  checkDiag
    "arity mismatch"
    "grammar pair(X, Y) ::=\n  | ( x@X , y@Y )\nexpr ::= | pair(expr)\n"
    [ ( "call span", "rules.syntax@3:12-3:22" )
    , ( "call label", "expected 2 argument(s), found 1" )
    , ( "decl label", "family declared here" )
    ]
  checkDiag
    "increasing recursion"
    "grammar list(X) ::= | \"l\"\ngrammar w(X) ::=\n  | w(list(X))\n"
    [ ( "call span", "rules.syntax@3:5-3:15" ), ( "label", "recursive argument grows here" ) ]
  checkDiag
    "duplicate deriving"
    "derive eq(X) ::= | x@X\nexpr {{ tex e }} deriving (eq, eq)\n"
    [ ( "dup span", "rules.syntax@2:32-2:34" ), ( "first label", "first derived here" ) ]
  checkDiag
    "crlf + block comment + atomic alias ref"
    "{- block\r\n   comment -}\r\na {{ tex   [[x]]  }}\r\n"
    [ ( "ref span", "rules.syntax@3:12-3:17" )
    , ( "alias label", "declared as an atomic alias here" )
    ]
  checkDiag
    "duplicate family parameter"
    "grammar pair(X, X) ::= | x@X\n"
    [ ( "param span", "rules.syntax@1:17-1:18" )
    , ( "dup label", "duplicate parameter" )
    , ( "first label", "first declared here" )
    ]
  checkDiag
    "duplicate alias template target"
    "expr {{ tex e }} {{ tex f }}\n"
    [ ( "dup span", "rules.syntax@1:18-1:29" )
    , ( "dup label", "duplicate 'tex' template" )
    , ( "first label", "first 'tex' template here" )
    ]
  checkDiag
    "duplicate production template target"
    "expr {{ tex e }} ::=\n  | expr + expr {{ tex a }} {{ tex b }}\n"
    [ ( "dup span", "rules.syntax@2:29-2:40" )
    , ( "dup label", "duplicate 'tex' template" )
    , ( "first label", "first 'tex' template here" )
    ]

testCliFlagsAndCrlf :: IO ()
testCliFlagsAndCrlf = do
  helpCode <- runCLI [ "--help" ]
  assertEq "--help exits 0" ExitSuccess helpCode
  verCode <- runCLI [ "--version" ]
  assertEq "--version exits 0" ExitSuccess verCode
  grammar <- compile "tex" "expr {{ tex e }}\n"
  let crlfInput = "ok [[ expr ]]\r\nbad [[ nope ]]\r\n"
  case processText grammar crlfInput of
    Right _          -> throwIO (userError "expected CRLF error")
    Left diagnostics -> do
      let rendered = renderDiagnostic (toDiagnose "win.mng" crlfInput diagnostics)
      assertTrue "CRLF target span" (T.isInfixOf "win.mng@2:5-2:15" rendered)

testBareDigitsAndLineCommit :: IO ()
testBareDigitsAndLineCommit = do
  let validSource
        = T.unlines
          [ "x {{ tex x }}"
          , "p ::= | x | p . 0 {{ tex [[p]].\\mathsf{0} }} | p . 1 {{ tex [[p]].\\mathsf{1} }}"
          , "r {{ tex r }} ::= | r [ k@x ]_ m@x {{ tex [[r]][[[k]]]_{[[m]]} }}"
          ]
  grammar <- compile "tex" validSource
  assertEntity "bare 0 literal" grammar "p" "x.0" [ "x.\\mathsf{0}" ]
  assertEntity "bare 1 literal" grammar "p" "x . 1" [ "x.\\mathsf{1}" ]
  assertEntity "bare ]_ literal" grammar "r" "r[x1]_ x2" [ "r[x_{1}]_{x_{2}}" ]
  case compileRulesDiag "rules.syntax" "tex" "expr {{ tex e }} ::=\n  | expr {{ }}\n" of
    Right _         -> throwIO (userError "expected empty template target error")
    Left diagnostic -> do
      let rendered = renderDiagnostic diagnostic
      assertTrue
        "error stays inside production line"
        (T.isInfixOf "template requires a target name" rendered)
      assertTrue "does not rewind to line-start |" (not (T.isInfixOf "unexpected '|'" rendered))
