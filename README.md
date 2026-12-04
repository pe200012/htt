# htt

A lightweight, Ott-inspired syntax parser and template-replacement filter for programming-language papers (LaTeX, Typst, and custom targets).

`htt` reads a `.syntax` grammar file and replaces every `[[ ... ]]` or Lua-style `[=[ ... ]=]` region in a document with its rendered target output, leaving surrounding prose untouched.

## Features

- **Readable `.syntax` grammars**: implicit terminals, whitespace-sensitive productions, Unicode XID word boundaries, Haskell-style `--` and nested `{- ... -}` comments, and `"..."` literal escapes.
- **Unbounded polymorphic grammar families**: `grammar F(X1, ..., Xn)`, opt-in `derive C(X)` capabilities with conjunctive propagation (`deriving (c if X derives c1 and Y derives c2)`), `?X` equality constraints, and lambda-lifted `where` local helpers.
- **Scannerless two-phase SPPF Earley + unification**: supports left recursion, filters vacuous zero-width cycles, and applies Ott-style output-equivalence ambiguity checking (distinct parse trees with identical rendered output succeed; distinct outputs report ambiguity).
- **Automatic metavariable suffixes**: aliases with templates (`expr {{ tex e }}`) automatically recognize digits, primes, and restricted subscripts (`expr1'`, `expr_i1`).
- **Rich diagnostics**: powered by `diagnose` with exact source spans and multi-marker annotations for both `.syntax` static errors and target-document region errors (colorized on TTY, plain UTF-8 when piped).

## Build & Install

Requires [Stack](https://docs.haskellstack.org/) (tested with `lts-24.65` / GHC 9.12.2):

```bash
stack build
stack install   # installs `htt` onto ~/.local/bin
```

## Usage

```text
htt <rules.syntax> [input] [-o output] [-t target]
```

Options:
- `-o <file>` — write output to `<file>` instead of `stdout`
- `-t <target>` — select rendering target (default: `tex`)
- `-h, --help` — show help
- `-V, --version` — show version

Try the bundled STLC example:

```bash
stack exec -- htt examples/stlc.syntax examples/valid.mng
stack exec -- htt examples/stlc.syntax examples/valid.mng -t typst
stack exec -- htt examples/stlc.syntax examples/invalid.mng
```

## Quick `.syntax` Example

```text
x {{ tex x }} deriving (eqn)

expr {{ tex e }} ::=
| ( expr )
| \ x . expr               {{ tex \lambda [[x]].\, [[expr]] }}
| e1@expr e2@expr          {{ tex ([[e1]]\; [[e2]]) }}
deriving (eqn)

derive eqn(X) ::=
| lhs@X = rhs@X            {{ tex [[lhs]] = [[rhs]] }}
```

In a `.mng` / `.tex` document, write `[[ \x. x = expr1 ]]` (or `[=[ ... ]=]` when the embedded syntax itself contains `]]`). See `DESIGN.md` for the full language specification and `examples/stlc.syntax` for a complete multi-target grammar.

## Development Checks

```bash
floskell src/Htt/Syntax/*.hs src/Htt/Engine/*.hs src/Htt/*.hs app/Main.hs test/Spec.hs
hlint src app test
stack build --ghc-options="-Werror"
stack test
python3 test/fuzz_e2e.py
```
