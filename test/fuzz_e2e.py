#!/usr/bin/env python3
"""
Black-box adversarial + procedural fuzz test suite for `htt-exe`.
Run from repository root: python3 test/fuzz_e2e.py
"""

import os
import random
import subprocess
import sys
import tempfile
import time
from dataclasses import dataclass
from pathlib import Path
from typing import List, Tuple

REPO_ROOT = Path(__file__).resolve().parent.parent


def resolve_htt_exe() -> str:
    env_bin = os.environ.get("HTT_EXE")
    if env_bin:
        return env_bin
    p = subprocess.run(
        ["stack", "exec", "--", "which", "htt-exe"],
        cwd=REPO_ROOT,
        text=True,
        capture_output=True,
        check=True,
    )
    return p.stdout.strip()


HTT_EXE = resolve_htt_exe()


@dataclass
class RunResult:
    rc: int
    stdout: str
    stderr: str
    elapsed: float
    timed_out: bool = False


def run_htt(rules: str, doc: str, target: str = "tex", timeout: float = 3.0) -> RunResult:
    with tempfile.NamedTemporaryFile("w", suffix=".syntax", delete=False, encoding="utf-8") as rf:
        rf.write(rules)
        rpath = rf.name
    try:
        t0 = time.perf_counter()
        p = subprocess.run(
            [HTT_EXE, rpath, "-t", target],
            input=doc,
            text=True,
            capture_output=True,
            timeout=timeout,
        )
        return RunResult(p.returncode, p.stdout, p.stderr, time.perf_counter() - t0)
    except subprocess.TimeoutExpired:
        return RunResult(-1, "", "TIMEOUT", timeout, timed_out=True)
    finally:
        os.unlink(rpath)


def run_htt_bytes(rules: bytes, doc: bytes, target: str = "tex", timeout: float = 3.0) -> Tuple[int, bytes, bytes, float, bool]:
    with tempfile.NamedTemporaryFile("wb", suffix=".syntax", delete=False) as rf:
        rf.write(rules)
        rpath = rf.name
    try:
        t0 = time.perf_counter()
        p = subprocess.run(
            [HTT_EXE, rpath, "-t", target],
            input=doc,
            capture_output=True,
            timeout=timeout,
        )
        return p.returncode, p.stdout, p.stderr, time.perf_counter() - t0, False
    except subprocess.TimeoutExpired:
        return -1, b"", b"TIMEOUT", timeout, True
    finally:
        os.unlink(rpath)


failures: List[str] = []
notes: List[str] = []
passed = 0


def check(name: str, cond: bool, detail: str = "") -> None:
    global passed
    if cond:
        passed += 1
        print(f"PASS  {name}")
    else:
        failures.append(f"FAIL  {name}: {detail}")
        print(f"FAIL  {name}: {detail}")


def test_examples() -> None:
    print("=== 0. Repository Examples (examples/stlc.syntax) ===")
    rules_path = REPO_ROOT / "examples" / "stlc.syntax"
    valid_path = REPO_ROOT / "examples" / "valid.mng"
    invalid_path = REPO_ROOT / "examples" / "invalid.mng"

    p_tex = subprocess.run([HTT_EXE, str(rules_path), str(valid_path)], text=True, capture_output=True)
    check(
        "examples/valid.mng renders cleanly to tex",
        p_tex.returncode == 0 and "[[" not in p_tex.stdout and r"\llbracket" in p_tex.stdout,
        f"rc={p_tex.returncode} err={p_tex.stderr!r}",
    )

    p_typ = subprocess.run([HTT_EXE, str(rules_path), str(valid_path), "-t", "typst"], text=True, capture_output=True)
    check(
        "examples/valid.mng renders cleanly to typst",
        p_typ.returncode == 0 and "bracket.l.double" in p_typ.stdout,
        f"rc={p_typ.returncode} err={p_typ.stderr!r}",
    )

    p_inv = subprocess.run([HTT_EXE, str(rules_path), str(invalid_path)], text=True, capture_output=True)
    err_headers = [ln for ln in p_inv.stderr.splitlines() if str(invalid_path) in ln]
    check(
        f"examples/invalid.mng reports all 12 errors strictly ({len(err_headers)}/12)",
        p_inv.returncode != 0 and p_inv.stdout == "" and len(err_headers) == 12,
        f"rc={p_inv.returncode} count={len(err_headers)} err={p_inv.stderr!r}",
    )


def test_adversarial() -> None:
    print("\n=== 1. Adversarial & Boundary Cases ===")

    # 1. Template ignores ambiguous child: should SUCCEED (Ott output equivalence)
    r = run_htt(
        """
expr {{ tex e }} ::=
| e1@expr + e2@expr {{ tex ([[e1]] + [[e2]]) }}
| a {{ tex a }}
const_wrap ::=
| "C" x@expr {{ tex CONST }}
""",
        "[[ C a + a + a ]]",
    )
    check(
        "template ignores ambiguous child -> unambiguous CONST",
        r.rc == 0 and r.stdout == "CONST",
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    # 2. Top-level #1 ambiguous must NOT fall through to top-level #2
    r = run_htt(
        """
amb ::=
| a1@amb + a2@amb {{ tex ([[a1]] + [[a2]]) }}
| "a" {{ tex a }}
fallback ::=
| "a + a + a" {{ tex OK }}
""",
        "[[ a + a + a ]]",
    )
    check(
        "top-level #1 ambiguity does NOT fall through to #2",
        r.rc != 0 and "ambiguity" in r.stderr,
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    # 3. Two families sharing local `where items` + unpolluted global literal `items`
    r = run_htt(
        """
expr {{ tex e }}
grammar list(X) ::=
| "[" xs@items "]" {{ tex [ [[xs]] ] }}
where
  items ::= x@X | x@X "," xs@items {{ tex [[x]] , [[xs]] }}
grammar set(X) ::=
| "{" xs@items "}" {{ tex \\{ [[xs]] \\} }}
where
  items ::= x@X | x@X ";" xs@items {{ tex [[x]] ; [[xs]] }}
kw_use ::=
| items e@expr {{ tex \\mathsf{items}([[e]]) }}
""",
        "[[ [expr, expr1] ]] / [[ {expr; expr'} ]] / [[ items expr ]]",
    )
    check(
        "two families share local `where items` + global literal `items` unpolluted",
        r.rc == 0 and r.stdout == "[ e , e_{1} ] / \\{ e ; e' \\} / \\mathsf{items}(e)",
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    # 4. Bare `[[ items ]]` must not match hidden where rule
    r = run_htt(
        """
expr {{ tex e }}
grammar list(X) ::=
| "[" xs@items "]"
where
  items ::= x@X | x@X "," xs@items
""",
        "[[ items ]]",
    )
    check(
        "hidden where rule `items` not exposed at top-level",
        r.rc != 0 and "no match" in r.stderr,
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    # 5. Metavariable suffixes (valid + invalid)
    r = run_htt(
        "expr {{ tex e }}\ni {{ tex i }}\nj {{ tex j }}\n",
        "[[ expr1 ]] | [[ expr' ]] | [[ expr1' ]] | [[ expr'_1 ]] | [[ expr_1' ]] | [[ expr_i ]] | [[ expr_i1 ]] | [[ expr_i' ]] | [[ expr_i_j ]] | [[ expr_i1' ]]",
    )
    check(
        "rich metavariable suffix combinations",
        r.rc == 0
        and r.stdout
        == "e_{1} | e' | e'_{1} | e'_{1} | e'_{1} | e_{i} | e_{i_{1}} | e'_{i} | e_{i_{j}} | e'_{i_{1}}",
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    for bad_suf in ["expr_foo", "expr1_2", "expr'a", "expr_1_2", "expr1a", "expr_"]:
        r = run_htt("expr {{ tex e }}\ni {{ tex i }}\n", f"[[ {bad_suf} ]]")
        check(
            f"bad suffix rejected: {bad_suf}",
            r.rc != 0 and "no match" in r.stderr,
            f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
        )

    # 6. Long ambiguous chain performance (25 atoms)
    chain_25 = " + ".join(["a"] * 25)
    r_same = run_htt(
        "expr {{ tex e }} ::=\n| e1@expr + e2@expr {{ tex [[e1]] + [[e2]] }}\n| a {{ tex a }}\n",
        f"[[ {chain_25} ]]",
        timeout=5.0,
    )
    check(
        f"25-atom left-recursive same-output chain ({r_same.elapsed:.3f}s)",
        not r_same.timed_out and r_same.rc == 0 and r_same.stdout == chain_25,
        f"rc={r_same.rc} t={r_same.elapsed:.2f}s err={r_same.stderr!r}",
    )
    r_diff = run_htt(
        "expr {{ tex e }} ::=\n| e1@expr + e2@expr {{ tex ([[e1]] + [[e2]]) }}\n| a {{ tex a }}\n",
        f"[[ {chain_25} ]]",
        timeout=5.0,
    )
    check(
        f"25-atom left-recursive ambiguous chain short-circuits ({r_diff.elapsed:.3f}s)",
        not r_diff.timed_out and r_diff.rc != 0 and "ambiguity" in r_diff.stderr,
        f"rc={r_diff.rc} t={r_diff.elapsed:.2f}s err={r_diff.stderr!r}",
    )

    # 7. Column tracking after `[=x[`, `[a]`, multiple regions, multiline, CRLF
    line = "pre [=x[ mid [a] [[ a ]] [=[ a ]=] [[ bad ]]"
    expected_col = line.index("[[ bad ]]") + 1
    r = run_htt("a {{ tex A }}\n", line)
    check(
        f"column tracking after `[=x[`, `[a]`, `[[ a ]]`, `[=[ a ]=]` (col {expected_col})",
        r.rc != 0 and f"@1:{expected_col}-" in r.stderr,
        f"rc={r.rc} err={r.stderr!r}",
    )

    r = run_htt(
        "expr {{ tex e }} ::=\n| e1@expr + e2@expr {{ tex [[e1]] + [[e2]] }}\n",
        "head [[ expr\n  +\n  expr1 ]]\nline4 [[ bad ]]",
    )
    check(
        "multiline region & subsequent line/col (4:7)",
        r.rc != 0 and "@4:7-" in r.stderr and "no match" in r.stderr,
        f"rc={r.rc} err={r.stderr!r}",
    )

    rc_b, out_b, err_b, _, _ = run_htt_bytes(
        b"expr {{ tex e }} ::=\r\n| e1@expr + e2@expr {{ tex [[e1]]+[[e2]] }}\r\n",
        b"X [[ expr +\r\n expr1 ]] Y\r\n",
    )
    check(
        "Windows CRLF preserved",
        rc_b == 0 and out_b == b"X e+e_{1} Y\r\n",
        f"rc={rc_b} out={out_b!r} err={err_b!r}",
    )

    # 8. 3-way mutual recursion, indirect left recursion, nullable prefix, empty region
    r = run_htt('a ::= | b | "x" {{ tex X }}\nb ::= | c\nc ::= | a\n', "[[ x ]]")
    check("3-way mutual recursion terminates", not r.timed_out and r.rc == 0 and r.stdout == "X", f"rc={r.rc} err={r.stderr!r}")

    r = run_htt('a ::= | b + "x" {{ tex ([[b]]+x) }} | "x" {{ tex x }}\nb ::= | a\n', "[[ x + x + x ]]")
    check("indirect left recursion", not r.timed_out and r.rc == 0 and r.stdout == "((x+x)+x)", f"rc={r.rc} out={r.stdout!r}")

    r = run_htt('opt ::= | {{ tex }} | "k" {{ tex K }}\ns ::= | o@opt "x" {{ tex [[o]]X }}\n', "[[ x ]] / [[ k x ]]")
    check("nullable prefix rule", not r.timed_out and r.rc == 0 and r.stdout == "X / KX", f"rc={r.rc} out={r.stdout!r}")

    r = run_htt("expr {{ tex e }}\n", "[[   ]]")
    check("empty region rejected by non-nullable grammar", r.rc != 0 and "no match" in r.stderr, f"rc={r.rc}")

    r = run_htt("emp ::= | {{ tex EMPTY }}\n", "[[   ]]")
    check("empty region accepted by nullable grammar", r.rc == 0 and r.stdout == "EMPTY", f"rc={r.rc} out={r.stdout!r}")

    # 9. Mutually recursive multiple `where` helpers & quoted escapes
    r = run_htt(
        'expr {{ tex e }}\ngrammar alt(X) ::=\n| "(" s@even ")" {{ tex ([[s]]) }}\nwhere\n  even ::= | x@X | x@X "," o@odd {{ tex [[x]] , [[o]] }}\n  odd  ::= | x@X ";" e@even {{ tex [[x]] ; [[e]] }}\n',
        "[[ (expr, expr1; expr2) ]]",
    )
    check("mutually recursive multiple `where` helpers", r.rc == 0 and r.stdout == "(e , e_{1} ; e_{2})", f"rc={r.rc} out={r.stdout!r}")

    r = run_htt(r's ::= | "say \"hi\" \\" {{ tex \text{hi} }} | "a  b" {{ tex AB }}' + "\n", '[[ say "hi" \\ ]] / [[ a  b ]]')
    check("quoted escapes & internal spaces", r.rc == 0 and r.stdout == "\\text{hi} / AB", f"rc={r.rc} out={r.stdout!r}")

    # 10. Nested polymorphic `eqn(list(list(?X)))` in RHS
    deep_rules = """
expr {{ tex e }} deriving (eqn)
type {{ tex \\tau }}
grammar list(X) ::=
| "[" "]" {{ tex [] }}
| "[" xs@items "]" {{ tex [ [[xs]] ] }}
where
  items ::= x@X | x@X "," xs@items {{ tex [[x]] , [[xs]] }}
deriving (eqn if X derives eqn)
derive eqn(X) ::=
| l@X "=" r@X {{ tex [[l]] = [[r]] }}
deep_eq ::=
| "D:" eq@eqn(list(list(?X))) {{ tex \\mathbf{D}([[eq]]) }}
"""
    r = run_htt(deep_rules, "[=[ D: [[expr], []] = [[expr1, expr']] ]=]")
    check("nested `eqn(list(list(?X)))` positive", r.rc == 0 and r.stdout == "\\mathbf{D}([ [ e ] , [] ] = [ [ e_{1} , e' ] ])", f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}")

    r = run_htt(deep_rules, "[=[ D: [[type]] = [[type]] ]=]")
    check("nested `eqn(list(list(?X)))` rejects non-eqn inner type", r.rc != 0 and "no match" in r.stderr, f"rc={r.rc}")

    # 10b. Two-phase SPPF regressions: no-prefix 0-width polymorphism,
    # explicit literal priority, and unclosed family applications.
    r = run_htt(
        """
expr {{ tex e }}
type {{ tex t }}
grammar empty(X) ::= | {{ tex E }}
prop ::= | a@empty(?X) b@empty(?Y) x@?X y@?Y
""",
        "[[ expr type ]]",
        timeout=1.0,
    )
    check(
        f"no-prefix 0-width polymorphism terminates quickly ({r.elapsed:.3f}s)",
        not r.timed_out and r.rc == 0 and r.stdout == "E E e t" and r.elapsed < 1.0,
        f"rc={r.rc} t={r.elapsed:.2f}s out={r.stdout!r} err={r.stderr!r}",
    )

    r = run_htt(
        r"""var {{ tex x }}
i {{ tex i }}
stmt ::= | var_i {{ tex \mathbf{var\_i} }} | v@var
""",
        "[[ var_i ]] / [[ var_i1 ]]",
    )
    check(
        "explicit literal word beats metavariable suffix",
        r.rc == 0 and r.stdout == "\\mathbf{var\\_i} / x_{i_{1}}",
        f"rc={r.rc} out={r.stdout!r} err={r.stderr!r}",
    )

    r = run_htt(
        '''grammar f(X) ::= | "[" x@X "]"
bad ::= | f(x
''',
        "plain",
    )
    check(
        "unclosed family application is a compile error",
        r.rc != 0 and "unclosed family application" in r.stderr,
        f"rc={r.rc} err={r.stderr!r}",
    )

    # 11. Compile-time invalid .syntax cases
    bad_grammars = [
        ("unclosed quote", 'expr ::= | "abc\n'),
        ("unclosed template", 'expr ::= | "a" {{ tex A\n'),
        ("empty template target", 'expr ::= | "a" {{ }}\n'),
        ("duplicate entity alias", 'a {{ tex A }}\na {{ tex B }}\n'),
        ("entity and family name clash", 'foo {{ tex F }}\ngrammar foo(X) ::= | X\n'),
        ("derive family with 2 params", 'derive eq(X, Y) ::= | X "=" Y\n'),
        ("duplicate binder", 'e {{ tex e }}\np ::= | x@e + x@e {{ tex [[x]] }}\n'),
        ("repeated bare nonterminal in template", 'e {{ tex e }}\np ::= | e + e {{ tex [[e]] }}\n'),
        ("alias template with [[ref]]", 'e {{ tex [[x]] }}\n'),
        ("binder on literal terminal", 'p ::= | x@"foo" {{ tex [[x]] }}\n'),
        ("duplicate deriving clause", 'derive eq(X) ::= | X\ne {{ tex e }} deriving (eq, eq)\n'),
        ("entity deriving with if premise", 'derive eq(X) ::= | X\ne {{ tex e }} deriving (eq if X derives eq)\n'),
        ("indirect 2-step increasing recursion", 'grammar l(X) ::= | "l"\ngrammar a(X) ::= | b(l(X))\ngrammar b(X) ::= | a(X)\n'),
    ]
    for label, g in bad_grammars:
        r = run_htt(g, "plain")
        check(f"bad .syntax rejected: {label}", r.rc != 0 and bool(r.stderr.strip()), f"rc={r.rc} err={r.stderr!r}")


# === 2. Procedural Generator on examples/stlc.syntax ===

def gen_suffix(rng: random.Random) -> Tuple[str, str]:
    kind = rng.choice(["none", "digit", "prime", "digit_prime", "sub_idx", "sub_idx_digit", "prime_sub"])
    if kind == "none":
        return "", ""
    if kind == "digit":
        d = str(rng.randint(1, 12))
        return d, f"_{{{d}}}"
    if kind == "prime":
        p = "'" * rng.randint(1, 2)
        return p, p
    if kind == "digit_prime":
        d = str(rng.randint(1, 9))
        return f"{d}'", f"'_{{{d}}}"
    if kind == "sub_idx":
        idx = rng.choice(["i", "j", "n"])
        return f"_{idx}", f"_{{{idx}}}"
    if kind == "sub_idx_digit":
        idx = rng.choice(["i", "j"])
        d = str(rng.randint(1, 3))
        return f"_{idx}{d}", f"_{{{idx}_{{{d}}}}}"
    idx = rng.choice(["i", "j"])
    return f"'_{idx}", f"'_{{{idx}}}"


def gen_type(rng: random.Random, depth: int) -> Tuple[str, str]:
    if depth <= 0 or rng.random() < 0.45:
        choice = rng.choice(["type", "ty", "int", "bool"])
        if choice == "int":
            return "int", r"\mathsf{Int}"
        if choice == "bool":
            return "bool", r"\mathsf{Bool}"
        s_in, s_tex = gen_suffix(rng)
        base = r"\tau" if choice == "type" else r"\sigma"
        return f"{choice}{s_in}", f"{base}{s_tex}"
    l_in, l_tex = gen_type(rng, depth - 1)
    r_in, r_tex = gen_type(rng, depth - 1)
    return f"({l_in} -> {r_in})", rf"({l_tex} \to {r_tex})"


def gen_expr(rng: random.Random, depth: int) -> Tuple[str, str]:
    if depth <= 0 or rng.random() < 0.4:
        choice = rng.choice(["expr", "value", "x", "y"])
        s_in, s_tex = gen_suffix(rng)
        base = {"expr": "e", "value": "v", "x": "x", "y": "y"}[choice]
        return f"{choice}{s_in}", f"{base}{s_tex}"
    form = rng.choice(["lam", "if", "denot", "paren"])
    if form == "lam":
        vx = rng.choice(["x", "y"])
        s_in, s_tex = gen_suffix(rng)
        t_in, t_tex = gen_type(rng, depth - 1)
        b_in, b_tex = gen_expr(rng, depth - 1)
        return f"(\\ {vx}{s_in} : {t_in} . {b_in})", rf"(\lambda {vx}{s_tex}{{:{''}}}{t_tex}.\, {b_tex})"
    if form == "if":
        c_in, c_tex = gen_expr(rng, depth - 1)
        t_in, t_tex = gen_expr(rng, depth - 1)
        f_in, f_tex = gen_expr(rng, depth - 1)
        return f"(if {c_in} then {t_in} else {f_in})", rf"(\mathsf{{if}}\ {c_tex}\ \mathsf{{then}}\ {t_tex}\ \mathsf{{else}}\ {f_tex})"
    if form == "denot":
        e_in, e_tex = gen_expr(rng, depth - 1)
        return f"[[ {e_in} ]]", rf"\llbracket {e_tex} \rrbracket"
    e_in, e_tex = gen_expr(rng, depth - 1)
    return f"({e_in})", f"({e_tex})"


def gen_effect(rng: random.Random) -> Tuple[str, str]:
    c = rng.choice(["effect", "pure", "io"])
    if c == "pure":
        return "pure", r"\emptyset"
    if c == "io":
        return "io", r"\mathsf{IO}"
    s_in, s_tex = gen_suffix(rng)
    return f"effect{s_in}", rf"\varepsilon{s_tex}"


def gen_of_sort(rng: random.Random, sort, depth: int) -> Tuple[str, str]:
    if sort == "expr":
        return gen_expr(rng, depth)
    if sort == "type":
        return gen_type(rng, depth)
    if sort == "effect":
        return gen_effect(rng)
    if sort[0] == "list":
        n = rng.randint(0, 3)
        if n == 0:
            return "[]", "[]"
        elems = [gen_of_sort(rng, sort[1], max(0, depth - 1)) for _ in range(n)]
        return "[" + ", ".join(a for a, _ in elems) + "]", "[ " + ", ".join(b for _, b in elems) + " ]"
    if sort[0] == "pair":
        a_in, a_tex = gen_of_sort(rng, sort[1], max(0, depth - 1))
        b_in, b_tex = gen_of_sort(rng, sort[2], max(0, depth - 1))
        return f"<{a_in}, {b_in}>", rf"\langle {a_tex}, {b_tex} \rangle"
    raise ValueError(sort)


def wrap_lua(s: str) -> str:
    k = 0
    while True:
        close = "]" + "=" * k + "]"
        if close not in s:
            return "[" + "=" * k + "[ " + s + " ]" + "=" * k + "]"
        k += 1


def test_fuzz_suite() -> None:
    print("\n=== 2. Procedural Valid & Invalid Fuzz Batch (200 cases) ===")
    pl_rules = (REPO_ROOT / "examples" / "stlc.syntax").read_text(encoding="utf-8")
    rng = random.Random(20261203)

    eq_sorts = [
        "expr",
        "type",
        ("list", "expr"),
        ("list", "type"),
        ("list", ("list", "expr")),
        ("pair", "expr", "type"),
        ("pair", ("list", "expr"), ("list", "type")),
        ("list", ("pair", "expr", "type")),
    ]

    valid_regions = []
    valid_expected = []
    for idx in range(100):
        mode = rng.choice(["expr", "type", "step", "eqn", "list", "pair"])
        if mode == "expr":
            s_in, s_tex = gen_expr(rng, rng.randint(0, 2))
        elif mode == "type":
            s_in, s_tex = gen_type(rng, rng.randint(0, 2))
        elif mode == "step":
            a_in, a_tex = gen_expr(rng, rng.randint(0, 1))
            b_in, b_tex = gen_expr(rng, rng.randint(0, 1))
            s_in, s_tex = f"{a_in} --> {b_in}", rf"{a_tex} \longrightarrow {b_tex}"
        elif mode == "eqn":
            sort = rng.choice(eq_sorts)
            a_in, a_tex = gen_of_sort(rng, sort, rng.randint(0, 1))
            b_in, b_tex = gen_of_sort(rng, sort, rng.randint(0, 1))
            s_in, s_tex = f"{a_in} = {b_in}", f"{a_tex} = {b_tex}"
        elif mode == "list":
            sort = ("list", rng.choice(["expr", "type", ("list", "expr")]))
            s_in, s_tex = gen_of_sort(rng, sort, rng.randint(0, 1))
        else:
            sort = ("pair", rng.choice(["expr", "type"]), rng.choice(["expr", "type", "effect"]))
            s_in, s_tex = gen_of_sort(rng, sort, rng.randint(0, 1))
        valid_regions.append(f"CASE{idx}: {wrap_lua(s_in)}")
        valid_expected.append(f"CASE{idx}: {s_tex}")

    doc = "\n".join(valid_regions) + "\n"
    expected_out = "\n".join(valid_expected) + "\n"
    r = run_htt(pl_rules, doc, target="tex", timeout=15.0)
    check(
        f"100 procedurally generated valid PL regions matched oracle exactly ({r.elapsed:.3f}s)",
        r.rc == 0 and r.stdout == expected_out,
        f"rc={r.rc} err={r.stderr[:300]!r}",
    )

    r_typ = run_htt(pl_rules, doc, target="typst", timeout=15.0)
    check(
        f"same 100 valid PL regions succeed under -t typst ({r_typ.elapsed:.3f}s)",
        not r_typ.timed_out and r_typ.rc == 0 and len(r_typ.stdout.splitlines()) == 100,
        f"rc={r_typ.rc} err={r_typ.stderr[:300]!r}",
    )

    invalid_cases = []
    for _ in range(20):
        a_in, _ = gen_effect(rng)
        b_in, _ = gen_effect(rng)
        form = rng.choice(["direct", "list", "pair_left", "pair_right"])
        if form == "direct":
            invalid_cases.append(("no_eqn_direct", f"{a_in} = {b_in}"))
        elif form == "list":
            invalid_cases.append(("no_eqn_list", f"[{a_in}] = [{b_in}]"))
        elif form == "pair_left":
            e1, _ = gen_expr(rng, 0)
            e2, _ = gen_expr(rng, 0)
            invalid_cases.append(("no_eqn_pair_l", f"<{a_in}, {e1}> = <{b_in}, {e2}>"))
        else:
            e1, _ = gen_expr(rng, 0)
            e2, _ = gen_expr(rng, 0)
            invalid_cases.append(("no_eqn_pair_r", f"<{e1}, {a_in}> = <{e2}, {b_in}>"))

    for _ in range(25):
        kind = rng.choice(["e_vs_t", "le_vs_lt", "depth", "pair_swap"])
        e1, _ = gen_expr(rng, 0)
        t1, _ = gen_type(rng, 0)
        if kind == "e_vs_t":
            invalid_cases.append(("mismatch_e_t", f"{e1} = {t1}"))
        elif kind == "le_vs_lt":
            invalid_cases.append(("mismatch_le_lt", f"[{e1}] = [{t1}]"))
        elif kind == "depth":
            invalid_cases.append(("mismatch_depth", f"[{e1}] = [[{e1}]]"))
        else:
            invalid_cases.append(("mismatch_pair", f"<{e1}, {t1}> = <{t1}, {e1}>"))

    bad_pool = [
        ("bad_suffix", "expr1_2"),
        ("bad_suffix", "expr_unknown"),
        ("bad_suffix", "type_foo"),
        ("non_atomic_nt", "judgement"),
        ("non_atomic_nt", "items"),
        ("broken_paren", "(expr"),
        ("broken_list", "[expr, ]"),
        ("broken_pair", "<expr, type"),
        ("bad_arrow", "expr --> int"),
        ("bad_if", "if expr then expr"),
        ("bad_lam", "\\ x : expr . expr"),
        ("ambiguous_prod", "type * type * type"),
        ("word_boundary", "ifx expr then expr else expr"),
        ("word_boundary", "int1"),
        ("extra_garbage", "expr expr"),
    ]
    for i in range(55):
        invalid_cases.append(bad_pool[i % len(bad_pool)])

    bad_doc = "\n".join(f"BAD{i}: {wrap_lua(s)}" for i, (_, s) in enumerate(invalid_cases)) + "\n"
    r_bad = run_htt(pl_rules, bad_doc, target="tex", timeout=15.0)
    err_lines = [ln for ln in r_bad.stderr.splitlines() if "<stdin>@" in ln]
    check(
        f"100 procedurally generated invalid regions ALL rejected in one strict pass ({r_bad.elapsed:.3f}s, {len(err_lines)}/100 errors)",
        not r_bad.timed_out and r_bad.rc != 0 and len(err_lines) == 100 and r_bad.stdout == "",
        f"rc={r_bad.rc} err_count={len(err_lines)}",
    )


if __name__ == "__main__":
    test_examples()
    test_adversarial()
    test_fuzz_suite()
    print(f"\n=== SUMMARY ===\nPassed: {passed}, Failed: {len(failures)}")
    if failures:
        for f in failures:
            print(" ", f)
        sys.exit(1)
