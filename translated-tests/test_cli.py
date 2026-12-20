"""
Tests of the translated binary.
"""

from __future__ import print_function

from textwrap import dedent
import os
import subprocess

import pytest

from rpylean import exporter
from rpylean.ffi import detect_prefix
from rpylean.objects import (
    HINT_OPAQUE,
    LEVEL_ONE,
    LEVEL_ZERO,
    PROP,
    TYPE,
    Name,
    arrow,
    forall,
    fun,
    names,
)

META = exporter.to_str([])

#: A valid export defining ``def basicDef : Type := Prop``.
VALID_EXPORT = exporter.to_str([
    Name.simple("basicDef").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
])

#: An invalid export with duplicate level parameter ``u``.
_dup_u = Name.simple("u")
INVALID_EXPORT = exporter.to_str([
    Name.simple("bad").definition(
        type=TYPE, value=PROP, levels=[_dup_u, _dup_u], hint=HINT_OPAQUE,
    ),
])

_LEAN_PREFIX = detect_prefix()


def _lean_version_tuple():
    if _LEAN_PREFIX is None:
        return None
    lean_bin = os.path.join(_LEAN_PREFIX, "bin", "lean")
    try:
        out = subprocess.check_output([lean_bin, "--version"])
    except (OSError, subprocess.CalledProcessError):
        return None
    marker = "version "
    idx = out.find(marker)
    if idx < 0:
        return None
    ver = out[idx + len(marker):].split(",")[0].split("-")[0]
    parts = ver.split(".")
    if len(parts) < 2:
        return None
    try:
        return (int(parts[0]), int(parts[1]))
    except ValueError:
        return None


_LEAN_VERSION = _lean_version_tuple()
requires_lean = pytest.mark.skipif(
    _LEAN_PREFIX is None or _LEAN_VERSION is None or _LEAN_VERSION < (4, 38),
    reason="`lean` >= 4.38 not on PATH (found %r)" % (_LEAN_VERSION,),
)


def rpylean(*args, **kwargs):
    return subprocess.Popen(
        ["rpylean-c"] + list(args),
        stdin=subprocess.PIPE,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=dict(os.environ, PATH=".:" + os.environ.get("PATH", "")),
    )


def test_stdin():
    process = rpylean("-")
    stdout, stderr = process.communicate(META)

    assert stdout == "", (stdout, stderr)


def test_no_such_file():
    process = rpylean("nonexistent/path")
    stdout, stderr = process.communicate()

    assert stdout == "", stdout
    assert stderr.strip().startswith("`nonexistent/path` does not exist.")


def test_invalid_def_exits_nonzero():
    process = rpylean("-")
    stdout, stderr = process.communicate(
        exporter.to_str([
            Name.simple("Anon").definition(type=PROP, value=TYPE, hint=HINT_OPAQUE),
        ]),
    )

    assert process.returncode != 0, (stdout, stderr)


@requires_lean
def test_ffi_check_against_pinned_toolchain():
    """End-to-end smoke against whatever `lean` resolves to.

    In CI that's the toolchain pinned by `lean-toolchain` (picked up by
    `Julian/setup-lean`). Locally it's whatever the user has installed.
    Either way: exercises FFI startup, the deep self-test, the prefix
    auto-detection path, and find_constant + walk on a handful of
    stable Init declarations.
    """
    process = rpylean(
        "ffi", "check", "-m", "--filter", "Nat,Eq.refl,Nat.succ", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)


@requires_lean
def test_ffi_export_emits_valid_meta_and_decls():
    """`ffi export -m --filter ... Init` writes a valid lean4export-format
    NDJSON header, contains the requested constants, and round-trips
    through the parser side (`check --print=names`) without errors."""
    process = rpylean(
        "ffi", "export", "-m", "--filter", "Nat.succ", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert lines, stdout
    assert lines[0].startswith('{"meta"'), lines[0]
    assert any('"inductive"' in line for line in lines), stdout
    assert any('"str":"succ"' in line for line in lines), stdout


@requires_lean
def test_ffi_export_roundtrips_through_check(tmpdir):
    """The two halves of rpylean agree: the names the FFI walker emits
    are the names the NDJSON parser reads back. Pulls a tiny, stable
    slice of Init so this stays fast and not coupled to iota gaps."""
    process = rpylean(
        "ffi", "export", "-m", "--filter", "Nat.succ,Eq.refl", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)

    exported = tmpdir.join("nat-eq.ndjson")
    # `tmpdir.write` is text-mode and chokes on non-ASCII bytes from
    # Init names like `α`; write raw bytes through.
    with open(str(exported), "wb") as f:
        f.write(stdout)

    check = rpylean("check", "--print=names", str(exported))
    out, err = check.communicate()
    assert check.returncode == 0, (out, err)
    out_names = out.splitlines()
    assert "Nat.succ ... OK" in out_names, out_names
    assert "Eq.refl ... OK" in out_names, out_names


@requires_lean
def test_ffi_export_decodes_big_nat_literals():
    """`UInt64.size = 2^64` — a literal that overflows a 63-bit word
    and lives in Lean 4.38's runtime as a little-endian `LeanScalarArray`
    bignum (tag 248). Exercises `read_nat` / `sarray_bytes`."""
    process = rpylean(
        "ffi", "export", "-m", "--filter", "UInt64.size", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert '"natVal":"18446744073709551616"' in stdout, stdout


@requires_lean
def test_ffi_repl_loads_env_via_command():
    """`ffi repl -m --command "print Nat.succ" Init` starts the REPL with
    Init imported (exercising the full 4.37/4.38 ConstMap/ConstTrie walk),
    runs the one command, and exits."""
    process = rpylean(
        "ffi", "repl", "-m", "--command", "print Nat.succ", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert "constructor Nat.succ" in stdout, stdout


@requires_lean
def test_ffi_check_lean_file(tmpdir):
    """`ffi check foo.lean` elaborates real Lean 4 source in-process and
    checks local declarations while demand-loading imports."""
    lean_file = tmpdir.join("sample.lean")
    lean_file.write(dedent("""\
        inductive Color where
          | red | green | blue

        structure Point where
          x : Nat
          y : Nat

        def addPoints (a b : Point) : Point :=
          { x := a.x + b.x, y := a.y + b.y }

        def double (n : Nat) : Nat :=
          match n with
          | 0 => 0
          | k + 1 => double k + 2

        theorem double_two : double 2 = 4 := rfl
    """))

    process = rpylean("ffi", "check", "--print=name", str(lean_file))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert "Color ... OK" in lines, lines
    assert "Point ... OK" in lines, lines
    assert "addPoints ... OK" in lines, lines
    assert "double ... OK" in lines, lines
    assert "double_two ... OK" in lines, lines
    # Default mode checks only local declarations, not imported `Nat`.
    assert "Nat ... OK" not in lines, lines


@requires_lean
def test_ffi_check_lean_stdin():
    """`ffi check --stdin` and `ffi check -` read Lean source from stdin."""
    source = "def answer : Nat := 42\ntheorem ok : answer = 42 := rfl\n"
    for extra in [["--stdin"], ["-"]]:
        process = rpylean("ffi", "check", "--print=name", *extra)
        stdout, stderr = process.communicate(source)
        assert process.returncode == 0, (extra, stdout, stderr)
        lines = stdout.splitlines()
        assert "answer ... OK" in lines, (extra, lines)
        assert "ok ... OK" in lines, (extra, lines)


@requires_lean
def test_ffi_check_multiple_lean_files(tmpdir):
    """Multiple `.lean` files are elaborated and checked in one FFI session."""
    a = tmpdir.join("a.lean")
    a.write("def fromA : Nat := 1\n")
    b = tmpdir.join("b.lean")
    b.write("def fromB : Nat := 2\n")

    process = rpylean("ffi", "check", "--print=name", str(a), str(b))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert "fromA ... OK" in lines, lines
    assert "fromB ... OK" in lines, lines


@requires_lean
def test_ffi_check_lean_check_deps(tmpdir):
    """`--check-deps` checks both local decls and their transitive imports."""
    lean_file = tmpdir.join("deps.lean")
    lean_file.write("def inc (n : Nat) : Nat := n + 1\n")

    process = rpylean(
        "ffi", "check", "--check-deps", "--print=name", str(lean_file),
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert "inc ... OK" in lines, lines
    assert "Nat ... OK" in lines, lines
    assert "Nat.add ... OK" in lines, lines


@requires_lean
def test_ffi_check_lean_elab_error(tmpdir):
    """Elaboration errors exit non-zero and surface Lean's diagnostics."""
    bad = tmpdir.join("bad.lean")
    bad.write('def bad : Nat := "oops"\n')

    process = rpylean("ffi", "check", str(bad))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)
    assert "Type mismatch" in (stdout + stderr), (stdout, stderr)


@requires_lean
def test_ffi_check_lean_prelude_file(tmpdir):
    """`prelude` files without `Nat` skip the `Nat` deep self-test cleanly."""
    pre = tmpdir.join("pre.lean")
    pre.write(dedent("""\
        prelude
        inductive MyUnit : Type where
          | unit : MyUnit
        def idUnit (x : MyUnit) : MyUnit := x
    """))

    process = rpylean("ffi", "check", "--print=name", str(pre))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert "MyUnit ... OK" in lines, lines
    assert "idUnit ... OK" in lines, lines


@requires_lean
def test_ffi_check_skips_lean_kernel_and_rpylean_catches_bad_decl(tmpdir):
    """With `debug.skipKernelTC := true`, Lean's kernel accepts an ill-typed
    declaration injected via `addDecl`, and rpylean's kernel rejects it."""
    unsound = tmpdir.join("unsound.lean")
    unsound.write(dedent("""\
        import Lean

        open Lean in
        run_meta do
          addDecl <| .defnDecl {
            name := `unsoundDef
            levelParams := []
            type := mkConst ``Nat
            value := mkConst ``Bool.true
            hints := .opaque
            safety := .safe
          }
    """))

    process = rpylean("ffi", "check", "--print=name", str(unsound))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)
    assert "unsoundDef ... FAIL" in stdout, (stdout, stderr)
    assert "(kernel)" not in (stdout + stderr), (stdout, stderr)


@requires_lean
def test_ffi_export_lean_file_roundtrips_through_check(tmpdir):
    """`ffi export foo.lean` emits local declarations + transitive deps as
    NDJSON that round-trips cleanly through `rpylean check`."""
    lean_file = tmpdir.join("exp.lean")
    lean_file.write(dedent("""\
        inductive MyBool where
          | tt | ff

        def notB : MyBool → MyBool
          | .tt => .ff
          | .ff => .tt

        theorem notB_tt : notB .tt = .ff := rfl
    """), mode="wb")

    process = rpylean("ffi", "export", str(lean_file))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert stdout.startswith('{"meta"'), stdout[:200]

    exported = tmpdir.join("exp.ndjson")
    with open(str(exported), "wb") as f:
        f.write(stdout)

    check = rpylean("check", "--print=name", str(exported))
    out, err = check.communicate()
    assert check.returncode == 0, (out, err)
    lines = out.splitlines()
    assert "MyBool ... OK" in lines, lines
    assert "notB ... OK" in lines, lines
    assert "notB_tt ... OK" in lines, lines


@requires_lean
def test_ffi_repl_lean_file(tmpdir):
    """`ffi repl foo.lean` loads local declarations and demand-loads imports."""
    lean_file = tmpdir.join("repl_sample.lean")
    lean_file.write("def fortyTwo : Nat := 42\n")

    proc1 = rpylean(
        "ffi", "repl", "--command", "print fortyTwo", str(lean_file),
    )
    out1, err1 = proc1.communicate()
    assert proc1.returncode == 0, (out1, err1)
    assert "def fortyTwo" in out1, out1

    proc2 = rpylean(
        "ffi", "repl", "--command", "print Nat.succ", str(lean_file),
    )
    out2, err2 = proc2.communicate()
    assert proc2.returncode == 0, (out2, err2)
    assert "constructor Nat.succ" in out2, out2

    proc3 = rpylean(
        "ffi", "repl", "--command", "check fortyTwo", str(lean_file),
    )
    out3, err3 = proc3.communicate()
    assert proc3.returncode == 0, (out3, err3)
    assert "fortyTwo correctly type checks." in out3, out3

    # `check` with no args must snapshot local decls before demand-loading
    # imports (no live dict mutation during iteration) and report local count.
    proc4 = rpylean("ffi", "repl", "--command", "check", str(lean_file))
    out4, err4 = proc4.communicate()
    assert proc4.returncode == 0, (out4, err4)
    assert "Checked 1 declarations." in out4, (out4, err4)


@requires_lean
def test_ffi_export_lean_warning_and_litstr_roundtrip(tmpdir):
    """Warnings/`#check` from Lean go to stderr (never corrupting NDJSON stdout),
    and `LitStr` kernel-reduction dependencies (`ByteArray`, `Array`, `List`,
    `UInt8`, `UInt8.ofNat`) are included so exported string proofs check cleanly."""
    lean_file = tmpdir.join("warn_str.lean")
    lean_file.write(dedent("""\
        #check Nat
        theorem str_len : "a".utf8ByteSize = 1 := rfl
        theorem uses_sorry : True := by sorry
    """))

    process = rpylean("ffi", "export", str(lean_file))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert stdout.startswith('{"meta"'), stdout[:200]
    assert "Nat : Type" in stderr, stderr
    assert "sorry" in stderr, stderr

    exported = tmpdir.join("warn_str.ndjson")
    with open(str(exported), "wb") as f:
        f.write(stdout)

    check = rpylean("check", "--print=name", str(exported))
    out, err = check.communicate()
    assert check.returncode == 0, (out, err)
    lines = out.splitlines()
    assert "str_len ... OK" in lines, lines
    assert "uses_sorry ... OK" in lines, lines


@requires_lean
def test_ffi_check_prelude_custom_nat_and_reserved_filename(tmpdir):
    """A `prelude` file named `aux.lean` (reserved Windows device name) that
    declares its own `Nat` axiom checks cleanly."""
    aux = tmpdir.join("aux.lean")
    aux.write(dedent("""\
        prelude
        axiom Nat : Type
        noncomputable def idNat (x : Nat) : Nat := x
    """))

    process = rpylean("ffi", "check", "--print=name", str(aux))
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    lines = stdout.splitlines()
    assert "Nat ... OK" in lines, lines
    assert "idNat ... OK" in lines, lines


@requires_lean
def test_ffi_check_lean_embedded_nul_not_truncated(tmpdir):
    """An embedded NUL byte must not silently truncate `.lean` source."""
    nul_file = tmpdir.join("nul.lean")
    nul_file.write('def ok : Nat := 1\n\x00\ndef bad : Nat := "oops"\n', mode="wb")

    process = rpylean("ffi", "check", str(nul_file))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)


@requires_lean
def test_ffi_check_and_export_missing_filter_exits_nonzero(tmpdir):
    """Requesting a non-existent declaration via `--filter` exits non-zero."""
    lean_file = tmpdir.join("small.lean")
    lean_file.write("def x : Nat := 1\n")

    p1 = rpylean("ffi", "check", "--filter", "NoSuchDecl", str(lean_file))
    out1, err1 = p1.communicate()
    assert p1.returncode != 0, (out1, err1)
    assert "NoSuchDecl: not found" in err1, (out1, err1)

    p2 = rpylean("ffi", "export", "--filter", "NoSuchDecl", str(lean_file))
    out2, err2 = p2.communicate()
    assert p2.returncode != 0, (out2, err2)
    assert out2 == "", out2
    assert "NoSuchDecl does not exist" in err2, (out2, err2)


@requires_lean
def test_ffi_check_multi_file_elab_error_and_max_fail(tmpdir):
    """An elaboration error on file 1 does not skip file 2 unless `--max-fail 1`."""
    bad = tmpdir.join("bad.lean")
    bad.write('def bad : Nat := "oops"\n')
    good = tmpdir.join("good.lean")
    good.write("def fromGood : Nat := 7\n")

    p1 = rpylean("ffi", "check", "--print=name", str(bad), str(good))
    out1, err1 = p1.communicate()
    assert p1.returncode != 0, (out1, err1)
    assert "fromGood ... OK" in out1.splitlines(), (out1, err1)
    assert "Type mismatch" in err1, (out1, err1)

    p2 = rpylean(
        "ffi", "check", "--max-fail", "1", "--print=name", str(bad), str(good),
    )
    out2, err2 = p2.communicate()
    assert p2.returncode != 0, (out2, err2)
    assert "fromGood ... OK" not in out2.splitlines(), (out2, err2)


@requires_lean
def test_ffi_export_and_repl_stdin():
    """`ffi export --stdin` and `ffi repl --stdin --command ...` read source from stdin."""
    source = "def fromStdin : Nat := 9\n"

    p_exp = rpylean("ffi", "export", "--stdin")
    out_exp, err_exp = p_exp.communicate(source)
    assert p_exp.returncode == 0, (out_exp, err_exp)
    assert out_exp.startswith('{"meta"'), out_exp[:200]
    assert '"str":"fromStdin"' in out_exp, out_exp

    p_repl = rpylean("ffi", "repl", "--stdin", "--command", "print fromStdin")
    out_repl, err_repl = p_repl.communicate(source)
    assert p_repl.returncode == 0, (out_repl, err_repl)
    assert "def fromStdin" in out_repl, out_repl


@requires_lean
def test_ffi_check_meta_fvar_reports_ffi_error_cleanly(tmpdir):
    """If meta-code injects an `Expr.fvar` with `skipKernelTC`, rpylean reports
    a clean FFI error instead of crashing with an unhandled traceback."""
    bad_fvar = tmpdir.join("fvar.lean")
    bad_fvar.write(dedent("""\
        import Lean

        open Lean in
        run_meta do
          addDecl <| .defnDecl {
            name := `hasFVar
            levelParams := []
            type := mkConst ``Nat
            value := mkFVar (FVarId.mk `bogus)
            hints := .opaque
            safety := .safe
          }
    """))

    process = rpylean("ffi", "check", str(bad_fvar))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)
    assert "error:" in stderr and "fvar" in stderr, (stdout, stderr)
    assert "Traceback" not in stderr, stderr


def test_export_error_does_not_skip_remaining_files(tmpdir):
    invalid = tmpdir.join("invalid.ndjson")
    invalid.write(INVALID_EXPORT)

    valid = tmpdir.join("valid.ndjson")
    valid.write(VALID_EXPORT)

    process = rpylean("check", "--print=names", str(invalid), str(valid))
    stdout, stderr = process.communicate()

    assert stdout == "basicDef ... OK\n", (stdout, stderr)


def test_level_dependent_prop_mask_distinct_plans_and_parallel(tmpdir):
    """Regression test for RPython flowspace constant-folding `len()` on a
    prebuilt module-level `_PROP_MASK_PLANS` list:
      1. Checking a 2-level decl before a 1-level decl must not read past
         the 1-level `Const.levels` array (previously SIGSEGV).
      2. Checking a 1-level decl (`G.{u} : Sort u -> Type -> u -> Prop`)
         before a 2-level decl (`H.{u,v} : Sort u -> Sort v -> v -> Prop`)
         must NOT let `H.{0, 1}` inherit `G`'s plan (which checked `levels[0]`,
         falsely treating `H`'s `Sort 1` argument as Prop!).
      3. Both `-j 1` and `-j 4` must agree.
    """
    u_n, v_n, x_n, h1_n, h2_n = names("u", "v", "x", "h1", "h2")
    u, v = u_n.level(), v_n.level()
    P_decl = Name.simple("P").axiom(type=PROP)
    A_decl = Name.simple("A").axiom(type=TYPE)
    P, A = P_decl.const(), A_decl.const()

    # Part 1: 2-level F checked BEFORE 1-level G (both valid).
    #   F.{u, v} : (α : Sort u) → (β : Sort v) → β → Prop
    #   G.{u}    : (α : Sort u) → α → Prop
    alpha_u = x_n.binder(type=u.sort()).fvar()
    beta_v = x_n.binder(type=v.sort()).fvar()
    F_decl = Name.simple("F").axiom(
        levels=[u_n, v_n],
        type=forall(alpha_u, beta_v)(arrow(beta_v, PROP)),
    )
    G1_decl = Name.simple("G").axiom(
        levels=[u_n],
        type=forall(alpha_u)(arrow(alpha_u, PROP)),
    )
    h1, h2 = h1_n.binder(type=P).fvar(), h2_n.binder(type=P).fvar()
    F10 = F_decl.const([LEVEL_ONE, LEVEL_ZERO])
    G1_0 = G1_decl.const([LEVEL_ZERO])
    x_F = x_n.binder(type=F10.app(A, P, h1)).fvar()
    x_G1 = x_n.binder(type=G1_0.app(P, h1)).fvar()
    okF = Name.simple("okF").definition(
        type=forall(h1, h2)(arrow(F10.app(A, P, h1), F10.app(A, P, h2))),
        value=fun(h1, h2, x_F)(x_F),
        hint=HINT_OPAQUE,
    )
    okG1 = Name.simple("okG").definition(
        type=forall(h1, h2)(arrow(G1_0.app(P, h1), G1_0.app(P, h2))),
        value=fun(h1, h2, x_G1)(x_G1),
        hint=HINT_OPAQUE,
    )
    p_valid = tmpdir.join("pm_valid.ndjson")
    p_valid.write(exporter.to_str([P_decl, A_decl, F_decl, G1_decl, okF, okG1]))
    for jobs in ["1", "4"]:
        proc = rpylean("check", "-j", jobs, str(p_valid))
        out, err = proc.communicate()
        assert proc.returncode == 0, (jobs, out, err)

    # Part 2: Soundness — 1-level G.{u} : (α : Sort u) → (β : Type) → α → Prop
    # checked first, then 2-level H.{u, v} : (α : Sort u) → (β : Sort v) → β → Prop
    # must REJECT equating `H.{0, 1} P A a1` with `H.{0, 1} P A a2`.
    a1_decl = Name.simple("a1").axiom(type=A)
    a2_decl = Name.simple("a2").axiom(type=A)
    G2_decl = Name.simple("G").axiom(
        levels=[u_n],
        type=forall(alpha_u)(arrow(TYPE, alpha_u, PROP)),
    )
    H_decl = Name.simple("H").axiom(
        levels=[u_n, v_n],
        type=forall(alpha_u, beta_v)(arrow(beta_v, PROP)),
    )
    G2_0 = G2_decl.const([LEVEL_ZERO])
    H01 = H_decl.const([LEVEL_ZERO, LEVEL_ONE])
    x_G2 = x_n.binder(type=G2_0.app(P, A, h1)).fvar()
    x_H = x_n.binder(type=H01.app(P, A, a1_decl.const())).fvar()
    okG2 = Name.simple("okG").definition(
        type=forall(h1, h2)(arrow(G2_0.app(P, A, h1), G2_0.app(P, A, h2))),
        value=fun(h1, h2, x_G2)(x_G2),
        hint=HINT_OPAQUE,
    )
    badH = Name.simple("badH").definition(
        type=arrow(H01.app(P, A, a1_decl.const()), H01.app(P, A, a2_decl.const())),
        value=fun(x_H)(x_H),
        hint=HINT_OPAQUE,
    )
    p_bad = tmpdir.join("pm_bad.ndjson")
    p_bad.write(exporter.to_str([
        P_decl, A_decl, a1_decl, a2_decl, G2_decl, H_decl, okG2, badH,
    ]))
    for jobs in ["1", "4"]:
        proc = rpylean("check", "-j", jobs, str(p_bad))
        out, err = proc.communicate()
        assert proc.returncode != 0, (jobs, out, err)
        assert "badH" in err, (jobs, err)


def test_ltar_check_dump_and_export(tmpdir):
    from tests.test_ltar import _build_valid_ltar_bytes

    p = tmpdir.join("demo.ltar")
    p.write_binary(_build_valid_ltar_bytes(reverse_order=True))

    for jobs in ["1", "2"]:
        proc = rpylean("check", "-j", jobs, str(p))
        out, err = proc.communicate()
        assert proc.returncode == 0, (jobs, out, err)
        assert "summary: 4/4 decls checked" in err

    proc = rpylean("dump", "--color", "no", str(p))
    out, err = proc.communicate()
    assert proc.returncode == 0, err
    assert "axiom A" in out
    assert "def id_prop" in out
    assert "my_arg" in out
    assert "theorem thm_a" in out

    proc = rpylean("dump", "--export", str(p))
    ndjson, err = proc.communicate()
    assert proc.returncode == 0, err
    p_ndjson = tmpdir.join("reexported.ndjson")
    p_ndjson.write(ndjson)
    proc = rpylean("check", "-j", "1", str(p_ndjson))
    out, err = proc.communicate()
    assert proc.returncode == 0, err
    assert "summary: 4/4 decls checked" in err
