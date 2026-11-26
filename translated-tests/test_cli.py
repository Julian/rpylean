"""
Tests of the translated binary.
"""

from __future__ import print_function

import os
import subprocess
from textwrap import dedent

from rpylean.parser import EXPORT_VERSION

META = '{"meta":{"format":{"version":"%s"}}}\n' % (EXPORT_VERSION,)

#: A valid export defining ``def basicDef : Type := Prop``.
VALID_EXPORT = META + dedent("""\
    {"in":1,"str":{"pre":0,"str":"basicDef"}}
    {"il":1,"succ":0}
    {"ie":0,"sort":1}
    {"ie":1,"sort":0}
    {"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
""")

#: An invalid export with duplicate level parameter ``u``.
INVALID_EXPORT = META + dedent("""\
    {"in":1,"str":{"pre":0,"str":"bad"}}
    {"in":2,"str":{"pre":0,"str":"u"}}
    {"il":1,"param":2}
    {"il":2,"succ":0}
    {"ie":0,"sort":2}
    {"ie":1,"sort":0}
    {"def":{"all":[1],"hints":"opaque","levelParams":[2,2],"name":1,"safety":"safe","type":0,"value":1}}
""")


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
        META + dedent("""\
            {"in":1,"str":{"pre":0,"str":"Anon"}}
            {"il":1,"succ":0}
            {"ie":0,"sort":0}
            {"ie":1,"sort":1}
            {"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":1}}
        """),
    )

    assert process.returncode != 0, (stdout, stderr)


def _lean_on_path():
    try:
        subprocess.check_output(["lean", "--print-prefix"],
                                stderr=subprocess.PIPE)
    except (OSError, subprocess.CalledProcessError):
        return False
    return True


def test_ffi_check_against_pinned_toolchain():
    """End-to-end smoke against whatever `lean` resolves to.

    In CI that's the toolchain pinned by `lean-toolchain` (picked up by
    `Julian/setup-lean`). Locally it's whatever the user has installed.
    Either way: exercises FFI startup, the deep self-test, the prefix
    auto-detection path, and find_constant + walk on a handful of
    stable Init declarations.
    """
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    process = rpylean(
        "ffi", "check", "-m", "--filter", "Nat,Eq.refl,Nat.succ", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)


def test_ffi_export_emits_valid_meta_and_decls():
    """`ffi export -m --filter ... Init` writes a valid lean4export-format
    NDJSON header, contains the requested constants, and round-trips
    through the parser side (`check --print=names`) without errors."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_export_roundtrips_through_check(tmpdir):
    """The two halves of rpylean agree: the names the FFI walker emits
    are the names the NDJSON parser reads back. Pulls a tiny, stable
    slice of Init so this stays fast and not coupled to iota gaps."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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
    names = out.splitlines()
    assert "Nat.succ ... OK" in names, names
    assert "Eq.refl ... OK" in names, names


def test_ffi_export_decodes_big_nat_literals():
    """`UInt64.size = 2^64` — a literal that overflows a 63-bit word
    and lives in Lean's runtime as a `LeanMPZ` heap object. Exercises
    the GMP-limb decode path in `_read_mpz`."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    process = rpylean(
        "ffi", "export", "-m", "--filter", "UInt64.size", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert '"natVal":"18446744073709551616"' in stdout, stdout


def test_ffi_repl_loads_env_via_command():
    """`ffi repl -m --command "print Nat.succ" Init` starts the REPL with
    Init imported (exercising the full 4.37/4.38 ConstMap/ConstTrie walk),
    runs the one command, and exits."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    process = rpylean(
        "ffi", "repl", "-m", "--command", "print Nat.succ", "Init",
    )
    stdout, stderr = process.communicate()
    assert process.returncode == 0, (stdout, stderr)
    assert "constructor Nat.succ" in stdout, stdout


def test_ffi_check_lean_file(tmpdir):
    """`ffi check foo.lean` elaborates real Lean 4 source in-process and
    checks local declarations while demand-loading imports."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_lean_stdin():
    """`ffi check --stdin` and `ffi check -` read Lean source from stdin."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    source = "def answer : Nat := 42\ntheorem ok : answer = 42 := rfl\n"
    for extra in [["--stdin"], ["-"]]:
        process = rpylean("ffi", "check", "--print=name", *extra)
        stdout, stderr = process.communicate(source)
        assert process.returncode == 0, (extra, stdout, stderr)
        lines = stdout.splitlines()
        assert "answer ... OK" in lines, (extra, lines)
        assert "ok ... OK" in lines, (extra, lines)


def test_ffi_check_multiple_lean_files(tmpdir):
    """Multiple `.lean` files are elaborated and checked in one FFI session."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_lean_check_deps(tmpdir):
    """`--check-deps` checks both local decls and their transitive imports."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_lean_elab_error(tmpdir):
    """Elaboration errors exit non-zero and surface Lean's diagnostics."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    bad = tmpdir.join("bad.lean")
    bad.write('def bad : Nat := "oops"\n')

    process = rpylean("ffi", "check", str(bad))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)
    assert "Type mismatch" in (stdout + stderr), (stdout, stderr)


def test_ffi_check_lean_prelude_file(tmpdir):
    """`prelude` files without `Nat` skip the `Nat` deep self-test cleanly."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_skips_lean_kernel_and_rpylean_catches_bad_decl(tmpdir):
    """With `debug.skipKernelTC := true`, Lean's kernel accepts an ill-typed
    declaration injected via `addDecl`, and rpylean's kernel rejects it."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_export_lean_file_roundtrips_through_check(tmpdir):
    """`ffi export foo.lean` emits local declarations + transitive deps as
    NDJSON that round-trips cleanly through `rpylean check`."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_repl_lean_file(tmpdir):
    """`ffi repl foo.lean` loads local declarations and demand-loads imports."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_export_lean_warning_and_litstr_roundtrip(tmpdir):
    """Warnings/`#check` from Lean go to stderr (never corrupting NDJSON stdout),
    and `LitStr` kernel-reduction dependencies (`String.ofList`, `Char.ofNat`)
    are included so exported string proofs check cleanly."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_prelude_custom_nat_and_reserved_filename(tmpdir):
    """A `prelude` file named `aux.lean` (reserved Windows device name) that
    declares its own `Nat` axiom checks cleanly."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_lean_embedded_nul_not_truncated(tmpdir):
    """An embedded NUL byte must not silently truncate `.lean` source."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

    nul_file = tmpdir.join("nul.lean")
    nul_file.write('def ok : Nat := 1\n\x00\ndef bad : Nat := "oops"\n', mode="wb")

    process = rpylean("ffi", "check", str(nul_file))
    stdout, stderr = process.communicate()
    assert process.returncode != 0, (stdout, stderr)


def test_ffi_check_and_export_missing_filter_exits_nonzero(tmpdir):
    """Requesting a non-existent declaration via `--filter` exits non-zero."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_multi_file_elab_error_and_max_fail(tmpdir):
    """An elaboration error on file 1 does not skip file 2 unless `--max-fail 1`."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_export_and_repl_stdin():
    """`ffi export --stdin` and `ffi repl --stdin --command ...` read source from stdin."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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


def test_ffi_check_meta_fvar_reports_ffi_error_cleanly(tmpdir):
    """If meta-code injects an `Expr.fvar` with `skipKernelTC`, rpylean reports
    a clean FFI error instead of crashing with an unhandled traceback."""
    if not _lean_on_path():
        import pytest
        pytest.skip("`lean` not on PATH")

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
    # Part 1: 2-level F checked BEFORE 1-level G (both valid).
    valid_two_before_one = META + dedent("""\
        {"in":1,"str":{"pre":0,"str":"P"}}
        {"in":2,"str":{"pre":0,"str":"A"}}
        {"in":3,"str":{"pre":0,"str":"F"}}
        {"in":4,"str":{"pre":0,"str":"G"}}
        {"in":5,"str":{"pre":0,"str":"u"}}
        {"in":6,"str":{"pre":0,"str":"v"}}
        {"in":7,"str":{"pre":0,"str":"x"}}
        {"in":8,"str":{"pre":0,"str":"h1"}}
        {"in":9,"str":{"pre":0,"str":"h2"}}
        {"in":10,"str":{"pre":0,"str":"okF"}}
        {"in":11,"str":{"pre":0,"str":"okG"}}
        {"il":1,"succ":0}
        {"il":2,"param":5}
        {"il":3,"param":6}
        {"ie":0,"sort":0}
        {"ie":1,"sort":1}
        {"ie":2,"sort":2}
        {"ie":3,"sort":3}
        {"ie":4,"bvar":0}
        {"ie":5,"bvar":1}
        {"ie":6,"bvar":2}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
        {"ie":7,"forallE":{"binderInfo":"default","body":0,"name":7,"type":4}}
        {"ie":8,"forallE":{"binderInfo":"default","body":7,"name":7,"type":3}}
        {"ie":9,"forallE":{"binderInfo":"default","body":8,"name":7,"type":2}}
        {"axiom":{"isUnsafe":false,"levelParams":[5,6],"name":3,"type":9}}
        {"ie":10,"forallE":{"binderInfo":"default","body":7,"name":7,"type":2}}
        {"axiom":{"isUnsafe":false,"levelParams":[5],"name":4,"type":10}}
        {"ie":11,"const":{"name":1,"us":[]}}
        {"ie":12,"const":{"name":2,"us":[]}}
        {"ie":13,"const":{"name":3,"us":[1,0]}}
        {"ie":14,"const":{"name":4,"us":[0]}}
        {"ie":15,"app":{"arg":12,"fn":13}}
        {"ie":16,"app":{"arg":11,"fn":15}}
        {"ie":17,"app":{"arg":5,"fn":16}}
        {"ie":18,"app":{"arg":4,"fn":16}}
        {"ie":19,"app":{"arg":5,"fn":16}}
        {"ie":20,"forallE":{"binderInfo":"default","body":19,"name":7,"type":17}}
        {"ie":21,"forallE":{"binderInfo":"default","body":20,"name":9,"type":11}}
        {"ie":22,"forallE":{"binderInfo":"default","body":21,"name":8,"type":11}}
        {"ie":23,"lam":{"binderInfo":"default","body":4,"name":7,"type":17}}
        {"ie":24,"lam":{"binderInfo":"default","body":23,"name":9,"type":11}}
        {"ie":25,"lam":{"binderInfo":"default","body":24,"name":8,"type":11}}
        {"def":{"all":[10],"hints":"opaque","levelParams":[],"name":10,"safety":"safe","type":22,"value":25}}
        {"ie":26,"app":{"arg":11,"fn":14}}
        {"ie":27,"app":{"arg":5,"fn":26}}
        {"ie":28,"app":{"arg":4,"fn":26}}
        {"ie":29,"forallE":{"binderInfo":"default","body":27,"name":7,"type":27}}
        {"ie":30,"forallE":{"binderInfo":"default","body":29,"name":9,"type":11}}
        {"ie":31,"forallE":{"binderInfo":"default","body":30,"name":8,"type":11}}
        {"ie":32,"lam":{"binderInfo":"default","body":4,"name":7,"type":27}}
        {"ie":33,"lam":{"binderInfo":"default","body":32,"name":9,"type":11}}
        {"ie":34,"lam":{"binderInfo":"default","body":33,"name":8,"type":11}}
        {"ie":35,"app":{"arg":6,"fn":16}}
        {"ie":36,"app":{"arg":5,"fn":16}}
        {"ie":37,"forallE":{"binderInfo":"default","body":36,"name":7,"type":17}}
        {"ie":38,"forallE":{"binderInfo":"default","body":37,"name":9,"type":11}}
        {"ie":39,"forallE":{"binderInfo":"default","body":38,"name":8,"type":11}}
        {"ie":40,"app":{"arg":6,"fn":26}}
        {"ie":41,"app":{"arg":5,"fn":26}}
        {"ie":42,"forallE":{"binderInfo":"default","body":41,"name":7,"type":27}}
        {"ie":43,"forallE":{"binderInfo":"default","body":42,"name":9,"type":11}}
        {"ie":44,"forallE":{"binderInfo":"default","body":43,"name":8,"type":11}}
        {"def":{"all":[11],"hints":"opaque","levelParams":[],"name":11,"safety":"safe","type":44,"value":34}}
    """)
    p_valid = tmpdir.join("pm_valid.ndjson")
    p_valid.write(valid_two_before_one)
    for jobs in ["1", "4"]:
        proc = rpylean("check", "-j", jobs, str(p_valid))
        out, err = proc.communicate()
        assert proc.returncode == 0, (jobs, out, err)

    # Part 2: Soundness — 1-level G.{u} : (α : Sort u) → (β : Type) → α → Prop
    # checked first, then 2-level H.{u, v} : (α : Sort u) → (β : Sort v) → β → Prop
    # must REJECT equating `H.{0, 1} P A a1` with `H.{0, 1} P A a2`.
    unsound_mix = META + dedent("""\
        {"in":1,"str":{"pre":0,"str":"P"}}
        {"in":2,"str":{"pre":0,"str":"A"}}
        {"in":3,"str":{"pre":0,"str":"a1"}}
        {"in":4,"str":{"pre":0,"str":"a2"}}
        {"in":5,"str":{"pre":0,"str":"G"}}
        {"in":6,"str":{"pre":0,"str":"H"}}
        {"in":7,"str":{"pre":0,"str":"u"}}
        {"in":8,"str":{"pre":0,"str":"v"}}
        {"in":9,"str":{"pre":0,"str":"x"}}
        {"in":10,"str":{"pre":0,"str":"h1"}}
        {"in":11,"str":{"pre":0,"str":"h2"}}
        {"in":12,"str":{"pre":0,"str":"okG"}}
        {"in":13,"str":{"pre":0,"str":"badH"}}
        {"il":1,"succ":0}
        {"il":2,"param":7}
        {"il":3,"param":8}
        {"ie":0,"sort":0}
        {"ie":1,"sort":1}
        {"ie":2,"sort":2}
        {"ie":3,"sort":3}
        {"ie":4,"bvar":0}
        {"ie":5,"bvar":1}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
        {"ie":6,"const":{"name":1,"us":[]}}
        {"ie":7,"const":{"name":2,"us":[]}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":7}}
        {"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":7}}
        {"ie":8,"const":{"name":3,"us":[]}}
        {"ie":9,"const":{"name":4,"us":[]}}
        {"ie":10,"forallE":{"binderInfo":"default","body":0,"name":9,"type":5}}
        {"ie":11,"forallE":{"binderInfo":"default","body":10,"name":9,"type":1}}
        {"ie":12,"forallE":{"binderInfo":"default","body":11,"name":9,"type":2}}
        {"axiom":{"isUnsafe":false,"levelParams":[7],"name":5,"type":12}}
        {"ie":13,"forallE":{"binderInfo":"default","body":0,"name":9,"type":4}}
        {"ie":14,"forallE":{"binderInfo":"default","body":13,"name":9,"type":3}}
        {"ie":15,"forallE":{"binderInfo":"default","body":14,"name":9,"type":2}}
        {"axiom":{"isUnsafe":false,"levelParams":[7,8],"name":6,"type":15}}
        {"ie":16,"const":{"name":5,"us":[0]}}
        {"ie":17,"app":{"arg":6,"fn":16}}
        {"ie":18,"app":{"arg":7,"fn":17}}
        {"ie":19,"app":{"arg":5,"fn":18}}
        {"ie":20,"app":{"arg":4,"fn":18}}
        {"ie":21,"forallE":{"binderInfo":"default","body":19,"name":9,"type":19}}
        {"ie":22,"forallE":{"binderInfo":"default","body":21,"name":11,"type":6}}
        {"ie":23,"forallE":{"binderInfo":"default","body":22,"name":10,"type":6}}
        {"ie":24,"lam":{"binderInfo":"default","body":4,"name":9,"type":19}}
        {"ie":25,"lam":{"binderInfo":"default","body":24,"name":11,"type":6}}
        {"ie":26,"lam":{"binderInfo":"default","body":25,"name":10,"type":6}}
        {"ie":27,"app":{"arg":5,"fn":18}}
        {"ie":28,"forallE":{"binderInfo":"default","body":27,"name":9,"type":19}}
        {"ie":29,"forallE":{"binderInfo":"default","body":28,"name":11,"type":6}}
        {"ie":30,"forallE":{"binderInfo":"default","body":29,"name":10,"type":6}}
        {"ie":31,"lam":{"binderInfo":"default","body":4,"name":9,"type":19}}
        {"ie":32,"lam":{"binderInfo":"default","body":31,"name":11,"type":6}}
        {"ie":33,"lam":{"binderInfo":"default","body":32,"name":10,"type":6}}
        {"def":{"all":[12],"hints":"opaque","levelParams":[],"name":12,"safety":"safe","type":30,"value":33}}
        {"ie":34,"const":{"name":6,"us":[0,1]}}
        {"ie":35,"app":{"arg":6,"fn":34}}
        {"ie":36,"app":{"arg":7,"fn":35}}
        {"ie":37,"app":{"arg":8,"fn":36}}
        {"ie":38,"app":{"arg":9,"fn":36}}
        {"ie":39,"forallE":{"binderInfo":"default","body":38,"name":9,"type":37}}
        {"ie":40,"lam":{"binderInfo":"default","body":4,"name":9,"type":37}}
        {"def":{"all":[13],"hints":"opaque","levelParams":[],"name":13,"safety":"safe","type":39,"value":40}}
    """)
    p_bad = tmpdir.join("pm_bad.ndjson")
    p_bad.write(unsound_mix)
    for jobs in ["1", "4"]:
        proc = rpylean("check", "-j", jobs, str(p_bad))
        out, err = proc.communicate()
        assert proc.returncode != 0, (jobs, out, err)
        assert "badH" in err, (jobs, err)
