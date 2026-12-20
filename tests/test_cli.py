from io import BytesIO
import os
import threading

from rpylean import exporter
from rpylean._display._printers import _HEAT_LEVELS, Printer, _heat_level
from rpylean._display._tokens import FORMAT_COLOR, FORMAT_PLAIN, BufferTokenWriter
from rpylean._rlib.rcli import CLI, Args, UsageError
from rpylean._runner._batch import (
    MIN_FORK_DECLS,
    DeclChunkRunner,
    ParallelRunner,
    StreamingRunner,
    _write_progress_heap_dump,
)
from rpylean.cli import (
    _module_name_from_path,
    _parse_bytes,
    _parse_seconds,
    cli as rpylean_cli,
)
from rpylean.environment import CheckResult, Environment
from rpylean.objects import (
    HINT_OPAQUE,
    PROP,
    TYPE,
    Name,
    arrow,
    forall,
    fun,
)


def run(cli, argv, exit=0):
    stdin = BytesIO()
    stdout, stderr = BytesIO(), BytesIO()
    got = cli.main(argv, (stdin, stdout, stderr))
    assert got == exit, stderr.getvalue()
    return stdout.getvalue(), stderr.getvalue()


def test_usage_error_on_no_args():
    cli = CLI()

    @cli.subcommand(["ARG"], help="Test command help.")
    def test(self, args, stdin, stdout, stderr):
        return 0

    _out, err = run(cli, ["prog"])
    assert "USAGE" in err


def test_known_command_runs():
    cli = CLI()

    @cli.subcommand(["ARG"], help="Test command help.")
    def test(self, args, stdin, stdout, stderr):
        stdout.write("ran test with %s\n" % args.args[0])
        return 0

    out, _err = run(cli, ["prog", "test", "foo"])
    assert "ran test with foo" in out


def test_underscored_command_name_dispatches_via_hyphen():
    cli = CLI()

    @cli.subcommand([], help="Multi-word command.")
    def my_command(self, args, stdin, stdout, stderr):
        stdout.write("ok\n")
        return 0

    out, _ = run(cli, ["prog", "my-command"])
    assert "ok" in out


def test_subcli_dispatches_to_named_child():
    cli = CLI()
    grp = cli.subcli("grp", help="A group.")

    @grp.subcommand([], help="Alpha leaf.")
    def alpha(self, args, stdin, stdout, stderr):
        stdout.write("alpha\n")
        return 0

    @grp.subcommand([], help="Beta leaf.")
    def beta(self, args, stdin, stdout, stderr):
        stdout.write("beta\n")
        return 0

    out, _ = run(cli, ["prog", "grp", "alpha"])
    assert "alpha" in out
    out, _ = run(cli, ["prog", "grp", "beta"])
    assert "beta" in out


def test_subcommand_explicit_name_and_custom_executable():
    cli = CLI(executable="mytool", version="1.2.3")
    grp = cli.subcli("grp", help="A group.")

    @cli.subcommand([], name="top-cmd", help="Top command.")
    def impl_top(self, args, stdin, stdout, stderr):
        stdout.write("top\n")
        return 0

    @grp.subcommand(["ARG"], name="sub-cmd", help="Sub command.")
    def impl_sub(self, args, stdin, stdout, stderr):
        stdout.write("sub=%s\n" % args.args[0])
        return 0

    out, _ = run(cli, ["mytool", "top-cmd"])
    assert out == "top\n"
    out, _ = run(cli, ["mytool", "grp", "sub-cmd", "x"])
    assert out == "sub=x\n"
    _, err = run(cli, ["mytool", "grp", "sub-cmd"], exit=1)
    assert "mytool grp sub-cmd ARG" in err
    _, err = run(cli, ["mytool", "--version"], exit=0)
    assert err == "mytool 1.2.3\n"


def test_subcli_shared_options_flow_to_child():
    cli = CLI()
    grp = cli.subcli("grp", help="A group.", options=[("shared", "shared opt")])

    @grp.subcommand([], help="Leaf.", options=[("local", "local opt")])
    def leaf(self, args, stdin, stdout, stderr):
        stdout.write("shared=%s local=%s\n"
                     % (args.options["shared"], args.options["local"]))
        return 0

    # Shared option before the leaf name.
    out, _ = run(
        cli, ["prog", "grp", "--shared", "S", "leaf", "--local", "L"],
    )
    assert "shared=S local=L" in out

    # Shared option after the leaf name still works.
    out, _ = run(
        cli, ["prog", "grp", "leaf", "--shared", "S", "--local", "L"],
    )
    assert "shared=S local=L" in out


def test_subcli_unknown_child_raises_usage():
    cli = CLI()
    grp = cli.subcli("grp", help="A group.")

    @grp.subcommand([], help="Only leaf.")
    def only(self, args, stdin, stdout, stderr):
        return 0

    _, err = run(cli, ["prog", "grp", "nope"], exit=1)
    assert "Unknown subcommand: nope" in err


def test_unknown_command_falls_back_to_default():
    cli = CLI(default="foo")

    @cli.subcommand(["ARG"], help="Fallback here.")
    def foo(self, args, stdin, stdout, stderr):
        assert args == Args(args=["unknown"])
        stdout.write("ran foo\n")
        return 0

    out, _err = run(cli, ["prog", "unknown"])
    assert "ran foo" in out


def test_help_no_command():
    cli = CLI()
    _out, err = run(cli, ["prog", "--help"])
    assert "USAGE" in err


def test_varargs_command():
    cli = CLI()

    @cli.subcommand(["A", "*REST"], help="Command with varargs.")
    def vargs(self, args, stdin, stdout, stderr):
        stdout.write("args=%r varargs=%r\n" % (args.args, args.varargs))
        return 0

    out, _err = run(cli, ["prog", "vargs", "foo", "bar", "baz"])
    assert "args=['foo'] varargs=['bar', 'baz']" in out


def test_too_few_args():
    cli = CLI()

    @cli.subcommand(["A", "B"], help="Needs two args.")
    def tworeq(self, args, stdin, stdout, stderr):
        stdout.write("should not get here\n")
        return 0

    out, err = run(cli, ["prog", "tworeq", "onlyone"], exit=1)
    assert "Expected an B" in err
    assert out == ""


def test_too_many_args():
    cli = CLI()

    @cli.subcommand(["A"], help="Only one arg.")
    def onearg(self, args, stdin, stdout, stderr):
        stdout.write("should not get here\n")
        return 0

    out, err = run(cli, ["prog", "onearg", "a", "b"], exit=1)
    assert "Unknown arguments: ['b']" in err
    assert out == ""


def test_help_for_command():
    cli = CLI()

    @cli.subcommand(["A"], help="Help for foo command.")
    def foo(self, args, stdin, stdout, stderr):
        stdout.write("should not get here\n")
        return 0

    _out, err = run(cli, ["prog", "foo", "--help"])
    assert "Help for foo command." in err
    assert "USAGE" in err


def test_short_help():
    cli = CLI()

    @cli.subcommand(["A"], help="Help for bar command.\n\nLonger description.")
    def bar(self, args, stdin, stdout, stderr):
        return 0

    _out, err = run(cli, ["prog", "--help"])
    assert "bar: Help for bar command.\n" in err


class TestOption(object):
    cli = CLI()

    @cli.subcommand(
        ["A"],
        options=[("opt", "Option with argument.")],
        help="Command with option.",
    )
    def foo(self, args, stdin, stdout, stderr):
        stdout.write("args=%r options=%r\n" % (args.args, args.options))
        return 0

    def test_option_before_argument(self):
        out, err = run(self.cli, ["prog", "foo", "--opt", "val", "arg"])
        assert "args=['arg']" in out
        assert "options={'opt': 'val'}" in out
        assert err == ""

    def test_option_after_argument(self):
        out, err = run(self.cli, ["prog", "foo", "arg", "--opt", "val"])
        assert "args=['arg']" in out
        assert "options={'opt': 'val'}" in out
        assert err == ""

    def test_option_equal(self):
        out, err = run(self.cli, ["prog", "foo", "--opt=val", "arg"])
        assert "args=['arg']" in out
        assert "options={'opt': 'val'}" in out
        assert err == ""

    def test_missing_argument(self):
        out, err = run(self.cli, ["prog", "foo", "--opt"], exit=1)
        assert "Option --opt requires an argument" in err
        assert out == ""

    def test_help(self):
        _out, err = run(self.cli, ["prog", "foo", "--help"])
        assert "--opt" in err
        assert "Option with argument." in err

    def test_unknown_option(self):
        out, err = run(self.cli, ["prog", "foo", "--bar", "1", "2"], exit=1)
        assert "Unknown option: --bar" in err
        assert out == ""


class TestFlag(object):
    cli = CLI()

    @cli.subcommand(
        ["A"],
        flags=[("flag", "A test flag.", "default", "enabled")],
        help="Command with flag.",
    )
    def bar(self, args, stdin, stdout, stderr):
        stdout.write("flag=%r\n" % args.options["flag"])
        return 0

    def test_flag_not_present(self):
        out, err = run(self.cli, ["prog", "bar", "arg"])
        assert "flag='default'" in out
        assert err == ""

    def test_flag_present(self):
        out, err = run(self.cli, ["prog", "bar", "arg", "--flag"])
        assert "flag='enabled'" in out
        assert err == ""

    def test_flag_before_argument(self):
        out, err = run(self.cli, ["prog", "bar", "--flag", "arg"])
        assert "flag='enabled'" in out
        assert err == ""

    def test_flag_does_not_consume_argument(self):
        out, err = run(self.cli, ["prog", "bar", "--flag", "arg1", "arg2"], exit=1)
        assert "Unknown arguments: ['arg2']" in err
        assert out == ""

    def test_flag_help(self):
        _out, err = run(self.cli, ["prog", "bar", "--help"])
        assert "--flag" in err
        assert "A test flag." in err

    def test_flag_rejects_equals_argument(self):
        out, err = run(self.cli, ["prog", "bar", "--flag=no", "arg"], exit=1)
        assert "Flag --flag does not take an argument" in err
        assert out == ""

    def test_unknown_command_without_default_raises_usage(self):
        out, err = run(self.cli, ["prog", "nope"], exit=1)
        assert "Unknown command: nope" in err
        assert out == ""

    def test_subcli_help_includes_shared_options(self):
        cli = CLI()
        grp = cli.subcli("grp", help="Group help.", options=[("prefix", "Path prefix.")])

        @grp.subcommand([], help="Leaf.")
        def leaf(self, args, stdin, stdout, stderr):
            return 0

        out, err = run(cli, ["prog", "grp", "--help"], exit=0)
        assert "--prefix" in err and "Path prefix." in err
        assert out == ""


class TestShortFlag(object):
    cli = CLI()
    grp = cli.subcli("grp", help="Group.")

    @cli.subcommand(
        ["*ARGS"],
        options=[("opt", "Option with argument.")],
        flags=[("module", "Treat args as modules.", "", "yes")],
        short_options=[("m", "module")],
        help="Command with short flag.",
    )
    def cmd(self, args, stdin, stdout, stderr):
        stdout.write("module=%r opt=%r varargs=%r\n" % (
            args.options["module"], args.options["opt"], args.varargs,
        ))
        return 0

    @grp.subcommand(
        ["*ARGS"],
        flags=[("module", "Treat args as modules.", "", "yes")],
        short_options=[("m", "module")],
        help="Subcommand with short flag.",
    )
    def leaf(self, args, stdin, stdout, stderr):
        stdout.write("module=%r varargs=%r\n" % (
            args.options["module"], args.varargs,
        ))
        return 0

    def test_short_flag_sets_value(self):
        out, err = run(self.cli, ["prog", "cmd", "-m", "Init"])
        assert out == "module='yes' opt=None varargs=['Init']\n"
        assert err == ""

    def test_short_flag_after_positional(self):
        out, err = run(self.cli, ["prog", "cmd", "Init", "-m"])
        assert out == "module='yes' opt=None varargs=['Init']\n"
        assert err == ""

    def test_short_flag_rejects_argument(self):
        out, err = run(self.cli, ["prog", "cmd", "-m=yes", "Init"], exit=1)
        assert "Flag -m does not take an argument" in err
        assert out == ""

        out, err = run(self.cli, ["prog", "cmd", "-mx", "Init"], exit=1)
        assert "Flag -m does not take an argument" in err
        assert out == ""

    def test_short_flag_not_consumed_as_option_value(self):
        out, err = run(self.cli, ["prog", "cmd", "--opt", "-m", "Init"], exit=1)
        assert "Option --opt requires an argument" in err
        assert out == ""

    def test_short_flag_help_lists_short_and_long(self):
        out, err = run(self.cli, ["prog", "cmd", "--help"], exit=0)
        assert "-m, --module: Treat args as modules." in err
        assert out == ""

    def test_subcli_forwards_short_flag(self):
        out, err = run(self.cli, ["prog", "grp", "leaf", "-m", "Init"])
        assert out == "module='yes' varargs=['Init']\n"
        assert err == ""

        # Short flag before the subcommand name is forwarded to the child too.
        out, err = run(self.cli, ["prog", "grp", "-m", "leaf", "Init"])
        assert out == "module='yes' varargs=['Init']\n"
        assert err == ""


class TestJitOption(object):
    cli = CLI()

    @cli.subcommand(["A"], help="Echoing command.")
    def echo(self, args, stdin, stdout, stderr):
        stdout.write("ran with %s\n" % args.args[0])
        return 0

    def test_strips_jit_space_form(self):
        out, _ = run(self.cli, ["prog", "--jit", "off", "echo", "x"])
        assert "ran with x" in out

    def test_strips_jit_equals_form(self):
        out, _ = run(self.cli, ["prog", "--jit=off", "echo", "x"])
        assert "ran with x" in out

    def test_jit_help_exits_zero(self):
        _, err = run(self.cli, ["prog", "--jit", "help"], exit=0)
        assert "PARAMETERS" in err
        assert "threshold" in err

    def test_jit_missing_argument(self):
        _, err = run(self.cli, ["prog", "--jit"], exit=1)
        assert "--jit requires an argument" in err

    def test_jit_invalid_optstring(self):
        _, err = run(self.cli, ["prog", "--jit", "nopesuchparam=1", "echo", "x"], exit=1)
        assert "Invalid --jit options" in err

    def test_jit_ignored_after_double_dash(self):
        out, _ = run(self.cli, ["prog", "echo", "--", "--jit=off"])
        assert "ran with --jit=off" in out

    def test_jit_before_double_dash_still_applies(self):
        out, _ = run(self.cli, ["prog", "--jit=off", "echo", "--", "--jit"])
        assert "ran with --jit" in out


class TestEndOfOptions(object):
    cli = CLI(default="echo")

    @cli.subcommand(
        ["*ARGS"],
        options=[("opt", "Option with argument.")],
        flags=[("flag", "A flag.", "", "yes")],
        help="Echo positional args.",
    )
    def echo(self, args, stdin, stdout, stderr):
        stdout.write("varargs=%r opt=%r flag=%r\n" % (
            args.varargs, args.options["opt"], args.options["flag"],
        ))
        return 0

    @cli.subcommand([], help="Another subcommand.")
    def other(self, args, stdin, stdout, stderr):
        stdout.write("ran other\n")
        return 0

    def test_option_like_args_after_double_dash(self):
        out, err = run(
            self.cli,
            ["prog", "echo", "--opt", "v", "--", "--help", "--flag", "--", "--opt"],
        )
        assert "varargs=['--help', '--flag', '--', '--opt']" in out
        assert "opt='v'" in out
        assert "flag=''" in out
        assert err == ""

    def test_option_still_requires_value_before_double_dash(self):
        out, err = run(self.cli, ["prog", "echo", "--opt", "--", "x"], exit=1)
        assert "Option --opt requires an argument" in err
        assert out == ""

    def test_double_dash_with_default_command_and_subcommand_name(self):
        out, err = run(self.cli, ["prog", "--", "other", "--help"])
        assert "varargs=['other', '--help']" in out
        assert err == ""

    def test_subcli_double_dash_passes_to_child(self):
        cli = CLI()
        grp = cli.subcli("grp", help="A group.", options=[("shared", "shared")])

        @grp.subcommand(["*ARGS"], help="Leaf.")
        def leaf(self, args, stdin, stdout, stderr):
            stdout.write("shared=%r varargs=%r\n" % (
                args.options["shared"], args.varargs,
            ))
            return 0

        out, _ = run(cli, ["prog", "grp", "--shared", "S", "leaf", "--", "--help"])
        assert "shared='S' varargs=['--help']" in out

        _, err = run(cli, ["prog", "grp", "--", "leaf"], exit=1)
        assert "Missing subcommand for grp" in err


class TestCheckCLI(object):
    def test_check_no_files_exits_nonzero(self):
        out, err = run(rpylean_cli, ["rpylean", "check"], exit=1)
        assert "Expected an EXPORT_FILE" in err
        assert out == ""

    def test_check_only_options_no_files_exits_nonzero(self):
        out, err = run(rpylean_cli, ["rpylean", "check", "--color=no"], exit=1)
        assert "Expected an EXPORT_FILE" in err
        assert out == ""

    def test_check_bare_double_dash_exits_nonzero(self):
        out, err = run(rpylean_cli, ["rpylean", "check", "--"], exit=1)
        assert "Expected an EXPORT_FILE" in err
        assert out == ""

    def test_default_bare_double_dash_exits_nonzero(self):
        out, err = run(rpylean_cli, ["rpylean", "--"], exit=1)
        assert "Expected an EXPORT_FILE" in err
        assert out == ""

    def test_check_option_like_filename_after_double_dash(self):
        out, err = run(
            rpylean_cli,
            ["rpylean", "check", "--", "--no-such-export.ndjson"],
            exit=1,
        )
        assert "`--no-such-export.ndjson` does not exist." in err
        assert "Unknown option" not in err
        assert out == ""

    def test_default_check_filename_matching_subcommand_after_double_dash(self):
        out, err = run(rpylean_cli, ["rpylean", "--", "dump"], exit=1)
        assert "`dump` does not exist." in err
        assert out == ""

    def test_check_regular_file_single_open_prescan_and_rewind(self, tmpdir):
        export = tmpdir.join("ok.ndjson")
        export.write(exporter.to_str([
            Name.simple("P").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ]))
        out, err = run(rpylean_cli, ["rpylean", "check", "--", str(export)], exit=0)
        assert out == ""
        assert "1/1 decls checked" in err

    def test_check_regular_file_bad_metadata_rewinds_and_reports(self, tmpdir):
        export = tmpdir.join("bad-meta.ndjson")
        export.write('{"meta":{"format":{"version":"9.9.9"}}}\n')
        out, err = run(rpylean_cli, ["rpylean", "check", str(export)], exit=1)
        assert out == ""
        assert "9.9.9" in err

    def test_check_non_seekable_fifo_works_in_single_pass(self, tmpdir):
        fifo_path = str(tmpdir.join("export.fifo"))
        os.mkfifo(fifo_path)
        payload = exporter.to_str([
            Name.simple("P").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ])

        def write_once():
            fd = os.open(fifo_path, os.O_WRONLY)
            try:
                os.write(fd, payload)
            finally:
                os.close(fd)

        writer = threading.Thread(target=write_once)
        writer.start()
        try:
            out, err = run(rpylean_cli, ["rpylean", "check", "--", fifo_path], exit=0)
        finally:
            writer.join(timeout=5)
        assert not writer.is_alive()
        assert out == ""
        assert "1/1 decls checked" in err

    def test_check_directory_exits_nonzero_cleanly(self, tmpdir):
        out, err = run(rpylean_cli, ["rpylean", "check", str(tmpdir)], exit=1)
        assert out == ""
        assert "Could not read" in err

    def test_progress_heap_dump_swallows_oserror(self, tmpdir):
        stderrw = BufferTokenWriter()
        missing_dir = str(tmpdir.join("no-such-dir"))
        _write_progress_heap_dump(stderrw, directory=missing_dir)
        assert "[progress] skipped heap dump:" in stderrw.getvalue()

    def test_dump_export_emits_declarations(self, tmpdir):
        export = tmpdir.join("ok.ndjson")
        export.write(exporter.to_str([
            Name.simple("P").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ]))
        out, err = run(rpylean_cli, ["rpylean", "dump", "--export", str(export)], exit=0)
        assert err == ""
        assert '{"def":' in out
        assert '"str":"P"' in out

    def test_dump_missing_decl_and_directory_exit_cleanly(self, tmpdir):
        export = tmpdir.join("ok.ndjson")
        export.write(exporter.to_str([]))
        out, err = run(rpylean_cli, ["rpylean", "dump", str(export), "Missing"], exit=1)
        assert out == ""
        assert "Missing does not exist" in err

        out, err = run(rpylean_cli, ["rpylean", "dump", str(tmpdir)], exit=1)
        assert out == ""
        assert "Could not read" in err

    def test_check_invalid_max_fail_and_bytes_overflow(self, tmpdir):
        export = tmpdir.join("ok.ndjson")
        export.write(exporter.to_str([]))
        for bad in ["abc", "-1"]:
            out, err = run(
                rpylean_cli,
                ["rpylean", "check", "--max-fail", bad, str(export)],
                exit=1,
            )
            assert out == ""
            assert "Invalid threshold" in err
        try:
            _parse_bytes("9999999999999999999G")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError on overflow"

    def test_ffi_subcommands_target_validation(self):
        for sub in ["check", "repl", "export"]:
            out, err = run(rpylean_cli, ["rpylean", "ffi", sub], exit=1)
            assert out == ""
            assert "Expected a LEAN_FILE" in err

            out, err = run(rpylean_cli, ["rpylean", "ffi", sub, "-m"], exit=1)
            assert out == ""
            assert "Expected a MODULE" in err

            out, err = run(
                rpylean_cli, ["rpylean", "ffi", sub, "--module"], exit=1,
            )
            assert out == ""
            assert "Expected a MODULE" in err

            out, err = run(
                rpylean_cli,
                ["rpylean", "ffi", sub, "-m", "--stdin"],
                exit=1,
            )
            assert out == ""
            assert "Cannot combine --module with --stdin" in err

            out, err = run(
                rpylean_cli,
                ["rpylean", "ffi", sub, "--stdin", "foo.lean"],
                exit=1,
            )
            assert out == ""
            assert "Cannot pass file paths with --stdin" in err

        for sub in ["repl", "export"]:
            out, err = run(
                rpylean_cli,
                ["rpylean", "ffi", sub, "a.lean", "b.lean"],
                exit=1,
            )
            assert out == ""
            assert "Expected a single LEAN_FILE" in err

        out, err = run(
            rpylean_cli, ["rpylean", "ffi", "check", "-", "-"], exit=1,
        )
        assert out == ""
        assert "more than once" in err

        for extra in [["--stdin"], ["-"]]:
            out, err = run(
                rpylean_cli, ["rpylean", "ffi", "repl"] + extra, exit=1,
            )
            assert out == ""
            assert "pass --command" in err

    def test_ffi_check_help_lists_new_flags(self):
        out, err = run(rpylean_cli, ["rpylean", "ffi", "check", "--help"], exit=0)
        assert out == ""
        assert "-m, --module:" in err
        assert "--stdin:" in err
        assert "--check-deps:" in err
        assert "--check-imports:" in err

    def test_module_name_from_path(self):
        assert _module_name_from_path("-") == "_stdin"
        assert _module_name_from_path("foo.lean") == "foo"
        assert _module_name_from_path("a/b/Bar.lean") == "Bar"
        assert _module_name_from_path("a\\b\\Baz.lean") == "Baz"
        assert _module_name_from_path(".hidden.lean") == "hidden"
        assert _module_name_from_path(".lean") == "_stdin"
        assert _module_name_from_path("aux.lean") == "_stdin"
        assert _module_name_from_path("CON.lean") == "_stdin"
        assert _module_name_from_path("dir/com1.lean") == "_stdin"
        assert _module_name_from_path("test!.lean") == "_stdin"
        assert _module_name_from_path("a?b.lean") == "_stdin"

    def test_ffi_collector_skipped_then_dep_checked_no_double_n_seen(self):
        from rpylean.cli import _FFICollector

        A = Name.simple("A")
        B = Name.simple("B")
        env = Environment()
        decl_a = A.axiom(type=TYPE)
        decl_b = B.axiom(type=TYPE)
        outw = BufferTokenWriter()
        errw = BufferTokenWriter()
        runner = StreamingRunner(
            env=env, stdoutw=outw, stderrw=errw, printer=None,
            slow_secs=-1.0, filter_match="B", filter_names=None,
            abort_at=0, break_at=None,
        )
        collector = _FFICollector(env, runner)
        assert not collector.handle(decl_a)  # skipped
        assert not collector.handle(decl_b)  # checked
        assert runner.n_seen == 2 and runner.n_checked == 1
        # Now simulate `--check-deps` drain with filter cleared: A is checked,
        # and `n_seen` must remain 2 rather than incrementing to 3.
        runner.clear_filters()
        assert not collector.handle(decl_a)
        assert runner.n_seen == 2 and runner.n_checked == 2
        # Duplicate call on A is a no-op.
        assert not collector.handle(decl_a)
        assert runner.n_seen == 2 and runner.n_checked == 2

    def test_check_multi_file_max_fail_stops_before_remaining_files(self, tmpdir):
        bad1 = tmpdir.join("bad1.ndjson")
        bad1.write(exporter.to_str([
            Name.simple("Bad1").definition(type=PROP, value=TYPE, hint=HINT_OPAQUE),
            Name.simple("Ok1").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ]))
        bad2 = tmpdir.join("bad2.ndjson")
        bad2.write(exporter.to_str([
            Name.simple("Bad2").definition(type=PROP, value=TYPE, hint=HINT_OPAQUE),
            Name.simple("Ok2").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ]))
        good3 = tmpdir.join("good3.ndjson")
        good3.write(exporter.to_str([
            Name.simple("Ok3").definition(type=TYPE, value=PROP, hint=HINT_OPAQUE),
        ]))

        for jobs in ["1", "4"]:
            # --max-fail 1 stops after file 1 without parsing or checking file 2/3.
            out, err = run(
                rpylean_cli,
                [
                    "rpylean", "check", "--color=no", "-j", jobs,
                    "--max-fail", "1", "--print=name",
                    str(bad1), str(bad2), str(good3),
                ],
                exit=1,
            )
            assert "Bad1 ... FAIL" in out
            assert "Bad2" not in out and "Bad2" not in err
            assert "Ok2" not in out and "Ok3" not in out

            # --max-fail 2 consumes 1 failure from file 1 + 1 from file 2, then skips file 3.
            out2, _err2 = run(
                rpylean_cli,
                [
                    "rpylean", "check", "--color=no", "-j", jobs,
                    "--max-fail", "2", "--print=name",
                    str(bad1), str(bad2), str(good3),
                ],
                exit=1,
            )
            assert "Bad1 ... FAIL" in out2
            assert "Bad2 ... FAIL" in out2
            assert "Ok3" not in out2

        # Without --max-fail, all files are checked.
        out_all, _ = run(
            rpylean_cli,
            [
                "rpylean", "check", "--color=no", "-j", "1", "--print=name",
                str(bad1), str(bad2), str(good3),
            ],
            exit=1,
        )
        assert "Bad1 ... FAIL" in out_all
        assert "Bad2 ... FAIL" in out_all
        assert "Ok3 ... OK" in out_all

    def test_ffi_repl_closes_env_in_module_and_file_modes(self, monkeypatch):
        from rpylean._runner import _ffi as runner_ffi
        import rpylean._cli_ffi as cli_ffi_mod

        # 1. Module mode: `ffi_repl` must close the env returned by `_ffi_repl_modules`.
        mod_env = Environment()
        mod_env.ensure_dag()
        assert mod_env.dag is not None
        monkeypatch.setattr(cli_ffi_mod, "_ffi_repl_modules", lambda prefix, targets: mod_env)
        out, _err = run(
            rpylean_cli,
            ["rpylean", "ffi", "--prefix", "/fake", "repl", "-m", "--command", "help", "Init"],
            exit=0,
        )
        assert mod_env.dag is None
        assert "help:" in out

        # Module mode still closes `env` even when `_run_repl` raises.
        mod_env2 = Environment()
        mod_env2.ensure_dag()
        monkeypatch.setattr(cli_ffi_mod, "_ffi_repl_modules", lambda prefix, targets: mod_env2)

        def boom_repl(env, args, stdin, stdout, stderr):
            raise RuntimeError("boom")

        monkeypatch.setattr(cli_ffi_mod, "_run_repl", boom_repl)
        try:
            run(
                rpylean_cli,
                ["rpylean", "ffi", "--prefix", "/fake", "repl", "-m", "--command", "help", "Init"],
                exit=0,
            )
        except RuntimeError:
            pass
        else:
            assert False, "expected RuntimeError"
        assert mod_env2.dag is None

        # 2. File mode: `_ffi_repl_file` closes `env` and releases `env_obj`.
        released = []
        captured_envs = []

        class FakeFFI(object):
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def elaborate_source(self, source, file_name, module_name):
                return object()

            def each_local_constant(self, env_obj, collector):
                return False

            def release(self, env_obj):
                released.append(env_obj)

        monkeypatch.setattr(runner_ffi.FFI, "from_prefix", staticmethod(lambda p: FakeFFI()))

        def ok_repl(env, args, stdin, stdout, stderr):
            assert env.dag is not None
            captured_envs.append(env)
            return 0

        rc = runner_ffi._ffi_repl_file(
            "/fake", "def x := 1", "x.lean", "x", ok_repl, None, None, None, None,
        )
        assert rc == 0
        assert len(captured_envs) == 1
        assert captured_envs[0].dag is None
        assert len(released) == 1

        # Also verify file-mode cleanup on exception.
        captured_envs[:] = []
        released[:] = []

        def fail_repl(env, args, stdin, stdout, stderr):
            assert env.dag is not None
            captured_envs.append(env)
            raise RuntimeError("repl error")

        try:
            runner_ffi._ffi_repl_file(
                "/fake", "def x := 1", "x.lean", "x", fail_repl, None, None, None, None,
            )
        except RuntimeError:
            pass
        else:
            assert False, "expected RuntimeError"
        assert len(captured_envs) == 1
        assert captured_envs[0].dag is None
        assert len(released) == 1

        # 3. Module-mode loader `_ffi_repl_modules` closes `env` if `each_constant` raises.
        mod_released = []
        mod_envs = []

        class FailingModuleFFI(object):
            def __enter__(self):
                return self

            def __exit__(self, *args):
                return False

            def import_modules(self, targets):
                return object()

            def each_constant(self, env_obj, collector):
                mod_envs.append(collector.env)
                assert collector.env.dag is not None
                raise RuntimeError("import walk boom")

            def release(self, env_obj):
                mod_released.append(env_obj)

        monkeypatch.setattr(
            runner_ffi.FFI, "from_prefix", staticmethod(lambda p: FailingModuleFFI()),
        )
        try:
            runner_ffi._ffi_repl_modules("/fake", ["Init"])
        except RuntimeError:
            pass
        else:
            assert False, "expected RuntimeError"
        assert len(mod_envs) == 1
        assert mod_envs[0].dag is None
        assert len(mod_released) == 1

    def test_ffi_check_env_obeys_runner_finish_and_abort_lifecycle(self):
        from rpylean._runner import _ffi as runner_ffi
        from rpylean._runner._batch import CheckRun, StreamingRunner

        events = []

        class RecordingRunner(StreamingRunner):
            def finish(self):
                events.append("finish")
                return False

            def abort(self):
                events.append("abort")

        class StubCheckRun(CheckRun):
            def start(self, abort_at):
                env = Environment()
                runner = RecordingRunner(
                    env=env, stdoutw=self.stdoutw, stderrw=self.stderrw,
                    printer=None, slow_secs=-1.0, filter_match=None,
                    filter_names=None, abort_at=abort_at, break_at=None,
                )
                self.last_env = env
                return env, runner, None

        class FakeFFI(object):
            def __init__(self, should_fail=False):
                self.should_fail = should_fail
                self.released = []

            def each_constant(self, env_obj, collector):
                if self.should_fail:
                    raise RuntimeError("walk boom")
                return False

            def release(self, env_obj):
                self.released.append(env_obj)

        outw, errw = BufferTokenWriter(), BufferTokenWriter()
        stub_run = StubCheckRun(
            outw, errw, 0, 0.0, 0, None, None, -1.0, None, None, None, False, False, 1, 0,
        )

        # Normal completion calls finish() and not abort().
        ffi_ok = FakeFFI(should_fail=False)
        token_ok = object()
        failures = runner_ffi._run_ffi_check_env(
            ffi_ok, token_ok, stub_run, 0, False, False, BytesIO(),
        )
        assert failures == 0
        assert events == ["finish"]
        assert ffi_ok.released == [token_ok]
        assert stub_run.last_env.dag is None

        # Unexpected exception calls abort() and still releases env_obj + closes env.
        events[:] = []
        ffi_err = FakeFFI(should_fail=True)
        token_err = object()
        try:
            runner_ffi._run_ffi_check_env(
                ffi_err, token_err, stub_run, 0, False, False, BytesIO(),
            )
        except RuntimeError:
            pass
        else:
            assert False, "expected RuntimeError"
        assert events == ["abort"]
        assert ffi_err.released == [token_err]
        assert stub_run.last_env.dag is None

    def test_ffi_mpz_divide_and_conquer_and_ctor_get_uint32(self):
        from rpython.rlib.rarithmetic import r_uint
        from rpython.rtyper.lltypesystem import lltype, rffi

        from rpylean._objects._lean_abi import (
            limbs_to_bigint as _mpz_limbs_to_bigint,
        )
        from rpylean._rlib import rraw
        from rpylean.ffi._lltypes import OBJ_HDR_SIZE, Object, ctor_get_uint32

        # 1. Divide-and-conquer GMP limb assembly across 1..10 limbs (64-bit ABI).
        if rraw.IS_64BIT:
            cases = [
                [0],
                [42],
                [1 << 32],
                [(1 << 64) - 1],
                [0, 1],  # 2^64 (UInt64.size)
                [0x123456789ABCDEF0, 0xFEDCBA9876543210, 0x0000000100000002],
                [i * 0x0102030405060708 + 1 for i in range(10)],
            ]
            for limb_vals in cases:
                n = len(limb_vals)
                expected = 0
                for idx in range(n - 1, -1, -1):
                    expected = (expected << 64) + limb_vals[idx]
                arr = lltype.malloc(rffi.ULONGP.TO, n, flavor='raw')
                try:
                    for idx, val in enumerate(limb_vals):
                        arr[idx] = rffi.cast(rffi.ULONG, r_uint(val))
                    got = _mpz_limbs_to_bigint(arr, 0, n)
                    assert got.str() == str(expected)
                finally:
                    lltype.free(arr, flavor='raw')

        # 2. ctor_get_uint32 via unaligned load_u32.
        if rraw.IS_64BIT and rraw.IS_LITTLE_ENDIAN:
            raw = lltype.malloc(rffi.CCHARP.TO, OBJ_HDR_SIZE + 16, flavor='raw')
            try:
                for offset, expected in ((0, 0x12345678), (1, 0x80000001), (4, 0xDEADBEEF)):
                    packed = rraw.pack_u32_le(expected)
                    rraw.copy_str_to_raw_buf(raw, OBJ_HDR_SIZE + offset, packed)
                    obj = rffi.cast(Object, raw)
                    assert ctor_get_uint32(obj, 0, offset) == expected
            finally:
                lltype.free(raw, flavor='raw')

        # 3. Lean 4.38 LeanScalarArray (tag 248) sarray_bytes & read_nat validation.
        if rraw.IS_64BIT and rraw.IS_LITTLE_ENDIAN:
            import pytest

            from rpylean.ffi._lltypes import ARRAY_HDR_SIZE, FFIError, sarray_bytes
            from rpylean.ffi._runtime import read_nat

            def _make_sarray(tag, other, payload):
                buf = lltype.malloc(
                    rffi.CCHARP.TO, ARRAY_HDR_SIZE + max(len(payload), 1), flavor='raw',
                )
                rraw.copy_str_to_raw_buf(buf, 0, "\x00" * 6 + chr(other) + chr(tag))
                sz = rraw.pack_u32_le(len(payload)) + rraw.pack_u32_le(0)
                rraw.copy_str_to_raw_buf(buf, OBJ_HDR_SIZE, sz + sz)
                if payload:
                    rraw.copy_str_to_raw_buf(buf, ARRAY_HDR_SIZE, payload)
                return buf

            # Valid elem_size=1, both unmarked (0x01) and linearity-marked (0x81).
            for other in (0x01, 0x81):
                buf = _make_sarray(248, other, "\x00\x00\x00\x00\x00\x00\x00\x00\x01")
                try:
                    obj = rffi.cast(Object, buf)
                    assert sarray_bytes(obj) == "\x00" * 8 + "\x01"
                    assert read_nat(obj).str() == str(1 << 64)
                finally:
                    lltype.free(buf, flavor='raw')

            # Reject scalar, wrong tag, and elem_size != 1.
            with pytest.raises(FFIError):
                sarray_bytes(rffi.cast(Object, 1))
            for bad_tag, bad_other in ((249, 1), (248, 8), (248, 0)):
                buf = _make_sarray(bad_tag, bad_other, "\x01\x02")
                try:
                    with pytest.raises(FFIError):
                        sarray_bytes(rffi.cast(Object, buf))
                finally:
                    lltype.free(buf, flavor='raw')


class TestPrinter(object):
    decl = Name.simple("Foo").axiom(type=TYPE)
    env = Environment.having([decl])

    def _run(self, mode, formatter=FORMAT_PLAIN, result=None):
        writer = BufferTokenWriter(formatter)
        printer = Printer.from_str(mode, writer)
        printer.before(self.env, self.decl)
        printer.after(self.env, self.decl, result or CheckResult())
        return writer.getvalue()

    def test_name_color(self):
        assert "\033[" in self._run("name", FORMAT_COLOR)

    def test_name_plain(self):
        assert self._run("name") == "Foo ... OK\n"

    def test_name_fail(self):
        # truthy non-None; printer only branches on `is None`
        assert self._run("name", result=CheckResult(error=object())) == "Foo ... FAIL\n"

    def test_dots_plain_distinct_glyphs(self):
        # All 5 heat levels must use distinct ASCII glyphs so --color=no
        # still conveys magnitude.
        glyphs = {glyph for _token, glyph in _HEAT_LEVELS}
        assert len(glyphs) == len(_HEAT_LEVELS)

    def test_dots_all_heat_levels_distinguishable(self):
        # End-to-end: one elapsed value per bucket goes in, 5 distinct
        # plain-text glyphs come out. Catches regressions where someone
        # accidentally collapses two heat levels in `_HEAT_LEVELS` or
        # `_heat_level`.
        per_bucket = [0.0005, 0.005, 0.05, 0.5, 5.0]
        outs = [
            self._run("dots", result=CheckResult(elapsed=secs))
            for secs in per_bucket
        ]
        assert len(set(outs)) == 5

    def test_dots_plain(self):
        assert self._run("dots") == "."

    def test_dots_color_hot(self):
        out = self._run("dots", FORMAT_COLOR, result=CheckResult(elapsed=5.0))
        assert "\033[" in out and "#" in out

    def test_timing(self):
        out = self._run("timing", result=CheckResult(elapsed=0.5))
        assert out.startswith("Foo ... ") and "0.5" in out and out.endswith("s\n")

    def test_jsonl(self):
        out = self._run("jsonl", result=CheckResult(elapsed=0.5))
        # Only `after` writes; `before` is a no-op, so output is exactly one line.
        # `ok` is positioned right after `name` so previews / `head -c` snippets
        # show success status first.
        assert out.startswith('{"name":"Foo","ok":true,')
        assert '"elapsed":0.5' in out
        assert '"heartbeats"' not in out
        assert out.endswith("}\n")

    def test_jsonl_failure_status_before_metrics(self):
        # `ok` and `error` are status fields and belong adjacent at the
        # top of each record so a parser can short-circuit on failure.
        class FakeError(object):
            def tokens(self):
                from rpylean._display._tokens import PLAIN
                return [PLAIN.emit("oops")]

        out = self._run("jsonl", result=CheckResult(error=FakeError()))
        assert out.startswith('{"name":"Foo","ok":false,"error":"oops",')

    def test_jsonl_failure_includes_error(self):
        class FakeError(object):
            def tokens(self):
                from rpylean._display._tokens import PLAIN
                return [PLAIN.emit("boom\nline2")]

        out = self._run("jsonl", result=CheckResult(error=FakeError()))
        # `\n` in the error must be JSON-escaped (`\\n`), not raw, so the line stays parseable.
        assert '"ok":false' in out
        assert '"error":"boom\\nline2"' in out

    def test_decls_plain(self):
        out = self._run("all")
        # Full declaration prints in `before`; `after` is a no-op.
        assert "Foo" in out and out.endswith("\n")

    def test_unknown(self):
        try:
            Printer.from_str("nope", BufferTokenWriter())
        except UsageError as err:
            assert "nope" in err.message
        else:
            assert False, "expected UsageError"

    def test_none(self):
        assert Printer.from_str(None, BufferTokenWriter()) is None
        assert Printer.from_str("none", BufferTokenWriter()) is None


class TestHeatLevel(object):
    def test_buckets(self):
        assert _heat_level(0.0005) == 0
        assert _heat_level(0.005) == 1
        assert _heat_level(0.05) == 2
        assert _heat_level(0.5) == 3
        assert _heat_level(5.0) == 4

    def test_boundaries_are_strict_less(self):
        # `< 0.001` so exactly 0.001 falls into the next bucket; lets us
        # change boundaries later without subtle off-by-one regressions.
        assert _heat_level(0.0009) == 0
        assert _heat_level(0.001) == 1
        assert _heat_level(0.009) == 1
        assert _heat_level(0.01) == 2
        assert _heat_level(0.09) == 2
        assert _heat_level(0.1) == 3
        assert _heat_level(0.9) == 3
        assert _heat_level(1.0) == 4


class TestParseSeconds(object):
    def test_none(self):
        assert _parse_seconds(None) == 0.0

    def test_bare_number_is_seconds(self):
        assert _parse_seconds("100") == 100.0

    def test_seconds_suffix(self):
        assert _parse_seconds("3s") == 3.0

    def test_milliseconds(self):
        assert _parse_seconds("500ms") == 0.5

    def test_minutes(self):
        assert _parse_seconds("2m") == 120.0

    def test_zero(self):
        assert _parse_seconds("0") == 0.0
        assert _parse_seconds("0s") == 0.0

    def test_invalid(self):
        try:
            _parse_seconds("nope")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError"

    def test_invalid_unit_value(self):
        try:
            _parse_seconds("xms")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError"

    def test_negative(self):
        try:
            _parse_seconds("-1")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError"


class TestParseBytes(object):
    def test_none(self):
        assert _parse_bytes(None) == 0

    def test_bare_number_is_bytes(self):
        assert _parse_bytes("4096") == 4096

    def test_kilobytes(self):
        assert _parse_bytes("4K") == 4096
        assert _parse_bytes("4KB") == 4096

    def test_megabytes(self):
        assert _parse_bytes("2M") == 2 * 1024 * 1024
        assert _parse_bytes("2MB") == 2 * 1024 * 1024

    def test_gigabytes(self):
        assert _parse_bytes("8G") == 8 * 1024 * 1024 * 1024
        assert _parse_bytes("8GB") == 8 * 1024 * 1024 * 1024

    def test_invalid(self):
        try:
            _parse_bytes("nope")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError"

    def test_negative(self):
        try:
            _parse_bytes("-1")
        except UsageError as err:
            assert "Invalid threshold" in err.message
        else:
            assert False, "expected UsageError"


class TestFFICollector(object):
    def test_already_registered_decl_is_checked_not_reregistered(self):
        """
        The walk reaching a constant the resolver already demand-loaded
        must not raise `AlreadyDeclared`, and must check the registered
        instance — the one other declarations resolved against.
        """
        from rpylean.cli import _FFICollector
        from rpylean.parser import DeclarationHook

        class Record(DeclarationHook):
            seen = ()

            def should_skip(self, decl):
                return False

            def on_declaration(self, decl):
                self.seen += (decl,)
                return False

        A = Name.simple("A")
        env = Environment()
        registered = A.axiom(type=TYPE)
        env.register_declaration(registered, ordered=False)

        hook = Record()
        aborted = _FFICollector(env, hook).handle(A.axiom(type=TYPE))

        assert not aborted
        assert hook.seen == (registered,)
        assert env.declarations[A] is registered


class TestShortOptionsAndJobs(object):
    def test_short_option_forms_and_help(self):
        cli = CLI()

        @cli.subcommand(
            ["*ARGS"],
            options=[("jobs", "Worker count.")],
            short_options=[("j", "jobs")],
            help="Test short opts.",
        )
        def work(self, args, stdin, stdout, stderr):
            stdout.write("jobs=%r varargs=%r\n" % (
                args.options["jobs"], args.varargs,
            ))
            return 0

        out, err = run(cli, ["prog", "work", "-j", "4", "a.ndjson"])
        assert out == "jobs='4' varargs=['a.ndjson']\n" and err == ""
        out, err = run(cli, ["prog", "work", "-j4", "a.ndjson"])
        assert out == "jobs='4' varargs=['a.ndjson']\n" and err == ""
        out, err = run(cli, ["prog", "work", "-j=4", "-"])
        assert out == "jobs='4' varargs=['-']\n" and err == ""
        _, err = run(cli, ["prog", "work", "-j"], exit=1)
        assert "Option -j requires an argument" in err
        _, err = run(cli, ["prog", "work", "-z", "x"], exit=1)
        assert "Unknown option: -z" in err
        _, err = run(cli, ["prog", "work", "--help"], exit=0)
        assert "-j, --jobs:" in err

    def test_parse_jobs_values(self):
        from rpylean._rlib.rposix import cpu_count
        from rpylean._runner._parallel import parse_jobs, parse_jobs_spec

        assert parse_jobs(None) == cpu_count()
        assert parse_jobs("1") == 1
        assert parse_jobs("4") == 4
        assert parse_jobs("auto") == cpu_count()
        assert parse_jobs("0") == cpu_count()
        for bad in ["-1", "nope", "", "99999999999999999999999999999"]:
            try:
                parse_jobs(bad)
            except UsageError as err:
                assert "Invalid --jobs" in err.message
            else:
                assert False, "expected UsageError for %r" % (bad,)

        assert parse_jobs_spec("00") == (cpu_count(), True)
        assert parse_jobs_spec("+0") == (cpu_count(), True)
        assert parse_jobs_spec("2") == (2, False)

    def test_missing_option_arg_before_short_option(self):
        cli = CLI()

        @cli.subcommand(
            ["*ARGS"],
            options=[("jobs", "Worker count."), ("print", "Print mode.")],
            short_options=[("j", "jobs")],
            help="Test missing arg.",
        )
        def work(self, args, stdin, stdout, stderr):
            return 0

        _, err = run(cli, ["prog", "work", "--print", "-j", "2"], exit=1)
        assert "Option --print requires an argument" in err

    def test_print_none_parallel_no_output_buffer(self, tmpdir):
        path = self._write_multi_export(tmpdir)
        out, err = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", "--print", "none", path],
        )
        assert out == ""
        assert "8/8 decls checked" in err
        runner = DeclChunkRunner(
            Environment.EMPTY, [], FORMAT_PLAIN, FORMAT_PLAIN, "none", -1.0,
        )
        assert runner.print_mode is None

    def test_parallel_child_base_exception_exits_nonzero(self):
        from rpylean._runner._parallel import (
            ChunkRunner,
            finish_parallel_batch,
            start_parallel_batch,
        )

        class _RaiseKeyboardInterrupt(ChunkRunner):
            def run_chunk(self, start, end, sink):
                if os.getpid() != parent_pid:
                    raise KeyboardInterrupt()
                for _ in range(start, end):
                    sink.record_checked()

        parent_pid = os.getpid()
        batch = [Name.simple("K%d" % i).axiom(type=PROP) for i in range(6)]
        import time

        inflight = start_parallel_batch(batch, 2, _RaiseKeyboardInterrupt())
        # Give the forked worker time to claim a chunk before parent drains.
        time.sleep(0.05)
        res = finish_parallel_batch(inflight)
        assert res.worker_errors is not None
        assert any("exited with code 2" in m for m in res.worker_errors)

    def test_break_at_falls_back_on_default_jobs_and_rejects_explicit_parallel(self, tmpdir):
        export = tmpdir.join("ok.ndjson")
        export.write(exporter.to_str([]))
        # Without explicit -j, --break-at falls back to single-process checking.
        out, err = run(
            rpylean_cli,
            ["rpylean", "check", "--break-at", "Foo", str(export)],
            exit=0,
        )
        assert out == ""
        assert "0/0 decls checked" in err
        # Explicit -j > 1 with --break-at is still rejected.
        _, err = run(
            rpylean_cli,
            ["rpylean", "check", "-j", "2", "--break-at", "Foo", str(export)],
            exit=1,
        )
        assert "--break-at cannot be combined with --jobs > 1" in err

    def test_auto_default_skips_fork_for_tiny_batches(self, tmpdir):
        from rpylean._runner._parallel import (
            finish_parallel_batch,
            start_parallel_batch,
        )

        path = self._write_multi_export(tmpdir)
        # Default (no -j) runs cleanly on tiny exports (< MIN_FORK_DECLS) without forking.
        out_def, err_def = run(rpylean_cli, ["rpylean", "check", "--color=no", path])
        out1, err1 = run(rpylean_cli, ["rpylean", "check", "--color=no", "-j", "1", path])
        assert out_def == out1 == ""
        assert "8/8 decls checked" in err_def
        assert "8/8 decls checked" in err1
        # Verify start_parallel_batch skips fork below MIN_FORK_DECLS even for non-empty batches.
        tiny = [
            Name.simple("A").axiom(type=PROP),
            Name.simple("B").axiom(type=PROP),
        ]
        env = Environment.having(tiny)
        runner = DeclChunkRunner(env, tiny, FORMAT_PLAIN, FORMAT_PLAIN, None, -1.0)
        inflight = start_parallel_batch(tiny, 4, runner, min_fork_decls=MIN_FORK_DECLS)
        assert inflight.work_r == -1
        res = finish_parallel_batch(inflight)
        assert res.total_checked == 2
        assert res.errors is None

    def _write_multi_export(self, tmpdir, bad_indices=()):
        """Build an export with 8 declarations (theorems + defs); indices in
        ``bad_indices`` have ill-typed values."""
        p_fv = Name.simple("p").binder(type=PROP).fvar()
        h_fv = Name.simple("h").binder(type=p_fv).fvar()
        id_prop_ty = forall(p_fv)(arrow(p_fv, p_fv))
        id_prop_val = fun(p_fv, h_fv)(h_fv)
        decls = []
        for i in range(1, 9):
            name = Name.simple("D%d" % i)
            if i % 2 == 0:
                decls.append(name.theorem(
                    type=id_prop_ty,
                    value=PROP if i in bad_indices else id_prop_val,
                ))
            else:
                decls.append(name.definition(
                    type=PROP if i in bad_indices else TYPE,
                    value=PROP,
                    hint=HINT_OPAQUE,
                ))
        export = tmpdir.join("multi.ndjson")
        export.write(exporter.to_str(decls))
        return str(export)

    def test_parallel_check_passing_matches_sequential(self, tmpdir):
        path = self._write_multi_export(tmpdir)
        out1, err1 = run(rpylean_cli, ["rpylean", "check", "--color=no", "-j", "1", path])
        out4, err4 = run(
            rpylean_cli, ["rpylean", "check", "--color=no", "-j", "4", path],
        )
        assert out1 == out4 == ""
        assert "8/8 decls checked" in err1
        assert "8/8 decls checked" in err4

    def test_parallel_check_errors_deterministic_and_max_fail(self, tmpdir):
        path = self._write_multi_export(tmpdir, bad_indices=(2, 5, 7))
        _, err1 = run(
            rpylean_cli, ["rpylean", "check", "--color=no", "-j", "1", path], exit=1,
        )
        _, err4 = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", path],
            exit=1,
        )
        # Strip the trailing timing line ("checked in ...s") for exact compare.
        lines1 = [l for l in err1.splitlines() if not l.startswith("checked in ")]
        lines4 = [l for l in err4.splitlines() if not l.startswith("checked in ")]
        assert lines1 == lines4
        assert err4.index("D2") < err4.index("D5") < err4.index("D7")

        # --max-fail 1 must report ONLY the first failing decl (D2).
        _, err_mf = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", "--max-fail", "1", path],
            exit=1,
        )
        assert "D2" in err_mf
        assert "D5" not in err_mf
        assert "D7" not in err_mf

    def test_parallel_print_and_filter_match_sequential(self, tmpdir):
        path = self._write_multi_export(tmpdir, bad_indices=(4,))
        out1, _ = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "1", "--print", "name", path],
            exit=1,
        )
        out4, _ = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", "--print", "name", path],
            exit=1,
        )
        assert out1 == out4

        out_f, err_f = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", "--filter", "D1,D3,D6", path],
            exit=0,
        )
        assert out_f == ""
        assert "3/8 decls checked" in err_f

    def test_printer_needs_binder_names(self):
        from rpylean.display import Printer

        for mode in ("all", "decls", "declarations"):
            assert Printer.needs_binder_names(mode) is True
        for mode in (None, "none", "name", "names", "dots", "timing", "jsonl"):
            assert Printer.needs_binder_names(mode) is False

    def test_parallel_rejects_forward_reference_within_batch(self, tmpdir):
        # D1 references D2 which is declared AFTER D1 in the same batch.
        # Parallel batching must still reject D1 identically to -j 1.
        export = tmpdir.join("fwd.ndjson")
        export.write(
            '{"meta":{"format":{"version":"3.2.0"}}}\n'
            '{"il":1,"succ":0}\n'
            '{"in":1,"str":{"pre":0,"str":"D1"}}\n'
            '{"in":2,"str":{"pre":0,"str":"D2"}}\n'
            '{"ie":0,"sort":1}\n'
            '{"ie":1,"sort":0}\n'
            '{"ie":2,"const":{"name":2,"us":[]}}\n'
            '{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":2}}\n'
            '{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":0,"value":1}}\n'
        )
        _, err1 = run(rpylean_cli, ["rpylean", "check", "--color=no", "-j", "1", str(export)], exit=1)
        _, err4 = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", str(export)],
            exit=1,
        )
        # Both -j 1 (UnknownDeclaration) and -j 4 (NotYetDeclared) reject D1.
        assert "D1" in err1 and "D2" in err1
        assert "D1" in err4 and "D2" in err4
        assert "2/2 decls checked" in err1 and "2/2 decls checked" in err4

    def test_parallel_inductive_block_and_multi_batch_drop(self, tmpdir):
        # Valid inductive `Unit` + 4 theorems checked with tiny batch_size=2
        # to exercise multiple fork waves and proof dropping.
        from rpython.rlib.streamio import open_file_as_stream

        from rpylean.objects import Theorem
        from rpylean.parser import EnvironmentBuilder, validate_export_metadata

        U = Name.simple("U")
        u_mk = U.child("mk").constructor(type=U.const())
        u_ind = U.structure(type=TYPE, constructor=u_mk)
        p_fv = Name.simple("p").binder(type=PROP).fvar()
        h_fv = Name.simple("h").binder(type=p_fv).fvar()
        thm_ty = forall(p_fv)(arrow(p_fv, p_fv))
        thm_val = fun(p_fv, h_fv)(h_fv)
        src = Environment.having([u_ind] + [
            Name.simple("T%d" % i).theorem(type=thm_ty, value=thm_val)
            for i in range(1, 5)
        ])
        src.add_recursors(u_ind)

        export = tmpdir.join("ind.ndjson")
        export.write(src.to_export_str())
        env = Environment()
        stdoutw, stderrw = BufferTokenWriter(), BufferTokenWriter()
        runner = ParallelRunner(
            env=env,
            stdoutw=stdoutw,
            stderrw=stderrw,
            slow_secs=-1.0,
            filter_match=None,
            filter_names=None,
            abort_at=0,
            jobs=2,
            print_mode=None,
            batch_size=2,
        )
        stream = open_file_as_stream(str(export), "r", 0)
        try:
            validate_export_metadata(stream)
            EnvironmentBuilder(env=env).consume(stream, hook=runner)
            runner.finish()
        finally:
            stream.close()
        assert runner.failures == 0, stderrw.getvalue()
        assert runner.n_checked == 7
        for tname in ["T1", "T2", "T3", "T4"]:
            wk = env.declarations[Name.simple(tname)].kind
            assert isinstance(wk, Theorem)
            assert wk.value is None

    def test_parallel_flushes_buffered_decls_before_export_error(self, tmpdir):
        # D1 fails type-checking; D2 duplicates D1 (ExportError during parse).
        # With --jobs 4, D1 must still be checked before reporting ExportError.
        export = tmpdir.join("dup.ndjson")
        export.write(
            '{"meta":{"format":{"version":"3.2.0"}}}\n'
            '{"il":1,"succ":0}\n'
            '{"in":1,"str":{"pre":0,"str":"D1"}}\n'
            '{"ie":0,"sort":0}\n'
            '{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}\n'
            '{"def":{"all":[1],"hints":"opaque","levelParams":[],"name":1,"safety":"safe","type":0,"value":0}}\n'
        )
        _, err1 = run(rpylean_cli, ["rpylean", "check", "--color=no", "-j", "1", str(export)], exit=1)
        _, err4 = run(
            rpylean_cli, ["rpylean", "check", "--color=no", "-j", "4", str(export)], exit=1,
        )
        assert "already declared" in err1 and "already declared" in err4
        lines1 = [l for l in err1.splitlines() if not l.startswith("checked in ")]
        lines4 = [l for l in err4.splitlines() if not l.startswith("checked in ")]
        assert lines1 == lines4

        # With --max-fail 1, D1 hits max-fail so AlreadyDeclared is suppressed.
        _, err_mf1 = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "1", "--max-fail", "1", str(export)],
            exit=1,
        )
        _, err_mf4 = run(
            rpylean_cli,
            ["rpylean", "check", "--color=no", "-j", "4", "--max-fail", "1", str(export)],
            exit=1,
        )
        assert "already declared" not in err_mf1
        assert "already declared" not in err_mf4
