"""
CLI for rpylean.
"""

from __future__ import print_function

from time import time
import errno
import os

from rpython.rlib.objectmodel import we_are_translated
from rpython.rlib.rarithmetic import ovfcheck
from rpython.rlib.rdynload import DLOpenError
from rpython.rlib.streamio import fdopen_as_stream, open_file_as_stream

from rpylean import __version__ as _VERSION, display, parser
from rpylean._rlib import rgcstats, rsignal
from rpylean._rlib.rcli import CLI, UsageError
from rpylean._rlib.rterminal import terminal_width
from rpylean._runner import _parallel
from rpylean._runner._batch import MIN_FORK_DECLS, CheckRun
from rpylean._runner._ffi import (  # noqa: F401
    _FFICollector,
    _FFILoader,
    _FFIResolver,
    _ffi_check_files,
    _ffi_check_modules,
    _ffi_export_load,
    _ffi_repl_modules,
)
from rpylean.display import Printer, decl_tokens, writer_from_arg
from rpylean.environment import Environment, using_resolver
from rpylean.exceptions import ExportError
from rpylean.exporter import Exporter
from rpylean.ffi import (
    FFI,
    FFIError,
    detect_prefix,
    module_name_from_path as _module_name_from_path,
)
from rpylean.objects import Name, name_dict
from rpylean.parser import EnvironmentBuilder, from_export


cli = CLI(
    tagline="A type checker for the Lean theorem prover.",
    default="check",
    executable="rpylean",
    version=_VERSION,
)
COLOR = (
    "color",
    "colorize output (yes|no|auto, default: auto)",
)
WIDTH = (
    "width",
    "wrap pretty-printed output at this many columns "
    "(default: the terminal width, or %d when not a terminal)"
    % (display.DEFAULT_WIDTH,),
)


def apply_width(width_arg, stdout):
    """
    Configure the pretty-printer's line width from ``--width``.

    An explicit ``--width`` wins; otherwise we use the terminal width when
    ``stdout`` is a terminal, falling back to the default width (which keeps
    piped/redirected output stable and reproducible).
    """
    if width_arg:
        try:
            width = int(width_arg)
        except (ValueError, OverflowError):
            raise UsageError("Invalid --width: %s" % (width_arg,))
        if width <= 0:
            raise UsageError("Invalid --width: %s" % (width_arg,))
        display.set_render_width(width)
        return
    if stdout.isatty():
        width = terminal_width(stdout.fileno())
        if width > 0:
            display.set_render_width(width)
            return
    display.set_render_width(display.DEFAULT_WIDTH)


def _pos_int(orig, n):
    try:
        value = int(n)
    except (ValueError, OverflowError):
        raise UsageError("Invalid threshold: %s" % (orig,))
    if value < 0:
        raise UsageError("Invalid threshold: %s" % (orig,))
    return value


def _parse_seconds(s):
    """Parse a wall-clock duration into seconds. Returns 0.0 for ``None``."""
    if s is None:
        return 0.0
    length = len(s)
    if s.endswith("ms"):
        end = length - 2
        assert end >= 0
        return _pos_int(s, s[:end]) * 0.001
    if s.endswith("s"):
        end = length - 1
        assert end >= 0
        return float(_pos_int(s, s[:end]))
    if s.endswith("m"):
        end = length - 1
        assert end >= 0
        return _pos_int(s, s[:end]) * 60.0
    return float(_pos_int(s, s))


def _parse_bytes(s):
    """Parse a memory size into bytes. Returns 0 for ``None``."""
    if s is None:
        return 0
    scaled = s
    if scaled.endswith("B"):
        end = len(scaled) - 1
        assert end >= 0
        scaled = scaled[:end]
    multiplier = 1
    if scaled.endswith("K"):
        multiplier = 1024
    elif scaled.endswith("M"):
        multiplier = 1024 * 1024
    elif scaled.endswith("G"):
        multiplier = 1024 * 1024 * 1024
    if multiplier > 1:
        end = len(scaled) - 1
        assert end >= 0
        scaled = scaled[:end]
    base = _pos_int(s, scaled)
    try:
        return ovfcheck(base * multiplier)
    except OverflowError:
        raise UsageError("Invalid threshold: %s" % (s,))


def _make_check_run(args, stdoutw, stderrw):
    """Parse CLI check options into a `CheckRun`."""
    raw_max_fail = args.options["max-fail"]
    max_fail = (
        _pos_int(raw_max_fail, raw_max_fail)
        if raw_max_fail is not None else 0
    )
    max_wall_time = _parse_seconds(args.options["max-wall-time-per-decl"])
    max_memory = _parse_bytes(args.options["max-memory-per-decl"])
    raw_print = args.options["print"]
    printer = Printer.from_str(raw_print, stdoutw)
    print_mode = None if printer is None else raw_print
    slower_than = args.options["slower-than"]
    slow_secs = _parse_seconds(slower_than) if slower_than is not None else -1.0

    filter_match = args.options["filter-match"]
    filter_names = None
    if filter_match is None and args.options["filter"] is not None:
        filter_names = name_dict()
        for each in args.options["filter"].split(","):
            filter_names[Name.from_str(each)] = True

    break_at = args.options["break-at"]
    if break_at is not None and we_are_translated():
        raise UsageError(
            "--break-at requires running rpylean untranslated "
            "(`pypy -m rpylean check ...`); pdb is unavailable in the "
            "translated binary."
        )

    trace = args.options["trace"]
    stats = args.options["stats"]
    if "jobs" in args.options:
        raw_jobs = args.options["jobs"]
        if break_at is not None and raw_jobs is None:
            jobs = 1
            min_fork_decls = 0
        else:
            jobs, is_auto = _parallel.parse_jobs_spec(raw_jobs)
            if jobs > 1 and break_at is not None:
                raise UsageError("--break-at cannot be combined with --jobs > 1")
            min_fork_decls = MIN_FORK_DECLS if is_auto else 0
    else:
        jobs = 1
        min_fork_decls = 0

    return CheckRun(
        stdoutw, stderrw,
        max_fail, max_wall_time, max_memory,
        printer, print_mode, slow_secs,
        filter_match, filter_names, break_at, trace, stats,
        jobs, min_fork_decls,
    )


#: The options shared by ``check`` and ``ffi check``, parsed by ``_make_check_run``.
CHECK_OPTIONS = [
    (
        "max-fail",
        "the maximum number of type errors to report before giving up",
    ),
    (
        "filter",
        "only check the given declaration(s), separated by commas",
    ),
    (
        "filter-match",
        "only check declarations whose name contains this substring",
    ),
    (
        "max-wall-time-per-decl",
        (
            "maximum wall-clock seconds per declaration before giving up "
            "(suffixes: s/ms/m, default seconds; sampled every 1024 def_eq calls)"
        ),
    ),
    (
        "max-memory-per-decl",
        (
            "give up on the declaration being checked when the process' "
            "live heap exceeds this size (suffixes: K/M/G, default bytes; "
            "sampled with the wall-time check)"
        ),
    ),
    (
        "print",
        (
            "print something for each declaration (valid values are "
            "name|dots|timing|jsonl|decls|declarations|all|none)"
        ),
    ),
    (
        "slower-than",
        (
            "print each declaration that exceeded this wall-clock duration "
            "to check (suffixes: s/ms/m, default seconds)"
        ),
    ),
    (
        "break-at",
        (
            "drop into pdb before checking each declaration whose name "
            "contains this substring; requires running rpylean "
            "untranslated (`pypy -m rpylean check ...`)"
        ),
    ),
    COLOR,
    WIDTH,
]
CHECK_FLAGS = [
    (
        "trace",
        "enable tracing some def eq and reduction steps",
        "",
        "yes",  # we can't use StreamTracer here, thanks static typing
    ),
    (
        "stats",
        (
            "collect reduction counts (def_eq, whnf, iota, beta, delta, "
            "native nat) and print a summary after the check"
        ),
        "",
        "yes",
    ),
]


def _setup_writers(args, stdout, stderr):
    stdoutw = writer_from_arg(args.options["color"], stdout)
    stderrw = writer_from_arg(args.options["color"], stderr)
    apply_width(args.options["width"], stdout)
    return stdoutw, stderrw


JOBS = (
    "jobs",
    (
        "number of parallel worker processes (positive integer, or 'auto'; "
        "default: auto)"
    ),
)
CHECK_SHORT_OPTIONS = [
    ("j", "jobs"),
]


@cli.subcommand(
    ["*EXPORT_FILES"],
    help="Type check an exported Lean environment.",
    options=CHECK_OPTIONS + [JOBS],
    flags=CHECK_FLAGS,
    short_options=CHECK_SHORT_OPTIONS,
)
def check(self, args, stdin, stdout, stderr):
    if not args.varargs:
        self.usage_error("Expected an EXPORT_FILE")

    stdoutw, stderrw = _setup_writers(args, stdout, stderr)

    # Wire ``kill -INFO <pid>`` (macOS) / ``kill -USR1 <pid>`` (Linux) to
    # print a one-line progress dump from the checker. Cheap — one flag-test
    # per declaration, zero work on the no-signal path.
    rsignal.install_flag()

    run = _make_check_run(args, stdoutw, stderrw)
    failures = 0
    for path in args.varargs:
        start = time()
        # ``abort_at_for`` clamps to >= 1 when ``max_fail > 0``, preserving
        # the quirk that subsequent files still parse and emit a single error
        # each before aborting once ``max_fail`` has been reached.
        abort_at = run.abort_at_for(failures)
        failures += _check_one_file(path, stdin, stderr, run, abort_at)
        elapsed = time() - start
        stderr.write("checked in %fs\n" % (elapsed,))
    return 1 if failures else 0


class _PrescanResources(object):
    """Owns optional prescan/preparse buffers for `_check_one_file` so eager
    and error-path cleanup share a single idempotent lifecycle."""

    def __init__(self):
        self.preparse = None
        self.refcount = None

    def release_preparse(self):
        if self.preparse is not None:
            self.preparse.free()
            self.preparse = None

    def release_refcount(self):
        if self.refcount is not None:
            self.refcount.free()
            self.refcount = None

    def close(self):
        self.release_preparse()
        self.release_refcount()


def _check_one_file(path, stdin, stderr, run, abort_at):
    """
    Stream-check a single export file (NDJSON or `.ltar`), returning the
    number of new failures.

    ``abort_at`` is the failure count at which to stop (0 means unlimited).
    """
    is_ltar = path != "-" and parser.is_ltar_file(path)
    file = None if is_ltar else _open_export(path, stdin)
    res = _PrescanResources()
    try:
        # For seekable NDJSON files, a reference-counting pre-pass lets the
        # real pass reclaim proof terms; non-seekable streams (stdin, pipes,
        # FIFOs) keep the single-pass path without reopening `path`.
        keep_binder_names = Printer.needs_expr_ast(run.print_mode)
        if not is_ltar and path != "-":
            try:
                prescan_jobs = 1 if (run.trace or run.stats) else run.jobs
                if prescan_jobs > 1 and not keep_binder_names and run.max_memory == 0:
                    res.preparse = parser.try_prescan_dag(file, jobs=prescan_jobs)
                if res.preparse is None:
                    res.refcount = parser.try_prescan_refcounts(
                        file, jobs=prescan_jobs,
                    )
            except OSError as err:
                _raise_read_error(path, err)

        env, runner, tracer = run.start(abort_at)
        builder = None
        if not is_ltar:
            builder = EnvironmentBuilder(
                env=env, keep_binder_names=keep_binder_names,
                materialize_decls=False,
            )
            if res.preparse is None and res.refcount is not None:
                builder.set_refcount(
                    res.refcount,
                    compact_proofs=not keep_binder_names,
                    parallel_compact=(not runner.checks_immediately()),
                    keep_binder_names=keep_binder_names,
                )
        bytes_at_start = rgcstats.bytes_allocated()
        try:
            try:
                if is_ltar:
                    if abort_at == 0:
                        runner.set_preparsed_batching()
                    parser.consume_ltar(
                        path, env, hook=runner,
                        keep_binder_names=keep_binder_names,
                    )
                    runner.finish()
                else:
                    assert file is not None and builder is not None
                    parser.validate_export_metadata(file)
                    if res.preparse is not None:
                        if abort_at == 0:
                            runner.set_preparsed_batching()
                        builder.consume_preparsed_dag(res.preparse, hook=runner)
                        res.release_preparse()
                        builder.release_pools()
                        res.release_refcount()
                        runner.finish()
                    else:
                        builder.consume(file, hook=runner)
                        runner.finish()
                        builder.release_pools()
                        res.release_refcount()
            except ExportError as err:
                if runner.finish():
                    return runner.failures
                _write_export_error(run.stderrw, err)
                return runner.failures + 1
            except OSError as err:
                _raise_read_error(path, err)
            except UsageError:
                raise
            except:
                stderr.write("Unexpected error during type checking\n")
                raise
        finally:
            runner.abort()
            if builder is not None:
                builder.release_pools()
            res.close()
            env.close()
            run.summarize(runner, tracer, bytes_at_start)
        return runner.failures
    finally:
        res.close()
        if file is not None and path != "-":
            file.close()


@cli.subcommand(
    ["EXPORT_FILE", "*DECLS"],
    help="Dump an exported Lean environment or specific declarations from it.",
    options=[COLOR, WIDTH],
    flags=[
        (
            "export",
            (
                "emit lean4export-format NDJSON (with transitive "
                "dependencies) instead of pretty-printing"
            ),
            "",
            "yes",
        ),
    ],
)
def dump(self, args, stdin, stdout, stderr):
    stdoutw, stderrw = _setup_writers(args, stdout, stderr)

    (path,) = args.args
    try:
        env = environment_from(path=path, stdin=stdin)
    except ExportError as err:
        _write_export_error(stderrw, err)
        return 1
    try:
        names = (
            [Name.from_str(each) for each in args.varargs]
            if args.varargs else None
        )
        if names is not None:
            missing = False
            for each in names:
                if each not in env.declarations:
                    stderrw.write_plain(
                        "%s does not exist in the environment.\n" % each.str(),
                    )
                    missing = True
            if missing:
                return 1
        if args.options["export"]:
            env.export(stdout, names)
            return 0
        declarations = env.only(names) if names is not None else env.all()
        for each in declarations:
            stdoutw.writeline(decl_tokens(each, env.declarations, dag=env.dag))
        return 0
    finally:
        env.close()


#: The options shared by ``repl`` and ``ffi repl``.
REPL_OPTIONS = [
    (
        "command",
        "run a single REPL command and exit instead of starting an interactive session",
    ),
    COLOR,
    WIDTH,
]


def _run_repl(environment, args, stdin, stdout, stderr):
    """
    Run a REPL ``--command`` (if given) or start an interactive session.
    """
    from rpylean import repl

    color = args.options["color"]
    apply_width(args.options["width"], stdout)

    command = args.options["command"]
    if command is not None:
        stdoutw = writer_from_arg(color, stdout)
        stderrw = writer_from_arg(color, stderr)
        try:
            return repl.dispatch(environment, command, stdin, stdoutw, stderrw)
        except repl.Quit as quit:
            return quit.exit_code

    repl.interact(environment, color=color)
    return 0


@cli.subcommand(
    ["EXPORT_FILE"],
    help="Open a REPL with the given export's environment loaded into it.",
    options=REPL_OPTIONS,
)
def repl(self, args, stdin, stdout, stderr):
    (path,) = args.args
    try:
        environment = environment_from(path=path, stdin=stdin)
    except ExportError as err:
        _write_export_error(writer_from_arg(args.options["color"], stderr), err)
        return 1
    try:
        return _run_repl(environment, args, stdin, stdout, stderr)
    finally:
        environment.close()


ffi = cli.subcli(
    "ffi",
    help="Talk to a real Lean toolchain via FFI.",
    options=[
        (
            "prefix",
            "path to the Lean prefix to link against",
        ),
    ],
)

FFI_SHARED_FLAGS = [
    (
        "module",
        "treat arguments as Lean module names to import instead of .lean files",
        "",
        "yes",
    ),
    (
        "stdin",
        "read Lean source from standard input",
        "",
        "yes",
    ),
]
FFI_SHORT_OPTIONS = [
    ("m", "module"),
]
FFI_CHECK_FLAGS = CHECK_FLAGS + FFI_SHARED_FLAGS + [
    (
        "check-deps",
        (
            "also type-check imported declarations transitively referenced by "
            "checked declarations"
        ),
        "",
        "yes",
    ),
    (
        "check-imports",
        "also type-check all imported declarations, not just local ones",
        "",
        "yes",
    ),
]


def _resolve_ffi_targets(
    cmd, args, stderr, allow_multiple_files=True, allow_stdin=True,
):
    """Validate FFI target arguments and resolve the Lean toolchain prefix.

    By default positional arguments are ``.lean`` source files (or ``-`` /
    ``--stdin`` for standard input). With ``-m``/``--module``, positional
    arguments are Lean module names to import.

    Returns ``(is_module, targets, prefix)``. Raises ``UsageError`` on invalid
    arguments; returns ``prefix=None`` (after writing a hint to ``stderr``)
    if no Lean prefix can be found.
    """
    is_module = bool(args.options["module"])
    use_stdin = bool(args.options["stdin"])
    targets = args.varargs

    if is_module and use_stdin:
        cmd.usage_error("Cannot combine --module with --stdin")
    if is_module:
        if not targets:
            cmd.usage_error("Expected a MODULE")
    elif use_stdin:
        if targets:
            cmd.usage_error("Cannot pass file paths with --stdin")
        targets = ["-"]
    else:
        if not targets:
            cmd.usage_error("Expected a LEAN_FILE")
        if not allow_multiple_files and len(targets) > 1:
            cmd.usage_error("Expected a single LEAN_FILE")
        stdin_count = 0
        for each in targets:
            if each == "-":
                stdin_count += 1
        if stdin_count > 1:
            cmd.usage_error("Cannot specify stdin (`-`) more than once")

    if not is_module and not allow_stdin:
        for each in targets:
            if each == "-":
                cmd.usage_error(
                    "Cannot start interactive REPL when reading Lean source "
                    "from stdin; pass --command"
                )

    prefix = args.options["prefix"]
    if prefix is None:
        prefix = detect_prefix()
    if prefix is None:
        stderr.write(
            "no --prefix, no $LEAN_PREFIX, and `lean` not on PATH\n"
        )
    return is_module, targets, prefix


def _read_lean_source(path, stdin):
    """Read Lean source text from ``path`` (or ``stdin`` when ``path == "-"``).

    Returns ``(source, file_name, module_name)``.
    """
    stream = _open_export(path, stdin)
    try:
        chunks = []
        try:
            while True:
                chunk = stream.read(65536)
                if not chunk:
                    break
                chunks.append(chunk)
        except OSError as err:
            _raise_read_error(path, err)
    finally:
        if path != "-":
            stream.close()
    file_name = "<stdin>" if path == "-" else path
    return "".join(chunks), file_name, _module_name_from_path(path)


@ffi.subcommand(
    ["*TARGETS"],
    name="check",
    help=(
        "Type-check Lean source files (or imported modules with -m/--module) "
        "via FFI."
    ),
    options=CHECK_OPTIONS,
    flags=FFI_CHECK_FLAGS,
    short_options=FFI_SHORT_OPTIONS,
)
def ffi_check(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=True,
    )
    if prefix is None:
        return 1

    stdoutw, stderrw = _setup_writers(args, stdout, stderr)
    rsignal.install_flag()

    run = _make_check_run(args, stdoutw, stderrw)
    check_deps = bool(args.options["check-deps"])
    check_imports = bool(args.options["check-imports"])

    if is_module:
        sources = None
    else:
        # File mode: read source files before loading Lean so missing files
        # fail immediately, then elaborate and check each file in one session.
        sources = []
        for path in targets:
            sources.append(_read_lean_source(path, stdin))

    try:
        if is_module:
            return _ffi_check_modules(
                prefix, targets, run, check_deps, stderr,
            )
        return _ffi_check_files(
            prefix, sources, run, check_deps, check_imports, stderr,
        )
    except DLOpenError as err:
        return _report_ffi_error(err.msg, stderr, dlopen=True)
    except FFIError as err:
        return _report_ffi_error(err.msg, stderr)


def _report_ffi_error(msg, stderr, dlopen=False):
    if dlopen:
        stderr.write("error: failed to load Lean libraries: %s\n" % (msg,))
    else:
        stderr.write("error: %s\n" % (msg,))
    return 1


def _ffi_repl_file(prefix, source, file_name, module_name, args, stdin, stdout, stderr):
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.elaborate_source(
            source, file_name=file_name, module_name=module_name,
        )
        if not env_obj:
            return 1
        env = Environment()
        try:
            ffi_obj.each_local_constant(env_obj, _FFILoader(env))
            with using_resolver(_FFIResolver(ffi_obj, env_obj, env)):
                return _run_repl(env, args, stdin, stdout, stderr)
        finally:
            ffi_obj.release(env_obj)


@ffi.subcommand(
    ["*TARGETS"],
    name="repl",
    help=(
        "Open a REPL on a Lean source file (or imported modules with "
        "-m/--module) via FFI."
    ),
    options=REPL_OPTIONS,
    flags=FFI_SHARED_FLAGS,
    short_options=FFI_SHORT_OPTIONS,
)
def ffi_repl(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=False,
        allow_stdin=args.options["command"] is not None,
    )
    if prefix is None:
        return 1

    if not is_module:
        source, file_name, module_name = _read_lean_source(targets[0], stdin)
    else:
        source, file_name, module_name = "", "", ""
    try:
        if is_module:
            env = _ffi_repl_modules(prefix, targets)
        else:
            return _ffi_repl_file(
                prefix, source, file_name, module_name, args,
                stdin, stdout, stderr,
            )
    except DLOpenError as err:
        return _report_ffi_error(err.msg, stderr, dlopen=True)
    except FFIError as err:
        return _report_ffi_error(err.msg, stderr)
    return _run_repl(env, args, stdin, stdout, stderr)


@ffi.subcommand(
    ["*TARGETS"],
    name="export",
    help=(
        "Emit lean4export-format NDJSON for a Lean source file (or imported "
        "modules with -m/--module) via FFI."
    ),
    options=[
        (
            "filter",
            (
                "only emit the given declaration(s) (plus their transitive "
                "dependencies), separated by commas"
            ),
        ),
    ],
    flags=FFI_SHARED_FLAGS,
    short_options=FFI_SHORT_OPTIONS,
)
def ffi_export(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=False,
    )
    if prefix is None:
        return 1

    filter_names = None
    if args.options["filter"] is not None:
        filter_names = [Name.from_str(each)
                        for each in args.options["filter"].split(",")]

    source = ""
    file_name = ""
    module_name = ""
    if not is_module:
        source, file_name, module_name = _read_lean_source(targets[0], stdin)

    exporter = Exporter(stdout)
    try:
        ok, emit_names = _ffi_export_load(
            prefix, is_module, targets, source, file_name, module_name,
            filter_names, exporter, stderr,
        )
    except DLOpenError as err:
        return _report_ffi_error(err.msg, stderr, dlopen=True)
    except FFIError as err:
        return _report_ffi_error(err.msg, stderr)
    if not ok:
        return 1
    exporter.export(emit_names)
    return 0


def _raise_read_error(path, err):
    raise UsageError("Could not read `%s`: %s" % (path, os.strerror(err.errno)))


def _write_export_error(stderrw, err):
    stderrw.writeline(err.tokens())
    stderrw.write_plain("\n")


def _open_export(path, stdin):
    if path == "-":
        return fdopen_as_stream(stdin.fileno(), "r", 0)
    try:
        return open_file_as_stream(path, "r", 0)
    except OSError as err:
        if err.errno == errno.ENOENT:
            raise UsageError("`%s` does not exist." % (path,))
        raise UsageError(
            "Could not open `%s`: %s" % (path, os.strerror(err.errno))
        )


def environment_from(path, stdin):
    if path != "-" and parser.is_ltar_file(path):
        try:
            return parser.from_ltar(path, keep_binder_names=True)
        except OSError as err:
            _raise_read_error(path, err)
    file = _open_export(path, stdin)
    try:
        try:
            return from_export(file, materialize_decls=False)
        except OSError as err:
            _raise_read_error(path, err)
    finally:
        if path != "-":
            file.close()


if __name__ == "__main__":
    import sys

    sys.exit(cli.main(sys.argv))
