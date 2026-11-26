"""
CLI for rpylean.
"""

from __future__ import print_function

from time import time
import errno
import os

from rpython.rlib.rarithmetic import intmask
from rpython.rlib.rdynload import DLOpenError
from rpython.rlib.streamio import fdopen_as_stream, open_file_as_stream

from rpylean import _format, _gcstats, _progress, parser
from rpylean._checker import _CheckRun
from rpylean._lookup import Resolver, set_resolver
from rpylean._pretty import decl_tokens
from rpylean._rlib.rcli import CLI, UsageError
from rpylean._rlib.rterminal import terminal_width
from rpylean._tokens import writer_from_arg
from rpylean.environment import Environment
from rpylean.exceptions import ExportError
from rpylean.exporter import Exporter
from rpylean.ffi import FFI, FFIError, detect_prefix, read_constant_info, read_name
from rpylean.objects import Name, name_dict
from rpylean.parser import EnvironmentBuilder, from_export


cli = CLI(
    tagline="A type checker for the Lean theorem prover.",
    default="check",
)
COLOR = (
    "color",
    "colorize output (yes|no|auto, default: auto)",
)
WIDTH = (
    "width",
    "wrap pretty-printed output at this many columns "
    "(default: the terminal width, or 100 when not a terminal)",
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
        _format.set_render_width(width)
        return
    if stdout.isatty():
        width = terminal_width(stdout.fileno())
        if width > 0:
            _format.set_render_width(width)
            return
    _format.set_render_width(_format.DEFAULT_WIDTH)


#: The options shared by ``check`` and ``ffi check``, parsed by ``_CheckRun``.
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
        "maximum wall-clock seconds per declaration before giving up "
        "(suffixes: s/ms/m, default seconds; sampled every 1024 def_eq calls)",
    ),
    (
        "max-memory-per-decl",
        "give up on the declaration being checked when the process' "
        "live heap exceeds this size (suffixes: K/M/G, default bytes; "
        "sampled with the wall-time check)",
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
        "print each declaration that exceeded this wall-clock duration "
        "to check (suffixes: s/ms/m, default seconds)",
    ),
    (
        "break-at",
        "drop into pdb before checking each declaration whose name "
        "contains this substring; requires running rpylean "
        "untranslated (`pypy -m rpylean check ...`)",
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
        "collect reduction counts (def_eq, whnf, iota, beta, delta, "
        "native nat) and print a summary after the check",
        "",
        "yes",
    ),
]


def _setup_writers(args, stdout, stderr):
    stdoutw = writer_from_arg(args.options["color"], stdout)
    stderrw = writer_from_arg(args.options["color"], stderr)
    apply_width(args.options["width"], stdout)
    return stdoutw, stderrw


def _emit_export(exporter, names=None):
    exporter.emit_meta()
    if names is not None:
        exporter.dump_named(names)
    else:
        exporter.dump_all()


JOBS = (
    "jobs",
    "number of parallel worker processes (positive integer, or 'auto'; "
    "default: auto)",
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
    _progress.install()

    run = _CheckRun(args, stdoutw, stderrw)
    failures = 0
    for path in args.varargs:
        start = time()
        if run.max_fail > 0:
            # ``max(1, ...)`` preserves a quirk of the original: once we've hit
            # max_fail, subsequent files still parse and emit a single error
            # each before aborting.
            abort_at = run.max_fail - failures
            if abort_at < 1:
                abort_at = 1
        else:
            abort_at = 0
        failures += _check_one_file(path, stdin, stderr, run, abort_at)
        elapsed = time() - start
        stderr.write("checked in %fs\n" % (elapsed,))
    return 1 if failures else 0


def _prescan_refcounts(stream):
    """
    Scan seekable ``stream`` once at raw-byte level to tally, per expression
    index, how many times the real parse will reference it, then rewind
    ``stream`` back to its starting offset.

    Returns the ``RefCountTable``, or ``None`` if the stream is not seekable
    (e.g. a pipe, FIFO, or ``/dev/fd/N``) or if the metadata line or any
    record is malformed (the real pass will report the error).
    """
    try:
        start_pos = stream.tell()
        stream.seek(0, 2)
        file_size = stream.tell() - start_pos
        stream.seek(start_pos, 0)
    except OSError:
        return None
    est = intmask(file_size // 50) + 1024
    size_hint = est if est > 4096 else 4096
    counts = None
    try:
        parser.validate_export_metadata(stream)
        counts = parser.prescan_refcounts(stream, size_hint)
    except ExportError:
        if counts is not None:
            counts.free()
        # Any malformed line makes the scan's counts unusable; fall
        # back to the unpruned path and let the real parse surface the
        # error (it is the authority on both checking and reporting).
        counts = None
    try:
        stream.seek(start_pos, 0)
    except:
        if counts is not None:
            counts.free()
        raise
    return counts


def _check_one_file(path, stdin, stderr, run, abort_at):
    """
    Stream-check a single export file, returning the number of new failures.

    ``abort_at`` is the failure count at which to stop (0 means unlimited).
    """
    file = _open_export(path, stdin)
    refcount = None
    try:
        # A reference-counting pre-pass over a seekable stream lets the real
        # pass free each expr-pool slot the moment its last parse-time
        # reference is consumed, so proof terms of already-checked theorems
        # don't pin the heap. Non-seekable streams (stdin, pipes, FIFOs,
        # `/dev/fd/N`) keep the single-pass path without reopening `path`.
        if path != "-":
            try:
                refcount = _prescan_refcounts(file)
            except OSError as err:
                raise UsageError(
                    "Could not read `%s`: %s" % (path, os.strerror(err.errno))
                )

        env, checker, tracer = run.start(abort_at)
        builder = EnvironmentBuilder(env=env)
        if refcount is not None:
            builder.set_refcount(refcount)
        bytes_at_start = _gcstats.bytes_allocated()
        try:
            try:
                parser.validate_export_metadata(file)
                builder.consume(file, hook=checker)
                checker.finish()
            except ExportError as err:
                if checker.finish():
                    return checker.failures
                run.stderrw.writeline(err.tokens())
                run.stderrw.write_plain("\n")
                return checker.failures + 1
            except OSError as err:
                raise UsageError(
                    "Could not read `%s`: %s" % (path, os.strerror(err.errno))
                )
            except UsageError:
                raise
            except:
                stderr.write("Unexpected error during type checking\n")
                raise
        finally:
            checker.abort()
            if refcount is not None:
                builder._refcount = None
                refcount.free()
                refcount = None
            run.summarize(checker, tracer, bytes_at_start)
        return checker.failures
    finally:
        if refcount is not None:
            refcount.free()
        if path != "-":
            file.close()


@cli.subcommand(
    ["EXPORT_FILE", "*DECLS"],
    help="Dump an exported Lean environment or specific declarations from it.",
    options=[COLOR, WIDTH],
    flags=[
        (
            "export",
            "emit lean4export-format NDJSON (with transitive "
            "dependencies) instead of pretty-printing",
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
        stderrw.writeline(err.tokens())
        stderrw.write_plain("\n")
        return 1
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
        exporter = Exporter(stdout)
        for each in env.declarations.values():
            exporter.register(each)
        _emit_export(exporter, names)
        return 0
    declarations = env.only(names) if names is not None else env.all()
    for each in declarations:
        stdoutw.writeline(decl_tokens(each, env.declarations))
    return 0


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
        except repl._Quit as quit:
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
        stderrw = writer_from_arg("auto", stderr)
        stderrw.writeline(err.tokens())
        stderrw.write_plain("\n")
        return 1
    return _run_repl(environment, args, stdin, stdout, stderr)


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


def _resolve_ffi_args(cmd, args, stderr):
    """Validate ``*MODULES`` and resolve ``--prefix`` / ``$LEAN_PREFIX`` / ``lean``.

    Raises ``UsageError`` when no modules were given; returns ``(modules, None)``
    (after writing a hint to ``stderr``) if no Lean prefix can be found.
    """
    modules = args.varargs
    if not modules:
        cmd.usage_error("Expected a MODULE")
    prefix = args.options["prefix"]
    if prefix is None:
        prefix = detect_prefix()
    if prefix is None:
        stderr.write(
            "no --prefix, no $LEAN_PREFIX, and `lean` not on PATH\n"
        )
    return modules, prefix


@ffi.subcommand(
    ["*MODULES"],
    name="check",
    help="Type-check declarations from a Lean toolchain via FFI.",
    options=CHECK_OPTIONS,
    flags=CHECK_FLAGS,
)
def ffi_check(self, args, stdin, stdout, stderr):
    modules, prefix = _resolve_ffi_args(self, args, stderr)
    if prefix is None:
        return 1

    stdoutw, stderrw = _setup_writers(args, stdout, stderr)

    _progress.install()

    run = _CheckRun(args, stdoutw, stderrw)
    start = time()
    abort_at = run.max_fail if run.max_fail > 0 else 0
    env, checker, tracer = run.start(abort_at)
    collector = _FFICollector(env, checker)
    bytes_at_start = _gcstats.bytes_allocated()
    try:
        try:
            with FFI.from_prefix(prefix) as ffi_obj:
                env_obj = ffi_obj.import_modules(modules)
                set_resolver(_FFIResolver(ffi_obj, env_obj, env))
                try:
                    if run.filter_names is not None:
                        # Fast path: look up each filtered name individually
                        # rather than walking the entire SMap.
                        for fname in run.filter_names:
                            decl = ffi_obj.read_constant_named(env_obj, fname)
                            if decl is None:
                                stderr.write("%s: not found\n" % fname.str())
                                continue
                            if collector._handle(decl):
                                break
                    else:
                        ffi_obj.each_constant(env_obj, collector)
                finally:
                    set_resolver(None)
                    ffi_obj.release(env_obj)
        except DLOpenError as err:
            stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
            return 1
        except FFIError as err:
            stderr.write("error: %s\n" % (err.msg,))
            return 1
    finally:
        run.summarize(checker, tracer, bytes_at_start)
    stderr.write("checked in %fs\n" % (time() - start,))
    return 1 if checker.failures else 0


@ffi.subcommand(
    ["*MODULES"],
    name="repl",
    help="Open a REPL with a Lean toolchain's environment loaded via FFI.",
    options=REPL_OPTIONS,
)
def ffi_repl(self, args, stdin, stdout, stderr):
    modules, prefix = _resolve_ffi_args(self, args, stderr)
    if prefix is None:
        return 1

    env = Environment(declarations=name_dict())
    collector = _FFILoader(env)
    try:
        with FFI.from_prefix(prefix) as ffi_obj:
            env_obj = ffi_obj.import_modules(modules)
            try:
                ffi_obj.each_constant(env_obj, collector)
            finally:
                ffi_obj.release(env_obj)
    except DLOpenError as err:
        stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
        return 1
    except FFIError as err:
        stderr.write("error: %s\n" % (err.msg,))
        return 1
    return _run_repl(env, args, stdin, stdout, stderr)


@ffi.subcommand(
    ["*MODULES"],
    name="export",
    help="Emit lean4export-format NDJSON for a Lean toolchain via FFI.",
    options=[
        (
            "filter",
            "only emit the given declaration(s) (plus their transitive "
            "dependencies), separated by commas",
        ),
    ],
)
def ffi_export(self, args, stdin, stdout, stderr):
    modules, prefix = _resolve_ffi_args(self, args, stderr)
    if prefix is None:
        return 1

    filter_names = None
    if args.options["filter"] is not None:
        filter_names = [Name.from_str(each)
                        for each in args.options["filter"].split(",")]

    exporter = Exporter(stdout)
    try:
        with FFI.from_prefix(prefix) as ffi_obj:
            exporter.set_lean_meta(ffi_obj.lean_version, ffi_obj.lean_githash)
            env_obj = ffi_obj.import_modules(modules)
            try:
                collector = _ExportCollector(exporter)
                ffi_obj.each_constant(env_obj, collector)
            finally:
                ffi_obj.release(env_obj)
    except DLOpenError as err:
        stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
        return 1
    except FFIError as err:
        stderr.write("error: %s\n" % (err.msg,))
        return 1
    _emit_export(exporter, filter_names)
    return 0


class _FFICollectorBase(object):
    """Common base for ``FFI.each_constant`` callbacks."""

    _attrs_ = []

    def on_constant(self, name_obj, ci_obj):
        return self._handle(read_constant_info(ci_obj))

    def _handle(self, decl):
        raise NotImplementedError


class _ExportCollector(_FFICollectorBase):
    """Register every walked constant with the Exporter."""

    _attrs_ = ['exporter']

    def __init__(self, exporter):
        self.exporter = exporter

    def _handle(self, decl):
        self.exporter.register(decl)
        return False


class _FFILoader(_FFICollectorBase):
    """Register every walked constant into an environment (for ``ffi repl``)."""

    _attrs_ = ['env']

    def __init__(self, env):
        self.env = env

    def _handle(self, decl):
        self.env.register_declaration(decl, ordered=False)
        return False


class _FFICollector(_FFICollectorBase):
    """Register -> stream-check, one declaration at a time."""

    _attrs_ = ['env', 'checker']

    def __init__(self, env, checker):
        self.env = env
        self.checker = checker

    def on_constant(self, name_obj, ci_obj):
        name = read_name(name_obj)
        existing = self.env.declarations.get(name, None)
        if existing is not None:
            return self.checker.on_declaration(existing)
        return self._handle(read_constant_info(ci_obj))

    def _handle(self, decl):
        declarations = self.env.declarations
        if decl.name in declarations:
            decl = declarations[decl.name]
        else:
            self.env.register_declaration(decl, ordered=False)
        return self.checker.on_declaration(decl)


class _FFIResolver(Resolver):
    """Demand-load missing declarations from the Lean environment."""

    _attrs_ = ['ffi', 'env_obj', 'env']

    def __init__(self, ffi, env_obj, env):
        self.ffi = ffi
        self.env_obj = env_obj
        self.env = env

    def resolve(self, name):
        decl = self.ffi.read_constant_named(self.env_obj, name)
        if decl is not None:
            self.env.register_declaration(decl, ordered=False)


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
    file = _open_export(path, stdin)
    try:
        try:
            return from_export(file)
        except OSError as err:
            raise UsageError(
                "Could not read `%s`: %s" % (path, os.strerror(err.errno))
            )
    finally:
        if path != "-":
            file.close()


if __name__ == "__main__":
    import sys

    sys.exit(cli.main(sys.argv))
