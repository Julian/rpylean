"""
CLI for rpylean.
"""

from __future__ import print_function

from time import time
import errno
import os

from rpython.rlib.rdynload import DLOpenError
from rpython.rlib.streamio import fdopen_as_stream, open_file_as_stream

from rpylean import __version__ as _VERSION, parser
from rpylean._display import _format
from rpylean._display._pretty import decl_tokens
from rpylean._display._tokens import writer_from_arg
from rpylean._rlib import rgcstats, rsignal
from rpylean._rlib.rcli import CLI, UsageError
from rpylean._rlib.rterminal import terminal_width
from rpylean._runner._batch import CheckRun
from rpylean.environment import Environment, Resolver, using_resolver
from rpylean.exceptions import ExportError
from rpylean.exporter import Exporter
from rpylean.ffi import FFI, FFIError, detect_prefix, read_constant_info, read_name
from rpylean.objects import (
    DeclKindWalker,
    ExprWalker,
    Name,
    expr_id_dict,
    name_dict,
)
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
    % (_format.DEFAULT_WIDTH,),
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


#: The options shared by ``check`` and ``ffi check``, parsed by ``CheckRun``.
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
    rsignal.install_flag()

    run = CheckRun(args, stdoutw, stderrw)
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


def _check_one_file(path, stdin, stderr, run, abort_at):
    """
    Stream-check a single export file, returning the number of new failures.

    ``abort_at`` is the failure count at which to stop (0 means unlimited).
    """
    file = _open_export(path, stdin)
    refcount = None
    preparse = None
    try:
        # A reference-counting pre-pass over a seekable stream lets the real
        # pass free each expr-pool slot the moment its last parse-time
        # reference is consumed, so proof terms of already-checked theorems
        # don't pin the heap. Non-seekable streams (stdin, pipes, FIFOs,
        # `/dev/fd/N`) keep the single-pass path without reopening `path`.
        if path != "-":
            try:
                prescan_jobs = 1 if (run.trace or run.stats) else run.jobs
                if prescan_jobs > 1 and run.print_mode is None:
                    preparse = parser.try_prescan_dag(file, jobs=prescan_jobs)
                if preparse is None:
                    refcount = parser.try_prescan_refcounts(
                        file, jobs=prescan_jobs,
                    )
            except OSError as err:
                raise UsageError(
                    "Could not read `%s`: %s" % (path, os.strerror(err.errno))
                )

        env, runner, tracer = run.start(abort_at)
        builder = EnvironmentBuilder(env=env)
        if preparse is None and refcount is not None:
            builder.set_refcount(refcount, use_dag=(run.print_mode is None))
        bytes_at_start = rgcstats.bytes_allocated()
        try:
            try:
                parser.validate_export_metadata(file)
                if preparse is not None:
                    if abort_at == 0 and run.max_memory == 0:
                        runner.set_preparsed_batching()
                    builder.consume_preparsed_dag(preparse, hook=runner)
                    preparse.free()
                    preparse = None
                else:
                    builder.consume(file, hook=runner)
                builder.release_pools()
                if refcount is not None:
                    refcount.free()
                    refcount = None
                runner.finish()
            except ExportError as err:
                if runner.finish():
                    return runner.failures
                run.stderrw.writeline(err.tokens())
                run.stderrw.write_plain("\n")
                return runner.failures + 1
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
            runner.abort()
            builder.release_pools()
            if preparse is not None:
                preparse.free()
                preparse = None
            if refcount is not None:
                refcount.free()
                refcount = None
            if env.dag is not None:
                env.dag.free()
                env.dag = None
            run.summarize(runner, tracer, bytes_at_start)
        return runner.failures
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
        env.export(stdout, names)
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
        stderrw = writer_from_arg(args.options["color"], stderr)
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
        "also type-check imported declarations transitively referenced by "
        "checked declarations",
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


# Matches `checkComponentPortability` in `Lean/Elab/Import.lean`.
_FORBIDDEN_MODULE_CHARS = '<>"|?*!'
_FORBIDDEN_MODULE_NAMES = {
    "CON": True, "PRN": True, "AUX": True, "NUL": True,
    "COM1": True, "COM2": True, "COM3": True, "COM4": True, "COM5": True,
    "COM6": True, "COM7": True, "COM8": True, "COM9": True,
    "COM\xc2\xb9": True, "COM\xc2\xb2": True, "COM\xc2\xb3": True,
    "LPT1": True, "LPT2": True, "LPT3": True, "LPT4": True, "LPT5": True,
    "LPT6": True, "LPT7": True, "LPT8": True, "LPT9": True,
    "LPT\xc2\xb9": True, "LPT\xc2\xb2": True, "LPT\xc2\xb3": True,
}


def _is_portable_module_part(part):
    if part.upper() in _FORBIDDEN_MODULE_NAMES:
        return False
    for ch in part:
        if ch in _FORBIDDEN_MODULE_CHARS:
            return False
    return True


def _module_name_from_path(path):
    """Derive a portable Lean module name for ``runFrontend`` from ``path``."""
    if path == "-":
        return "_stdin"
    slash = path.rfind("/")
    bslash = path.rfind("\\")
    sep = slash if slash > bslash else bslash
    base = path[sep + 1:] if sep >= 0 else path
    if base.endswith(".lean"):
        end = len(base) - 5
        assert end >= 0
        base = base[:end]
    parts = [p for p in base.split(".") if p]
    if not parts:
        return "_stdin"
    for p in parts:
        if not _is_portable_module_part(p):
            return "_stdin"
    return ".".join(parts)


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
            raise UsageError(
                "Could not read `%s`: %s" % (path, os.strerror(err.errno))
            )
    finally:
        if path != "-":
            stream.close()
    file_name = "<stdin>" if path == "-" else path
    return "".join(chunks), file_name, _module_name_from_path(path)


def _check_ffi_env(
    ffi_obj, env_obj, env, runner, run, local_only, check_deps, stderr,
):
    """Type-check declarations from an FFI ``Lean.Kernel.Environment``.

    Returns the number of explicitly requested ``--filter`` names that were
    not found in ``env_obj``.
    """
    # When walking all constants with no filter, every constant is already
    # visited — collecting a duplicate `dep_queue` is unnecessary.
    need_dep_queue = check_deps and (
        local_only
        or run.filter_names is not None
        or run.filter_match is not None
    )
    dep_queue = [] if need_dep_queue else None
    collector = _FFICollector(env, runner)
    missing = 0
    with using_resolver(_FFIResolver(ffi_obj, env_obj, env, loaded=dep_queue)):
        aborted = False
        if run.filter_names is not None:
            # Fast path: look up each filtered name individually rather than
            # walking the ConstMap.
            for fname in run.filter_names:
                decl = ffi_obj.read_constant_named(env_obj, fname)
                if decl is None:
                    stderr.write("%s: not found\n" % fname.str())
                    missing += 1
                    continue
                if collector.handle(decl):
                    aborted = True
                    break
        elif local_only:
            aborted = ffi_obj.each_local_constant(env_obj, collector)
        else:
            aborted = ffi_obj.each_constant(env_obj, collector)

        if need_dep_queue and not aborted and dep_queue is not None:
            # Check every imported/referenced declaration that was demand-loaded
            # while checking the roots, bypassing root-level filters.
            runner.clear_filters()
            i = 0
            while i < len(dep_queue):
                dep = dep_queue[i]
                i += 1
                if collector.handle(dep):
                    break
    return missing


def _ffi_check_modules(prefix, targets, run, check_deps, stderr):
    start = time()
    abort_at = run.max_fail if run.max_fail > 0 else 0
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        env, runner, tracer = run.start(abort_at)
        bytes_at_start = rgcstats.bytes_allocated()
        missing = 0
        try:
            try:
                missing = _check_ffi_env(
                    ffi_obj, env_obj, env, runner, run,
                    local_only=False,
                    check_deps=check_deps,
                    stderr=stderr,
                )
            finally:
                ffi_obj.release(env_obj)
        finally:
            run.summarize(runner, tracer, bytes_at_start)
    stderr.write("checked in %fs\n" % (time() - start,))
    return 1 if (runner.failures or missing) else 0


def _ffi_check_files(prefix, sources, run, check_deps, check_imports, stderr):
    failures = 0
    with FFI.from_prefix(prefix) as ffi_obj:
        for source, file_name, module_name in sources:
            start = time()
            if run.max_fail > 0:
                abort_at = run.max_fail - failures
                if abort_at < 1:
                    abort_at = 1
            else:
                abort_at = 0
            env_obj = ffi_obj.elaborate_source(
                source, file_name=file_name, module_name=module_name,
            )
            if not env_obj:
                failures += 1
                if 0 < run.max_fail <= failures:
                    break
                continue
            env, runner, tracer = run.start(abort_at)
            bytes_at_start = rgcstats.bytes_allocated()
            missing = 0
            try:
                try:
                    missing = _check_ffi_env(
                        ffi_obj, env_obj, env, runner, run,
                        local_only=not check_imports,
                        check_deps=check_deps,
                        stderr=stderr,
                    )
                finally:
                    ffi_obj.release(env_obj)
            finally:
                run.summarize(runner, tracer, bytes_at_start)
            stderr.write("checked in %fs\n" % (time() - start,))
            failures += runner.failures + missing
            if 0 < run.max_fail <= failures:
                break
    return 1 if failures else 0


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

    run = CheckRun(args, stdoutw, stderrw)
    check_deps = bool(args.options["check-deps"])
    check_imports = bool(args.options["check-imports"])

    if is_module:
        try:
            return _ffi_check_modules(
                prefix, targets, run, check_deps, stderr,
            )
        except DLOpenError as err:
            stderr.write(
                "error: failed to load Lean libraries: %s\n" % (err.msg,)
            )
            return 1
        except FFIError as err:
            stderr.write("error: %s\n" % (err.msg,))
            return 1

    # File mode: read source files before loading Lean so missing files fail
    # immediately, then elaborate and check each file in a shared FFI session.
    sources = []
    for path in targets:
        sources.append(_read_lean_source(path, stdin))

    try:
        return _ffi_check_files(
            prefix, sources, run, check_deps, check_imports, stderr,
        )
    except DLOpenError as err:
        stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
        return 1
    except FFIError as err:
        stderr.write("error: %s\n" % (err.msg,))
        return 1


def _ffi_repl_modules(prefix, targets):
    env = Environment()
    collector = _FFILoader(env)
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        try:
            ffi_obj.each_constant(env_obj, collector)
        finally:
            ffi_obj.release(env_obj)
    return env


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

    if is_module:
        try:
            env = _ffi_repl_modules(prefix, targets)
        except DLOpenError as err:
            stderr.write(
                "error: failed to load Lean libraries: %s\n" % (err.msg,)
            )
            return 1
        except FFIError as err:
            stderr.write("error: %s\n" % (err.msg,))
            return 1
        return _run_repl(env, args, stdin, stdout, stderr)

    source, file_name, module_name = _read_lean_source(targets[0], stdin)
    try:
        return _ffi_repl_file(
            prefix, source, file_name, module_name, args, stdin, stdout, stderr,
        )
    except DLOpenError as err:
        stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
        return 1
    except FFIError as err:
        stderr.write("error: %s\n" % (err.msg,))
        return 1


_NAT_NAME = Name.simple("Nat")
_STRING_NAME = Name.simple("String")
_STRING_OF_LIST_NAME = _STRING_NAME.child("ofList")
_LIST_NAME = Name.simple("List")
_CHAR_NAME = Name.simple("Char")
_CHAR_OF_NAT_NAME = _CHAR_NAME.child("ofNat")


def _enqueue_name(name, queue, seen):
    if name not in seen:
        seen[name] = True
        queue.append(name)


class _ExportExprDepCollector(ExprWalker):
    _attrs_ = ['queue', 'seen', 'lit_flags', 'stack']

    def __init__(self, queue, seen, lit_flags):
        self.queue = queue
        self.seen = seen
        self.lit_flags = lit_flags
        self.stack = []

    def collect(self, expr):
        visited = expr_id_dict()
        stack = self.stack
        stack.append(expr)
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited[cur] = True
            cur.accept(self)

    def visit_const(self, expr):
        _enqueue_name(expr.name, self.queue, self.seen)

    def visit_app(self, expr):
        self.stack.append(expr.arg)
        self.stack.append(expr.fn)

    def visit_fun(self, expr):
        self.stack.append(expr.body)
        self.stack.append(expr.type)

    def visit_let(self, expr):
        self.stack.append(expr.body)
        self.stack.append(expr.value)
        self.stack.append(expr.type)

    def visit_proj(self, expr):
        _enqueue_name(expr.struct_name, self.queue, self.seen)
        self.stack.append(expr.struct_expr)

    def visit_lit_nat(self, expr):
        self.lit_flags[0] = True
        _enqueue_name(_NAT_NAME, self.queue, self.seen)

    def visit_lit_str(self, expr):
        self.lit_flags[1] = True
        _enqueue_name(_STRING_NAME, self.queue, self.seen)
        _enqueue_name(_STRING_OF_LIST_NAME, self.queue, self.seen)
        _enqueue_name(_LIST_NAME, self.queue, self.seen)
        _enqueue_name(_CHAR_NAME, self.queue, self.seen)
        _enqueue_name(_CHAR_OF_NAT_NAME, self.queue, self.seen)


class _DeclDepEnqueuer(DeclKindWalker):
    _attrs_ = ['queue', 'seen', 'expr_collector']

    def __init__(self, queue, seen, lit_flags):
        self.queue = queue
        self.seen = seen
        self.expr_collector = _ExportExprDepCollector(queue, seen, lit_flags)

    def enqueue(self, decl):
        self.expr_collector.collect(decl.type)
        decl.kind.accept(self)

    def visit_definition(self, kind):
        self.expr_collector.collect(kind.value)
        if kind.all is not None:
            for n in kind.all:
                _enqueue_name(n, self.queue, self.seen)

    def visit_theorem(self, kind):
        if kind.value is not None:
            self.expr_collector.collect(kind.value)

    def visit_opaque(self, kind):
        if kind.value is not None:
            self.expr_collector.collect(kind.value)

    def visit_inductive(self, kind):
        for n in kind.all:
            _enqueue_name(n, self.queue, self.seen)
            _enqueue_name(n.child("rec"), self.queue, self.seen)
        if kind.num_nested > 0 and kind.all:
            first_ind = kind.all[0]
            for k in range(1, kind.num_nested + 1):
                _enqueue_name(first_ind.child("rec_%d" % k), self.queue, self.seen)
        for cname in kind.ctor_names:
            _enqueue_name(cname, self.queue, self.seen)

    def visit_constructor(self, kind):
        if kind.induct is not None:
            _enqueue_name(kind.induct, self.queue, self.seen)

    def visit_recursor(self, kind):
        for n in kind.all:
            _enqueue_name(n, self.queue, self.seen)
        for rule in kind.rules:
            _enqueue_name(rule.ctor_name, self.queue, self.seen)
            self.expr_collector.collect(rule.rhs)


def _load_export_closure(ffi_obj, env_obj, exporter, root_names):
    """Demand-load ``root_names`` and their transitive dependencies into
    ``exporter``.

    Returns extra prefix roots (e.g. `Nat`, `String.ofList`, `Char.ofNat`)
    that must be emitted ahead of ``root_names`` whenever `LitNat` / `LitStr`
    terms appear in the closure.
    """
    queue = []
    seen = name_dict()
    lit_flags = [False, False]  # [has_lit_nat, has_lit_str]
    enqueuer = _DeclDepEnqueuer(queue, seen, lit_flags)
    for name in root_names:
        _enqueue_name(name, queue, seen)
    i = 0
    while i < len(queue):
        name = queue[i]
        i += 1
        decl = exporter.decls.get(name, None)
        if decl is None:
            decl = ffi_obj.read_constant_named(env_obj, name)
            if decl is None:
                continue
            exporter.register(decl)
        enqueuer.enqueue(decl)
    extra_roots = []
    if lit_flags[0] and _NAT_NAME in exporter.decls:
        extra_roots.append(_NAT_NAME)
    if lit_flags[1]:
        for name in [
            _STRING_NAME, _LIST_NAME, _CHAR_NAME,
            _CHAR_OF_NAT_NAME, _STRING_OF_LIST_NAME,
        ]:
            if name in exporter.decls:
                extra_roots.append(name)
    return extra_roots


def _ffi_export_load(
    prefix, is_module, targets, source, file_name, module_name,
    filter_names, exporter, stderr,
):
    """Populate ``exporter`` from an FFI session; returns ``(ok, emit_names)``."""
    emit_names = filter_names
    with FFI.from_prefix(prefix) as ffi_obj:
        exporter.set_lean_meta(ffi_obj.lean_version, ffi_obj.lean_githash)
        if is_module:
            env_obj = ffi_obj.import_modules(targets)
        else:
            env_obj = ffi_obj.elaborate_source(
                source, file_name=file_name, module_name=module_name,
            )
            if not env_obj:
                return False, None
        try:
            if filter_names is not None:
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, filter_names,
                )
                missing = False
                for fname in filter_names:
                    if fname not in exporter.decls:
                        stderr.write(
                            "%s does not exist in the environment.\n"
                            % fname.str()
                        )
                        missing = True
                if missing:
                    return False, None
                emit_names = extra_roots + filter_names
            elif is_module:
                collector = _ExportCollector(exporter)
                ffi_obj.each_constant(env_obj, collector)
            else:
                local = _LocalExportCollector(exporter)
                ffi_obj.each_local_constant(env_obj, local)
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, local.roots,
                )
                emit_names = extra_roots + local.roots
        finally:
            ffi_obj.release(env_obj)
    return True, emit_names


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
            "only emit the given declaration(s) (plus their transitive "
            "dependencies), separated by commas",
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
        stderr.write("error: failed to load Lean libraries: %s\n" % (err.msg,))
        return 1
    except FFIError as err:
        stderr.write("error: %s\n" % (err.msg,))
        return 1
    if not ok:
        return 1
    exporter.export(emit_names)
    return 0


class _FFICollectorBase(object):
    """Common base for ``FFI.each_constant`` / ``each_local_constant`` callbacks."""

    _attrs_ = []

    def on_constant(self, name_obj, ci_obj):
        return self.handle(read_constant_info(ci_obj))

    def handle(self, decl):
        raise NotImplementedError


class _ExportCollector(_FFICollectorBase):
    """Register every walked constant with the Exporter."""

    _attrs_ = ['exporter']

    def __init__(self, exporter):
        self.exporter = exporter

    def handle(self, decl):
        self.exporter.register(decl)
        return False


class _LocalExportCollector(_FFICollectorBase):
    """Register local constants with the Exporter and collect non-internal roots."""

    _attrs_ = ['exporter', 'roots']

    def __init__(self, exporter):
        self.exporter = exporter
        self.roots = []

    def handle(self, decl):
        self.exporter.register(decl)
        if not decl.name.is_internal and not decl.is_unsafe():
            self.roots.append(decl.name)
        return False


class _FFILoader(_FFICollectorBase):
    """Register every walked constant into an environment (for ``ffi repl``)."""

    _attrs_ = ['env']

    def __init__(self, env):
        self.env = env

    def handle(self, decl):
        self.env.register_declaration(decl, ordered=False)
        return False


class _FFICollector(_FFICollectorBase):
    """Register -> stream-check, one declaration at a time, deduplicated."""

    _attrs_ = ['env', 'runner', 'checked', 'skipped']

    def __init__(self, env, runner):
        self.env = env
        self.runner = runner
        self.checked = name_dict()
        self.skipped = name_dict()

    def on_constant(self, name_obj, ci_obj):
        name = read_name(name_obj)
        if name in self.checked:
            return False
        existing = self.env.declarations.get(name, None)
        if existing is not None:
            return self._finish_decl(existing)
        return self.handle(read_constant_info(ci_obj))

    def handle(self, decl):
        name = decl.name
        if name in self.checked:
            return False
        if self.runner.should_skip(decl):
            self.skipped[name] = True
            return self.runner.on_declaration(decl)
        declarations = self.env.declarations
        if name in declarations:
            decl = declarations[name]
        else:
            self.env.register_declaration(decl, ordered=False)
        return self._finish_decl(decl)

    def _finish_decl(self, decl):
        if self.runner.should_skip(decl):
            self.skipped[decl.name] = True
            return self.runner.on_declaration(decl)
        if decl.name in self.skipped:
            # Avoid double-counting `n_seen` when a previously-skipped local
            # decl is later checked as a transitive dependency.
            self.runner.uncount_skipped()
        self.checked[decl.name] = True
        return self.runner.on_declaration(decl)


class _FFIResolver(Resolver):
    """Demand-load missing declarations from the Lean environment."""

    _attrs_ = ['ffi', 'env_obj', 'env', 'loaded']

    def __init__(self, ffi, env_obj, env, loaded=None):
        self.ffi = ffi
        self.env_obj = env_obj
        self.env = env
        self.loaded = loaded

    def resolve(self, name):
        decl = self.ffi.read_constant_named(self.env_obj, name)
        if decl is not None:
            self.env.register_declaration(decl, ordered=False)
            if self.loaded is not None:
                self.loaded.append(decl)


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
