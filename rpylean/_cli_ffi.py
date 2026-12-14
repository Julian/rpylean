"""
FFI CLI subcommands (`rpylean ffi check|repl|export`) and target/source
resolution helpers.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import not_rpython
from rpython.rlib.rdynload import DLOpenError

from rpylean._runner._ffi import (
    _ffi_check_files,
    _ffi_check_modules,
    _ffi_export_load,
    _ffi_repl_file,
    _ffi_repl_modules,
)
from rpylean.exporter import Exporter
from rpylean.ffi import (
    FFIError,
    detect_prefix,
    module_name_from_path as _module_name_from_path,
)
from rpylean.objects import Name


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
FFI_CHECK_EXTRA_FLAGS = [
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

# Shared CLI helpers wired once at import time by `register_ffi` (never
# mutated during translated execution, so RPython treats them as constants).
_prepare_check_run = None
_run_repl = None
_open_export = None
_raise_read_error = None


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


def _read_optional_source(is_module, targets, stdin):
    if is_module:
        return "", "", ""
    return _read_lean_source(targets[0], stdin)


def _report_ffi_error(msg, stderr, dlopen=False):
    if dlopen:
        stderr.write("error: failed to load Lean libraries: %s\n" % (msg,))
    else:
        stderr.write("error: %s\n" % (msg,))
    return 1


def ffi_check(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=True,
    )
    if prefix is None:
        return 1

    run = _prepare_check_run(args, stdout, stderr)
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


def ffi_repl(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=False,
        allow_stdin=args.options["command"] is not None,
    )
    if prefix is None:
        return 1

    source, file_name, module_name = _read_optional_source(
        is_module, targets, stdin,
    )
    try:
        if is_module:
            env = _ffi_repl_modules(prefix, targets)
        else:
            return _ffi_repl_file(
                prefix, source, file_name, module_name,
                _run_repl, args, stdin, stdout, stderr,
            )
    except DLOpenError as err:
        return _report_ffi_error(err.msg, stderr, dlopen=True)
    except FFIError as err:
        return _report_ffi_error(err.msg, stderr)
    try:
        return _run_repl(env, args, stdin, stdout, stderr)
    finally:
        env.close()


def ffi_export(self, args, stdin, stdout, stderr):
    is_module, targets, prefix = _resolve_ffi_targets(
        self, args, stderr, allow_multiple_files=False,
    )
    if prefix is None:
        return 1

    filter_names = None
    if args.options["filter"] is not None:
        filter_names = [
            Name.from_str(each) for each in args.options["filter"].split(",")
        ]

    source, file_name, module_name = _read_optional_source(
        is_module, targets, stdin,
    )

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


@not_rpython
def register_ffi(
    cli, check_options, check_flags, repl_options,
    prepare_check_run, run_repl, open_export, raise_read_error,
):
    """Attach the ``ffi`` subcommand group to ``cli`` and wire shared helpers."""
    global _prepare_check_run, _run_repl, _open_export, _raise_read_error
    _prepare_check_run = prepare_check_run
    _run_repl = run_repl
    _open_export = open_export
    _raise_read_error = raise_read_error

    ffi = cli.subcli(
        "ffi",
        help="Talk to a real Lean toolchain via FFI.",
        options=[
            ("prefix", "path to the Lean prefix to link against"),
        ],
    )
    ffi.subcommand(
        ["*TARGETS"],
        name="check",
        help=(
            "Type-check Lean source files (or imported modules with -m/--module) "
            "via FFI."
        ),
        options=check_options,
        flags=check_flags + FFI_SHARED_FLAGS + FFI_CHECK_EXTRA_FLAGS,
        short_options=FFI_SHORT_OPTIONS,
    )(ffi_check)
    ffi.subcommand(
        ["*TARGETS"],
        name="repl",
        help=(
            "Open a REPL on a Lean source file (or imported modules with "
            "-m/--module) via FFI."
        ),
        options=repl_options,
        flags=FFI_SHARED_FLAGS,
        short_options=FFI_SHORT_OPTIONS,
    )(ffi_repl)
    ffi.subcommand(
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
    )(ffi_export)
    return ffi
