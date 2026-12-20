"""
A mini-framework for CLIs in RPython.
"""

from __future__ import absolute_import

import errno
import os
import sys

from rpython.rlib import jit
from rpython.rlib.objectmodel import not_rpython, we_are_translated
from rpython.rlib.rarithmetic import ovfcheck
from rpython.rlib.rfile import create_stdio
from rpython.rlib.rstring import StringBuilder
from rpython.rlib.streamio import fdopen_as_stream, open_file_as_stream

from rpylean._rlib import rposix
from rpylean._rlib.rterminal import terminal_width


class UsageError(Exception):
    _attrs_ = ['message', 'exit_code']

    def __init__(self, message, exit_code=1):
        self.message = message
        self.exit_code = exit_code

    def __str__(self):
        return self.message


_USAGE = """\
USAGE

  %s <subcommand> [<args>]

OPTIONS

  --help: Show this help message
  --jit OPTS: Configure the JIT (`off`, `default`, `help`, or `name=value,...`)
  --version: Show version information

COMMANDS

"""


def _build_jit_help():
    lines = [
        "Configure the JIT via `--jit name=value,name=value`,",
        "or `--jit off` to disable, or `--jit default` to reset.",
        "",
        "PARAMETERS",
        "",
    ]
    for k in sorted(jit.PARAMETER_DOCS):
        lines.append("  %s: %s" % (k, jit.PARAMETER_DOCS[k]))
    return "\n".join(lines)


_JIT_HELP = _build_jit_help()


def _apply_jit(optstring):
    if optstring == "help":
        raise UsageError(_JIT_HELP, exit_code=0)
    try:
        jit.set_user_param(None, optstring)
    except ValueError:
        raise UsageError("Invalid --jit options: %s" % (optstring,))


def _extract_jit(argv):
    result = [argv[0]]
    i = 1
    while i < len(argv):
        a = argv[i]
        if a == "--":
            while i < len(argv):
                result.append(argv[i])
                i += 1
            break
        if a == "--jit":
            if i + 1 >= len(argv):
                raise UsageError("Option --jit requires an argument")
            _apply_jit(argv[i + 1])
            i += 2
        elif a.startswith("--jit="):
            _apply_jit(a[len("--jit="):])
            i += 1
        else:
            result.append(a)
            i += 1
    return result


COMMAND_USAGE = """\
%s

USAGE

  %s %s %s%s
"""
USAGE_ERROR = """\
%s

%s

USAGE

  %s %s %s
"""


def _format_executable(executable, app_name):
    if executable.endswith("__main__.py"):
        return "pypy -m %s" % (app_name,)
    return executable.split("/")[-1]


class _CommandLike(object):
    """Common base for top-level commands (`Command`) and nested
    subcommand groups (`SubCLI`), so they're storable in the same
    `CLI._commands` dict without RPython complaining about
    can't-unify instances."""

    _attrs_ = ['name', 'short_help', '_executable']

    name = ""
    short_help = ""
    _executable = "cli"

    def run(self, executable, args, stdin, stdout, stderr):
        raise NotImplementedError


class Command(_CommandLike):
    _attrs_ = [
        '_help', '_metavars', '_options', '_short_options',
        '_long_to_short', '_run', '_flags', '_invoked_executable',
    ]

    def __init__(
        self,
        name,
        help,
        metavars,
        options,
        flags,
        run,
        executable="cli",
        short_options=None,
    ):
        self.name = name
        self.short_help = help.strip().split("\n", 1)[0]
        self._executable = executable
        self._invoked_executable = ""
        self._help = help
        self._metavars = metavars
        self._options = dict(options)
        self._flags = {}
        for flag_name, flag_help, if_false, if_true in flags:
            self._flags[flag_name] = flag_help, if_false, if_true

        self._short_options = {}
        self._long_to_short = {}
        if short_options is not None:
            for short_name, long_name in short_options:
                assert len(short_name) == 1
                assert long_name in self._options or long_name in self._flags
                self._short_options[short_name] = long_name
                self._long_to_short[long_name] = short_name
        self._run = run

    def run(self, executable, args, stdin, stdout, stderr):
        self._invoked_executable = executable
        expected, parsed_args, varargs = len(self._metavars), [], []

        options = {}
        for k in self._options:
            options[k] = None
        for f, (_, if_false, _) in self._flags.iteritems():
            options[f] = if_false

        positional = []
        i = 0
        while i < len(args):
            arg = args[i]
            if arg == "--":
                i += 1
                while i < len(args):
                    positional.append(args[i])
                    i += 1
                break
            if arg.startswith("--"):
                opt = arg[2:]
                if opt == "help":
                    raise self.help(executable)

                if "=" in opt:
                    opt, arg = opt.split("=", 1)
                    if opt in self._flags:
                        self.usage_error(
                            "Flag --%s does not take an argument" % opt
                        )
                    if opt not in options:
                        self.usage_error("Unknown option: --%s" % opt)
                    options[opt] = arg
                    i += 1
                elif opt in self._flags:
                    options[opt] = self._flags[opt][2]
                    i += 1
                elif opt in options:
                    if self._missing_option_arg(args, i):
                        self.usage_error("Option --%s requires an argument" % opt)
                    options[opt] = args[i + 1]
                    i += 2
                else:
                    self.usage_error("Unknown option: --%s" % opt)
            elif len(arg) >= 2 and arg[0] == "-" and arg[1] != "-":
                short = arg[1]
                if short not in self._short_options:
                    self.usage_error("Unknown option: -%s" % short)
                opt = self._short_options[short]
                if opt in self._flags:
                    if len(arg) > 2:
                        self.usage_error(
                            "Flag -%s does not take an argument" % short
                        )
                    options[opt] = self._flags[opt][2]
                    i += 1
                elif len(arg) > 2:
                    if arg[2] == "=":
                        options[opt] = arg[3:]
                    else:
                        options[opt] = arg[2:]
                    i += 1
                else:
                    if self._missing_option_arg(args, i):
                        self.usage_error("Option -%s requires an argument" % short)
                    options[opt] = args[i + 1]
                    i += 2
            else:
                positional.append(arg)
                i += 1

        if self._metavars and self._metavars[-1].startswith("*"):
            nfixed = expected = expected - 1
            assert nfixed >= 0

            if len(positional) > nfixed:
                parsed_args, varargs = positional[:nfixed], positional[nfixed:]
            else:
                parsed_args = positional
        else:
            if len(positional) > expected:
                self.usage_error("Unknown arguments: %s" % (positional[expected:],))
            parsed_args = positional

        if len(parsed_args) < expected:
            self.usage_error("Expected an %s" % (self._metavars[len(parsed_args)],))

        combined = Args(args=parsed_args, varargs=varargs, options=options)
        return self._run(self, combined, stdin, stdout, stderr)

    def _missing_option_arg(self, args, i):
        if i + 1 >= len(args):
            return True
        nxt = args[i + 1]
        if nxt.startswith("--"):
            return True
        return len(nxt) >= 2 and nxt[0] == "-" and nxt[1] in self._short_options

    def _format_opt(self, opt, desc):
        short = self._long_to_short.get(opt, None)
        if short is not None:
            return "  -%s, --%s: %s" % (short, opt, desc)
        return "  --%s: %s" % (opt, desc)

    def help(self, executable):
        executable = _format_executable(executable, self._executable)
        options = [
            self._format_opt(opt, desc)
            for opt, desc in self._options.iteritems()
        ]
        if self._flags:
            options.append("")
            for flag, (desc, _, _) in self._flags.iteritems():
                options.append(self._format_opt(flag, desc))
            options.append("")

        options.append("  --help: Show this help message")
        message = COMMAND_USAGE % (
            self._help,
            executable,
            self.name,
            " ".join(self._metavars),
            "\n\nOPTIONS\n\n%s" % "\n".join(options),
        )
        return UsageError(message, exit_code=0)

    def usage_error(self, message):
        executable = self._invoked_executable or self._executable
        formatted = _format_executable(executable, self._executable)
        message = USAGE_ERROR % (
            message,
            self._help,
            formatted,
            self.name,
            " ".join(self._metavars),
        )
        raise UsageError(message)


def _register_subcommand(
    commands, executable, metavars, help, options, flags, name,
    short_options, prefix="", shared_options=None,
):
    def _subcommand(fn):
        sub_name = fn.__name__.replace("_", "-") if name is None else name
        assert sub_name not in commands, sub_name
        merged = (
            list(shared_options) + list(options or [])
            if shared_options is not None
            else (options or [])
        )
        full_name = "%s %s" % (prefix, sub_name) if prefix else sub_name
        command = commands[sub_name] = Command(
            name=full_name,
            help=help.strip("\n"),
            metavars=metavars,
            options=merged,
            flags=flags or [],
            run=fn,
            executable=executable,
            short_options=short_options,
        )
        return command

    return _subcommand


class CLI(object):
    _attrs_ = ['executable', 'tagline', 'version_str', '_default', '_commands']

    def __init__(
        self, tagline="", default=None, executable="cli", version="unknown",
    ):
        self.executable = executable
        self.tagline = tagline
        self.version_str = version
        self._default = default
        self._commands = {}

    def subcommand(
        self, metavars, help, options=None, flags=None, name=None,
        short_options=None,
    ):
        return _register_subcommand(
            self._commands, self.executable, metavars, help, options, flags,
            name, short_options,
        )

    def subcli(self, name, help, options=None):
        """Register a nested-subcommand group.

        Returns a `SubCLI` that exposes its own `subcommand` decorator.
        The `options` here are *shared* across every child: each child's
        parser receives them in `args.options` alongside its own.
        """
        assert name not in self._commands, name
        sub = self._commands[name] = SubCLI(
            name=name,
            help=help.strip("\n"),
            options=options or [],
            executable=self.executable,
        )
        return sub

    def parse(self, argv):
        argv = _extract_jit(argv)

        if len(argv) == 1 or argv[1] == "--help":
            raise self.with_tagline(argv[0])

        if argv[1] == "--version":
            raise self.version(argv[0])

        command = self._commands.get(argv[1])
        if command is None:
            if self._default is None or self._default not in self._commands:
                raise UsageError("Unknown command: %s" % argv[1])
            command, args = self._commands[self._default], argv[1:]
        else:
            args = argv[2:]

        return command, args

    def main(self, argv, stdio=None):
        if stdio is None:
            stdio = create_stdio()
        stdin, stdout, stderr = stdio

        try:
            command, args = self.parse(argv)
            return command.run(argv[0], args, stdin, stdout, stderr)
        except UsageError as error:
            stderr.write(error.__str__())
            stderr.write("\n")
            return error.exit_code

    def usage(self, executable):
        executable = _format_executable(executable, self.executable)
        return _USAGE % (executable,) + "\n".join(
            [
                "  %s: %s" % (k, cmd.short_help)
                for k, cmd in self._commands.iteritems()
            ],
        )

    def version(self, executable):
        return UsageError(
            "%s %s" % (self.executable, self.version_str), exit_code=0,
        )

    def with_tagline(self, executable):
        return UsageError(
            self.tagline + "\n\n" + self.usage(executable),
            exit_code=0,
        )


class SubCLI(_CommandLike):
    """A nested-subcommand group.

    Looks like a `Command` to the top-level `CLI` (has `.run`,
    `.short_help`, etc.) but dispatches further based on the first
    non-option positional in its args. Each registered child sees the
    parent's shared options merged into its own option set.
    """

    _attrs_ = ['_help', '_options', '_commands']

    def __init__(self, name, help, options, executable="cli"):
        self.name = name
        self._executable = executable
        self._help = help
        self.short_help = help.split("\n", 1)[0]
        self._options = options  # list of (name, desc) tuples
        self._commands = {}

    def subcommand(
        self, metavars, help, options=None, flags=None, name=None,
        short_options=None,
    ):
        return _register_subcommand(
            self._commands, self._executable, metavars, help, options, flags,
            name, short_options, prefix=self.name, shared_options=self._options,
        )

    def run(self, executable, args, stdin, stdout, stderr):
        # Scan for the first positional argument — that's the sub-subcommand
        # name. Skip option-value pairs only for our shared options; unknown
        # `--opt VAL` pairs belong to the child (which we don't recurse
        # into here — we just need to find where the positional sits).
        parent_opt_names = {}
        for opt_name, _ in self._options:
            parent_opt_names[opt_name] = True
        sub_name = None
        sub_idx = None
        i = 0
        while i < len(args):
            a = args[i]
            if a == "--help":
                raise self.help(executable)
            if a == "--":
                break
            if a.startswith("--"):
                # Unknown options before the subcommand could be either ours
                # or the child's; we conservatively skip ahead by 2 only when
                # we recognise the option and it's not `--opt=value` form.
                key = a[2:].split("=", 1)[0]
                if "=" in a or key not in parent_opt_names:
                    i += 1
                else:
                    i += 2
            elif len(a) >= 2 and a[0] == "-" and a[1] != "-":
                # Short flags (e.g. `-m`) before the subcommand belong to the
                # child; skip past them to locate the subcommand name.
                i += 1
            else:
                sub_name = a
                sub_idx = i
                break
        if sub_name is None:
            raise UsageError(self._help + "\n\nMissing subcommand for " + self.name)
        if sub_name not in self._commands:
            raise UsageError(self._help + "\n\nUnknown subcommand: " + sub_name)
        # Pass the child everything except the subcommand-name token itself.
        sub_args = args[:sub_idx] + args[sub_idx + 1:]
        return self._commands[sub_name].run(
            executable, sub_args, stdin, stdout, stderr,
        )

    def help(self, executable):
        executable = _format_executable(executable, self._executable)
        lines = [self._help, "", "USAGE", "",
                 "  %s %s <subcommand> [<args>]" % (executable, self.name)]
        if self._options:
            lines.append("")
            lines.append("OPTIONS")
            lines.append("")
            for opt_name, desc in self._options:
                lines.append("  --%s: %s" % (opt_name, desc))
        lines.append("")
        lines.append("SUBCOMMANDS")
        lines.append("")
        for k, cmd in self._commands.iteritems():
            lines.append("  %s: %s" % (k, cmd.short_help))
        return UsageError("\n".join(lines), exit_code=0)


class Args(object):
    _attrs_ = ['args', 'varargs', 'options']

    def __init__(self, args=None, varargs=None, options=None):
        self.args = args if args is not None else []
        self.varargs = varargs if varargs is not None else []
        self.options = options if options is not None else {}

    @not_rpython
    def __repr__(self):
        return "<Args {} varargs={} options={}>".format(
            self.args,
            self.varargs,
            self.options,
        )

    @not_rpython
    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return vars(self) == vars(other)


# ---- Option value parsers & path-or-stdin helpers -------------------------

def parse_int(s, label="value", min_value=0, orig=None):
    """Parse an integer CLI argument >= ``min_value`` or raise :class:`UsageError`."""
    display = s if orig is None else orig
    try:
        value = int(s)
    except (ValueError, OverflowError):
        raise UsageError("Invalid %s: %s" % (label, display))
    if value < min_value or (not we_are_translated() and value > sys.maxint):
        raise UsageError("Invalid %s: %s" % (label, display))
    return value


def parse_seconds(s, label="threshold"):
    """Parse a wall-clock duration (``ms``/``s``/``m`` or plain seconds) into
    ``float`` seconds. Returns ``0.0`` for ``None``."""
    if s is None:
        return 0.0
    length = len(s)
    if s.endswith("ms"):
        end = length - 2
        assert end >= 0
        return parse_int(s[:end], label=label, min_value=0, orig=s) * 0.001
    if s.endswith("s"):
        end = length - 1
        assert end >= 0
        return float(parse_int(s[:end], label=label, min_value=0, orig=s))
    if s.endswith("m"):
        end = length - 1
        assert end >= 0
        return parse_int(s[:end], label=label, min_value=0, orig=s) * 60.0
    return float(parse_int(s, label=label, min_value=0, orig=s))


def parse_bytes(s, label="threshold"):
    """Parse a byte size (optional trailing ``B``, ``K``/``M``/``G`` binary
    multipliers) into an integer byte count. Returns ``0`` for ``None``."""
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
    base = parse_int(scaled, label=label, min_value=0, orig=s)
    try:
        return ovfcheck(base * multiplier)
    except OverflowError:
        raise UsageError("Invalid %s: %s" % (label, s))


def parse_jobs_spec(jobs_arg):
    """Parse ``-j`` / ``--jobs`` into ``(worker_count, is_auto)``.

    ``None``, ``"auto"``, or zero (``"0"``, ``"00"``, ``"+0"``) selects the
    online CPU count with ``is_auto=True``.
    """
    if jobs_arg is None or jobs_arg == "auto":
        return rposix.cpu_count(), True
    n = parse_int(jobs_arg, label="--jobs", min_value=0)
    if n == 0:
        return rposix.cpu_count(), True
    return n, False


def parse_jobs(jobs_arg):
    """Parse ``-j`` / ``--jobs`` into a positive worker count."""
    jobs, _ = parse_jobs_spec(jobs_arg)
    return jobs


def resolve_width(width_arg, stream, default):
    """Resolve an output column width from ``--width``, a TTY ``stream``'s
    terminal width, or ``default``."""
    if width_arg is not None:
        return parse_int(width_arg, label="--width", min_value=1)
    if stream.isatty():
        width = terminal_width(stream.fileno())
        if width > 0:
            return width
    return default


def raise_read_error(path, err):
    """Raise :class:`UsageError` describing a failed read from ``path``."""
    raise UsageError("Could not read `%s`: %s" % (path, os.strerror(err.errno)))


def open_input_stream(path, stdin, buffering=0):
    """Open ``path`` (or ``stdin`` when ``path == "-"``) as a ``streamio`` stream."""
    if path == "-":
        try:
            return fdopen_as_stream(stdin.fileno(), "rb", buffering)
        except OSError as err:
            raise UsageError(
                "Could not open `-`: %s" % (os.strerror(err.errno),)
            )
    try:
        return open_file_as_stream(path, "rb", buffering)
    except OSError as err:
        if err.errno == errno.ENOENT:
            raise UsageError("`%s` does not exist." % (path,))
        raise UsageError(
            "Could not open `%s`: %s" % (path, os.strerror(err.errno))
        )


def read_input_stream(path, stdin, buffering=0):
    """Read all bytes from ``path`` (or ``stdin`` when ``path == "-"``)."""
    stream = open_input_stream(path, stdin, buffering)
    try:
        sb = StringBuilder()
        try:
            while True:
                chunk = stream.read(65536)
                if not chunk:
                    break
                sb.append(chunk)
        except OSError as err:
            raise_read_error(path, err)
        return sb.build()
    finally:
        if path != "-":
            stream.close()
