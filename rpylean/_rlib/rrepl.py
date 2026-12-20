"""
A mini-framework for interactive command-driven REPLs in RPython.

Sibling to :mod:`rpylean._rlib.rcli`: provides command registration with
aliases and arity checks, whitespace command dispatch, built-in ``help`` /
``quit`` commands, and an interactive TTY/pipe loop wired with
:mod:`rpylean._rlib.rlineedit` history and TAB completion.
"""

from __future__ import absolute_import

from rpython.rlib.listsort import TimSort
from rpython.rlib.rfile import create_stdio

from rpylean._rlib import rlineedit
from rpylean._rlib.rterminal import ANSI_RESET
from rpylean._rlib.rtokens import (
    FORMAT_PLAIN,
    PLAIN,
    TokenWriter,
    writer_from_arg,
)


class Quit(Exception):
    """Raised by a command to unwind out of the REPL loop with an exit code."""

    _attrs_ = ['exit_code']

    def __init__(self, exit_code=0):
        self.exit_code = exit_code


#: Either 0 or 1 arguments.
OPTIONAL = -2


class _CommandCompleter(rlineedit.Completer):
    """Default completer matching registered REPL command names."""

    _attrs_ = ['_commands']

    def __init__(self, commands):
        self._commands = commands

    def complete(self, prefix):
        return [name for name in self._commands if name.startswith(prefix)]


class REPL(object):
    """Command registry and interactive loop for an RPython REPL."""

    _attrs_ = [
        'prompt', 'app_name', 'default_command',
        '_commands', '_help', '_prompt_token', '_error_token',
        '_prompt_ansi', '_color_formatter',
    ]

    def __init__(
        self,
        prompt="> ",
        app_name=None,
        default_command="help",
        prompt_token=None,
        error_token=None,
        color_formatter=None,
        add_builtins=True,
    ):
        self.prompt = prompt
        self.app_name = app_name
        self.default_command = default_command
        self._commands = {}
        self._help = {}
        self._prompt_token = prompt_token if prompt_token is not None else PLAIN
        self._error_token = error_token
        self._prompt_ansi = (
            self._prompt_token.ansi_prefix
            if self._prompt_token.ansi_prefix is not None
            else ""
        )
        self._color_formatter = (
            color_formatter if color_formatter is not None else FORMAT_PLAIN
        )
        if add_builtins:
            self._register_builtins()

    def _register_builtins(self):
        help_map = self._help

        @self.command(["help", "commands", "?"], help="Show the available REPL commands.")
        def _help_cmd(ctx, args, stdin, stdoutw, stderrw):
            keys = help_map.keys()
            TimSort(keys).sort()
            for cmd in keys:
                stdoutw.write_plain(cmd)
                stdoutw.write_plain(": ")
                stdoutw.write_plain(help_map[cmd])
                stdoutw.write_plain("\n")

        @self.command(["exit", "quit"], help="Quit the REPL.")
        def _quit_cmd(ctx, args, stdin, stdoutw, stderrw):
            raise Quit()

    def command(self, names, nargs=0, help=None):
        """Decorator registering a command handler under one or more ``names``."""
        assert help is not None, "No help given for command %r" % names
        assert nargs in (0, 1, OPTIONAL), "Unsupported nargs: %r" % nargs
        commands = self._commands
        help_map = self._help
        error_token = self._error_token
        expected_str = str(nargs) if nargs > 0 else "no"

        def _register(fn):
            assert names, "No names given for command %r" % fn.__name__
            primary = names[0]
            help_map[primary] = help

            def wrapper(ctx, args, stdin, stdoutw, stderrw):
                if nargs != OPTIONAL and len(args) != nargs:
                    msg = "%s takes %s arguments, got %d.\n" % (
                        primary,
                        expected_str,
                        len(args),
                    )
                    if error_token is not None:
                        stderrw.write([error_token.emit(msg)])
                    else:
                        stderrw.write_plain(msg)
                    return None
                return fn(ctx, args, stdin, stdoutw, stderrw)

            wrapper.__name__ = "repl_cmd_" + primary
            for name in names:
                assert name not in commands, "Duplicate command name: %r" % name
                commands[name] = wrapper
            return wrapper

        return _register

    def matching_commands(self, prefix):
        """Return registered command names starting with ``prefix``."""
        return [name for name in self._commands if name.startswith(prefix)]

    def dispatch(self, ctx, line, stdin, stdoutw, stderrw):
        """Run a single REPL command line, returning ``0`` or ``1``.

        Returns ``0`` if the line was blank or matched a registered command,
        or ``1`` if the command name was unknown. ``quit``/``exit`` raises
        :class:`Quit`.
        """
        stripped = line.strip()
        if not stripped:
            return 0
        i = 0
        n = len(stripped)
        while i < n and stripped[i] not in " \t\r\n":
            i += 1
        cmd = stripped[:i]
        fn = self._commands.get(cmd, None)
        if fn is None:
            stderrw.write_plain("Unknown command: %s\n" % cmd)
            return 1
        args = []
        if i < n:
            rest = stripped[i:].strip()
            if rest:
                args = [rest]
        fn(ctx, args, stdin, stdoutw, stderrw)
        return 0

    def editor_prompt(self, editor, use_color=True):
        """Build the prompt string formatted for ``editor`` (readline vs libedit)."""
        if not use_color or not self._prompt_ansi:
            return self.prompt
        return editor.format_prompt(self._prompt_ansi, self.prompt, ANSI_RESET)

    def _make_writer(self, color, stream):
        if self._color_formatter is FORMAT_PLAIN and not color:
            return TokenWriter(stream, FORMAT_PLAIN)
        return writer_from_arg(color, stream, self._color_formatter)

    def interact(self, ctx, color="auto", completer=None, stdio=None):
        """Run the interactive REPL loop on ``stdio`` (default ``create_stdio()``)."""
        if stdio is None:
            stdio = create_stdio()
        stdin, stdout, stderr = stdio
        stdoutw = self._make_writer(color, stdout)
        stderrw = self._make_writer(color, stderr)

        editor = (
            rlineedit.try_open(app_name=self.app_name)
            if stdin.isatty() else None
        )
        prompt = ""
        if editor is not None:
            use_color = stdoutw.formatter is not FORMAT_PLAIN
            prompt = self.editor_prompt(editor, use_color)
            active_completer = (
                completer if completer is not None
                else _CommandCompleter(self._commands)
            )
            editor.enable_completer(active_completer)
            editor.load_history()

        last = self.default_command

        try:
            while True:
                if editor is None:
                    stdoutw.write([self._prompt_token.emit(self.prompt)])
                    stdoutw.flush()
                    try:
                        line = stdin.readline()
                    except KeyboardInterrupt:
                        continue
                    if not line:
                        return 0
                else:
                    stdoutw.flush()
                    stderrw.flush()
                    try:
                        maybe = editor.readline(prompt)
                    except KeyboardInterrupt:
                        continue
                    if maybe is None:
                        stdoutw.write_plain("\n")
                        stdoutw.flush()
                        return 0
                    line = maybe
                    if line.strip():
                        editor.add_history(line)

                cmd_line = line.strip()
                if not cmd_line:
                    if not last:
                        continue
                    cmd_line = last

                last = cmd_line
                try:
                    self.dispatch(ctx, cmd_line, stdin, stdoutw, stderrw)
                except Quit as err:
                    return err.exit_code
        finally:
            if editor is not None:
                try:
                    editor.save_history()
                finally:
                    editor.close()
