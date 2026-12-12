"""
Streaming per-declaration pretty-printers for `rpylean check`.
"""

from __future__ import print_function

from rpylean._display._pretty import decl_tokens, name_tokens
from rpylean._display._tokens import (
    ERROR, FORMAT_PLAIN, HEAT_0, HEAT_1, HEAT_2, HEAT_3, HEAT_4, PLAIN,
)
from rpylean._rlib.rcli import UsageError
from rpylean._rlib.rjson import escape as _json_escape


#: Heat levels for streaming printers, ordered cool -> hot. Each entry is
#: ``(token, glyph)``. Glyphs are 5 visually distinct ASCII chars so the
#: magnitude survives ``--color=no``; colors layer on top via the token
#: when the writer is in ANSI mode.
_HEAT_LEVELS = [
    (HEAT_0, "."),
    (HEAT_1, ":"),
    (HEAT_2, "o"),
    (HEAT_3, "O"),
    (HEAT_4, "#"),
]


def _heat_level(elapsed):
    """Pick an index into ``_HEAT_LEVELS`` from one decl's elapsed wall time."""
    if elapsed < 0.001:
        return 0
    elif elapsed < 0.01:
        return 1
    elif elapsed < 0.1:
        return 2
    elif elapsed < 1.0:
        return 3
    return 4


class Printer(object):
    """
    A streaming pretty-printer for declarations being type-checked.

    Subclasses override ``before`` (called just before a decl is checked)
    and/or ``after`` (called with the ``CheckResult`` once the check returns).
    """

    _attrs_ = ['writer']

    def __init__(self, writer):
        self.writer = writer

    def before(self, env, decl):
        """Run just before ``decl`` is type-checked."""

    def after(self, env, decl, result):
        """Run just after ``decl`` is type-checked, with its ``CheckResult``."""

    @staticmethod
    def needs_expr_ast(pp_str):
        """Return True if ``pp_str`` pretty-prints declaration `Expr` ASTs
        (requiring binder-name-preserving `Expr` parsing instead of `FlatDAG`)."""
        return pp_str == "all" or pp_str == "decls" or pp_str == "declarations"

    @staticmethod
    def from_str(pp_str, writer):
        """Construct a Printer from a CLI string, or return None for 'none'."""
        if pp_str == "all" or pp_str == "decls" or pp_str == "declarations":
            return _DeclPrinter(writer)
        elif pp_str == "name" or pp_str == "names":
            return _NamePrinter(writer)
        elif pp_str == "dots":
            return _DotPrinter(writer)
        elif pp_str == "timing":
            return _TimingPrinter(writer)
        elif pp_str == "jsonl":
            return _JSONLPrinter(writer)
        elif pp_str is None or pp_str == "none":
            return None
        else:
            raise UsageError("Unknown pretty print choice: %s" % (pp_str,))


class _DeclPrinter(Printer):
    _attrs_ = []

    def before(self, env, decl):
        self.writer.writeline(decl_tokens(decl, env.declarations, dag=env.dag))


class _NamePrinter(Printer):
    """Print ``name ... `` before, then ``OK`` / ``FAIL`` after the check."""

    _attrs_ = []

    def before(self, env, decl):
        self.writer.write(name_tokens(decl.name, env.declarations))
        self.writer.write([PLAIN.emit(" ... ")])
        self.writer.flush()

    def after(self, env, decl, result):
        if result.error is None:
            self.writer.writeline([PLAIN.emit("OK")])
        else:
            self.writer.writeline([ERROR.emit("FAIL")])
        self.writer.flush()


class _DotPrinter(Printer):
    """One glyph per decl, colored by wall time."""

    _attrs_ = []

    def after(self, env, decl, result):
        token, glyph = _HEAT_LEVELS[_heat_level(result.elapsed)]
        self.writer.write([token.emit(glyph)])
        self.writer.flush()


class _TimingPrinter(_NamePrinter):
    """Stream ``name ... elapsed`` per decl (extends ``_NamePrinter``)."""

    _attrs_ = []

    def after(self, env, decl, result):
        timing = "%fs" % (result.elapsed,)
        if result.error is None:
            self.writer.writeline([PLAIN.emit(timing)])
        else:
            self.writer.writeline(
                [PLAIN.emit(timing + " "), ERROR.emit("FAIL")],
            )
        self.writer.flush()


class _JSONLPrinter(Printer):
    """One JSON object per checked decl, newline delimited."""

    _attrs_ = []

    def after(self, env, decl, result):
        if result.error is None:
            status = "\"ok\":true"
        else:
            status = "\"ok\":false,\"error\":\"%s\"" % (
                _json_escape(FORMAT_PLAIN(result.error.tokens())),
            )
        line = (
            "{\"name\":\"%s\",%s,"
            "\"elapsed\":%f,"
            "\"gc_elapsed\":%f,"
            "\"bytes_allocated\":%d,"
            "\"live_memory\":%d,"
            "\"peak_growth\":%d}\n"
        ) % (
            _json_escape(decl.name.str()),
            status,
            result.elapsed,
            result.gc_elapsed,
            result.bytes_allocated,
            result.live_memory,
            result.peak_growth,
        )
        self.writer.write([PLAIN.emit(line)])
        self.writer.flush()
