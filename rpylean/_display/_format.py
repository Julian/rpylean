"""
Process-wide rendering width and diagnostic walk budget for `rpylean._display`,
re-exporting the Wadler-style document algebra from ``rpylean._rlib.rformat``.
"""

from rpylean._rlib.rformat import (  # noqa: F401
    DEFAULT_WIDTH,
    LINE,
    NIL,
    append,
    concat,
    fill,
    group,
    join,
    nest,
    pretty,
    render,
    tag,
    text,
)


class _RenderWidth(object):
    """Holds the process-wide rendering width (a mutable int box)."""

    _attrs_ = ['width']

    def __init__(self):
        self.width = DEFAULT_WIDTH


#: The width `rpylean._display._pretty` renders declarations at. The CLI sets
#: this once at startup from ``--width`` or the detected terminal size.
RENDER_WIDTH = _RenderWidth()


def get_render_width():
    """Return the current process-wide rendering width."""
    return RENDER_WIDTH.width


def set_render_width(width):
    """Set the process-wide rendering width."""
    RENDER_WIDTH.width = width


class using_width(object):
    """Temporarily set the process-wide rendering width within a ``with`` block."""

    _attrs_ = ['_width', '_prev']

    def __init__(self, width):
        self._width = width
        self._prev = DEFAULT_WIDTH

    def __enter__(self):
        self._prev = RENDER_WIDTH.width
        RENDER_WIDTH.width = self._width
        return self._width

    def __exit__(self, *args):
        RENDER_WIDTH.width = self._prev


class _RenderBudget(object):
    """
    A walk bound for diagnostic rendering.

    Pretty-printing un-shares the expression DAG: every occurrence of a
    shared subterm is walked again, so rendering a failing declaration
    whose value is a heavily-shared reduction product can take effectively
    forever — and none of it ticks the wall-time guard. Diagnostic entry
    points arm the budget; `_sub` spends one unit per subexpression visit
    and cuts the walk off with an ellipsis when it runs out.
    `remaining == -1` means unlimited (the REPL / `dump` paths, where the
    caller asked for the full term).
    """

    _attrs_ = ['remaining']

    def __init__(self):
        self.remaining = -1


_RENDER_BUDGET = _RenderBudget()

#: Subexpression visits allowed per rendered diagnostic — generous
#: enough for the megabyte-scale statements BVDecide lemmas print,
#: while bounding the un-shared walk.
_DIAGNOSTIC_RENDER_LIMIT = 200000


class using_render_budget(object):
    """Temporarily arm the diagnostic render-visit budget within a ``with`` block."""

    _attrs_ = ['_limit', '_prev']

    def __init__(self, limit=_DIAGNOSTIC_RENDER_LIMIT):
        self._limit = limit
        self._prev = -1

    def __enter__(self):
        self._prev = _RENDER_BUDGET.remaining
        _RENDER_BUDGET.remaining = self._limit
        return self._limit

    def __exit__(self, *args):
        _RENDER_BUDGET.remaining = self._prev
