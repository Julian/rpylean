"""
A stack-safe Wadler-Lindig pretty-printing document algebra for RPython.

A ``Format`` is a tree describing a *set* of possible layouts of some text,
differing in where newlines and indentation are placed.  Given a target
line ``width``, :func:`render` picks the layout that uses the fewest lines
while keeping every line within the width where possible.

The building blocks:

* :data:`NIL` -- the empty document.
* :func:`text` / :func:`text_tag` -- a literal string carrying a syntactic-
  category tag (used downstream for syntax-highlighted output).  A string may
  contain ``"\\n"``, which is a *hard* line break: it is always emitted and
  re-indents to the current level.
* :data:`LINE` -- a *soft* line break: rendered as a single space when its
  enclosing group fits on one line, or as a newline (plus indentation) when
  it does not.
* :func:`append` / :func:`concat` / :func:`join` -- concatenation.
* :func:`nest` -- increase the indentation level of newlines inside a document.
* :func:`group` -- a flattening group: either all of its soft lines become
  spaces (if the whole group fits) or each is laid out per the group's
  behavior.
* :func:`fill` -- a group that breaks as few soft lines as possible.
* :func:`tag` -- mark a sub-document so :func:`render` reports the
  token-index range it occupied (used to place diagnostic carets).
"""

from __future__ import absolute_import

from rpylean._rlib.rtokens import FORMAT_PLAIN, NO_SPAN, PLAIN
from rpylean._rlib.rutf8 import codepoint_count

#: ``group`` behaviors.
ALL_OR_NONE = 0  # every soft line in the group breaks, or none do
FILL = 1         # break as few soft lines as possible

#: Default line width for rendering when no terminal width is known.
DEFAULT_WIDTH = 120


class Format(object):
    _attrs_ = []

    def space_step(self, fl, stack, state, w):
        """Advance `_space_upto_line` by one node; return True when finished."""
        raise NotImplementedError

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        """Advance `_Renderer.be` by one node, returning the next group stack."""
        raise NotImplementedError


class _Nil(Format):
    _attrs_ = []

    def space_step(self, fl, stack, state, w):
        return False

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        renderer.end_tags(item.active_tags)
        return renderer.with_items(group, rest_items, rest_groups)


class _Line(Format):
    _attrs_ = []

    def space_step(self, fl, stack, state, w):
        if fl:
            state.space += 1
            return state.space > w
        state.found_line = True
        return True

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        if group.flb == ALL_OR_NONE:
            if _should_flatten(group.fla):
                renderer.push_output(PLAIN.name, " ")
            else:
                renderer.push_newline(item.indent)
            renderer.end_tags(item.active_tags)
            return renderer.with_items(group, rest_items, rest_groups)
        # FILL
        if _should_flatten(group.fla):
            trial = renderer.push_group(
                FILL, rest_items, rest_groups, renderer.width - 1,
            )
            if _should_flatten(trial.head.fla):
                renderer.push_output(PLAIN.name, " ")
                renderer.end_tags(item.active_tags)
                return trial
        renderer.push_newline(item.indent)
        renderer.end_tags(item.active_tags)
        return renderer.push_group(
            FILL, rest_items, rest_groups, renderer.width,
        )


class _Text(Format):
    _attrs_ = ['tag', 'string']
    _immutable_fields_ = ['tag', 'string']

    def __init__(self, tag, string):
        self.tag = tag
        self.string = string

    def space_step(self, fl, stack, state, w):
        s = self.string
        nl = s.find("\n")
        if nl < 0:
            state.space += codepoint_count(s)
            return state.space > w
        state.found_line = True
        state.found_flat_hard = fl
        state.space += codepoint_count(s[:nl])
        return True

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        s = self.string
        nl = s.find("\n")
        if nl < 0:
            renderer.push_output(self.tag, s)
            renderer.end_tags(item.active_tags)
            return renderer.with_items(group, rest_items, rest_groups)
        # A hard line break embedded in text.
        if nl > 0:
            renderer.push_output(self.tag, s[:nl])
        renderer.push_newline(item.indent)
        if nl + 1 < len(s):
            tail_text = _Text(self.tag, s[nl + 1:])
            remainder = _WorkItem(tail_text, item.indent, item.active_tags)
            new_items = _icons(remainder, rest_items)
        else:
            renderer.end_tags(item.active_tags)
            new_items = rest_items
        if group.fla == _DISALLOW:
            return renderer.with_items(group, new_items, rest_groups)
        return renderer.push_group(
            group.flb, new_items, rest_groups, renderer.width,
        )


class _Append(Format):
    _attrs_ = ['left', 'right']
    _immutable_fields_ = ['left', 'right']

    def __init__(self, left, right):
        self.left = left
        self.right = right

    def space_step(self, fl, stack, state, w):
        stack.append((self.right, fl))
        stack.append((self.left, fl))
        return False

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        a = _WorkItem(self.left, item.indent, 0)
        b = _WorkItem(self.right, item.indent, item.active_tags)
        return renderer.with_items(
            group, _icons(a, _icons(b, rest_items)), rest_groups,
        )


class _Nest(Format):
    _attrs_ = ['indent', 'inner']
    _immutable_fields_ = ['indent', 'inner']

    def __init__(self, indent, inner):
        self.indent = indent
        self.inner = inner

    def space_step(self, fl, stack, state, w):
        stack.append((self.inner, fl))
        return False

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        inner = _WorkItem(self.inner, item.indent + self.indent, item.active_tags)
        return renderer.with_items(
            group, _icons(inner, rest_items), rest_groups,
        )


class _Group(Format):
    _attrs_ = ['inner', 'behavior']
    _immutable_fields_ = ['inner', 'behavior']

    def __init__(self, inner, behavior):
        self.inner = inner
        self.behavior = behavior

    def space_step(self, fl, stack, state, w):
        stack.append((self.inner, True))
        return False

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        inner = _WorkItem(self.inner, item.indent, item.active_tags)
        if _should_flatten(group.fla):
            return renderer.with_items(
                group, _icons(inner, rest_items), rest_groups,
            )
        tail_gs = renderer.with_items(group, rest_items, rest_groups)
        return renderer.push_group(
            self.behavior, _icons(inner, None), tail_gs, renderer.width,
        )


class _Tag(Format):
    _attrs_ = ['inner']
    _immutable_fields_ = ['inner']

    def __init__(self, inner):
        self.inner = inner

    def space_step(self, fl, stack, state, w):
        stack.append((self.inner, fl))
        return False

    def render_step(self, renderer, item, group, rest_items, rest_groups):
        renderer.start_tag()
        inner = _WorkItem(self.inner, item.indent, item.active_tags + 1)
        return renderer.with_items(
            group, _icons(inner, rest_items), rest_groups,
        )


NIL = _Nil()
LINE = _Line()


def text_tag(tag_name, string):
    """A literal ``string`` tagged with the string ``tag_name``."""
    return _Text(tag_name, string)


def text(token, string):
    """A literal ``string`` tagged with the syntactic-category ``token``."""
    return _Text(token.name, string)


def append(left, right):
    """Concatenate two documents, dropping ``NIL`` operands."""
    if left is NIL:
        return right
    if right is NIL:
        return left
    return _Append(left, right)


def concat(parts):
    """Concatenate a list of documents."""
    result = NIL
    i = len(parts) - 1
    while i >= 0:
        result = append(parts[i], result)
        i -= 1
    return result


def join(sep, parts):
    """Concatenate ``parts`` separated by ``sep``."""
    n = len(parts)
    if n == 0:
        return NIL
    result = parts[n - 1]
    i = n - 2
    while i >= 0:
        result = append(parts[i], append(sep, result))
        i -= 1
    return result


def nest(indent, inner):
    """Render ``inner`` with the indentation level increased by ``indent``."""
    return _Nest(indent, inner)


def group(inner):
    """A flattening group: all soft lines break together, or none do."""
    return _Group(inner, ALL_OR_NONE)


def fill(inner):
    """A group that breaks as few soft lines as possible."""
    return _Group(inner, FILL)


def tag(inner):
    """Mark ``inner`` for span reporting."""
    return _Tag(inner)


# -- Fitting measurement -----------------------------------------------------

class _SpaceResult(object):
    """How much horizontal space a prefix of a document needs."""

    _attrs_ = ['found_line', 'found_flat_hard', 'space']

    def __init__(self, found_line=False, found_flat_hard=False, space=0):
        #: A (soft or hard) line break was reached.
        self.found_line = found_line
        #: A hard line break was reached while measuring as flattened.
        self.found_flat_hard = found_flat_hard
        #: Columns consumed before the first line break (or the end).
        self.space = space


def _space_upto_line(f, flatten, w):
    """
    Columns ``f`` consumes up to its first line break, measured as if its
    enclosing group is ``flatten``ed, stopping once ``w`` is exceeded.
    """
    state = _SpaceResult()
    stack = [(f, flatten)]
    while stack:
        cur, fl = stack.pop()
        if cur.space_step(fl, stack, state, w):
            return state
    return state


# -- Work lists (purely-functional cons stacks) ------------------------------
#
# Two distinct cons types so RPython can give each list a single element
# type: one of `_WorkItem`, one of `_WorkGroup`.

class _ItemCons(object):
    _attrs_ = ['head', 'tail']
    _immutable_fields_ = ['head', 'tail']

    def __init__(self, head, tail):
        self.head = head   # a _WorkItem
        self.tail = tail   # an _ItemCons, or None


class _GroupCons(object):
    _attrs_ = ['head', 'tail']
    _immutable_fields_ = ['head', 'tail']

    def __init__(self, head, tail):
        self.head = head   # a _WorkGroup
        self.tail = tail   # a _GroupCons, or None


def _icons(head, tail):
    return _ItemCons(head, tail)


def _gcons(head, tail):
    return _GroupCons(head, tail)


# Flatten-allowability states for a work group.
_DISALLOW = -1     # outside any group; never flatten
_ALLOW_FALSE = 0   # in a group, but it does not fit -> do not flatten
_ALLOW_TRUE = 1    # in a group that fits -> flatten


class _WorkItem(object):
    _attrs_ = ['f', 'indent', 'active_tags']

    def __init__(self, f, indent, active_tags):
        self.f = f
        self.indent = indent
        #: Number of open tags to close once this item is fully rendered.
        self.active_tags = active_tags


class _WorkGroup(object):
    _attrs_ = ['fla', 'flb', 'items']

    def __init__(self, fla, flb, items):
        self.fla = fla        # one of the _ALLOW_*/_DISALLOW states
        self.flb = flb        # ALL_OR_NONE or FILL
        self.items = items    # an _ItemCons list of _WorkItem (or None)


def _should_flatten(fla):
    return fla == _ALLOW_TRUE


def _space_upto_line_groups(groups, w):
    """Measure a ``_GroupCons`` list of work groups up to the first line break."""
    space = 0
    g = groups
    while g is not None:
        wg = g.head
        flatten = _should_flatten(wg.fla)
        it = wg.items
        while it is not None:
            r = _space_upto_line(it.head.f, flatten, w)
            if r.space > w or r.found_line:
                return _SpaceResult(
                    found_line=r.found_line,
                    found_flat_hard=r.found_flat_hard,
                    space=space + r.space,
                )
            space += r.space
            w -= r.space
            it = it.tail
        g = g.tail
    return _SpaceResult(space=space)


class _Renderer(object):
    _attrs_ = ['width', 'out', 'column', 'tag_depth', 'span_start', 'span_end']

    def __init__(self, width):
        self.width = width
        self.out = []          # list of (tag, text) tuples
        self.column = 0
        self.tag_depth = 0
        self.span_start = -1
        self.span_end = -1

    def push_output(self, tag, s):
        self.out.append((tag, s))
        self.column += codepoint_count(s)

    def push_newline(self, indent):
        if indent < 0:
            indent = 0
        self.out.append((PLAIN.name, "\n" + " " * indent))
        self.column = indent

    def start_tag(self):
        if self.span_start == -1:
            self.span_start = len(self.out)
        self.tag_depth += 1

    def end_tags(self, count):
        for _ in range(count):
            if self.tag_depth > 0:
                self.tag_depth -= 1
                if self.tag_depth == 0 and self.span_start != -1 \
                        and self.span_end == -1:
                    self.span_end = len(self.out)

    def push_group(self, flb, items, gs, w):
        """
        Decide whether the group ``items`` (followed by the remaining work
        ``gs``) fits within ``w``, and push it onto ``gs`` accordingly.
        """
        k = self.column
        budget = w - k
        # Measure the group as it would render if allowed to flatten:
        # ALL_OR_NONE measures flattened; FILL measures only to its next line.
        measure_fla = _ALLOW_TRUE if flb == ALL_OR_NONE else _ALLOW_FALSE
        measure_group = _WorkGroup(measure_fla, flb, items)
        r = _space_upto_line_groups(_gcons(measure_group, None), budget)
        if r.space > budget or r.found_line:
            rprime_space = r.space
        else:
            r2 = _space_upto_line_groups(gs, budget - r.space)
            rprime_space = r.space + r2.space
        fits = (not r.found_flat_hard) and rprime_space <= budget
        fla = _ALLOW_TRUE if fits else _ALLOW_FALSE
        return _gcons(_WorkGroup(fla, flb, items), gs)

    def with_items(self, g, items, rest_groups):
        """Replace ``g``'s items, returning the new group stack."""
        return _gcons(_WorkGroup(g.fla, g.flb, items), rest_groups)

    def be(self, gs):
        while gs is not None:
            g = gs.head
            if g.items is None:
                gs = gs.tail
                continue
            item = g.items.head
            gs = item.f.render_step(self, item, g, g.items.tail, gs.tail)


def render(f, width=DEFAULT_WIDTH):
    """
    Render ``f`` at the given line ``width``.

    Returns ``(tokens, span)`` where ``tokens`` is a list of ``(tag, text)``
    pairs and ``span`` is the ``(start, end)`` token-index range covered by
    the :func:`tag`-ged sub-document (or :data:`NO_SPAN` if none).
    """
    r = _Renderer(width)
    root_item = _WorkItem(f, 0, 0)
    root_group = _WorkGroup(_DISALLOW, ALL_OR_NONE, _icons(root_item, None))
    r.be(_gcons(root_group, None))
    if r.span_start != -1 and r.span_end != -1:
        return r.out, (r.span_start, r.span_end)
    return r.out, NO_SPAN


def pretty(f, width=DEFAULT_WIDTH):
    """Render ``f`` at ``width`` columns as a plain string."""
    tokens, _ = render(f, width)
    return FORMAT_PLAIN(tokens)
