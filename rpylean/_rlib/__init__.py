"""
Extra RPython standard library.

Could in theory move upstream if desired.
"""

from __future__ import absolute_import

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    not_rpython,
    specialize,
)


class count(object):
    """
    An equivalent of ``itertools.count``.

    Especially useful because RPython does not support mutating
    global variables.
    """

    _attrs_ = ['count']

    def __init__(self, start=0):
        self.count = start

    @always_inline
    def next(self):
        value = self.count
        self.count = value + 1
        return value

    @always_inline
    def next_bounded(self, limit):
        """Return the next value while ``< limit``, else ``-1`` without advancing."""
        value = self.count
        if value < limit:
            self.count = value + 1
            return value
        return -1


@always_inline
@specialize.call_location()
def new_fixed_list(size, fill):
    """Allocate a fixed-size GC list pre-filled with ``fill``."""
    res = [fill] * size
    make_sure_not_resized(res)
    return res


@dont_inline
@specialize.call_location()
def grow_fixed_list(old, count, fill):
    """Double a fixed-size GC list, preserving ``old[:count]``."""
    old_len = len(old)
    new_cap = old_len * 2 if old_len > 0 else 1
    new = [fill] * new_cap
    make_sure_not_resized(new)
    i = 0
    while i < count:
        new[i] = old[i]
        i += 1
    return new


@specialize.call_location()
def fill_fixed_list(lst, stop, fill=None, start=0):
    """Overwrite ``lst[start:stop]`` in place with ``fill``."""
    i = start
    while i < stop:
        lst[i] = fill
        i += 1


@specialize.call_location()
def set_padded(table, idx, value, placeholder):
    """Assign ``table[idx] = value``, padding gaps with ``placeholder`` so
    RPython preserves homogeneous non-Optional list typing. Raises
    ``IndexError`` if ``idx < 0``."""
    if idx < 0:
        raise IndexError("negative index")
    n = len(table)
    if idx == n:
        table.append(value)
    elif idx < n:
        table[idx] = value
    else:
        while len(table) < idx:
            table.append(placeholder)
        table.append(value)


@not_rpython
def attach_methods(cls, holder):
    """Copy non-dunder attributes from ``holder`` onto ``cls`` at import time,
    allowing acyclic module layers to attach methods post-definition."""
    for k, v in holder.__dict__.iteritems():
        if not k.startswith("__") and k != "_attrs_" and k != "_immutable_fields_":
            setattr(cls, k, v)


@not_rpython
def r_dict_eq(left, right):
    # r_dict doesn't define sane __eq__
    return (
        len(left) == len(right)
        and all(k in right and right[k] == v for k, v in left.iteritems())
    )
