"""
Extra RPython standard library.

Could in theory move upstream if desired.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, not_rpython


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


@not_rpython
def r_dict_eq(left, right):
    # r_dict doesn't define sane __eq__
    return (
        len(left) == len(right)
        and all(k in right and right[k] == v for k, v in left.iteritems())
    )
