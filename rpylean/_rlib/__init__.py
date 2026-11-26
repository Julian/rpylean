"""
Extra RPython standard library.

Could in theory move upstream if desired.
"""


from rpython.rlib.objectmodel import not_rpython


class count(object):
    """
    An equivalent of `itertools.count`.

    Especially useful because RPython does not support mutating
    global variables.
    """

    _attrs_ = ['count']

    def __init__(self):
        self.count = 0

    def next(self):
        count, self.count = self.count, self.count + 1
        return count


@not_rpython
def r_dict_eq(left, right):
    # r_dict doesn't define sane __eq__
    return (
        len(left) == len(right)
        and all(k in right and right[k] == v for k, v in left.iteritems())
    )
