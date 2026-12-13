"""
Shared handle and record-kind tag definitions for `ExprArena` (`rpylean._kernel`)
and `ScalarVM` (`rpylean._scalar`).

A handle is a tagged machine int:
  - bit 0 set: a leaf, index ``h >> 1`` into the leaf table.
  - bit 0 clear and non-zero: a record, index ``(h >> 1) - 1``.
  - zero (`INVALID`): empty sentinel for every table.
"""

from rpython.rlib.objectmodel import always_inline


INVALID = 0


@always_inline
def is_leaf(h):
    return (h & 1) == 1


@always_inline
def leaf_index(h):
    return h >> 1


@always_inline
def rec_index(h):
    return (h >> 1) - 1


@always_inline
def rec_id(i):
    return (i + 1) << 1


@always_inline
def leaf_id(j):
    return (j << 1) | 1


KIND_APP = 1      # 1-arg: a = fn, b = arg (fn is never KIND_APP/KIND_APPS)
KIND_APPS = 2     # n-arg (n >= 2): a = head, b = off in app_args, info = (sz << 24) | n
KIND_LAMBDA = 3   # a = binder type, b = body; info = 1-based Binder index
KIND_FORALL = 4   # a = binder type, b = body; info = 1-based Binder index
KIND_PROJ = 5     # a = struct, b = packed (name_id, field_index); info = name_id
KIND_LET = 6      # a = type, b = PAIR(value, body); info = name_id
KIND_PAIR = 7     # a = value, b = body (auxiliary to KIND_LET)
