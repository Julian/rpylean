"""
The kernel: packed `Expr` records in unmanaged memory (`ExprArena`), addressed
by unboxed `ExprId` integers, and the pooled checker that reduces, infers,
and compares them.

Implementation lives in the `rpylean._kernel` package; this module re-exports
the public kernel facade.
"""

from rpylean._kernel._arena import ExprArena
from rpylean._kernel._checker import (
    KernelChecker,
    acquire,
    check_declaration,
    release,
    reset_spare,
)
from rpylean._kernel._inductive import recursors_of
from rpylean._kernel._ll import (
    is_leaf,
    leaf_index,
    rec_index,
)

__all__ = [
    "ExprArena",
    "KernelChecker",
    "acquire",
    "check_declaration",
    "is_leaf",
    "leaf_index",
    "rec_index",
    "recursors_of",
    "release",
    "reset_spare",
]
