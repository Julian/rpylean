"""
The kernel: terms as flat records in unmanaged memory, addressed by
integer handles, and the checker that reduces, infers and compares them.

Implementation lives in the `rpylean._machine` package; this module
re-exports the public and test-visible symbols.
"""

from rpylean._machine import (
    _SPARE,
    Machine,
    acquire,
    release,
    reset_spare,
)
from rpylean._machine._ll import (
    _ANON_FVAR,
    _CHECKED_PERM,
    _DB_SEEN_TAG,
    _LEAF_INFER_PROMOTE,
    _LEAF_INFER_SEEN,
    _LF_CASES,
    INVALID,
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    M_CHECKED_GEN,
    M_EQV,
    M_INFER,
    M_WHNF,
    M_WHNF_CORE,
    M_WHNF_CORE_CHEAP,
    MEMO_SLOTS,
    IntMap,
    IntSet,
    PairMap,
    SubstMemo,
    U32Map,
    _canonical_const,
    _canonical_sort,
    _s32,
    _u32,
    is_leaf,
    leaf_handle,
    leaf_index,
    rec_handle,
    rec_index,
)
from rpylean._machine._store import TermStore

__all__ = [
    "INVALID",
    "KIND_APP",
    "KIND_FORALL",
    "KIND_LAMBDA",
    "KIND_LET",
    "KIND_PAIR",
    "KIND_PROJ",
    "MEMO_SLOTS",
    "M_CHECKED_GEN",
    "M_EQV",
    "M_INFER",
    "M_WHNF",
    "M_WHNF_CORE",
    "M_WHNF_CORE_CHEAP",
    "IntMap",
    "IntSet",
    "Machine",
    "PairMap",
    "SubstMemo",
    "TermStore",
    "U32Map",
    "acquire",
    "is_leaf",
    "leaf_handle",
    "leaf_index",
    "rec_handle",
    "rec_index",
    "release",
    "reset_spare",
]
