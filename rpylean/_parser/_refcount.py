"""
Unmanaged saturating 8-bit expression reference-count table and low-level
index validation helpers shared by the SWAR and general lean4export parsers.
"""

import sys

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    instantiate,
    specialize,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib.rraw import (
    alloc_u8 as _alloc_u8,
    free_u8 as _free_u8,
    grow_u8 as _grow_u8,
    u32 as _u32,
)
from rpylean.exceptions import MalformedLine

_RC_SAT = 255
_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10
_MAX_CAP = sys.maxint >> 1


@dont_inline
def _raise_bad_index(what, idx):
    raise MalformedLine("invalid %s index %d" % (what, idx))


@always_inline
def _get_name(names, idx):
    if r_uint(idx) >= r_uint(len(names)):
        _raise_bad_index("name", idx)
    assert idx >= 0
    return names[idx]


@always_inline
def _get_level(levels, idx):
    if r_uint(idx) >= r_uint(len(levels)):
        _raise_bad_index("level", idx)
    assert idx >= 0
    return levels[idx]


class _PrescanOverflow(Exception):
    """Raised when a fixed-capacity shared prescan table exceeds its cap."""


class RefCountTable(object):
    """
    Unmanaged saturating 8-bit expression reference-count table (1 byte/slot,
    zero GC pressure). Counts saturate at 255 (pinned for the rest of the file;
    <0.02% of expressions in real corpora), cutting memory and cache traffic 4x
    versus 32-bit counters. Pre-sized from file length and explicitly freed
    after streaming completes.
    """

    _attrs_ = ['data', 'length', 'cap', '_freed', '_fixed']

    def __init__(self, initial_cap=4096):
        cap = initial_cap if initial_cap >= 64 else 64
        self.data = _alloc_u8(cap)
        self.length = 0
        self.cap = cap
        self._freed = False
        self._fixed = False

    @staticmethod
    def from_fixed_buffer(data, cap):
        """Wrap an externally-owned raw ``UCHAR`` buffer of capacity ``cap``.

        Calling ``free()`` is a no-op (caller owns the backing buffer), and
        exceeding ``cap`` raises ``_PrescanOverflow`` instead of reallocating.
        """
        t = instantiate(RefCountTable)
        t.data = data
        t.length = 0
        t.cap = cap
        t._freed = True
        t._fixed = True
        return t

    @dont_inline
    def _grow(self, min_cap):
        if self._fixed:
            raise _PrescanOverflow()
        if min_cap < 0 or min_cap > _MAX_CAP:
            raise MalformedLine("expr index out of range")
        cap = self.cap
        while cap < min_cap:
            cap *= 2
        self.data = _grow_u8(self.data, self.length, cap)
        self.cap = cap

    @dont_inline
    def _ensure_slow(self, idx):
        if idx < 0:
            raise MalformedLine("negative expr index")
        if idx >= self.cap:
            self._grow(idx + 1)
        self.length = idx + 1

    @always_inline
    def ensure(self, idx):
        if r_uint(idx) >= r_uint(self.length):
            if idx == self.length and idx < self.cap:
                self.length = idx + 1
            else:
                self._ensure_slow(idx)

    @dont_inline
    def _bump_slow(self, idx):
        self._ensure_slow(idx)
        c = rffi.cast(lltype.Signed, self.data[idx])
        if c < _RC_SAT:
            self.data[idx] = rffi.cast(rffi.UCHAR, c + 1)

    @dont_inline
    def _record2_slow(self, eidx, a, b):
        self.ensure(eidx)
        self.bump(a)
        self.bump(b)

    @always_inline
    def bump(self, idx):
        if r_uint(idx) < r_uint(self.length):
            c = rffi.cast(lltype.Signed, self.data[idx])
            self.data[idx] = rffi.cast(
                rffi.UCHAR, c + (1 if c < _RC_SAT else 0),
            )
        else:
            self._bump_slow(idx)

    @always_inline
    def get(self, idx):
        if r_uint(idx) < r_uint(self.length):
            return rffi.cast(lltype.Signed, self.data[idx])
        return 0

    def free(self):
        if not self._freed:
            _free_u8(self.data)
            self._freed = True

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    def __eq__(self, other):
        if not isinstance(other, RefCountTable):
            return NotImplemented
        if self.length != other.length:
            return False
        i = 0
        n = self.length
        while i < n:
            if (rffi.cast(lltype.Signed, self.data[i])
                    != rffi.cast(lltype.Signed, other.data[i])):
                return False
            i += 1
        return True

    def __ne__(self, other):
        if not isinstance(other, RefCountTable):
            return NotImplemented
        return not (self == other)


class ParallelDagTarget(RefCountTable):
    """Per-worker target for parallel `FlatDAG` pre-parsing: extends a
    fixed-buffer `RefCountTable` with a shared `MAP_SHARED` `FlatDAG.nodes`
    array and a per-worker `MAP_SHARED` remainder byte buffer for lines not
    handled directly by the parallel workers."""

    _attrs_ = [
        'nodes', 'nodes_cap', 'rem_buf', 'rem_len', 'rem_cap',
        'name_nodes', 'names_cap', 'str_buf', 'str_len', 'str_cap', 'slice_idx',
    ]

    @staticmethod
    def create(
        rc_data, rc_cap, nodes, nodes_cap, rem_buf, rem_cap,
        name_nodes, names_cap, str_buf, str_cap, slice_idx,
    ):
        t = instantiate(ParallelDagTarget)
        t.data = rc_data
        t.length = 0
        t.cap = rc_cap
        t._freed = True
        t._fixed = True
        t.nodes = nodes
        t.nodes_cap = nodes_cap
        t.rem_buf = rem_buf
        t.rem_len = 0
        t.rem_cap = rem_cap
        t.name_nodes = name_nodes
        t.names_cap = names_cap
        t.str_buf = str_buf
        t.str_len = 0
        t.str_cap = str_cap
        t.slice_idx = slice_idx
        return t

    @always_inline
    def try_set_name_str(self, nidx, pre, line, start, slen):
        """Record a string `Name` into `MAP_SHARED` `FlatNames` layout,
        returning False if the string exceeds the worker's fixed buffer."""
        off = self.str_len
        if slen >= 0x10000000 or off + slen > self.str_cap:
            return False
        if slen > 0:
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, rffi.ptradd(self.str_buf, off)),
                rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(line, start)),
                rffi.cast(rffi.SIZE_T, slen),
            )
        self.str_len = off + slen
        base = nidx * 3
        nn = self.name_nodes
        nn[base] = _u32((pre + 1) << 1)
        nn[base + 1] = _u32((self.slice_idx << 28) | slen)
        nn[base + 2] = _u32(off)
        return True

    @always_inline
    def set_name_num(self, nidx, pre, id_val):
        """Record a numeric `Name` into `MAP_SHARED` `FlatNames` layout."""
        base = nidx * 3
        nn = self.name_nodes
        nn[base] = _u32(((pre + 1) << 1) | 1)
        nn[base + 1] = _u32((id_val >> 32) & 0xFFFFFFFF)
        nn[base + 2] = _u32(id_val & 0xFFFFFFFF)

    def append_rem_raw(self, buf, start, end):
        n = end - start
        if n <= 0:
            return
        cur = self.rem_len
        if cur + n > self.rem_cap:
            raise _PrescanOverflow()
        rffi.c_memcpy(
            rffi.cast(rffi.VOIDP, rffi.ptradd(self.rem_buf, cur)),
            rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(buf, start)),
            n,
        )
        self.rem_len = cur + n

    def append_rem_nl_raw(self, buf, start, end):
        n = end - start
        if n <= 0:
            return
        cur = self.rem_len
        if cur + n + 1 > self.rem_cap:
            raise _PrescanOverflow()
        rffi.c_memcpy(
            rffi.cast(rffi.VOIDP, rffi.ptradd(self.rem_buf, cur)),
            rffi.cast(rffi.CONST_VOIDP, rffi.ptradd(buf, start)),
            n,
        )
        self.rem_buf[cur + n] = '\n'
        self.rem_len = cur + n + 1


@specialize.call_location()
def _register_at(table, idx, value, placeholder):
    if idx < 0:
        _raise_bad_index("table", idx)
    n = len(table)
    if idx == n:
        table.append(value)
    elif idx < n:
        table[idx] = value
    else:
        while len(table) < idx:
            table.append(placeholder)
        table.append(value)
