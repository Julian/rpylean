"""
Unmanaged saturating 8-bit expression reference-count table and low-level
index validation helpers shared by the SWAR and general lean4export parsers.
"""

import sys

from rpython.rlib.objectmodel import (
    always_inline, dont_inline, specialize, we_are_translated,
)
from rpython.rlib.rarithmetic import r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean import objects
from rpylean.exceptions import MalformedLine


_RC_U8_ARRAY = rffi.CArray(rffi.UCHAR)
_RC_SAT = 255
_MAX_DIV10 = sys.maxint // 10
_MAX_MOD10 = sys.maxint % 10
_MAX_CAP = sys.maxint >> 1


@dont_inline
def _bad_index(what, idx):
    return MalformedLine("invalid %s index %d" % (what, idx))


@always_inline
def _get_name(names, idx):
    if idx < 0 or idx >= len(names):
        raise _bad_index("name", idx)
    assert idx >= 0
    return names[idx]


@always_inline
def _get_level(levels, idx):
    if idx < 0 or idx >= len(levels):
        raise _bad_index("level", idx)
    assert idx >= 0
    return levels[idx]


class RefCountTable(object):
    """
    Unmanaged saturating 8-bit expression reference-count table (1 byte/slot,
    zero GC pressure). Counts saturate at 255 (pinned for the rest of the file;
    <0.02% of expressions in real corpora), cutting memory and cache traffic 4x
    versus 32-bit counters. Pre-sized from file length and explicitly freed
    after streaming completes.
    """

    _attrs_ = ['data', 'length', 'cap', '_freed']

    def __init__(self, initial_cap=4096):
        cap = initial_cap if initial_cap >= 64 else 64
        self.data = lltype.malloc(_RC_U8_ARRAY, cap, flavor='raw', zero=True)
        self.length = 0
        self.cap = cap
        self._freed = False

    @dont_inline
    def _grow(self, min_cap):
        if min_cap < 0 or min_cap > _MAX_CAP:
            raise MalformedLine("expr index out of range")
        cap = self.cap
        while cap < min_cap:
            cap *= 2
        new_data = lltype.malloc(_RC_U8_ARRAY, cap, flavor='raw', zero=True)
        used = self.length
        if used > 0:
            if we_are_translated():
                rffi.c_memcpy(
                    rffi.cast(rffi.VOIDP, new_data),
                    rffi.cast(rffi.CONST_VOIDP, self.data),
                    used * rffi.sizeof(rffi.UCHAR),
                )
            else:
                i = 0
                while i < used:
                    new_data[i] = self.data[i]
                    i += 1
        lltype.free(self.data, flavor='raw')
        self.data = new_data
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
    def set_zero(self, idx):
        self.ensure(idx)
        self.data[idx] = rffi.cast(rffi.UCHAR, 0)

    @always_inline
    def get(self, idx):
        if r_uint(idx) < r_uint(self.length):
            return rffi.cast(lltype.Signed, self.data[idx])
        return 0

    @always_inline
    def dec(self, idx):
        if idx < 0 or idx >= self.length:
            raise _bad_index("expr", idx)
        c = rffi.cast(lltype.Signed, self.data[idx])
        if r_uint(c - 1) < r_uint(_RC_SAT - 1):
            c -= 1
            self.data[idx] = rffi.cast(rffi.UCHAR, c)
            return c
        if c == 0:
            raise _bad_index("expr", idx)
        return _RC_SAT

    def free(self):
        if not self._freed:
            lltype.free(self.data, flavor='raw')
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


#: Write-only placeholder handed back by `EnvironmentBuilder.ref_expr` during
#: the counting pre-pass (`start_scan`), where sub-expressions are built only
#: to tally references and immediately discarded.
_SCAN_SCAFFOLD = objects._mk_bvar(0)


@specialize.call_location()
def _register_at(table, idx, value, placeholder):
    if idx < 0:
        raise _bad_index("table", idx)
    n = len(table)
    if idx == n:
        table.append(value)
    elif idx < n:
        table[idx] = value
    else:
        while len(table) < idx:
            table.append(placeholder)
        table.append(value)
