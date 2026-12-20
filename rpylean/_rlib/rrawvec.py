"""
Unmanaged raw-memory dynamic containers for RPython:

- :class:`SatU8Table`: saturating 8-bit counter array (growable or externally-
  owned fixed buffer) with bulk saturating merge via :func:`rraw.sat_add_u8`.
- :class:`RawWordStack`: growable unmanaged ``lltype.Signed`` stack.
- :class:`TaggedU32Vec`: flat 5-byte/entry unmanaged ``(u8 tag, u32 val)``
  vector backed by demand-paged ``mmap`` arrays.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    instantiate,
    not_rpython,
    we_are_translated,
)
from rpython.rlib.rarithmetic import ovfcheck, r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib.rraw import (
    SIGNED_ARRAY as _SIGNED_ARRAY,
    U8_ARRAY as _U8_ARRAY,
    U32_ARRAY as _U32_ARRAY,
    alloc_u8 as _alloc_u8,
    alloc_u8_mmap as _alloc_u8_mmap,
    alloc_u32_mmap as _alloc_u32_mmap,
    alloc_words as _alloc_words,
    free_u8 as _free_u8,
    free_u8_mmap as _free_u8_mmap,
    free_u32_mmap as _free_u32_mmap,
    free_words as _free_words,
    grow_u8 as _grow_u8,
    grow_u8_mmap as _grow_u8_mmap,
    grow_u32_mmap as _grow_u32_mmap,
    grow_words as _grow_words,
    s32 as _s32,
    sat_add_u8 as _sat_add_u8,
    u32 as _u32,
)

MAX_CAP = sys.maxint >> 1
U8_SAT = 255


class BufferOverflowError(Exception):
    """Raised when a fixed-capacity unmanaged buffer exceeds its cap."""


class SatU8Table(object):
    """Unmanaged saturating 8-bit counter array (1 byte/slot, zero GC pressure).

    Counts saturate at 255. Supports both growable owned buffers and
    externally-owned fixed buffers (e.g. ``MAP_SHARED`` slabs).
    """

    _attrs_ = ['data', 'length', 'cap', '_freed', '_fixed']

    def __init__(self, initial_cap=4096):
        cap = initial_cap if initial_cap >= 64 else 64
        self.data = _alloc_u8(cap)
        self.length = 0
        self.cap = cap
        self._freed = False
        self._fixed = False

    def _init_fixed(self, data, cap):
        self.data = data
        self.length = 0
        self.cap = cap
        self._freed = True
        self._fixed = True

    @staticmethod
    def from_fixed_buffer(data, cap):
        """Wrap an externally-owned raw ``UCHAR`` buffer of capacity ``cap``.

        Calling :meth:`free` is a no-op (caller owns the backing buffer), and
        exceeding ``cap`` raises :class:`BufferOverflowError`.
        """
        t = instantiate(SatU8Table)
        t._init_fixed(data, cap)
        return t

    @dont_inline
    def _on_fixed_overflow(self):
        raise BufferOverflowError()

    @dont_inline
    def _on_cap_overflow(self):
        raise OverflowError("index out of range")

    @dont_inline
    def _on_negative_index(self):
        raise ValueError("negative index")

    @dont_inline
    def _grow(self, min_cap):
        if self._fixed:
            self._on_fixed_overflow()
        if min_cap < 0 or min_cap > MAX_CAP:
            self._on_cap_overflow()
        cap = self.cap
        while cap < min_cap:
            cap *= 2
        self.data = _grow_u8(self.data, self.length, cap)
        self.cap = cap

    @dont_inline
    def _ensure_slow(self, idx):
        if idx < 0:
            self._on_negative_index()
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
        if c < U8_SAT:
            self.data[idx] = rffi.cast(rffi.UCHAR, c + 1)

    @always_inline
    def bump(self, idx):
        if r_uint(idx) < r_uint(self.length):
            c = rffi.cast(lltype.Signed, self.data[idx])
            self.data[idx] = rffi.cast(
                rffi.UCHAR, c + (1 if c < U8_SAT else 0),
            )
        else:
            self._bump_slow(idx)

    @always_inline
    def get(self, idx):
        if r_uint(idx) < r_uint(self.length):
            return rffi.cast(lltype.Signed, self.data[idx])
        return 0

    def merge_from(self, src_buf, count):
        """Saturating byte-wise add of ``src_buf[:count]`` into this table."""
        if count <= 0:
            return
        self.ensure(count - 1)
        _sat_add_u8(self.data, src_buf, count)

    def free(self):
        if not self._freed:
            self._freed = True
            if self.data:
                _free_u8(self.data)
                self.data = lltype.nullptr(_U8_ARRAY)
            self.length = 0
            self.cap = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    @not_rpython
    def __eq__(self, other):
        if not isinstance(other, SatU8Table):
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

    @not_rpython
    def __ne__(self, other):
        if not isinstance(other, SatU8Table):
            return NotImplemented
        return not (self == other)


class RawWordStack(object):
    """Unmanaged growable ``lltype.Signed`` word stack (zero GC list churn)."""

    _attrs_ = ['buf', 'top', 'cap']

    def __init__(self, initial_cap=1 << 14):
        if initial_cap < 16:
            initial_cap = 16
        self.buf = _alloc_words(initial_cap)
        self.top = 0
        self.cap = initial_cap

    def free(self):
        if self.buf:
            _free_words(self.buf)
            self.buf = lltype.nullptr(_SIGNED_ARRAY)
            self.top = 0
            self.cap = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    @dont_inline
    def grow(self, stop):
        if self.cap <= 0:
            raise MemoryError()
        try:
            ncap = ovfcheck(self.cap * 2)
        except OverflowError:
            raise MemoryError()
        self.buf = _grow_words(self.buf, stop, ncap)
        self.cap = ncap
        return self.buf

    @always_inline
    def push(self, val):
        stop = self.top
        if stop == self.cap:
            buf = self.grow(stop)
        else:
            buf = self.buf
        buf[stop] = val
        self.top = stop + 1

    @always_inline
    def pop(self):
        if not we_are_translated():
            assert self.top > 0
        top = self.top - 1
        self.top = top
        return self.buf[top]


class TaggedU32Vec(object):
    """Flat 5-byte/entry unmanaged ``(u8 kind, u32 val)`` vector backed by
    demand-paged ``mmap`` arrays."""

    _attrs_ = [
        'kinds', 'vals', 'length', 'cap',
        '_k_mmap', '_v_mmap', '_max_fallback_bytes', '_freed',
    ]

    def __init__(self, initial_cap=1024, max_fallback_bytes=0):
        self._freed = True
        self.kinds = lltype.nullptr(_U8_ARRAY)
        self.vals = lltype.nullptr(_U32_ARRAY)
        self.length = 0
        self.cap = 0
        self._k_mmap = 0
        self._v_mmap = 0
        self._max_fallback_bytes = max_fallback_bytes
        cap = initial_cap if initial_cap >= 1024 else 1024
        try:
            self.kinds, self._k_mmap = _alloc_u8_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.vals, self._v_mmap = _alloc_u32_mmap(
                cap, max_fallback_bytes=max_fallback_bytes,
            )
            self.cap = cap
            self._freed = False
        except BaseException:
            self._freed = False
            self.free()
            raise

    def free(self):
        if self._freed:
            return
        self._freed = True
        if self.kinds:
            _free_u8_mmap(self.kinds, self._k_mmap)
            self.kinds = lltype.nullptr(_U8_ARRAY)
            self._k_mmap = 0
        if self.vals:
            _free_u32_mmap(self.vals, self._v_mmap)
            self.vals = lltype.nullptr(_U32_ARRAY)
            self._v_mmap = 0
        self.cap = 0
        self.length = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()

    @dont_inline
    def _on_overflow(self):
        raise OverflowError("TaggedU32Vec overflow")

    @dont_inline
    def _on_oob(self, idx):
        raise IndexError("index %d out of range (%d)" % (idx, self.length))

    @dont_inline
    def _grow(self):
        old_cap = self.cap
        if old_cap >= (1 << 30):
            self._on_overflow()
        new_cap = old_cap << 1
        mfb = self._max_fallback_bytes
        self.kinds, self._k_mmap = _grow_u8_mmap(
            self.kinds, old_cap, self._k_mmap, new_cap,
            max_fallback_bytes=mfb,
        )
        self.vals, self._v_mmap = _grow_u32_mmap(
            self.vals, old_cap, self._v_mmap, new_cap,
            max_fallback_bytes=mfb,
        )
        self.cap = new_cap

    @always_inline
    def push(self, kind, val):
        idx = self.length
        if idx >= self.cap:
            self._grow()
        self.kinds[idx] = rffi.cast(rffi.UCHAR, kind)
        self.vals[idx] = _u32(val)
        self.length = idx + 1

    @always_inline
    def get_kind(self, idx):
        if r_uint(idx) >= r_uint(self.length):
            self._on_oob(idx)
        return rffi.cast(lltype.Signed, self.kinds[idx])

    @always_inline
    def get_val(self, idx):
        if not we_are_translated():
            assert 0 <= idx < self.length
        return _s32(self.vals[idx])
