"""
GC-free open-addressed integer hash tables and sets in unmanaged memory.

Provides :class:`IntMap`, :class:`IntSet`, :class:`U32Map`, and
:class:`PairMap` backed by raw C arrays with sparse dirty-list clearing
(avoiding ``memset`` churn on small resets) and optional capacity limits for
bounded caches. :func:`mix_int` and :class:`U32Map` assume 64-bit
``lltype.Signed``.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, dont_inline, we_are_translated
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib.rraw import make_raw_array_ops


_SIGNED_ARRAY = rffi.CArray(lltype.Signed)
_alloc_words, _free_words, _zero_words, _ = make_raw_array_ops(
    _SIGNED_ARRAY, lltype.Signed, 0, "rawmap_words",
)

#: Maximum entries cleared via the sparse dirty list in ``_RawOpenTable``
#: before falling back to a full array ``memset``.
_DIRTY_CAP = 4096
_U32_KEY_LIMIT = 1 << 31
_U32_VAL_MASK = 0xFFFFFFFF


@always_inline
def mix_int(k):
    """Single-multiply SplitMix finalizer for integer hash keys."""
    x = r_uint(k)
    x = (x ^ (x >> 30)) * r_uint(0xbf58476d1ce4e5b9)
    x ^= x >> 27
    return intmask(x)


class _RawOpenTable(object):
    """Shared unmanaged open-addressed hash table storage with sparse dirty
    clearing for :class:`IntMap`, :class:`IntSet`, and :class:`U32Map`."""

    _attrs_ = ['entries', 'dirty', '_dirty_count', 'mask', 'size', 'keep_cap']

    def _init_raw(self, capacity, keep_cap, words_per_slot):
        cap = 2
        while cap < capacity:
            cap <<= 1
        kcap = cap
        while kcap < keep_cap:
            kcap <<= 1
        self.keep_cap = kcap
        entries = _alloc_words(cap * words_per_slot)
        try:
            dirty = _alloc_words(_DIRTY_CAP)
        except MemoryError:
            _free_words(entries)
            raise
        self.entries = entries
        self.dirty = dirty
        self._dirty_count = 0
        self.mask = cap - 1
        self.size = 0

    @always_inline
    def _clear_raw(self, words_per_slot):
        sz = self.size
        if sz == 0:
            self._dirty_count = 0
            return
        cap = self.mask + 1
        if cap > self.keep_cap and sz * 8 < cap:
            new_cap = self.keep_cap
            new_entries = _alloc_words(new_cap * words_per_slot)
            _free_words(self.entries)
            self.entries = new_entries
            self.mask = new_cap - 1
        elif self._dirty_count >= 0:
            entries = self.entries
            dirty = self.dirty
            dc = self._dirty_count
            i = 0
            while i < dc:
                entries[dirty[i]] = 0
                i += 1
        else:
            _zero_words(self.entries, cap * words_per_slot)
        self.size = 0
        self._dirty_count = 0

    @always_inline
    def _record_dirty(self, off):
        dc = self._dirty_count
        if dc >= 0:
            if dc < _DIRTY_CAP:
                self.dirty[dc] = off
                self._dirty_count = dc + 1
            else:
                self._dirty_count = -1

    def free(self):
        if self.mask >= 0:
            _free_words(self.entries)
            _free_words(self.dirty)
            self.mask = -1
            self.size = 0
            self._dirty_count = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()


class IntMap(_RawOpenTable):
    """
    An open-addressed ``int -> int`` map in unmanaged memory. Keys must be
    non-zero (zero marks an empty slot). Key and value are interleaved in
    a single array so probes touch one cache line, and small populations
    clear via a dirty-offset list without ``memset`` or shrink/grow churn.
    """

    _attrs_ = ['limit']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15, limit=0):
        self._init_raw(capacity, keep_cap, 2)
        self.limit = limit

    def clear(self):
        self._clear_raw(2)

    @always_inline
    def get(self, key, default):
        if not we_are_translated():
            assert key != 0
        mask = self.mask
        entries = self.entries
        i = mix_int(key) & mask
        while True:
            off = i << 1
            k = entries[off]
            if k == key:
                return entries[off + 1]
            if k == 0:
                return default
            i = (i + 1) & mask

    def set(self, key, val):
        if not we_are_translated():
            assert key != 0
        if (self.size + 1) * 2 > self.mask + 1:
            self._grow()
        mask = self.mask
        entries = self.entries
        i = mix_int(key) & mask
        while True:
            off = i << 1
            k = entries[off]
            if k == key:
                entries[off + 1] = val
                return
            if k == 0:
                entries[off] = key
                entries[off + 1] = val
                self._record_dirty(off)
                self.size += 1
                return
            i = (i + 1) & mask

    def _grow(self):
        old_cap = self.mask + 1
        if self.limit > 0 and old_cap >= self.limit:
            _zero_words(self.entries, old_cap << 1)
            self.size = 0
            self._dirty_count = 0
            return
        old_entries = self.entries
        cap = old_cap * 2
        entries = _alloc_words(cap << 1)
        mask = cap - 1
        i = 0
        end = old_cap << 1
        while i < end:
            k = old_entries[i]
            if k != 0:
                j = mix_int(k) & mask
                while entries[j << 1] != 0:
                    j = (j + 1) & mask
                off = j << 1
                entries[off] = k
                entries[off + 1] = old_entries[i + 1]
            i += 2
        self.entries = entries
        self.mask = mask
        self._dirty_count = -1
        _free_words(old_entries)


class IntSet(_RawOpenTable):
    """
    A compact word-per-slot open-addressed set of non-zero signed integer
    keys, with sparse clearing and an optional capacity limit for pure caches.
    """

    _attrs_ = ['limit']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15, limit=0):
        self._init_raw(capacity, keep_cap, 1)
        self.limit = limit

    def clear(self):
        self._clear_raw(1)

    @always_inline
    def contains(self, key):
        if not we_are_translated():
            assert key != 0
        mask = self.mask
        entries = self.entries
        i = mix_int(key) & mask
        while True:
            k = entries[i]
            if k == key:
                return True
            if k == 0:
                return False
            i = (i + 1) & mask

    def add(self, key):
        if not we_are_translated():
            assert key != 0
        if (self.size + 1) * 2 > self.mask + 1:
            self._grow()
        mask = self.mask
        entries = self.entries
        i = mix_int(key) & mask
        while True:
            k = entries[i]
            if k == key:
                return
            if k == 0:
                entries[i] = key
                self._record_dirty(i)
                self.size += 1
                return
            i = (i + 1) & mask

    def _grow(self):
        old_cap = self.mask + 1
        if self.limit > 0 and old_cap >= self.limit:
            _zero_words(self.entries, old_cap)
            self.size = 0
            self._dirty_count = 0
            return
        old_entries = self.entries
        cap = old_cap * 2
        entries = _alloc_words(cap)
        mask = cap - 1
        i = 0
        while i < old_cap:
            k = old_entries[i]
            if k != 0:
                j = mix_int(k) & mask
                while entries[j] != 0:
                    j = (j + 1) & mask
                entries[j] = k
            i += 1
        self.entries = entries
        self.mask = mask
        self._dirty_count = -1
        _free_words(old_entries)


class U32Map(_RawOpenTable):
    """
    A compact 8-byte/slot open-addressed map for positive 31-bit keys ->
    unsigned 32-bit values (``(key << 32) | val``). Halves cache footprint
    versus :class:`IntMap`, falling back losslessly to a lazy :class:`IntMap`
    for out-of-range keys (values must fit in unsigned 32 bits).
    """

    _attrs_ = ['overflow']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15):
        self._init_raw(capacity, keep_cap, 1)
        self.overflow = None

    def clear(self):
        if self.overflow is not None:
            self.overflow.clear()
        self._clear_raw(1)

    @dont_inline
    def _get_overflow(self, key, default):
        if self.overflow is not None:
            return self.overflow.get(key, default)
        return default

    @always_inline
    def get(self, key, default):
        if not we_are_translated():
            assert key > 0
        if key >= _U32_KEY_LIMIT:
            return self._get_overflow(key, default)
        mask = self.mask
        entries = self.entries
        i = mix_int(key) & mask
        while True:
            entry = entries[i]
            if (entry >> 32) == key:
                return entry & _U32_VAL_MASK
            if entry == 0:
                return default
            i = (i + 1) & mask

    @dont_inline
    def _set_overflow(self, key, val):
        ov = self.overflow
        if ov is None:
            ov = self.overflow = IntMap(1 << 8)
        ov.set(key, val)

    def set(self, key, val):
        if not we_are_translated():
            assert key > 0
            assert 0 <= val <= _U32_VAL_MASK
        if key >= _U32_KEY_LIMIT:
            self._set_overflow(key, val)
            return
        if (self.size + 1) * 2 > self.mask + 1:
            self._grow()
        mask = self.mask
        entries = self.entries
        packed = (key << 32) | val
        i = mix_int(key) & mask
        while True:
            entry = entries[i]
            if (entry >> 32) == key:
                entries[i] = packed
                return
            if entry == 0:
                entries[i] = packed
                self._record_dirty(i)
                self.size += 1
                return
            i = (i + 1) & mask

    def _grow(self):
        old_cap = self.mask + 1
        old_entries = self.entries
        cap = old_cap * 2
        entries = _alloc_words(cap)
        mask = cap - 1
        i = 0
        while i < old_cap:
            entry = old_entries[i]
            if entry != 0:
                j = mix_int(entry >> 32) & mask
                while entries[j] != 0:
                    j = (j + 1) & mask
                entries[j] = entry
            i += 1
        self.entries = entries
        self.mask = mask
        self._dirty_count = -1
        _free_words(old_entries)

    def free(self):
        if self.overflow is not None:
            self.overflow.free()
            self.overflow = None
        _RawOpenTable.free(self)


class PairMap(object):
    """
    An open-addressed ``(int, int) -> int`` map in unmanaged memory. The
    first half of a key must be non-zero (zero marks an empty slot).
    """

    _attrs_ = ['keys', 'vals', 'mask', 'size', 'initial', 'limit']

    def __init__(self, capacity=1 << 10, limit=0):
        cap = 2
        while cap < capacity:
            cap <<= 1
        self.initial = cap
        self.limit = limit
        keys = _alloc_words(cap * 2)
        try:
            vals = _alloc_words(cap)
        except MemoryError:
            _free_words(keys)
            raise
        self.keys = keys
        self.vals = vals
        self.mask = cap - 1
        self.size = 0

    def clear(self):
        """Forget every entry, shrinking back to ``initial`` if sparse."""
        cap = self.mask + 1
        if cap > self.initial and self.size * 8 < cap:
            new_cap = self.initial
            new_keys = _alloc_words(new_cap * 2)
            try:
                new_vals = _alloc_words(new_cap)
            except MemoryError:
                _free_words(new_keys)
                raise
            _free_words(self.keys)
            _free_words(self.vals)
            self.keys = new_keys
            self.vals = new_vals
            self.mask = new_cap - 1
        elif self.size > 0:
            _zero_words(self.keys, cap * 2)
        self.size = 0

    def get(self, k1, k2, default):
        if not we_are_translated():
            assert k1 != 0
        mask = self.mask
        keys = self.keys
        i = mix_int(k1 ^ mix_int(k2)) & mask
        while True:
            k = keys[i * 2]
            if k == k1 and keys[i * 2 + 1] == k2:
                return self.vals[i]
            if k == 0:
                return default
            i = (i + 1) & mask

    def set(self, k1, k2, val):
        if not we_are_translated():
            assert k1 != 0
        if (self.size + 1) * 2 > self.mask + 1:
            self._grow()
        mask = self.mask
        keys = self.keys
        i = mix_int(k1 ^ mix_int(k2)) & mask
        while True:
            k = keys[i * 2]
            if k == k1 and keys[i * 2 + 1] == k2:
                self.vals[i] = val
                return
            if k == 0:
                keys[i * 2] = k1
                keys[i * 2 + 1] = k2
                self.vals[i] = val
                self.size += 1
                return
            i = (i + 1) & mask

    def _grow(self):
        if self.limit > 0 and self.mask + 1 >= self.limit:
            _zero_words(self.keys, (self.mask + 1) * 2)
            self.size = 0
            return
        old_keys = self.keys
        old_vals = self.vals
        old_cap = self.mask + 1
        cap = old_cap * 2
        keys = _alloc_words(cap * 2)
        try:
            vals = _alloc_words(cap)
        except MemoryError:
            _free_words(keys)
            raise
        mask = cap - 1
        i = 0
        while i < old_cap:
            k1 = old_keys[i * 2]
            if k1 != 0:
                k2 = old_keys[i * 2 + 1]
                j = mix_int(k1 ^ mix_int(k2)) & mask
                while keys[j * 2] != 0:
                    j = (j + 1) & mask
                keys[j * 2] = k1
                keys[j * 2 + 1] = k2
                vals[j] = old_vals[i]
            i += 1
        self.keys = keys
        self.vals = vals
        self.mask = mask
        _free_words(old_keys)
        _free_words(old_vals)

    def free(self):
        if self.mask >= 0:
            _free_words(self.keys)
            _free_words(self.vals)
            self.mask = -1
            self.size = 0

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.free()
