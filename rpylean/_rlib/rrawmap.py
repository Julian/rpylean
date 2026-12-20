"""
Open-addressed integer hash tables, sets, packed-key helpers, and epoch caches
for RPython.

Provides unmanaged raw-memory tables (:class:`IntMap`, :class:`IntSet`,
:class:`U32Map`, :class:`PairMap`, :class:`TripleMap`) with sparse dirty-list
clearing and optional capacity limits for bounded caches, plus the GC-managed
pointer-free :class:`OpenIndexTable` for interned object pools and 2-way epoch
cache helpers (:func:`epoch_cache2_get`, :func:`epoch_cache2_put`). The 64-bit
mixers, packed-key helpers, :class:`U32Map`, :class:`TripleMap`, and
:class:`OpenIndexTable` assume 64-bit ``lltype.Signed``.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, dont_inline, we_are_translated
from rpython.rlib.rarithmetic import intmask, r_uint

from rpylean._rlib import new_fixed_list
from rpylean._rlib.rraw import (
    IS_64BIT as _IS_64BIT,
    alloc_words as _alloc_words,
    free_words as _free_words,
    s32 as _s32,
    zero_words as _zero_words,
)

#: Maximum entries cleared via the sparse dirty list in ``_RawOpenTable``
#: before falling back to a full array ``memset``.
_DIRTY_CAP = 4096
_U32_KEY_LIMIT = 1 << 31
_U32_VAL_MASK = 0xFFFFFFFF
_WIDE_TRIPLE_C_BITS = 24
_WIDE_TRIPLE_C = 1 << _WIDE_TRIPLE_C_BITS
_WIDE_TRIPLE_B = (r_uint(1) << 39) if _IS_64BIT else (r_uint(1) << 7)


@always_inline
def mix_int(k):
    """Single-multiply SplitMix finalizer for integer hash keys."""
    x = r_uint(k)
    x = (x ^ (x >> 30)) * r_uint(0xbf58476d1ce4e5b9)
    x ^= x >> 27
    return intmask(x)


@always_inline
def mix_int_fast(k):
    """Lighter single-multiply mixer for compact (<= 42-bit) packed keys."""
    x = r_uint(k) * r_uint(0xbf58476d1ce4e5b9)
    return intmask(x ^ (x >> 27))


@always_inline
def mix_3ints(a, b, c):
    """64-bit SplitMix64 mixer for an integer triple ``(a, b, c)``."""
    x = (
        (r_uint(a) * r_uint(0x9e3779b97f4a7c15))
        ^ (r_uint(b) * r_uint(0xbf58476d1ce4e5b9))
        ^ (r_uint(c) * r_uint(0x94d049bb133111eb))
    )
    x ^= x >> 32
    return intmask(x)


@always_inline
def hash_u32_slice(seed, buf, start, n):
    """64-bit hash of ``(seed, buf[start:start + n])`` over a raw ``U32_ARRAY``."""
    if n == 2:
        x = (r_uint(seed) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x *= r_uint(0xbf58476d1ce4e5b9)
    elif n == 3:
        x = (r_uint(seed) * r_uint(0x9e3779b97f4a7c15)) ^ (
            (r_uint(_s32(buf[start])) << 32) | r_uint(_s32(buf[start + 1]))
        )
        x = (x * r_uint(0xbf58476d1ce4e5b9)) ^ r_uint(_s32(buf[start + 2]))
        x *= r_uint(0x94d049bb133111eb)
    else:
        x = (r_uint(seed) * r_uint(0x9e3779b97f4a7c15)) ^ r_uint(n)
        k = 0
        limit = n - 1
        while k < limit:
            pair = (
                (r_uint(_s32(buf[start + k])) << 32)
                | r_uint(_s32(buf[start + k + 1]))
            )
            x = (x ^ pair) * r_uint(0xbf58476d1ce4e5b9)
            k += 2
        if k < n:
            x = (x ^ r_uint(_s32(buf[start + k]))) * r_uint(0x94d049bb133111eb)
    x ^= x >> 32
    return intmask(x)


@always_inline
def pack_pair_31(a, b):
    """Pack two non-negative 31-bit ints into one 62-bit key, or ``0`` on
    overflow (or when ``a == b == 0``; callers passing ``(0, 0)`` should handle
    ``0`` as uncacheable/miss)."""
    if r_uint(a | b) >= r_uint(1 << 31):
        return 0
    return (a << 31) | b


@always_inline
def pack_sym_pair_31(a, b):
    """Pack an unordered pair of non-negative 31-bit ints, or ``0`` on
    overflow (or when ``a == b == 0``)."""
    if r_uint(a | b) >= r_uint(1 << 31):
        return 0
    return ((a << 31) | b) if a < b else ((b << 31) | a)


@always_inline
def pack_triple(a, b, c):
    """Pack non-negative ``(a, b, c)`` with ``a > 0``, ``a < 2^25``,
    ``b < 2^25``, ``c < 2^13`` into one non-zero 63-bit key, or ``0`` on
    overflow (signalling :class:`TripleMap` wide fallback)."""
    if r_uint(a | b) >= r_uint(1 << 25) or r_uint(c) >= r_uint(1 << 13):
        return 0
    return (a << 38) | (b << 13) | c


@always_inline
def epoch_cache2_get(table, slot_base, key):
    """2-way set-associative lookup in a 4-word/set raw ``SIGNED_ARRAY`` cache.

    Each set holds ``[k0, v0, k1, v1]`` starting at ``slot_base``. Returns ``0``
    on miss.
    """
    if table[slot_base] == key:
        return table[slot_base + 1]
    if table[slot_base + 2] == key:
        return table[slot_base + 3]
    return 0


@always_inline
def epoch_cache2_put(table, slot_base, key, base_gen, val):
    """2-way set-associative insert with O(1) epoch invalidation in a 4-word/set
    raw ``SIGNED_ARRAY`` cache (keys pack ``(gen << 32) | id``). Stale entries
    with ``(k >> 32) < base_gen`` are overwritten before evicting live slots."""
    k0 = table[slot_base]
    k1 = table[slot_base + 2]
    if k0 == key:
        table[slot_base + 1] = val
        return
    if k1 == key:
        table[slot_base + 3] = val
        return
    if (k0 >> 32) < base_gen:
        table[slot_base] = key
        table[slot_base + 1] = val
        return
    if (k1 >> 32) < base_gen:
        table[slot_base + 2] = key
        table[slot_base + 3] = val
        return
    table[slot_base + 2] = k0
    table[slot_base + 3] = table[slot_base + 1]
    table[slot_base] = key
    table[slot_base + 1] = val


class _RawOpenTable(object):
    """Shared unmanaged open-addressed hash table storage with sparse dirty
    clearing for :class:`IntMap`, :class:`IntSet`, :class:`U32Map`, and
    :class:`PairMap`."""

    _attrs_ = ['entries', 'dirty', '_dirty_count', 'mask', 'size', 'keep_cap']
    _words_per_slot = 1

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

    @always_inline
    def _commit_grow(self, entries, mask, old_entries):
        self.entries = entries
        self.mask = mask
        self._dirty_count = -1
        _free_words(old_entries)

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


class _BoundedOpenTable(_RawOpenTable):
    """`_RawOpenTable` subclass with optional capacity-limit eviction."""

    _attrs_ = ['limit']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15, limit=0):
        self._init_raw(capacity, keep_cap, self._words_per_slot)
        self.limit = limit

    def clear(self):
        self._clear_raw(self._words_per_slot)

    def _evict_if_at_limit(self, old_cap):
        if self.limit > 0 and old_cap >= self.limit:
            _zero_words(self.entries, old_cap * self._words_per_slot)
            self.size = 0
            self._dirty_count = 0
            return True
        return False


class IntMap(_BoundedOpenTable):
    """
    An open-addressed ``int -> int`` map in unmanaged memory. Keys must be
    non-zero (zero marks an empty slot). Key and value are interleaved in
    a single array so probes touch one cache line, and small populations
    clear via a dirty-offset list without ``memset`` or shrink/grow churn.
    """

    _attrs_ = []
    _words_per_slot = 2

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
        if self._evict_if_at_limit(old_cap):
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
        self._commit_grow(entries, mask, old_entries)


class IntSet(_BoundedOpenTable):
    """
    A compact word-per-slot open-addressed set of non-zero signed integer
    keys, with sparse clearing and an optional capacity limit for pure caches.
    """

    _attrs_ = []
    _words_per_slot = 1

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
        if self._evict_if_at_limit(old_cap):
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
        self._commit_grow(entries, mask, old_entries)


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
        self._commit_grow(entries, mask, old_entries)

    def free(self):
        if self.overflow is not None:
            self.overflow.free()
            self.overflow = None
        _RawOpenTable.free(self)


class PairMap(_BoundedOpenTable):
    """
    An open-addressed ``(int, int) -> int`` map in unmanaged memory. The
    first half of a key must be non-zero (zero marks an empty slot). Keys
    and value are interleaved (3 words per slot) in a single array so probes
    touch one cache line, and small populations clear via a dirty-offset
    list without ``memset`` or shrink/grow churn.
    """

    _attrs_ = []
    _words_per_slot = 3

    @always_inline
    def get(self, k1, k2, default):
        if not we_are_translated():
            assert k1 != 0
        mask = self.mask
        entries = self.entries
        i = mix_int(k1 ^ mix_int(k2)) & mask
        while True:
            off = i * 3
            k = entries[off]
            if k == k1 and entries[off + 1] == k2:
                return entries[off + 2]
            if k == 0:
                return default
            i = (i + 1) & mask

    def set(self, k1, k2, val):
        if not we_are_translated():
            assert k1 != 0
        if (self.size + 1) * 2 > self.mask + 1:
            self._grow()
        mask = self.mask
        entries = self.entries
        i = mix_int(k1 ^ mix_int(k2)) & mask
        while True:
            off = i * 3
            k = entries[off]
            if k == k1 and entries[off + 1] == k2:
                entries[off + 2] = val
                return
            if k == 0:
                entries[off] = k1
                entries[off + 1] = k2
                entries[off + 2] = val
                self._record_dirty(off)
                self.size += 1
                return
            i = (i + 1) & mask

    def _grow(self):
        old_cap = self.mask + 1
        if self._evict_if_at_limit(old_cap):
            return
        old_entries = self.entries
        cap = old_cap * 2
        entries = _alloc_words(cap * 3)
        mask = cap - 1
        i = 0
        end = old_cap * 3
        while i < end:
            k1 = old_entries[i]
            if k1 != 0:
                k2 = old_entries[i + 1]
                j = mix_int(k1 ^ mix_int(k2)) & mask
                while entries[j * 3] != 0:
                    j = (j + 1) & mask
                off = j * 3
                entries[off] = k1
                entries[off + 1] = k2
                entries[off + 2] = old_entries[i + 2]
            i += 3
        self._commit_grow(entries, mask, old_entries)


class TripleMap(IntMap):
    """
    Bounded open-addressed ``(a, b, c) -> val`` integer cache (``a > 0``, ``0``
    marks absent). Triples fitting in :func:`pack_triple` live directly in the
    underlying 2-word/slot :class:`IntMap`; wider triples with non-negative
    ``b < 2^39`` and ``c < 2^24`` spill lazily into a :class:`PairMap` keyed on
    ``(a, (b << 24) | c)``. Triples exceeding those wide bounds are skipped
    (pure cache semantics: ``get_wide`` returns ``0``, ``set_wide`` is a no-op).
    """

    _attrs_ = ['wide']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15, limit=0):
        IntMap.__init__(self, capacity, keep_cap=keep_cap, limit=limit)
        self.wide = None

    @always_inline
    def get_packed(self, key, a, b, c):
        if key != 0:
            return self.get(key, 0)
        return self.get_wide(a, b, c)

    @always_inline
    def set_packed(self, key, a, b, c, val):
        if key != 0:
            self.set(key, val)
        else:
            self.set_wide(a, b, c, val)

    def get_wide(self, a, b, c):
        wide = self.wide
        if (
            wide is None
            or a == 0
            or r_uint(b) >= _WIDE_TRIPLE_B
            or r_uint(c) >= r_uint(_WIDE_TRIPLE_C)
        ):
            return 0
        return wide.get(a, (b << _WIDE_TRIPLE_C_BITS) | c, 0)

    def set_wide(self, a, b, c, val):
        if (
            a == 0
            or r_uint(b) >= _WIDE_TRIPLE_B
            or r_uint(c) >= r_uint(_WIDE_TRIPLE_C)
        ):
            return
        wide = self.wide
        if wide is None:
            wcap = self.limit if (0 < self.limit < (1 << 10)) else (1 << 10)
            wide = self.wide = PairMap(wcap, keep_cap=wcap, limit=self.limit)
        wide.set(a, (b << _WIDE_TRIPLE_C_BITS) | c, val)

    def clear(self):
        IntMap.clear(self)
        if self.wide is not None:
            self.wide.free()
            self.wide = None

    def count(self):
        wide = self.wide
        if wide is None:
            return self.size
        return self.size + wide.size

    def free(self):
        IntMap.free(self)
        if self.wide is not None:
            self.wide.free()
            self.wide = None


class OpenIndexTable(object):
    """Pointer-free GC open-addressed index table for interned object pools.

    Stores ``(hash31 << 32) | (entry_idx + 1)`` in a fixed-size ``list[int]``
    while subclasses hold a typed dense append-only ``entries`` list
    (``insert_index`` expects dense ``0, 1, 2, ...`` indices and non-negative
    31-bit hashes ``0 <= h <= 0x7FFFFFFF``), avoiding GC card-marking storms on
    random inserts and pointer chasing on misses and resizes. Assumes 64-bit
    ``lltype.Signed``.
    """

    _attrs_ = ['indexes', 'mask']

    def __init__(self, initial_cap):
        cap = 2
        while cap < initial_cap:
            cap <<= 1
        self.indexes = new_fixed_list(cap, 0)
        self.mask = cap - 1

    @dont_inline
    def _grow(self):
        old = self.indexes
        new_cap = (self.mask + 1) * 2
        new_mask = new_cap - 1
        ni = new_fixed_list(new_cap, 0)
        for v in old:
            if v != 0:
                h = intmask(r_uint(v) >> 32)
                slot = (h ^ (h >> 15)) & new_mask
                while ni[slot] != 0:
                    slot = (slot + 1) & new_mask
                ni[slot] = v
        self.indexes = ni
        self.mask = new_mask

    def insert_index(self, h, idx):
        if not we_are_translated():
            assert 0 <= h <= 0x7FFFFFFF
            assert idx >= 0
        indexes = self.indexes
        mask = self.mask
        if (idx + 1) * 2 > mask + 1:
            self._grow()
            indexes = self.indexes
            mask = self.mask
        slot = (h ^ (h >> 15)) & mask
        while indexes[slot] != 0:
            slot = (slot + 1) & mask
        indexes[slot] = (h << 32) | (idx + 1)
