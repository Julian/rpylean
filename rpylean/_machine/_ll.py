"""
Low-level handle layout, unmanaged C array primitives, level helpers,
COW caches, and open-addressed hash tables for `rpylean._machine`.
"""

from rpython.rlib.objectmodel import (
    always_inline,
    dont_inline,
    r_dict,
    we_are_translated,
)
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rlib.rstack import stack_almost_full
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean.exceptions import DeepRecursion
from rpylean.objects import (
    Binder,
    Name,
    PROP,
    FVar,
    LevelParam,
    LevelSucc,
    _CANON_BIT,
    _canonical_const,
    _canonical_sort,
    _expr_id_hash,
    _expr_is,
)


# ---- Handles --------------------------------------------------------------
#
# A handle is a tagged machine int. Bit 0 set: a leaf, index `h >> 1`
# into the leaf table. Bit 0 clear and non-zero: a record, index
# `(h >> 1) - 1`. Zero never names anything, so it doubles as the empty
# marker of every table.

INVALID = 0

#: Shared placeholder binder used by `TermStore` / `Machine` during warm
#: checking (`record_nodes=False`), where binder names and styles do not affect
#: soundness and any error re-checks cold with `record_nodes=True` for exact
#: diagnostics. Keeps `TermStore.infos` and `store.leaves` from pinning dead
#: theorem AST subtrees across warm epochs.
_ANON_BINDER = Binder.default(Name.ANONYMOUS, PROP)

#: Shared sentinel `FVar` stored in `TermStore.leaves` for anonymous binder
#: openings when `record_nodes=False`, avoiding per-binder `FVar` allocations
#: and `_fvar_uid` hash insertions; `export_term` lazily materializes a unique
#: `FVar` if ever exported.
_ANON_FVAR = FVar(_ANON_BINDER)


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
def rec_handle(i):
    return (i + 1) << 1


@always_inline
def leaf_handle(j):
    return (j << 1) | 1


# ---- Records --------------------------------------------------------------
#
# Four 32-bit words per record: word 0 packs `kind` (bits 0..2), `has_fvar`
# (bit 3), and `loose_bvar_range` (bits 4..31); words 1-2 hold two
# kind-specific fields (`F_A`, `F_B`); word 3 (`F_INFO`) packs `size` (top
# 8 bits) and an auxiliary info/name index (low 24 bits).

KIND_APP = 1      # a = fn, b = arg
KIND_LAMBDA = 2   # a = binder type, b = body; info = 1-based Binder index
KIND_FORALL = 3   # a = binder type, b = body; info = 1-based Binder index
KIND_PROJ = 4     # a = struct, b = packed (name_id, field_index); info = name_id
KIND_LET = 5      # a = type, b = PAIR(value, body); info = name_id
KIND_PAIR = 6     # a = value, b = body (auxiliary to KIND_LET)

F_A = 1
F_B = 2
F_INFO = 3
_KIND_MASK = 7
_INFO_MASK = 0xFFFFFF
_SIZE_SHIFT = 24
_HEAVY_ENC = 255
_PROJ_SHIFT = 10
_PROJ_MASK = (1 << _PROJ_SHIFT) - 1
_PROJ_OVF_NAME = _PROJ_MASK
_PROJ_OVF_BASE = _PROJ_OVF_NAME << _PROJ_SHIFT

# Per-record memo slots (parallel to the records, 0 = not yet known).
MEMO_SLOTS = 6
M_WHNF_CORE = 0
M_WHNF = 1
M_INFER = 2
M_CHECKED_GEN = 3
M_WHNF_CORE_CHEAP = 4
M_EQV = 5
#: High bit set in `M_WHNF_CORE_CHEAP` on a `_LF_DELTA` `KIND_APP` record to
#: cache its one-step `try_unfold_head` result. Any record carrying this tag is
#: a delta-headed `KIND_APP` and therefore already in `whnf_core` normal form
#: (both full and cheap).
_UNFOLD_TAG = 0x80000000
_UNFOLD_MASK = 0x7FFFFFFF

_SIGNED_ARRAY = rffi.CArray(lltype.Signed)
_U32_ARRAY = rffi.CArray(rffi.UINT)
_I32_ARRAY = rffi.CArray(rffi.INT)
_NO_INFO = 0


@always_inline
def _u32(x):
    return rffi.cast(rffi.UINT, x)


@always_inline
def _i32(x):
    return rffi.cast(rffi.INT, x)


@always_inline
def _s32(x):
    return rffi.cast(lltype.Signed, x)


@always_inline
def _si32(x):
    return rffi.cast(lltype.Signed, x)


def _make_raw_array_ops(arr_type, elem_type, zero_val, suffix, with_uninit=False):
    def alloc(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=True)

    def free(arr):
        lltype.free(arr, flavor='raw')

    def zero(arr, n):
        if n <= 0:
            return
        if we_are_translated():
            rffi.c_memset(
                rffi.cast(rffi.VOIDP, arr), 0, n * rffi.sizeof(elem_type),
            )
        else:
            i = 0
            while i < n:
                arr[i] = zero_val
                i += 1

    def grow(arr, used, cap):
        new = alloc(cap)
        if we_are_translated():
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new), rffi.cast(rffi.CONST_VOIDP, arr),
                used * rffi.sizeof(elem_type),
            )
        else:
            i = 0
            while i < used:
                new[i] = arr[i]
                i += 1
        free(arr)
        return new

    alloc.__name__ = "_alloc_" + suffix
    free.__name__ = "_free_" + suffix
    zero.__name__ = "_zero_" + suffix
    grow.__name__ = "_grow_" + suffix
    if not with_uninit:
        return alloc, free, zero, grow

    def alloc_uninit(n):
        return lltype.malloc(arr_type, n, flavor='raw', zero=False)

    def grow_uninit(arr, used, cap):
        new = alloc_uninit(cap)
        if we_are_translated():
            rffi.c_memcpy(
                rffi.cast(rffi.VOIDP, new), rffi.cast(rffi.CONST_VOIDP, arr),
                used * rffi.sizeof(elem_type),
            )
        else:
            i = 0
            while i < used:
                new[i] = arr[i]
                i += 1
        free(arr)
        return new

    alloc_uninit.__name__ = "_alloc_" + suffix + "_uninit"
    grow_uninit.__name__ = "_grow_" + suffix + "_uninit"
    return alloc, alloc_uninit, free, zero, grow, grow_uninit


(_alloc_u32, _alloc_u32_uninit, _free_u32,
 _zero_u32, _grow_u32, _grow_u32_uninit) = _make_raw_array_ops(
    _U32_ARRAY, rffi.UINT, _u32(0), "u32", with_uninit=True,
)
_alloc_i32, _free_i32, _zero_i32, _grow_i32 = _make_raw_array_ops(
    _I32_ARRAY, rffi.INT, _i32(0), "i32",
)
_alloc_words, _free_words, _zero_words, _grow_words = _make_raw_array_ops(
    _SIGNED_ARRAY, lltype.Signed, 0, "words",
)


@always_inline
def _spread(k):
    # Single-multiply SplitMix finalizer: mixes high bits (handles shifted by
    # 38) and low bits (depths) into every bit with half the latency of fmix64.
    x = r_uint(k)
    x = (x ^ (x >> 30)) * r_uint(0xbf58476d1ce4e5b9)
    x ^= x >> 27
    return intmask(x)


@always_inline
def _hash_rec(kind, a, b):
    """64-bit hash for a record ``(kind, a, b)``. Low bits index `table`,
    upper 31 bits form the collision-filtering tag packed into `table[i]`."""
    x = (
        (r_uint(a) * r_uint(0x9e3779b97f4a7c15))
        ^ (r_uint(b) * r_uint(0xbf58476d1ce4e5b9))
        ^ (r_uint(kind) * r_uint(0x94d049bb133111eb))
    )
    x ^= x >> 32
    return intmask(x)


_TABLE_SLOT_MASK = 0xFFFFFFFF
_TABLE_TAG_MASK = 0x7FFFFFFF
_APP_PACK_LIMIT = 1 << 21
_APP_SLOT_MASK = (1 << 21) - 1
_OTHER_PACK_LIMIT = 1 << 20
_OTHER_SLOT_MASK = (1 << 20) - 1
_U32_KEY_LIMIT = 1 << 31
_U32_VAL_MASK = 0xFFFFFFFF
_BVAR_ARR_LEN = 256
_LGEN_SIZE = 512
_LGEN_MASK = _LGEN_SIZE - 1


@dont_inline
def _check_stack_store(label):
    if stack_almost_full():
        raise DeepRecursion(label)


@always_inline
def _subst_lvl_inline(lvl, params, clevels, np):
    if not lvl.has_param:
        return lvl
    if lvl.__class__ is LevelParam:
        assert isinstance(lvl, LevelParam)
        lname = lvl.name
        if np == 1:
            return clevels[0] if lname is params[0] else lvl
        if np == 2:
            if lname is params[0]:
                return clevels[0]
            if lname is params[1]:
                return clevels[1]
            return lvl
        if np == 3:
            if lname is params[0]:
                return clevels[0]
            if lname is params[1]:
                return clevels[1]
            if lname is params[2]:
                return clevels[2]
            return lvl
    return _subst_level_fast(lvl, params, clevels)


def _subst_level_fast(lvl, params, clevels):
    """Fast level substitution for `LevelParam` and `LevelSucc(LevelParam)`
    without virtual dispatch."""
    if not lvl.has_param:
        return lvl
    cls = lvl.__class__
    if cls is LevelParam:
        assert isinstance(lvl, LevelParam)
        lname = lvl.name
        n = len(params)
        if n == 1:
            return clevels[0] if lname is params[0] else lvl
        if n == 2:
            if lname is params[0]:
                return clevels[0]
            if lname is params[1]:
                return clevels[1]
            return lvl
        if n == 3:
            if lname is params[0]:
                return clevels[0]
            if lname is params[1]:
                return clevels[1]
            if lname is params[2]:
                return clevels[2]
            return lvl
        i = 0
        while i < n:
            if lname is params[i]:
                return clevels[i]
            i += 1
        return lvl
    if cls is LevelSucc:
        assert isinstance(lvl, LevelSucc)
        par = lvl.parent
        if par.__class__ is LevelParam:
            assert isinstance(par, LevelParam)
            lname = par.name
            n = len(params)
            sub = None
            if n == 1:
                if lname is params[0]:
                    sub = clevels[0]
            elif n == 2:
                if lname is params[0]:
                    sub = clevels[0]
                elif lname is params[1]:
                    sub = clevels[1]
            elif n == 3:
                if lname is params[0]:
                    sub = clevels[0]
                elif lname is params[1]:
                    sub = clevels[1]
                elif lname is params[2]:
                    sub = clevels[2]
            else:
                i = 0
                while i < n:
                    if lname is params[i]:
                        sub = clevels[i]
                        break
                    i += 1
            if sub is None or sub is par:
                return lvl
            sc = sub._succ_cache
            if sc is not None:
                return sc
            return sub.succ()
    return lvl.subst_levels_lists(params, clevels)


def _level_subst_eq(lvl, params, clevels, target_lvl):
    """Whether substituting ``params -> clevels`` in ``lvl`` produces a level
    semantically equal to ``target_lvl``, avoiding `LevelSucc` allocation on
    common `Type u` / `Sort (u + 1)` comparisons."""
    while lvl.__class__ is LevelSucc and target_lvl.__class__ is LevelSucc:
        assert isinstance(lvl, LevelSucc)
        assert isinstance(target_lvl, LevelSucc)
        lvl = lvl.parent
        target_lvl = target_lvl.parent
    sub = _subst_level_fast(lvl, params, clevels)
    return sub is target_lvl or sub.eq(target_lvl)


_LF_CLASSIFIED = 1
_LF_RECURSOR = 2
_LF_QUOT_LIFT = 4
_LF_DELTA = 8
_LF_CTOR = 16
_LF_NAT_BINOP = 32
_LF_ITE = 64
_LF_SHORT_BOOL = 128
_LF_BOOL_ARG0 = 256
_LF_NAT_SUCC = 512
_LF_NAT_ZERO = 1024
_LF_CASES = 2048
_LF_QUOT_MK = 4096
_LF_FVAR_OPEN = 8192
_LF_HINT_SHIFT = 16
_LF_HINT_OVF = 65535
#: Tag bits (60..61) of `TermStore.leaf_delta_body[j]` for fast unfolds that
#: bypass `import_const_term` and `instantiate`:
#:   0 = generic stripped body `(arity << 32) | body_handle`
#:   1 = identity/arg-picker `λ... => BVar(b)`: `_DB_BVAR_TAG | (m << 32) | b`
#:   2 = projection `λ... => Proj(S, idx, BVar(b))`:
#:       `_DB_PROJ_TAG | (m << 52) | (b << 44) | (name_id << 24) | proj_packed`
#:   3 = seen once via fused AST-subst unfold (`_DB_SEEN_TAG`); a second
#:       unfold promotes the stripped body into `TermStore`.
_DB_TAG_SHIFT = 60
_DB_BVAR_TAG = 1 << 60
_DB_PROJ_TAG = 2 << 60
_DB_SEEN_TAG = 3 << 60
_STORE_KEEP_CAP = 1 << 18
_WARM_MAX_RECS = 196608
_WARM_MAX_LEAVES = 1 << 16
_WARM_MAX_EQV = 1 << 17
_WARM_MAX_NEQ = 1 << 17
_WARM_MAX_FAILED = 1 << 17
#: Sentinel stored in `leaf_checked` and `M_CHECKED_GEN` for closed ground
#: leaves/records proven well-typed under `SAFETY_SAFE`, `group < 0`, zero
#: `LevelParam`s, and `decl.index < current.index`. Valid across all
#: subsequent monotonic warm declarations even after `check_gen` bumps.
_CHECKED_PERM = 0x7FFFFFFF
#: Sentinels stored in `TermStore.leaf_infer[j]` while a `Const` leaf stays
#: on the AST-direct `_infer_app` path. Constants used <= 2 times per warm
#: epoch never import their `decl.type` (`KIND_FORALL` wrappers and matched
#: binder domains), while the 3rd application promotes the constant into
#: `TermStore` for flat `u32` checking and `_infer_app_expected_pat` reuse.
#: Values in `[0x7FFFFFF0 .. 0x7FFFFFFF]` are reserved sentinels (well above
#: any valid handle `< 2^25`). `_proj_field_cache` also uses `_LEAF_INFER_SEEN`.
_LEAF_INFER_SEEN = 0x7FFFFFF0
_LEAF_INFER_PROMOTE = 0x7FFFFFF1

#: Worker-private 4-way set-associative caches for COW-free parallel checking
#: (`TermStore._cow_mode`), replacing intrusive `Expr._cache` writes so
#: forked workers never dirty shared parent heap pages.
_COW_P_CAP = 1 << 17
_COW_P_SET_MASK = _COW_P_CAP - 4
_COW_P_DIRTY_CAP = 4096
_COW_T_CAP = 1 << 14
_COW_T_SET_MASK = _COW_T_CAP - 4
_COW_T_DIRTY_CAP = 1024
_COW_OVF_BIT = 1 << 62
_COW_GEN_MASK = 0x3FFFFFFF


def _make_cow_cache_class(name, cap, set_mask, dirty_cap, shift):
    """Import-time factory generating a monomorphic 4-way set-associative
    COW-free `Expr -> handle` cache with compile-time power-of-two sizing."""

    class _CowCache(object):
        _attrs_ = ['keys', 'vals', 'dirty', 'dirty_n', 'ovf']

        def __init__(self):
            self.keys = [None] * cap
            self.vals = _alloc_words(cap)
            self.dirty = _alloc_u32_uninit(dirty_cap)
            self.dirty_n = 0
            self.ovf = None

        @dont_inline
        def clear(self):
            dn = self.dirty_n
            if dn > 0:
                keys = self.keys
                if dn <= dirty_cap:
                    dirty = self.dirty
                    i = 0
                    while i < dn:
                        slot = _s32(dirty[i])
                        assert slot >= 0
                        keys[slot] = None
                        i += 1
                else:
                    i = 0
                    while i < cap:
                        keys[i] = None
                        i += 1
                self.dirty_n = 0
            if self.ovf is not None:
                self.ovf = None

        def free(self):
            if self.vals:
                _free_words(self.vals)
                self.vals = lltype.nullptr(_SIGNED_ARRAY)
            if self.dirty:
                _free_u32(self.dirty)
                self.dirty = lltype.nullptr(_U32_ARRAY)

        @dont_inline
        def _ovf_get(self, e, gen):
            ovf = self.ovf
            if ovf is not None:
                d = ovf.get(gen, None)
                if d is not None:
                    return d.get(e, 0)
            return 0

        @dont_inline
        def _ovf_put(self, e, gen, h):
            ovf = self.ovf
            if ovf is None:
                ovf = self.ovf = {}
            d = ovf.get(gen, None)
            if d is None:
                # Keep `r_dict` even when translated: plain `{}` invokes
                # `incminimark.identityhash`, which allocates old-gen shadows
                # and sets `GCFLAG_HAS_SHADOW` on shared nursery COW pages in
                # forked workers, adding ~200K COW page reclaims on Mathlib.
                d = ovf[gen] = r_dict(_expr_is, _expr_id_hash)
            d[e] = h

        @always_inline
        def _record_dirty(self, slot):
            dn = self.dirty_n
            if dn < dirty_cap:
                self.dirty[dn] = _u32(slot)
                self.dirty_n = dn + 1
            elif dn == dirty_cap:
                self.dirty_n = dirty_cap + 1

        @always_inline
        def get(self, e, gen, floor):
            if gen <= 0:
                return 0
            keys = self.keys
            vals = self.vals
            hh = e.hash() ^ intmask(gen * 1000003)
            base = ((hh ^ (hh >> shift)) << 2) & set_mask
            v0 = vals[base]
            g0 = (v0 >> 32) & _COW_GEN_MASK
            if g0 < floor:
                return 0
            if g0 == gen and keys[base] is e:
                return v0 & _TABLE_SLOT_MASK
            v1 = vals[base + 1]
            g1 = v1 >> 32
            if g1 < floor:
                return 0
            if g1 == gen and keys[base + 1] is e:
                return v1 & _TABLE_SLOT_MASK
            v2 = vals[base + 2]
            g2 = v2 >> 32
            if g2 < floor:
                return 0
            if g2 == gen and keys[base + 2] is e:
                return v2 & _TABLE_SLOT_MASK
            v3 = vals[base + 3]
            g3 = v3 >> 32
            if g3 < floor:
                return 0
            if g3 == gen and keys[base + 3] is e:
                return v3 & _TABLE_SLOT_MASK
            if (v0 & _COW_OVF_BIT) != 0 and self.ovf is not None:
                return self._ovf_get(e, gen)
            return 0

        @always_inline
        def put(self, e, gen, floor, h):
            if gen <= 0:
                return
            keys = self.keys
            vals = self.vals
            hh = e.hash() ^ intmask(gen * 1000003)
            base = ((hh ^ (hh >> shift)) << 2) & set_mask
            tagged = (gen << 32) | h
            v0 = vals[base]
            g0 = (v0 >> 32) & _COW_GEN_MASK
            if g0 < floor:
                if keys[base] is None:
                    self._record_dirty(base)
                keys[base] = e
                vals[base] = tagged
                return
            if g0 == gen and keys[base] is e:
                vals[base] = (v0 & _COW_OVF_BIT) | tagged
                return
            i = 1
            while i < 4:
                slot = base + i
                v = vals[slot]
                vg = v >> 32
                if vg < floor:
                    if keys[slot] is None:
                        self._record_dirty(slot)
                    keys[slot] = e
                    vals[slot] = tagged
                    return
                if vg == gen and keys[slot] is e:
                    vals[slot] = tagged
                    return
                i += 1
            vals[base] = v0 | _COW_OVF_BIT
            self._ovf_put(e, gen, h)

    _CowCache.__name__ = name
    return _CowCache


_CowPCache = _make_cow_cache_class(
    "_CowPCache", _COW_P_CAP, _COW_P_SET_MASK, _COW_P_DIRTY_CAP, 15,
)
_CowTCache = _make_cow_cache_class(
    "_CowTCache", _COW_T_CAP, _COW_T_SET_MASK, _COW_T_DIRTY_CAP, 12,
)


@always_inline
def _pack_key(h, other, depth):
    """
    ``(h, other, depth)`` as one map key, or 0 when a component is too
    large to pack (the caller then skips the memo for this call).
    Handles get 25 bits each, the depth 13; ``h`` is never 0, so the
    key is never 0.
    """
    if h >= (1 << 25) or other >= (1 << 25) or depth >= (1 << 13):
        return 0
    return (h << 38) | (other << 13) | depth


_ITE_NAME = Name.simple("ite")
_DITE_NAME = Name.simple("dite")
_COND_NAME = Name.simple("cond")
_BOOL_AND_NAME = Name.from_str("Bool.and")
_BOOL_OR_NAME = Name.from_str("Bool.or")
_BOOL_NOT_NAME = Name.from_str("Bool.not")
_AND_NAME = Name.simple("and")
_OR_NAME = Name.simple("or")

#: How many records a declaration's store holds before the types of
#: heavy terms under binders are inferred without substituting into
#: them. Few declarations get there, and those that don't are spared
#: finding out what is heavy.
_OPEN_RECORDS = 1 << 17

#: How many slots a `SubstMemo` may have. A substitution memo only
#: pays for itself while a lookup is cheaper than redoing the work,
#: which it stops being once the table has outgrown the caches.
_MEMO_LIMIT = 1 << 18

#: Maximum entries cleared via the sparse dirty list in `IntMap.clear()`
#: before falling back to a full array memset.
_DIRTY_CAP = 4096

#: The depths a `SubstMemo` remembers beyond what packs into a word.
_WIDE_DEPTH_BITS = 24
_WIDE_DEPTH = 1 << _WIDE_DEPTH_BITS


class _RawOpenTable(object):
    """Shared unmanaged open-addressed hash table storage with sparse dirty
    clearing for `IntMap`, `IntSet`, and `U32Map`."""

    _attrs_ = ['entries', 'dirty', '_dirty_count', 'mask', 'size', 'keep_cap']

    def _init_raw(self, capacity, keep_cap, words_per_slot):
        cap = 1
        while cap < capacity:
            cap <<= 1
        self.keep_cap = keep_cap if keep_cap >= cap else cap
        self.entries = _alloc_words(cap * words_per_slot)
        self.dirty = _alloc_words(_DIRTY_CAP)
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
    An open-addressed int -> int map in unmanaged memory. Keys must be
    non-zero (zero marks an empty slot). Key and value are interleaved in
    a single array so probes touch one cache line, and small populations
    clear via a dirty-offset list without `memset` or shrink/grow churn.
    """

    _attrs_ = ['limit']

    def __init__(self, capacity=1 << 10, keep_cap=1 << 15):
        self._init_raw(capacity, keep_cap, 2)
        self.limit = 0

    def clear(self):
        self._clear_raw(2)

    @always_inline
    def get(self, key, default):
        if not we_are_translated():
            assert key != 0
        mask = self.mask
        entries = self.entries
        i = _spread(key) & mask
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
        i = _spread(key) & mask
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
                j = _spread(k) & mask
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
    A compact 8-byte/slot open-addressed set of non-zero signed 64-bit keys
    (16 entries per 128-byte cache line), with sparse clearing and an optional
    capacity limit for pure caches like `Machine._neq` and `Machine._failed`.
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
        i = _spread(key) & mask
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
        i = _spread(key) & mask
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
                j = _spread(k) & mask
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
    unsigned 32-bit values (`(key << 32) | val`). Halves cache footprint
    versus `IntMap` (16 entries per 128-byte cache line), falling back
    losslessly to a lazy `IntMap` for out-of-range keys (values must fit in
    unsigned 32 bits).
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
        i = _spread(key) & mask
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
        i = _spread(key) & mask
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
                j = _spread(entry >> 32) & mask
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
    An open-addressed (int, int) -> int map in unmanaged memory. The
    first half of a key must be non-zero (zero marks an empty slot).
    """

    _attrs_ = ['keys', 'vals', 'mask', 'size', 'initial', 'limit']

    def __init__(self, capacity=1 << 10):
        cap = 1
        while cap < capacity:
            cap <<= 1
        self.initial = cap
        self.limit = 0
        self.keys = _alloc_words(cap * 2)
        self.vals = _alloc_words(cap)
        self.mask = cap - 1
        self.size = 0

    def clear(self):
        """Forget every entry, and most of the room a few were left."""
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
        i = _spread(k1 ^ _spread(k2)) & mask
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
        i = _spread(k1 ^ _spread(k2)) & mask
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
            # Only ever a way to skip work already done: start over
            # rather than outgrow the caches.
            _zero_words(self.keys, (self.mask + 1) * 2)
            self.size = 0
            return
        old_keys = self.keys
        old_vals = self.vals
        old_cap = self.mask + 1
        cap = old_cap * 2
        keys = _alloc_words(cap * 2)
        vals = _alloc_words(cap)
        mask = cap - 1
        i = 0
        while i < old_cap:
            k1 = old_keys[i * 2]
            if k1 != 0:
                k2 = old_keys[i * 2 + 1]
                j = _spread(k1 ^ _spread(k2)) & mask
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


class SubstMemo(IntMap):
    """
    What a substitution made of a record: ``(h, other, depth)`` to the
    result, with ``other`` whatever the substitution is of (a handle,
    or a count) and 0 for a triple not yet seen. Triples small enough
    to pack into one word, which nearly all are, are the `IntMap`'s own
    entries; the rest go to a map keyed on two words.
    """

    _attrs_ = ['wide']

    def __init__(self, capacity):
        IntMap.__init__(self, capacity)
        self.limit = _MEMO_LIMIT
        self.wide = None

    def get_wide(self, h, other, depth):
        wide = self.wide
        if wide is None or depth >= _WIDE_DEPTH:
            return 0
        return wide.get(h, (other << _WIDE_DEPTH_BITS) | depth, 0)

    def set_wide(self, h, other, depth, val):
        if depth >= _WIDE_DEPTH:
            return
        wide = self.wide
        if wide is None:
            wide = self.wide = PairMap(1 << 10)
            wide.limit = _MEMO_LIMIT
        wide.set(h, (other << _WIDE_DEPTH_BITS) | depth, val)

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
