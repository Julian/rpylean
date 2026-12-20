"""
Low-level handle layout, unmanaged C array primitives, level helpers,
and open-addressed hash tables for `rpylean._kernel`.
"""

from rpython.rlib.objectmodel import always_inline
from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._objects._exprs import (  # noqa: F401
    _canonical_const,
    _canonical_sort,
)
from rpylean._objects._ir import (  # noqa: F401
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    is_leaf,
    leaf_id,
    leaf_index,
    rec_id,
    rec_index,
)
from rpylean._objects._levels import (
    _LVL_CLOSED,
    _LVL_PARAM,
    _LVL_SUCC_PARAM,
)
from rpylean._rlib.rraw import (  # noqa: F401
    I32_ARRAY as _I32_ARRAY,
    SIGNED_ARRAY as _SIGNED_ARRAY,
    U32_ARRAY as _U32_ARRAY,
    alloc_i32 as _alloc_i32,
    alloc_u32 as _alloc_u32,
    alloc_u32_uninit as _alloc_u32_uninit,
    alloc_words as _alloc_words,
    free_i32 as _free_i32,
    free_u32 as _free_u32,
    free_words as _free_words,
    grow_i32 as _grow_i32,
    grow_u32 as _grow_u32,
    grow_u32_uninit as _grow_u32_uninit,
    grow_words as _grow_words,
    i32 as _i32,
    s32 as _s32,
    si32 as _si32,
    u32 as _u32,
    zero_i32 as _zero_i32,
    zero_u32 as _zero_u32,
    zero_words as _zero_words,
)
from rpylean._rlib.rrawmap import (  # noqa: F401
    IntMap,
    IntSet,
    PairMap,
    U32Map,
    mix_int as _spread,
)
from rpylean.objects import (
    PROP,
    Binder,
    FVar,
    LevelSucc,
    Name,
)

#: Shared placeholder binder used by `ExprArena` / `KernelChecker` during warm
#: checking (`record_nodes=False`), where binder names and styles do not affect
#: soundness and any error re-checks cold with `record_nodes=True` for exact
#: diagnostics. Keeps `ExprArena.infos` and `ExprArena.leaves` from pinning dead
#: theorem AST subtrees across warm epochs.
_ANON_BINDER = Binder.default(Name.ANONYMOUS, PROP)

#: Shared sentinel `FVar` stored in `ExprArena.leaves` for anonymous binder
#: openings when `record_nodes=False`, avoiding per-binder `FVar` allocations
#: and `_fvar_uid` hash insertions; `export_expr` lazily materializes a unique
#: `FVar` if ever exported.
_ANON_FVAR = FVar(_ANON_BINDER)


# ---- Records --------------------------------------------------------------
#
# Four 32-bit words per record: word 0 packs `kind` (bits 0..2), `has_fvar`
# (bit 3), and `loose_bvar_range` (bits 4..31); words 1-2 hold two
# kind-specific fields (`F_A`, `F_B`); word 3 (`F_INFO`) packs `size` (top
# 8 bits) and an auxiliary info/name index (low 24 bits).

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
_NO_INFO = 0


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
_BVAR_ARR_LEN = 256
_LGEN_SIZE = 512
_LGEN_MASK = _LGEN_SIZE - 1

# 30-bit cap: keeps `(gen << 32) | id` non-negative in 64-bit signed words
# (used by `_import_dag.py` and `_leaves.py` caches).
_CACHE_GEN_LIMIT = 1 << 30


class _CacheGen(object):
    _attrs_ = ['count']

    def __init__(self):
        self.count = 0


_CACHE_GEN = _CacheGen()


@always_inline
def _next_cache_gen():
    g = _CACHE_GEN.count + 1
    if g < _CACHE_GEN_LIMIT:
        _CACHE_GEN.count = g
        return g
    return -1


_LVL_TAG_CLOSED = rffi.cast(lltype.Signed, _LVL_CLOSED)
_LVL_TAG_PARAM = rffi.cast(lltype.Signed, _LVL_PARAM)
_LVL_TAG_SUCC_PARAM = rffi.cast(lltype.Signed, _LVL_SUCC_PARAM)


@always_inline
def _subst_lvl_inline(lvl, params, clevels, np):
    tag = rffi.cast(lltype.Signed, lvl._subst_tag)
    if tag == _LVL_TAG_CLOSED:
        return lvl
    if tag == _LVL_TAG_PARAM:
        lname = lvl._param_name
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
    """Fast 0-frame leaf level substitution for `LevelParam` and
    `LevelSucc(LevelParam)` using `Level._subst_tag` and `Level._param_name`
    (no vtable/typeid checks; slow paths live in `_objects/_levels.py` so
    clang keeps this function a 0-frame leaf)."""
    tag = rffi.cast(lltype.Signed, lvl._subst_tag)
    if tag == _LVL_TAG_CLOSED:
        return lvl
    if tag <= _LVL_TAG_SUCC_PARAM:
        lname = lvl._param_name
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
        if sub is None:
            return lvl
        if tag == _LVL_TAG_PARAM:
            return sub
        sc = sub._succ_cache
        if sc is not None:
            return sc
        return sub._succ_miss()
    return lvl._subst_slow(params, clevels)


def _level_subst_eq(lvl, params, clevels, target_lvl):
    """Whether substituting ``params -> clevels`` in ``lvl`` produces a level
    semantically equal to ``target_lvl``, avoiding `LevelSucc` allocation on
    common `Type u` / `Sort (u + 1)` comparisons."""
    while isinstance(lvl, LevelSucc) and isinstance(target_lvl, LevelSucc):
        lvl = lvl.parent
        target_lvl = target_lvl.parent
    sub = _subst_level_fast(lvl, params, clevels)
    return sub is target_lvl or sub.eq(target_lvl)


#: Bit flags packed into the low 16 bits of `ExprArena.leaf_head_kind[j]`;
#: bits 16..31 store the encoded delta hint (`hint + 2`, capped at `_LF_HINT_OVF`).
#:   bit  0 (1)    : _LF_CLASSIFIED      -- leaf has been classified
#:   bit  1 (2)    : _LF_RECURSOR        -- Recursor constant
#:   bit  2 (4)    : _LF_QUOT_LIFT       -- Quot.lift constant
#:   bit  3 (8)    : _LF_DELTA           -- reducible Definition constant
#:   bit  4 (16)   : _LF_CTOR            -- Constructor constant
#:   bit  5 (32)   : _LF_NAT_BINOP       -- closed Nat binary op
#:   bit  6 (64)   : _LF_NAT_SUCC        -- Nat.succ constant
#:   bit  7 (128)  : _LF_NAT_ZERO        -- Nat.zero constant
#:   bit  8 (256)  : _LF_CASES           -- casesOn/recOn wrapper definition
#:   bit  9 (512)  : _LF_QUOT_MK         -- Quot.mk constant
#:   bit 10 (1024) : _LF_FVAR_OPEN       -- FVar currently open in local context
#:   bit 11 (2048) : _LF_CTOR_BODY_KNOWN -- `_CtorBody` status has been cached
#:   bit 12 (4096) : _LF_CTOR_BODY       -- delta head has a `_CtorBody`
#:   bit 13 (8192) : _LF_BYTEARRAY_SIZE  -- ByteArray.size constant
#:   bit 14 (16384): _LF_BYTEARRAY_GET   -- ByteArray.getAsNat! constant
#:   bit 15        : unused
_LF_CLASSIFIED = 1
_LF_RECURSOR = 2
_LF_QUOT_LIFT = 4
_LF_DELTA = 8
_LF_CTOR = 16
_LF_NAT_BINOP = 32
_LF_NAT_SUCC = 64
_LF_NAT_ZERO = 128
_LF_CASES = 256
_LF_QUOT_MK = 512
_LF_FVAR_OPEN = 1024
_LF_CTOR_BODY_KNOWN = 2048
_LF_CTOR_BODY = 4096
_LF_BYTEARRAY_SIZE = 8192
_LF_BYTEARRAY_GET = 16384
_LF_BYTEARRAY_OP = _LF_BYTEARRAY_SIZE | _LF_BYTEARRAY_GET
_LF_HINT_SHIFT = 16
_LF_HINT_OVF = 65535
#: Tag bits (60..61) of `ExprArena.leaf_delta_body[j]` for fast unfolds that
#: bypass `import_const_expr` and `instantiate`:
#:   0 = generic stripped body `(arity << 32) | body_handle`
#:   1 = identity/arg-picker `λ... => BVar(b)`: `_DB_BVAR_TAG | (m << 32) | b`
#:   2 = projection `λ... => Proj(S, idx, BVar(b))`:
#:       `_DB_PROJ_TAG | (m << 52) | (b << 44) | (name_id << 24) | proj_packed`
#:   3 = seen once via fused DAG-subst unfold (`_DB_SEEN_TAG`); a second
#:       unfold promotes the stripped body into `ExprArena`.
_DB_TAG_SHIFT = 60
_DB_BVAR_TAG = 1 << 60
_DB_PROJ_TAG = 2 << 60
_DB_SEEN_TAG = 3 << 60
_ARENA_KEEP_CAP = 1 << 18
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
#: Sentinels stored in `ExprArena.leaf_infer[j]` while a `Const` leaf stays
#: on the DAG-direct `_infer_app` path. Constants used <= 2 times per warm
#: epoch never import their `decl.type` (`KIND_FORALL` wrappers and matched
#: binder domains), while the 3rd application promotes the constant into
#: `ExprArena` for flat `u32` checking and `_infer_app_expected_pat` reuse.
#: Values in `[0x7FFFFFF0 .. 0x7FFFFFFF]` are reserved sentinels (well above
#: any valid handle `< 2^25`). `_proj_field_cache` also uses `_LEAF_INFER_SEEN`.
_LEAF_INFER_SEEN = 0x7FFFFFF0
_LEAF_INFER_PROMOTE = 0x7FFFFFF1


@always_inline
def _inst_fvars_rev(arena, h, fvars, nf):
    """Instantiate loose BVars in ``h`` with reversed ``fvars[0:nf]``
    (innermost at ``fvars[nf - 1]``), with an inline leaf-BVar fast path."""
    if nf > 0 and arena.loose_bvar_range(h) > 0:
        if is_leaf(h):
            bid = (_s32(arena.leaf_meta[leaf_index(h)]) >> 1) - 1
            return fvars[nf - 1 - bid] if bid < nf else arena.bvar(bid - nf)
        return arena.instantiate_multi_rev(h, fvars, nf, 0)
    return h


@always_inline
def _pack_key(h, other, depth):
    """
    ``(h, other, depth)`` as one map key, or 0 when a component is too
    large to pack (the caller then falls back to `get_wide`/`set_wide`).
    Handles get 25 bits each, the depth 13; ``h`` is never 0, so the
    key is never 0.
    """
    if h >= (1 << 25) or other >= (1 << 25) or depth >= (1 << 13):
        return 0
    return (h << 38) | (other << 13) | depth


#: How many records a declaration's arena holds before the types of
#: heavy terms under binders are inferred without substituting into
#: them. Few declarations get there, and those that don't are spared
#: finding out what is heavy.
_OPEN_RECORDS = 1 << 17

#: How many slots a `SubstMemo` may have. A substitution memo only
#: pays for itself while a lookup is cheaper than redoing the work,
#: which it stops being once the table has outgrown the caches.
_MEMO_LIMIT = 1 << 18

#: The depths a `SubstMemo` remembers beyond what packs into a word.
_WIDE_DEPTH_BITS = 24
_WIDE_DEPTH = 1 << _WIDE_DEPTH_BITS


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

    @always_inline
    def get_packed(self, key, h, other, depth):
        if key != 0:
            return self.get(key, 0)
        return self.get_wide(h, other, depth)

    @always_inline
    def set_packed(self, key, h, other, depth, val):
        if key != 0:
            self.set(key, val)
        else:
            self.set_wide(h, other, depth, val)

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
