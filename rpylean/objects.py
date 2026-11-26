from rpython.rlib.jit import elidable, unroll_safe
from rpython.rlib.objectmodel import (
    always_inline, compute_hash, dont_inline, instantiate, newlist_hint,
    not_rpython, r_dict, specialize, we_are_translated,
)
from rpython.rlib.rbigint import rbigint

from rpylean._rlib import count


#: A declaration's `DefinitionSafety`. Ordered by how much a declaration
#: is trusted to do: one may use exactly the constants whose safety is
#: at most its own, so a safe declaration never rests on a partial or
#: unsafe one and a partial declaration never rests on an unsafe one.
SAFETY_SAFE = 0
SAFETY_PARTIAL = 1
SAFETY_UNSAFE = 2


def _safety_of(is_unsafe):
    return SAFETY_UNSAFE if is_unsafe else SAFETY_SAFE


# 30-bit cap: COW caches in `machine.py` reserve bits 62..63 (`_COW_OVF_BIT`
# and sign) and mask slot-0 generations with `_COW_GEN_MASK = 0x3FFFFFFF`.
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


@not_rpython
def _public_vars(obj):
    """``vars(obj)`` filtered to public attributes only.

    Used by ``_Item.__eq__`` so that mutable, by-design implementation
    details (inline caches, JIT-relevant state) don't make two otherwise
    equal Lean items compare unequal — comparison reflects the *Lean
    object* the instance represents, not its current cache state.
    """
    return {k: v for k, v in vars(obj).iteritems() if not k.startswith("_")}


class _Item(object):
    """
    A common type for all Lean items.

    The "item" nomenclature comes from the export format documentation (and
    possibly is used elsewhere).

    Don't put any Lean behavior here, it's strictly used to satisfy RPython
    (by making sure all Lean objects have the same base class) and to give Lean
    objects some sane default Python behavior for tests.
    """

    _attrs_ = []

    def get_binder(self):
        raise NotImplementedError

    @not_rpython
    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return _public_vars(self) == _public_vars(other)

    @not_rpython
    def __ne__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return not self == other

    def __repr__(self):
        parts = []
        for k, v in vars(self).items():
            if isinstance(v, bool):
                if v:
                    parts.append(k)
            elif isinstance(v, (int, list)):
                if v:
                    parts.append("=".join((k, repr(v))))
            else:
                parts.append("=".join((k, repr(v))))
        return "<%s%s%s>" % (
            self.__class__.__name__,
            " " if parts else "",
            " ".join(parts),
        )

    def is_named(self, name):
        """Whether this item is a leaf (constant, level parameter) with the given name."""
        return False


@always_inline
def name_eq(name, other):
    # Names are globally hash-consed, so structural equality is pointer identity.
    return name is other


@specialize.call_location()
def name_dict():
    """A fresh empty dict keyed by `Name`.

    All `Name` instances are globally hash-consed (`_mk_str_name`,
    `_mk_num_name`, `Name.ANONYMOUS`), so plain identity dicts replace
    `r_dict` and eliminate indirect hash/eq calls on hot lookups.
    """
    return {}


# ---- Hash-consing intern tables -----------------------------------------
#
# One global ``dict[int, list[T]]`` per interned kind, keyed by a
# scalar hash computed directly from the already-stored ``_hash``
# fields of the interned components (or, for primitive-keyed types,
# the primitive). Collision buckets are short Python lists scanned
# with ``is``-comparisons.
#
# Why this shape:
#   * native ``dict[int, ...]`` ops are inlined by the JIT — unlike
#     ``r_dict`` (which dispatches its eq/hash through function
#     pointers and stays opaque to the tracer);
#   * no allocation on hit — the lookup never builds a probe instance,
#     it just hashes two ints and walks a bucket;
#   * no per-instance carrier overhead — one shared structure rather
#     than thousands of tiny dicts attached to each ``fn``/``binder``;
#   * the per-construction work the JIT sees is just two field loads,
#     one ``dict.get``, and a few ``is``-checks — every step
#     constant-foldable when the components are promoted.
#
# Two primitive-keyed exceptions: ``BVar`` (small ``int`` index ─
# preallocated array fast path) and ``LitStr`` (``str`` value ─
# native ``dict[str, ...]``). ``LitNat`` mixes both: a preallocated
# array for the small-nat fast path, plus a string-keyed dict for big
# nats.

# Bucket scan helpers. Each takes the existing instance's stored
# components and compares them to the proposed ones via identity.
# Kept tiny so the JIT inlines them.

_HASH_MASK = 0x7FFFFFFF


# The `* 1000003 ^` mixing step is CPython's tuple-hash primitive,
# inlined here so we can combine already-precomputed `_hash` slots
# from Expr / Level / Name fields without allocating a tuple per
# call (which `compute_hash((a, b))` would). Keep `_HASH_MASK` applied
# only at the boundary of the public `_mixN` helpers; intermediate
# accumulators in loops (see `_mk_const`) skip the mask to preserve
# entropy across steps.

def _mix1(a):
    return (a * 1000003) & _HASH_MASK


def _mix2(a, b):
    return ((a * 1000003) ^ b) & _HASH_MASK


# ---- Primitive-keyed tables ---------------------------------------------

_BVAR_PREALLOC = 1024
_BVAR_ARRAY = [None] * _BVAR_PREALLOC  # type: list  # filled lazily
_BVAR_BIG = {}  # int -> BVar (idx >= _BVAR_PREALLOC)


def _mk_bvar(idx):
    if 0 <= idx < _BVAR_PREALLOC:
        existing = _BVAR_ARRAY[idx]
        if existing is not None:
            return existing
        e = BVar(idx)
        _BVAR_ARRAY[idx] = e
        return e
    existing = _BVAR_BIG.get(idx, None)
    if existing is not None:
        return existing
    e = BVar(idx)
    _BVAR_BIG[idx] = e
    return e


_LITSTR_TABLE = {}  # str -> LitStr


def _mk_litstr(val):
    existing = _LITSTR_TABLE.get(val, None)
    if existing is not None:
        return existing
    e = LitStr(val)
    _LITSTR_TABLE[val] = e
    return e


_LITNAT_PREALLOC = 1024
_LITNAT_ARRAY = [None] * _LITNAT_PREALLOC  # filled lazily
_LITNAT_BIG = {}  # str(val) -> LitNat (big nats only)


def _mk_litnat(val):
    # Small fast path: nats that fit in a native int are pre-arrayed.
    if val.int_le(_LITNAT_PREALLOC - 1):
        i = val.toint()
        if i >= 0:
            existing = _LITNAT_ARRAY[i]
            if existing is not None:
                return existing
            e = LitNat(val)
            _LITNAT_ARRAY[i] = e
            return e
    key = val.str()
    existing = _LITNAT_BIG.get(key, None)
    if existing is not None:
        return existing
    e = LitNat(val)
    _LITNAT_BIG[key] = e
    return e


# ---- Globally-interned content-keyed tables -----------------------------

class _OpenNameTable(object):
    """Shared open-addressed index array for globally interned `Name` tables.

    Stores `(hash:31 << 32) | (entry_idx + 1)` in a pointer-free `list[int]`
    while each subclass holds its typed dense `entries` list, avoiding GC
    card-marking storms on random inserts and pointer chasing on misses/resizes.
    """

    _attrs_ = ['indexes', 'mask']

    def __init__(self, initial_cap):
        self.indexes = [0] * initial_cap
        self.mask = initial_cap - 1

    @dont_inline
    def _grow(self):
        old = self.indexes
        new_cap = (self.mask + 1) * 2
        new_mask = new_cap - 1
        ni = [0] * new_cap
        for v in old:
            if v != 0:
                h = v >> 32
                slot = (h ^ (h >> 15)) & new_mask
                while ni[slot] != 0:
                    slot = (slot + 1) & new_mask
                ni[slot] = v
        self.indexes = ni
        self.mask = new_mask


class _StrNameTable(_OpenNameTable):
    """Compact open-addressed hash table for globally interned `StrName`s."""

    _attrs_ = ['entries']

    def __init__(self, initial_cap):
        _OpenNameTable.__init__(self, initial_cap)
        self.entries = []


class _NumNameTable(_OpenNameTable):
    """Compact open-addressed hash table for globally interned `NumName`s."""

    _attrs_ = ['entries']

    def __init__(self, initial_cap):
        _OpenNameTable.__init__(self, initial_cap)
        self.entries = []


_STR_NAME_TABLE = _StrNameTable(1 << 12)
_NUM_NAME_TABLE = _NumNameTable(1 << 12)
_EMPTY_LEVELS = []         # shared empty list[Level] for monomorphic Const
_EMPTY_LEVEL_NAMES = []    # shared empty list[Name] for monomorphic Declaration
# The expression tables map each content hash to a single node — on a
# collision the newest node simply takes the slot. Losing the displaced
# node only costs sharing (a future structurally-equal request allocates
# anew); nothing relies on interned-expression identity for correctness.
# One-node slots keep the table at a dict entry per node where chained
# buckets cost a `list` + backing array apiece — tens of millions of
# entries on Mathlib-sized exports. The name/level tables stay chained:
# they are small, and keeping every name canonical preserves the `is`
# fast paths and per-instance caches (`_level_cache`) at full strength.
_CONST_CACHE_SIZE = 1 << 16
_CONST_CACHE_MASK = _CONST_CACHE_SIZE - 1
_CONST_CACHE = [None] * _CONST_CACHE_SIZE
_INTERN_SORT = {}        # int -> list[Sort]
_INTERN_LEVEL_SUCC = {}    # int -> list[LevelSucc]
_INTERN_LEVEL_MAX = {}     # int -> list[LevelMax]
_INTERN_LEVEL_IMAX = {}    # int -> list[LevelIMax]
_INTERN_LEVEL_PARAM = {}   # int -> list[LevelParam]
# NOT hash-consed (see comments by their `_mk_*` factories):
#   * App / Proj / Let — `lean4export` already DAG-shares parsed terms
#     by `ie` index and `TermStore` hash-conses them per declaration; keeping
#     strong refs in global dicts pinned dead theorem proofs across Mathlib.
#   * Lambda / ForAll — their binders can't be interned (below).
#   * Binder — `_fvar` is *per-binding-position* mutable state that
#     interning would silently share across distinct positions.


# A process-global monotonic id stamped on every `Expr` at
# construction: a cheap, stable per-node integer for identity-keyed
# tables (the machine's import memo), where the GC's identity hash would
# force a shadow object and an address lookup per node. Two
# structurally-equal-but-distinct nodes get distinct uids.
_EXPR_UID = count()


@always_inline
def _next_uid():
    uid = _EXPR_UID.count + 1
    _EXPR_UID.count = uid
    return uid


def _mk_str_name(parent, suffix):
    assert isinstance(parent, Name)
    h = ((parent._hash * 1000003) ^ compute_hash(suffix)) & 0x7FFFFFFF
    table = _STR_NAME_TABLE
    indexes = table.indexes
    entries = table.entries
    mask = table.mask
    slot = (h ^ (h >> 15)) & mask
    while True:
        v = indexes[slot]
        if v == 0:
            break
        if (v >> 32) == h:
            cand = entries[(v & 0xFFFFFFFF) - 1]
            if cand.parent is parent and cand.suffix == suffix:
                return cand
        slot = (slot + 1) & mask
    e = StrName(parent, suffix, h)
    idx = len(entries)
    entries.append(e)
    if (idx + 1) * 2 > mask + 1:
        table._grow()
        indexes = table.indexes
        mask = table.mask
        slot = (h ^ (h >> 15)) & mask
        while indexes[slot] != 0:
            slot = (slot + 1) & mask
    indexes[slot] = (h << 32) | (idx + 1)
    return e


def _mk_num_name_int(parent, idx):
    assert isinstance(parent, Name)
    assert idx >= 0
    ih = ((idx * 1000003) ^ (idx >> 16)) ^ 0x5A5A5A5A
    h = ((parent._hash * 1000003) ^ ih) & 0x7FFFFFFF
    table = _NUM_NAME_TABLE
    indexes = table.indexes
    entries = table.entries
    mask = table.mask
    slot = (h ^ (h >> 15)) & mask
    while True:
        v = indexes[slot]
        if v == 0:
            break
        if (v >> 32) == h:
            cand = entries[(v & 0xFFFFFFFF) - 1]
            if cand._small_idx == idx and cand.parent is parent:
                return cand
        slot = (slot + 1) & mask
    e = NumName(parent, idx, None, h)
    eidx = len(entries)
    entries.append(e)
    if (eidx + 1) * 2 > mask + 1:
        table._grow()
        indexes = table.indexes
        mask = table.mask
        slot = (h ^ (h >> 15)) & mask
        while indexes[slot] != 0:
            slot = (slot + 1) & mask
    indexes[slot] = (h << 32) | (eidx + 1)
    return e


def _mk_num_name(parent, idx):
    assert isinstance(parent, Name)
    try:
        iv = idx.toint()
    except OverflowError:
        iv = -1
    if iv >= 0:
        return _mk_num_name_int(parent, iv)
    ih = idx.hash() ^ 0x5A5A5A5A
    h = ((parent._hash * 1000003) ^ ih) & 0x7FFFFFFF
    table = _NUM_NAME_TABLE
    indexes = table.indexes
    entries = table.entries
    mask = table.mask
    slot = (h ^ (h >> 15)) & mask
    while True:
        v = indexes[slot]
        if v == 0:
            break
        if (v >> 32) == h:
            cand = entries[(v & 0xFFFFFFFF) - 1]
            if cand._small_idx < 0 and cand.parent is parent:
                big = cand._big_idx
                assert big is not None
                if big.eq(idx):
                    return cand
        slot = (slot + 1) & mask
    e = NumName(parent, -1, idx, h)
    eidx = len(entries)
    entries.append(e)
    if (eidx + 1) * 2 > mask + 1:
        table._grow()
        indexes = table.indexes
        mask = table.mask
        slot = (h ^ (h >> 15)) & mask
        while indexes[slot] != 0:
            slot = (slot + 1) & mask
    indexes[slot] = (h << 32) | (eidx + 1)
    return e


def _sort_levels(levels):
    """Sort ``levels`` in place by `norm_lt` (they are few)."""
    i = 1
    while i < len(levels):
        j = i
        while j > 0 and levels[j].norm_lt(levels[j - 1]):
            levels[j], levels[j - 1] = levels[j - 1], levels[j]
            j -= 1
        i += 1


def _mk_level_succ(parent):
    assert isinstance(parent, Level)
    h = _mix1(parent.hash())
    bucket = _INTERN_LEVEL_SUCC.get(h, None)
    if bucket is None:
        e = LevelSucc(parent)
        _INTERN_LEVEL_SUCC[h] = [e]
        return e
    for existing in bucket:
        if existing.parent is parent:
            return existing
    e = LevelSucc(parent)
    bucket.append(e)
    return e


def level_max(lhs, rhs):
    """
    ``max lhs rhs`` exactly as written, for a level read from an
    export: a parsed level keeps its shape so it can be written back
    and compared the way the kernel that produced it would.
    """
    return _mk_level_max(lhs, rhs)


def level_imax(lhs, rhs):
    """``imax lhs rhs`` exactly as written (see `level_max`)."""
    return _mk_level_imax(lhs, rhs)


def _mk_level_max(lhs, rhs):
    assert isinstance(lhs, Level)
    assert isinstance(rhs, Level)
    h = _mix2(lhs.hash(), rhs.hash())
    bucket = _INTERN_LEVEL_MAX.get(h, None)
    if bucket is None:
        e = LevelMax(lhs, rhs)
        _INTERN_LEVEL_MAX[h] = [e]
        return e
    for existing in bucket:
        if existing.lhs is lhs and existing.rhs is rhs:
            return existing
    e = LevelMax(lhs, rhs)
    bucket.append(e)
    return e


def _mk_level_imax(lhs, rhs):
    assert isinstance(lhs, Level)
    assert isinstance(rhs, Level)
    h = _mix2(lhs.hash(), rhs.hash())
    bucket = _INTERN_LEVEL_IMAX.get(h, None)
    if bucket is None:
        e = LevelIMax(lhs, rhs)
        _INTERN_LEVEL_IMAX[h] = [e]
        return e
    for existing in bucket:
        if existing.lhs is lhs and existing.rhs is rhs:
            return existing
    e = LevelIMax(lhs, rhs)
    bucket.append(e)
    return e


def _mk_level_param(name):
    assert isinstance(name, Name)
    h = _mix1(name.hash())
    bucket = _INTERN_LEVEL_PARAM.get(h, None)
    if bucket is None:
        e = LevelParam(name)
        _INTERN_LEVEL_PARAM[h] = [e]
        return e
    for existing in bucket:
        if existing.name is name:
            return existing
    e = LevelParam(name)
    bucket.append(e)
    return e


def _mk_sort(level):
    assert isinstance(level, Level)
    h = _mix1(level.hash())
    bucket = _INTERN_SORT.get(h, None)
    if bucket is None:
        e = Sort(level)
        _INTERN_SORT[h] = [e]
        return e
    for existing in bucket:
        if existing.level is level:
            return existing
    e = Sort(level)
    bucket.append(e)
    return e


def _mk_const(name, levels):
    assert isinstance(name, Name)
    h = name.hash()
    for lvl in levels:
        assert isinstance(lvl, Level)
        h = (h * 1000003) ^ lvl.hash()
    slot = (h ^ (h >> 16)) & _CONST_CACHE_MASK
    existing = _CONST_CACHE[slot]
    if existing is not None and existing.name is name:
        el = existing.levels
        if len(el) == len(levels):
            match = True
            for i in range(len(levels)):
                if el[i] is not levels[i]:
                    match = False
                    break
            if match:
                return existing
    e = Const(name=name, levels=levels)
    _CONST_CACHE[slot] = e
    return e


def _mk_const1(name, l0):
    assert isinstance(name, Name)
    assert isinstance(l0, Level)
    h = (name.hash() * 1000003) ^ l0.hash()
    slot = (h ^ (h >> 16)) & _CONST_CACHE_MASK
    existing = _CONST_CACHE[slot]
    if existing is not None and existing.name is name:
        el = existing.levels
        if len(el) == 1 and el[0] is l0:
            return existing
    e = Const(name=name, levels=[l0])
    _CONST_CACHE[slot] = e
    return e


def _mk_const2(name, l0, l1):
    assert isinstance(name, Name)
    assert isinstance(l0, Level)
    assert isinstance(l1, Level)
    h = (((name.hash() * 1000003) ^ l0.hash()) * 1000003) ^ l1.hash()
    slot = (h ^ (h >> 16)) & _CONST_CACHE_MASK
    existing = _CONST_CACHE[slot]
    if existing is not None and existing.name is name:
        el = existing.levels
        if len(el) == 2 and el[0] is l0 and el[1] is l1:
            return existing
    e = Const(name=name, levels=[l0, l1])
    _CONST_CACHE[slot] = e
    return e


# Binder style is fixed per `_mk_binder_*` factory, so we use one
# table per style. The hash mixes name + type only; left/right are
# implied by which table you're in.

# Binders are NOT hash-consed. Each `Binder` instance carries a
# mutable `_fvar` slot used by `binder.fvar()` to hand out a stable
# `FVar` for that *binding occurrence*. Interning would collapse two
# distinct binding positions that happen to share `(name, type)` into
# one instance, so both positions would receive the *same* FVar — the
# type-checker uses FVar identity to distinguish enclosing binders, so
# this silently corrupts inferred types (e.g. `∀ p p, Eq p p` checks
# even where the declared signature was `∀ p a, Eq p a`).

def _mk_binder_default(name, type):
    return Binder(name, type, style=_BINDER_DEFAULT)


def _mk_binder_implicit(name, type):
    return Binder(name, type, style=_BINDER_IMPLICIT)


def _mk_binder_instance(name, type):
    return Binder(name, type, style=_BINDER_INSTANCE)


def _mk_binder_strict_implicit(name, type):
    return Binder(name, type, style=_BINDER_STRICT_IMPLICIT)


# App is hash-consed via `_INTERN_APP`. Its fields (`fn`, `arg`)
# are themselves Exprs, mostly drawn from already-interned classes
# (`Const`, `Sort`, `Proj`, …) or from other interned Apps,
# so identity-keyed bucket lookup finds duplicates reliably during
# reduction (the case `assemble*`-family `init.ndjson` decls hit).
#
# Lambda / ForAll have no intern table: their binders carry a
# mutable `_fvar` slot used by `binder.fvar()` to hand out a stable
# FVar for that *binding occurrence*, so binders themselves can't be
# interned (see the comment by `_mk_binder_default`).

def _mk_app(fn, arg):
    """Allocate a `App(fn, arg)`."""
    assert isinstance(fn, Expr)
    assert isinstance(arg, Expr)
    return App(fn, arg)


def _mk_lambda(binder, body):
    return Lambda(binder, body)


def _mk_forall(binder, body):
    return ForAll(binder, body)


@always_inline
def _mk_lambda_flat(name, style, btype, body):
    e = instantiate(Lambda)
    e._init_flat(name, btype, body, style, None)
    return e


@always_inline
def _mk_forall_flat(name, style, btype, body):
    e = instantiate(ForAll)
    e._init_flat(name, btype, body, style, None)
    return e


def _mk_proj(struct_name, field_index, struct_expr):
    assert isinstance(struct_name, Name)
    assert isinstance(struct_expr, Expr)
    return Proj(struct_name, field_index, struct_expr)


def _mk_let(name, type, value, body):
    assert isinstance(name, Name)
    assert isinstance(type, Expr)
    assert isinstance(value, Expr)
    assert isinstance(body, Expr)
    return Let(name=name, type=type, value=value, body=body)


class Name(_Item):
    """
    Lean's ``Name`` inductive type — a linked structure mirroring::

        inductive Name | anonymous | str (p : Name) (s : String) | num (p : Name) (n : Nat)

    Use the ``Name.ANONYMOUS`` singleton for the anonymous case, then
    build up via ``.child(suffix)`` for ``Name.str`` parts and
    ``.num_child(idx)`` for ``Name.num`` parts. Build from a flat list
    of string parts via ``Name.of([...])``.

    Subclasses ``_AnonymousName``, ``StrName``, and ``NumName`` provide
    the actual data; this base class is abstract-in-spirit (don't
    construct it directly).
    """

    _attrs_ = [
        '_level_cache', '_empty_const', 'parent', '_hash',
        'is_internal', 'is_private',
        '_decl_dict', '_decl_cached',
    ]
    _immutable_fields_ = ['parent', '_hash', 'is_internal', 'is_private']

    def __init__(self):
        # Lazy cache for `as_level_param()`; populated on first call.
        # Subclasses set their own `parent` / `_hash` / `is_internal` /
        # `is_private` fields after calling this.
        self._level_cache = None
        # Lazy cache for `const()` with no universe levels.
        self._empty_const = None
        # Inline cache for `get_decl`: the declarations dict this name
        # was last resolved in, and the declaration it resolved to.
        # Names are interned, so this turns the hot Name-keyed r_dict
        # probe (indirect hash/eq calls) into two field reads. Sound for
        # the same reason `_get_decl` may be `@elidable`: a registered
        # binding is never replaced (`AlreadyDeclared`), and the dict
        # identity check keeps distinct environments apart.
        self._decl_dict = None
        self._decl_cached = None

    @staticmethod
    def simple(part):
        """A name with one (string) part."""
        return Name.ANONYMOUS.child(part)

    @staticmethod
    def from_str(s):
        """Construct a name by splitting a string on ``.``. A digit-only
        part becomes a *numeric* part -- the inverse of how names print,
        so e.g. the ``.0.`` component of a private name round-trips
        (an all-string parse can never equal such a name)."""
        name = Name.ANONYMOUS
        for p in s.split("."):
            if p and p.isdigit():
                name = name.num_child(rbigint.fromdecimalstr(p))
            else:
                name = name.child(p)
        return name

    @staticmethod
    @not_rpython
    def of(parts):
        """
        Test helper: build a name from a flat list of parts. ``str``
        parts become ``Name.str``; ``int`` parts become ``Name.num``.

        Not used in translated code — call ``.child(s)`` / ``.num_child(idx)``
        directly there.
        """
        name = Name.ANONYMOUS
        for p in parts:
            if isinstance(p, int):
                name = name.num_child(rbigint.fromint(p))
            else:
                name = name.child(p)
        return name

    def child(self, suffix):
        """Construct a ``Name.str`` child of this name."""
        return _mk_str_name(self, suffix)

    def num_child(self, idx):
        """
        Construct a ``Name.num`` child of this name. ``idx`` is the
        integer index (an ``rbigint`` since Lean's ``Nat`` is unbounded).
        """
        return _mk_num_name(self, idx)

    def num_child_int(self, idx):
        """Construct a ``Name.num`` child from a non-negative machine int."""
        return _mk_num_name_int(self, idx)

    def __repr__(self):
        return "`%s" % (self.str(),)

    @elidable
    def hash(self):
        return self._hash

    @not_rpython
    def __hash__(self):
        return self.hash()

    @not_rpython
    def __eq__(self, other):
        # Override `_Item.__eq__`: that compares `__dict__` items, which
        # would recurse infinitely through the self-link in
        # `_AnonymousName.parent`. We have `syntactic_eq` already
        # implemented per-subclass — use it.
        if not isinstance(other, Name):
            return NotImplemented
        return self.syntactic_eq(other)

    @not_rpython
    def __ne__(self, other):
        if not isinstance(other, Name):
            return NotImplemented
        return not self.syntactic_eq(other)

    def is_anonymous(self):
        # Default for `StrName` / `NumName`; `_AnonymousName` overrides.
        return False

    @always_inline
    def syntactic_eq(self, other):
        """
        Lean's ``Name.beq``: all `Name`s are globally hash-consed, so
        structural equality is pointer identity.
        """
        return self is other

    def user_name(self):
        """
        The user-facing prefix of this name — everything before the
        ``_@`` macro-scope marker introduced by Lean's ``MacroScopesView``
        encoding. If there is no ``_@`` marker, returns ``self`` unchanged.

        This is the inverse of ``MacroScopesView.review``: given a
        hygienic name like ``a._@.M._hygCtx._hyg.7``, returns ``a``.
        """
        # Walk leaf-to-root, tracking the root-most `_@` we encounter
        # (the boundary between the user-typed name and the macro
        # context). Per-subclass `is_at_marker()` keeps the loop free
        # of isinstance checks.
        last_marker = None
        cur = self
        while not cur.is_anonymous():
            if cur.is_at_marker():
                last_marker = cur
            cur = cur.parent
        if last_marker is None:
            return self
        return last_marker.parent

    def is_at_marker(self):
        """True if this is the ``_@`` macro-scope-boundary marker."""
        return False  # only StrName overrides

    def str(self):
        """
        Lean's ``Name.toString``: dot-joined parts, with non-identifier
        suffixes wrapped in ``«»``. Walked leaf-to-root so deep names
        don't blow the C stack on translated builds.
        """
        if self.is_anonymous():
            return "[anonymous]"
        parts = []
        cur = self
        while not cur.is_anonymous():
            parts.append(cur._part_str())
            cur = cur.parent
        # parts is leaf-first; reverse to render root-first.
        parts.reverse()
        return ".".join(parts)

    def depth(self):
        """Number of components in this name (0 for anonymous)."""
        n = 0
        cur = self
        while not cur.is_anonymous():
            n += 1
            cur = cur.parent
        return n

    def app(self, *args):
        """
        Apply this name to the given argument(s).
        """
        return self.const().app(*args)


    def binder(self, type):
        """
        Bind this name in a (default) binder.
        """
        return Binder.default(name=self, type=type)

    def implicit_binder(self, type):
        """
        Bind this name in an implicit binder.
        """
        return Binder.implicit(name=self, type=type)

    def instance_binder(self, type):
        """
        Bind this name in an instance-implicit binder.
        """
        return Binder.instance(name=self, type=type)

    def strict_implicit_binder(self, type):
        """
        Bind this name in a strict implicit binder.
        """
        return Binder.strict_implicit(name=self, type=type)

    def const_empty(self):
        """Construct the cached universe-monomorphic constant for this name."""
        c = self._empty_const
        if c is None:
            c = Const(name=self, levels=_EMPTY_LEVELS)
            self._empty_const = c
        return c

    @unroll_safe
    def const(self, levels=None):
        """
        Construct a constant expression for this name.
        """
        if levels is None or len(levels) == 0:
            return self.const_empty()
        return _mk_const(self, levels)

    def declaration(self, type, kind, levels=None, safety=SAFETY_SAFE):
        """
        Make a declaration with this name.
        """
        return Declaration(
            name=self,
            type=type,
            levels=_EMPTY_LEVEL_NAMES if (levels is None or len(levels) == 0) else levels,
            kind=kind,
            safety=safety,
        )

    def constructor(self, type, num_params=0, num_fields=-1, cidx=0,
                    levels=None, is_unsafe=False, induct=None):
        """
        Make a constructor declaration with this name.

        When ``num_fields`` is omitted (``-1``), counts the leading
        ``ForAll`` binders in ``type`` past ``num_params`` (stopping at any
        non-``ForAll`` node such as a ``Let``).
        """
        if num_fields == -1:
            n = 0
            cur = type
            while isinstance(cur, ForAll):
                n += 1
                cur = cur.body
            num_fields = n - num_params
            if num_fields < 0:
                num_fields = 0
        constructor = Constructor(
            num_params=num_params,
            num_fields=num_fields,
            cidx=cidx,
            induct=self.parent if induct is None else induct,
        )
        return self.declaration(
            type=type, kind=constructor, levels=levels,
            safety=_safety_of(is_unsafe),
        )

    def inductive(
        self,
        type,
        all=None,
        constructors=None,
        recursors=None,
        num_nested=0,
        num_params=0,
        num_indices=0,
        is_reflexive=False,
        is_recursive=False,
        levels=None,
        ctor_names=None,
        is_unsafe=False,
    ):
        """
        Make an inductive type declaration with this name.

        ``all`` is the list of inductives in the mutual block; defaults
        to ``[self]`` for a non-mutual inductive. Matches Lean's
        ``InductiveVal.all``.
        """
        inductive = Inductive(
            name=self,
            all=[self] if all is None else all,
            constructors=[] if constructors is None else constructors,
            recursors=[] if recursors is None else recursors,
            num_nested=num_nested,
            num_params=num_params,
            num_indices=num_indices,
            is_reflexive=is_reflexive,
            is_recursive=is_recursive,
            ctor_names=ctor_names,
        )
        return self.declaration(
            type=type, kind=inductive, levels=levels,
            safety=_safety_of(is_unsafe),
        )

    def structure(self, type, constructor, levels=None, num_params=-1,
                  recursors=None):
        """
        Make a structure declaration with this name.

        Structures are inductive types that have only a single constructor and
        no indices. ``num_params`` defaults to the constructor's
        ``num_params``.
        """
        if num_params == -1:
            ck = constructor.kind
            assert isinstance(ck, Constructor)
            num_params = ck.num_params
        return self.inductive(
            type=type,
            constructors=[constructor],
            recursors=recursors,
            num_params=num_params,
            num_indices=0,
            levels=levels,
        )

    def definition(self, type, value, hint=1, levels=None,
                   safety=SAFETY_SAFE, all=None):
        """
        Make a definition of the given type and value with this name.

        ``all`` lists the members of the definition's mutual block when
        it has one (`DefinitionVal.all`).
        """
        definition = Definition(value=value, hint=hint, all=all)
        return self.declaration(type=type, kind=definition, levels=levels,
                                safety=safety)

    def opaque(self, type, value, levels=None, is_unsafe=False):
        """
        Make an opaque declaration with this name.
        """
        opaque = Opaque(value=value)
        return self.declaration(type=type, kind=opaque, levels=levels,
                                safety=_safety_of(is_unsafe))

    def axiom(self, type, levels=None, is_unsafe=False):
        """
        Make an axiom with this name.
        """
        return self.declaration(type=type, kind=Axiom(), levels=levels,
                                safety=_safety_of(is_unsafe))

    def quotient(self, type, kind, levels=None):
        """
        Make a Quot kernel-axiom declaration with this name.
        ``kind`` is one of the ``Quotient.KIND_*`` constants
        (type/ctor/lift/ind).
        """
        return self.declaration(type=type, kind=Quotient(kind=kind),
                                levels=levels)

    def theorem(self, type, value, levels=None):
        """
        Make a theorem with this name.
        """
        theorem = Theorem(value=value)
        return self.declaration(type=type, kind=theorem, levels=levels)

    def recursor(
        self,
        type,
        rules=None,
        num_motives=1,
        num_params=0,
        num_indices=0,
        num_minors=0,
        k=False,
        all=None,
        levels=None,
        is_unsafe=False,
    ):
        """
        Make a recursor with this name.

        ``all`` is the list of inductives this recursor is for (Lean's
        ``RecursorVal.all``). For a non-mutual recursor named
        ``Foo.rec``, the default is ``[Foo]`` — the recursor's parent
        name. Mutual recursors must pass ``all`` explicitly.
        """
        if all is None:
            all = [self.parent]
        recursor = Recursor(
            all=all,
            rules=[] if rules is None else rules,
            k=k,
            num_params=num_params,
            num_indices=num_indices,
            num_motives=num_motives,
            num_minors=num_minors,
        )
        return self.declaration(
            type=type, kind=recursor, levels=levels,
            safety=_safety_of(is_unsafe),
        )

    def let(self, type, value, body):
        """
        Construct a let expression with this name.
        """
        return _mk_let(self, type, value, body)

    def proj(self, field_index, struct_expr):
        """
        Construct a projection with this name.
        """
        return _mk_proj(self, field_index, struct_expr)


    def as_level_param(self):
        """
        Return this name's `LevelParam`. Cached: every reader
        (the FFI walker's `read_level` for `Lean.Level.param`, the
        exporter's pre-emit, tests, etc.) sees the same instance,
        so `compute_unique_id`-based dedup in the exporter works
        without a separate name-keyed cache.

        Spelled `as_level_param` rather than `level` because the
        latter would shadow `Sort.level` in RPython's annotator
        (both are read as `.level`; the union of an instancemethod
        PBC and `Level` is then unanalysable).
        """
        if self._level_cache is None:
            self._level_cache = _mk_level_param(self)
        return self._level_cache

    # Kept for backwards-compat with test fixtures that call `.level()`
    # — they don't run through the annotator in the same way, so the
    # name collision is harmless there.
    level = as_level_param


class _AnonymousName(Name):
    """
    Lean's ``Name.anonymous``. Singleton — use ``Name.ANONYMOUS``.

    Self-links ``parent`` to itself so generic walkers don't have to
    null-check; callers gate on ``is_anonymous()`` before recursing.
    """

    _attrs_ = []

    def __init__(self):
        Name.__init__(self)
        self.parent = self
        self._hash = 0x345678
        self.is_internal = False
        self.is_private = False

    def is_anonymous(self):
        return True

    def has_macro_scopes(self):
        return False

    def _part_str(self):
        # Anonymous never contributes a part to `str()` — the iterative
        # walk in `Name.str()` stops before calling this.
        return ""


class StrName(Name):
    """Lean's ``Name.str p s``: a string-suffixed name nested in ``p``."""

    _attrs_ = ['suffix']
    _immutable_fields_ = ['suffix']

    def __init__(self, parent, suffix, h):
        Name.__init__(self)
        self.parent = parent
        self.suffix = suffix
        self._hash = h
        self.is_internal = (
            parent.is_internal
            or (len(suffix) > 0 and suffix[0] == "_")
        )
        self.is_private = parent.is_private or suffix == "_private"

    def has_macro_scopes(self):
        # Lean: `.str _ s => s == "_hyg"`
        return self.suffix == "_hyg"

    def is_at_marker(self):
        return self.suffix == "_@"

    def _part_str(self):
        # Lean's `escapePart`: wrap suffix in `«»` if any non-identifier
        # character is present.
        s = self.suffix
        for c in s:
            if ord(c) > 127 or c.isalnum() or c in "'_":
                continue
            return "\xc2\xab" + s + "\xc2\xbb"
        return s


class NumName(Name):
    """
    Lean's ``Name.num p n``: a numerically-indexed name nested in ``p``.
    Non-negative indices that fit in a machine int are stored directly in
    ``_small_idx`` without allocating an ``rbigint``; larger indices store
    ``_small_idx = -1`` and the ``rbigint`` in ``_big_idx``.
    """

    _attrs_ = ['_small_idx', '_big_idx']
    _immutable_fields_ = ['_small_idx', '_big_idx']

    def __init__(self, parent, small_idx, big_idx, h):
        Name.__init__(self)
        self.parent = parent
        self._small_idx = small_idx
        self._big_idx = big_idx
        self._hash = h
        # Lean's `isInternal` / private-name checks: num parts don't
        # trigger themselves but they don't block parent propagation.
        self.is_internal = parent.is_internal
        self.is_private = parent.is_private

    def has_macro_scopes(self):
        # Lean: `.num n _ => hasMacroScopes n`
        return self.parent.has_macro_scopes()

    def idx_str(self):
        if self._small_idx >= 0:
            return str(self._small_idx)
        assert self._big_idx is not None
        return self._big_idx.str()

    def idx_int(self):
        if self._small_idx >= 0:
            return self._small_idx
        assert self._big_idx is not None
        return self._big_idx.toint()

    def _part_str(self):
        return self.idx_str()


def names(*many):
    """
    Create a bunch of names at once.
    """
    return [Name.from_str(each) for each in many]


#: The anonymous name.
Name.ANONYMOUS = _AnonymousName()


_BINDER_DEFAULT = 0
_BINDER_IMPLICIT = 1
_BINDER_INSTANCE = 2
_BINDER_STRICT_IMPLICIT = 3
_BINDER_LEFT = ["(", "{", "[", "\xe2\xa6\x83"]
_BINDER_RIGHT = [")", "}", "]", "\xe2\xa6\x84"]
_BINDER_INFO_NAMES = ["default", "implicit", "instImplicit", "strictImplicit"]


class Binder(_Item):
    """
    A binder within a Lambda or ForAll.

    Only `type` is really functionally important, the other attributes are
    strictly for pretty printing.
    """

    _attrs_ = ['name', 'type', '_pos_style', '_fvar']
    _immutable_fields_ = ['name', 'type']

    @staticmethod
    def default(name, type):
        """
        A default style binder.
        """
        return _mk_binder_default(name, type)

    @staticmethod
    def implicit(name, type):
        """
        An implicit style binder.
        """
        return _mk_binder_implicit(name, type)

    @staticmethod
    def instance(name, type):
        """
        An intance-implicit style binder.
        """
        return _mk_binder_instance(name, type)

    @staticmethod
    def strict_implicit(name, type):
        """
        A strict implicit style binder.
        """
        return _mk_binder_strict_implicit(name, type)

    def __init__(self, name, type, left=None, right=None, style=_BINDER_DEFAULT):
        if left is not None:
            if left == "{":
                style = _BINDER_IMPLICIT
            elif left == "[":
                style = _BINDER_INSTANCE
            elif left == "\xe2\xa6\x83":
                style = _BINDER_STRICT_IMPLICIT
            else:
                style = _BINDER_DEFAULT
        self.name = name
        self.type = type
        #: Packs `(position << 2) | style`: the binding position this binder
        #: stands at (shared by `with_type`, carried as its fvar's id) plus
        #: its 2-bit binder style (`_BINDER_*`).
        self._pos_style = (next(FVar._counter) << 2) | style
        self._fvar = None

    def style(self):
        return self._pos_style & 3

    def get_binder(self):
        return self

    def left_bracket(self):
        return _BINDER_LEFT[self._pos_style & 3]

    def right_bracket(self):
        return _BINDER_RIGHT[self._pos_style & 3]

    def hash(self):
        h = self.name.hash() ^ self.type.hash()
        h = (h * 1000003) ^ (self._pos_style & 3)
        return h & 0xFFFFFFFF

    def __repr__(self):
        return "<Binder %s>" % (self.name.str())

    @not_rpython
    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return (
            self.name == other.name
            and self.type == other.type
            and (self._pos_style & 3) == (other._pos_style & 3)
        )

    def to_implicit(self):
        return Binder.implicit(name=self.name, type=self.type)

    def is_default(self):
        """
        Is this a default binder (i.e. not implicit, instance or strict)?
        """
        return (self._pos_style & 3) == _BINDER_DEFAULT

    def is_instance(self):
        """
        Is this a typeclass instance binder?
        """
        return (self._pos_style & 3) == _BINDER_INSTANCE

    def fvar(self):
        """
        An FVar for this binder.

        Returns the same FVar each time so that identity comparisons
        work across inference and rendering.
        """
        fvar = self._fvar
        if fvar is None:
            fvar = FVar(self, self._pos_style >> 2)
            self._fvar = fvar
        return fvar

    def bind_fvar(self, fvar, depth):
        if not self.type.has_fvar():
            return self
        new_type = self.type.bind_fvar(fvar, depth)
        if new_type is self.type:
            return self
        return self.with_type(type=new_type)

    def incr_free_bvars(self, expr, depth):
        if self.type.loose_bvar_range() <= depth:
            return self
        return self.with_type(type=self.type.incr_free_bvars(expr, depth))

    def instantiate(self, expr, depth=0):
        if self.type.loose_bvar_range() <= depth:
            return self
        return self.with_type(type=self.type.instantiate(expr, depth))

    def subst_levels(self, subts):
        new_type = self.type.subst_levels(subts)
        if new_type is self.type:
            return self
        return self.with_type(type=new_type)

    def syntactic_eq(self, other):
        """
        Check if this binder is syntactically equal to another.
        """
        assert isinstance(other, Binder)
        # TODO - does syntactic equality really care about binder info/name?
        return (
            (self._pos_style & 3) == (other._pos_style & 3)
            and syntactic_eq(self.name, other.name)
            and syntactic_eq(self.type, other.type)
        )

    def with_type(self, type):
        """
        Create a new binder of the same name and kind but with a new type.
        """
        binder = Binder(self.name, type, style=self._pos_style & 3)
        binder._pos_style = self._pos_style
        return binder


def leq(fn):
    def leq(self, other, balance=0):
        if self is other or syntactic_eq(self, other):
            return balance >= 0
        return fn(self, other, balance)

    return leq


# Based on https://github.com/gebner/trepplein/blob/c704ffe81941779dacf9efa20a75bf22832f98a9/src/main/scala/trepplein/level.scala#L100
class Level(_Item):
    _attrs_ = ['_hash', '_normal', '_sort_cache', '_succ_cache', 'has_param']
    _immutable_fields_ = ['_hash', 'has_param']

    #: The normal form, once computed (levels are immutable and
    #: interned, so it never changes).
    _normal = None
    _sort_cache = None
    _succ_cache = None

    def check_params(self, allowed):
        """Return the first `LevelParam` name not in ``allowed``, or None."""
        return None

    @elidable
    def hash(self):
        """
        A content hash. Subclasses set ``self._hash`` eagerly in
        ``__init__`` (mixing parent / lhs+rhs / name hashes), so this
        is O(1) and JIT-foldable.
        """
        return self._hash

    def str(self):
        parts = []
        text, balance = self.pretty_parts()
        if text:
            parts.append(text)
        if balance:
            parts.append(str(balance))
        # FIXME: Actually get rid of this and implement it on each level type
        return " + ".join(parts)

    def eq(self, other):
        """
        Whether two levels denote the same universe for every
        assignment of their parameters: their normal forms coincide,
        or each is at most the other.
        """
        if self is other:
            return True
        n1 = self.normalize()
        n2 = other.normalize()
        if syntactic_eq(n1, n2):
            return True
        return n1.leq(n2) and n2.leq(n1)

    def to_offset(self):
        """``(base, k)`` with ``self = base + k`` and ``base`` not a successor."""
        return self, 0

    def normalize(self):
        """
        A canonical form: the arguments of a max are flattened, sorted,
        and merged (an explicit universe subsumed by a larger offset, a
        base kept only at its largest offset), and a successor of a max
        is pushed into each argument. Equal universes have syntactically
        equal normal forms far more often than not, which is what makes
        `eq` decide the reorderings that structural comparison cannot.
        """
        normal = self._normal
        if normal is None:
            normal = self.normalize_at(0)
            self._normal = normal
        return normal

    def normalize_at(self, k):
        """The normal form of ``self + k`` (``self`` not a successor)."""
        return self.succ_n(k)

    def norm_kind(self):
        """Ordering class among level kinds in a normal form."""
        return 0

    def norm_lt(self, other):
        """A total order on levels, for sorting a max's arguments."""
        if self is other:
            return False
        b1, k1 = self.to_offset()
        b2, k2 = other.to_offset()
        if b1 is not b2 and not syntactic_eq(b1, b2):
            kind1 = b1.norm_kind()
            kind2 = b2.norm_kind()
            if kind1 != kind2:
                return kind1 < kind2
            return b1.norm_lt_same_kind(b2)
        return k1 < k2

    def norm_lt_same_kind(self, other):
        return False

    def is_not_zero(self):
        """Whether this level is nonzero under every assignment of its
        parameters."""
        return False

    def push_max_args(self, out):
        """Append this level's max arguments (itself, unless a max)."""
        out.append(self)

    def succ_n(self, k):
        level = self
        while k > 0:
            level = level.succ()
            k -= 1
        return level

    def sort(self):
        """
        Return a Sort for this level.
        """
        s = self._sort_cache
        if s is None:
            s = _mk_sort(self)
            self._sort_cache = s
        return s

    def succ(self):
        """
        Return the level which is successor to this one.
        """
        s = self._succ_cache
        if s is None:
            s = _mk_level_succ(self)
            self._succ_cache = s
        return s

    def gt(self, other, balance):
        """Whether ``other + balance ≤ self``; every `leq` is
        ``self ≤ other + balance``, so the two convert with a sign flip."""
        raise NotImplementedError

    def imax_leq(self, imax, other, balance):
        """Check imax ≤ other when self is the imax's rhs: both sides of
        the imax must fit, since it is their max unless this rhs is
        zero (when it is zero itself)."""
        return imax.lhs.leq(other, balance) and self.leq(other, balance)

    def imax_gt(self, imax, other, balance):
        """Check other ≤ imax when self is the imax's rhs: only the rhs
        can be relied on, since a zero rhs zeroes the whole imax."""
        return self.gt(other, balance)

    def max(self, other):
        """
        Return the (simplified) max of this level with another: one
        side is dropped only when the other is at least as large for
        every assignment of the parameters.
        """
        if self is other:
            return self
        if isinstance(other, LevelZero):
            return self
        if isinstance(other, LevelMax):
            if syntactic_eq(other.lhs, self) or syntactic_eq(other.rhs, self):
                return other
        if other.leq(self):
            return self
        if self.leq(other):
            return other
        return _mk_level_max(self, other)

    def imax(self, other):
        """
        Return the (simplified) imax of this level with another.
        """
        if self is other:
            return self

        if isinstance(other, LevelZero):
            return LEVEL_ZERO
        if syntactic_eq(self, LEVEL_ONE):
            return other
        if other.is_not_zero():
            return self.max(other)
        return _mk_level_imax(self, other)


class LevelZero(Level):
    _attrs_ = []

    def __init__(self):
        self._hash = 0x4C5A  # arbitrary distinct from other level kinds
        self.has_param = False
        self._normal = self

    def __repr__(self):
        return "<Level 0>"

    @leq
    def leq(self, other, balance):
        if balance >= 0:
            return True
        if isinstance(other, LevelParam):
            return balance >= 0
        return other.gt(self, -balance)

    def gt(self, other, balance):
        if isinstance(other, LevelZero):
            return balance <= 0
        return False

    def pretty_parts(self):
        return "", 0

    def subst_levels(self, substs):
        return self

    def subst_levels_lists(self, params, levels):
        return self

    def syntactic_eq(self, other):
        assert isinstance(other, LevelZero)
        return True

    def max(self, other):
        return other

    def imax(self, other):
        return other


LEVEL_ZERO = LevelZero()


class LevelSucc(Level):
    _attrs_ = ['parent']
    _immutable_fields_ = ['parent']

    def __init__(self, parent):
        self.parent = parent
        self.has_param = parent.has_param
        self._hash = ((parent.hash() * 1000003) ^ 0x53C7) & 0xFFFFFFFF
        if (parent._normal is parent
                and not isinstance(parent, LevelMax)
                and not isinstance(parent, LevelIMax)):
            self._normal = self

    def check_params(self, allowed):
        if not self.has_param:
            return None
        return self.parent.check_params(allowed)

    def __repr__(self):
        joined = " + ".join(str(part) for part in self.pretty_parts() if part)
        return "<Level {}>".format(joined)

    @leq
    def leq(self, other, balance):
        return self.parent.leq(other, balance - 1)

    def gt(self, lhs, balance):
        return lhs.leq(self.parent, -balance + 1)

    def to_offset(self):
        base, k = self.parent.to_offset()
        return base, k + 1

    def normalize(self):
        normal = self._normal
        if normal is None:
            base, k = self.to_offset()
            normal = base.normalize_at(k)
            self._normal = normal
        return normal

    def norm_kind(self):
        return 1

    def is_not_zero(self):
        return True

    def pretty_parts(self):
        text, balance = self.parent.pretty_parts()
        return text, balance + 1

    def subst_levels(self, substs):
        if not self.has_param:
            return self
        new_parent = self.parent.subst_levels(substs)
        if new_parent is self.parent:
            return self
        return new_parent.succ()

    def subst_levels_lists(self, params, levels):
        if not self.has_param:
            return self
        new_parent = self.parent.subst_levels_lists(params, levels)
        if new_parent is self.parent:
            return self
        return new_parent.succ()

    def syntactic_eq(self, other):
        assert isinstance(other, LevelSucc)
        return syntactic_eq(self.parent, other.parent)

    def max(self, other):
        if self is other:
            return self
        if isinstance(other, LevelSucc):
            return self.parent.max(other.parent).succ()
        if syntactic_eq(self.parent, other):
            return self
        return Level.max(self, other)


class LevelMax(Level):
    _attrs_ = ['lhs', 'rhs']
    _immutable_fields_ = ['lhs', 'rhs']

    def __init__(self, lhs, rhs):
        self.lhs = lhs
        self.rhs = rhs
        self.has_param = lhs.has_param or rhs.has_param
        h = (lhs.hash() * 1000003) ^ rhs.hash()
        self._hash = ((h * 1000003) ^ 0x6D4A) & 0xFFFFFFFF

    def check_params(self, allowed):
        if not self.has_param:
            return None
        bad = self.lhs.check_params(allowed)
        if bad is not None:
            return bad
        return self.rhs.check_params(allowed)

    def __repr__(self):
        return "<Level max({!r} {!r})>".format(self.lhs, self.rhs)

    @leq
    def leq(self, other, balance):
        return self.lhs.leq(other, balance) and self.rhs.leq(other, balance)

    def gt(self, other, balance):
        return (
            other.leq(self.lhs, -balance) or other.leq(self.rhs, -balance)
        )

    def imax_leq(self, imax, other, balance):
        return (
            imax.lhs.imax(self.lhs).leq(other, balance)
            and imax.lhs.imax(self.rhs).leq(other, balance)
        )

    def norm_kind(self):
        return 2

    def norm_lt_same_kind(self, other):
        assert isinstance(other, LevelMax)
        if not syntactic_eq(self.lhs, other.lhs):
            return self.lhs.norm_lt(other.lhs)
        return self.rhs.norm_lt(other.rhs)

    def is_not_zero(self):
        return self.lhs.is_not_zero() or self.rhs.is_not_zero()

    def push_max_args(self, out):
        self.lhs.push_max_args(out)
        self.rhs.push_max_args(out)

    def normalize_at(self, k):
        todo = []
        self.push_max_args(todo)
        args = []
        for each in todo:
            each.normalize().push_max_args(args)
        _sort_levels(args)
        # An explicit universe k is subsumed by any argument at offset
        # >= k; keep the largest explicit one only when nothing does.
        i = 0
        n = len(args)
        if isinstance(args[i].to_offset()[0], LevelZero):
            while i + 1 < n and isinstance(args[i + 1].to_offset()[0], LevelZero):
                i += 1
            explicit = args[i].to_offset()[1]
            j = i + 1
            while j < n:
                if args[j].to_offset()[1] >= explicit:
                    break
                j += 1
            if j < n:
                i += 1
        kept = [args[i]]
        prev_base, prev_off = args[i].to_offset()
        i += 1
        while i < n:
            base, off = args[i].to_offset()
            if syntactic_eq(prev_base, base):
                if prev_off < off:
                    prev_off = off
                    kept[len(kept) - 1] = args[i]
            else:
                prev_base = base
                prev_off = off
                kept.append(args[i])
            i += 1
        result = kept[len(kept) - 1].succ_n(k)
        i = len(kept) - 2
        while i >= 0:
            result = _mk_level_max(kept[i].succ_n(k), result)
            i -= 1
        return result

    def pretty_parts(self):
        left, balance = self.lhs.pretty_parts()
        if not left:
            lhs = str(balance)
        elif balance == 0:
            lhs = left
        else:
            lhs = "(%s + %s)" % (left, balance)

        right, balance = self.rhs.pretty_parts()
        if not right:
            rhs = str(balance)
        elif balance == 0:
            rhs = right
        else:
            rhs = "(%s + %s)" % (right, balance)

        return "(max %s %s)" % (lhs, rhs), 0

    def subst_levels(self, substs):
        if not self.has_param:
            return self
        new_lhs = self.lhs.subst_levels(substs)
        new_rhs = self.rhs.subst_levels(substs)
        if new_lhs is self.lhs and new_rhs is self.rhs:
            return self
        return new_lhs.max(new_rhs)

    def subst_levels_lists(self, params, levels):
        if not self.has_param:
            return self
        new_lhs = self.lhs.subst_levels_lists(params, levels)
        new_rhs = self.rhs.subst_levels_lists(params, levels)
        if new_lhs is self.lhs and new_rhs is self.rhs:
            return self
        return new_lhs.max(new_rhs)

    def syntactic_eq(self, other):
        assert isinstance(other, LevelMax)
        return syntactic_eq(self.lhs, other.lhs) and syntactic_eq(self.rhs, other.rhs)


class LevelIMax(Level):
    _attrs_ = ['lhs', 'rhs']
    _immutable_fields_ = ['lhs', 'rhs']

    def __init__(self, lhs, rhs):
        self.lhs = lhs
        self.rhs = rhs
        self.has_param = lhs.has_param or rhs.has_param
        h = (lhs.hash() * 1000003) ^ rhs.hash()
        self._hash = ((h * 1000003) ^ 0x694D) & 0xFFFFFFFF

    def check_params(self, allowed):
        if not self.has_param:
            return None
        bad = self.lhs.check_params(allowed)
        if bad is not None:
            return bad
        return self.rhs.check_params(allowed)

    def __repr__(self):
        return "<Level imax({!r} {!r})>".format(self.lhs, self.rhs)

    @leq
    def leq(self, other, balance):
        # A max on the right may contain this imax outright; look
        # there before decomposing the imax, which loses information.
        if isinstance(other, LevelMax):
            if self.leq(other.lhs, balance) or self.leq(other.rhs, balance):
                return True
        return self.rhs.imax_leq(self, other, balance)

    def gt(self, other, balance):
        return self.rhs.imax_gt(self, other, balance)

    def imax_leq(self, imax, other, balance):
        return (
            imax.lhs.imax(self.rhs).leq(other, balance)
            and self.lhs.imax(self.rhs).leq(other, balance)
        )

    def norm_kind(self):
        return 3

    def norm_lt_same_kind(self, other):
        assert isinstance(other, LevelIMax)
        if not syntactic_eq(self.lhs, other.lhs):
            return self.lhs.norm_lt(other.lhs)
        return self.rhs.norm_lt(other.rhs)

    def is_not_zero(self):
        return self.rhs.is_not_zero()

    def normalize_at(self, k):
        lhs = self.lhs.normalize()
        rhs = self.rhs.normalize()
        if isinstance(rhs, LevelMax):
            return _mk_level_max(
                lhs.imax(rhs.lhs), lhs.imax(rhs.rhs),
            ).normalize_at(k)
        if isinstance(rhs, LevelIMax):
            return _mk_level_max(
                lhs.imax(rhs.rhs), rhs.lhs.imax(rhs.rhs),
            ).normalize_at(k)
        result = lhs.imax(rhs)
        if not isinstance(result, LevelIMax):
            # The imax turned into a max (or a side) that the flattening
            # and sorting of normal forms still has to reach.
            result = result.normalize()
        return result.succ_n(k)

    def pretty_parts(self):
        return "(imax %s %s)" % (self.lhs.str(), self.rhs.str()), 0

    def subst_levels(self, substs):
        if not self.has_param:
            return self
        new_lhs = self.lhs.subst_levels(substs)
        new_rhs = self.rhs.subst_levels(substs)
        if new_lhs is self.lhs and new_rhs is self.rhs:
            return self
        return new_lhs.imax(new_rhs)

    def subst_levels_lists(self, params, levels):
        if not self.has_param:
            return self
        new_lhs = self.lhs.subst_levels_lists(params, levels)
        new_rhs = self.rhs.subst_levels_lists(params, levels)
        if new_lhs is self.lhs and new_rhs is self.rhs:
            return self
        return new_lhs.imax(new_rhs)

    def syntactic_eq(self, other):
        assert isinstance(other, LevelIMax)
        return syntactic_eq(self.lhs, other.lhs) and syntactic_eq(self.rhs, other.rhs)


class LevelParam(Level):
    _attrs_ = ['name']
    _immutable_fields_ = ['name']

    def __init__(self, name):
        self.name = name
        self.has_param = True
        self._hash = ((name.hash() * 1000003) ^ 0x5041) & 0xFFFFFFFF
        self._normal = self

    def check_params(self, allowed):
        for each in allowed:
            if self.name.syntactic_eq(each):
                return None
        return self.name

    def __repr__(self):
        return "<Level {}>".format(self.name.str())

    @leq
    def leq(self, other, balance):
        if isinstance(other, LevelZero):
            return False

        if isinstance(other, LevelParam):
            return balance >= 0 and syntactic_eq(self.name, other.name)
        if isinstance(other, LevelMax):
            return self.leq(other.lhs, balance) or self.leq(other.rhs, balance)

        return other.gt(self, -balance)

    def gt(self, other, balance):
        if isinstance(other, LevelZero):
            return balance <= 0
        if isinstance(other, LevelParam):
            return balance <= 0 and syntactic_eq(self.name, other.name)
        return False

    def pretty_parts(self):
        return self.name.str(), 0

    def syntactic_eq(self, other):
        assert isinstance(other, LevelParam)
        return syntactic_eq(self.name, other.name)

    def is_named(self, name):
        return self.name.syntactic_eq(name)

    def subst_levels(self, substs):
        return substs.get(self.name, self)

    def subst_levels_lists(self, params, levels):
        name = self.name
        n = len(params)
        if n == 1:
            return levels[0] if name is params[0] else self
        i = 0
        while i < n:
            if name is params[i]:
                return levels[i]
            i += 1
        return self

    def norm_kind(self):
        return 4

    def norm_lt_same_kind(self, other):
        assert isinstance(other, LevelParam)
        return self.name.str() < other.name.str()

    def imax_leq(self, imax, other, balance):
        """Check imax ≤ other by case-splitting on this param."""
        subst_zero = {self.name: LEVEL_ZERO}
        subst_succ = {self.name: self.succ()}
        return (
            imax.subst_levels(subst_zero).leq(
                other.subst_levels(subst_zero), balance,
            )
            and imax.subst_levels(subst_succ).leq(
                other.subst_levels(subst_succ), balance,
            )
        )

    def imax_gt(self, imax, other, balance):
        """Check other ≤ imax by case-splitting on this param."""
        subst_zero = {self.name: LEVEL_ZERO}
        subst_succ = {self.name: self.succ()}
        # `gt` carries its offset on the other side from `leq`.
        return (
            other.subst_levels(subst_zero).leq(
                imax.subst_levels(subst_zero), -balance,
            )
            and other.subst_levels(subst_succ).leq(
                imax.subst_levels(subst_succ), -balance,
            )
        )


LEVEL_ONE = LEVEL_ZERO.succ()


_LP_BIT = 1 << 62
_STYLE_SHIFT = 60
_CANON_BIT = 1 << 59
_LOOSE_MASK = 0x03FFFFFF
_NON_STYLE_UPPER_MASK = (_LOOSE_MASK << 33) | (1 << 32) | _LP_BIT


class Expr(_Item):
    # Five per-node immutable scalars are packed into one `_packed` word:
    #
    #   bits  0-31 : the content `hash()` (already masked to 32 bits)
    #   bit     32 : `has_fvar` (does any free variable occur)
    #   bits 33-58 : `loose_bvar_range` (largest loose de-Bruijn index + 1)
    #   bit     59 : `_CANON_BIT` (on `Const`/`Sort`: levels already normal)
    #   bits 60-61 : `binder_style` (0..3 on `FunBase`, 0 elsewhere)
    #   bit     62 : `has_level_param` (does any universe level param occur)
    #
    # Each was its own machine word before (`_hash`, plus a `_bvar_fvar`
    # that already folded the latter two). They are all small — a term's
    # bvar depth is tiny and the hash is 32-bit — so one word holds them
    # with bit 62 tracking universe-parameter presence for O(1) skips
    # during polymorphic constant import.
    _attrs_ = ['_packed', '_cache']
    _immutable_fields_ = ['_packed']
    #: Intrusive generation-stamped handle cache `(gen << 32) | handle` for
    #: `TermStore.import_term`, `leaf_for`, and `_import_with_levels` (0 = empty).
    _cache = 0

    @always_inline
    def hash(self):
        """
        A content hash (the low 32 bits of `_packed`). Subclasses mix
        the hashes of their sub-expressions / levels / names into it in
        ``__init__``. Used by the exporter's content-keyed dedup to
        match `lean4export`'s `HashMap Expr Nat`.
        """
        return self._packed & 0xFFFFFFFF

    @always_inline
    def loose_bvar_range(self):
        """The largest loose de-Bruijn index occurring + 1 (0 if none)."""
        return (self._packed >> 33) & _LOOSE_MASK

    @always_inline
    def has_fvar(self):
        """Whether any free variable (`FVar`) occurs in this term."""
        return ((self._packed >> 32) & 1) != 0

    @always_inline
    def has_level_param(self):
        """Whether any universe level parameter (`LevelParam`) occurs."""
        return (self._packed & _LP_BIT) != 0


    def bind_fvar(self, fvar, depth):
        return self

    def instantiate(self, expr, depth=0):
        return self

    def incr_free_bvars(self, count, depth):
        return self

    def head(self):
        """
        The head of an application spine.

        For ``f a b c``, returns ``f``. For non-applications, returns self.
        """
        expr = self
        while isinstance(expr, App):
            expr = expr.fn
        return expr

    def unapp(self):
        """
        Decompose an application spine into head and reversed arg list.

        For ``f a b c``, returns ``(f, [c, b, a])``. The args are
        reversed because they are peeled outermost-first; callers that
        need left-to-right order should reverse the result.
        """
        # Most spines we see are 1-4 args; preallocating skips the
        # first 2-3 list resizes per call (this is a hot path —
        # profiles consistently put `unapp` near the top).
        args = newlist_hint(4)
        expr = self
        while isinstance(expr, App):
            args.append(expr.arg)
            expr = expr.fn
        return expr, args

    def whnf(self, checker):
        """The weak head normal form of this expression."""
        return checker.whnf(self)

    def infer(self, checker):
        """The type of this expression, checking it along the way."""
        return checker.infer(self)

    def subst_levels(self, substs):
        return self

    @unroll_safe
    def app(self, arg, *more):
        """
        Apply this (which better be a function) to the given argument(s).
        """
        expr = _mk_app(self, arg)
        if not more:
            return expr
        return expr.app(*more)


    def binder_name(self, index):
        """The name of the ``index``-th binder, or None."""
        expr = self
        i = 0
        while isinstance(expr, ForAll):
            if i == index:
                return expr.name.user_name().str()
            i += 1
            expr = expr.body
        return None


class BVar(Expr):
    _attrs_ = ['id']
    _immutable_fields_ = ['id']

    def __init__(self, id):
        if id < 0 or id >= _LOOSE_MASK:
            raise ValueError("BVar index out of range")
        self.id = id
        bf = (id + 1) << 1
        self._packed = (((id * 1000003) ^ 0xB7A8) & 0xFFFFFFFF) | (bf << 32)

    def __repr__(self):
        return "<BVar %s>" % (self.id,)

    def str(self):
        return "#%s" % (self.id,)

    def syntactic_eq(self, other):
        assert isinstance(other, BVar)
        return self.id == other.id

    def instantiate(self, expr, depth=0):
        if self.id == depth:
            return expr.incr_free_bvars(depth, 0)
        elif self.id > depth:
            return _mk_bvar(self.id - 1)
        return self

    def incr_free_bvars(self, count, depth):
        if self.id >= depth:
            return _mk_bvar(self.id + count)
        return self


class FVar(Expr):
    """An FVar which refers to its binder by identity."""

    _attrs_ = ['id', 'binder', '_uid']
    _immutable_fields_ = ['id', 'binder', '_uid']

    _counter = count()

    def __init__(self, binder, id=-1):
        if id < 0:
            id = next(self._counter)
        self.id = id
        assert isinstance(binder, Binder)
        self.binder = binder
        bf = 1
        # FVars are unique by id, so hashing on id alone is fine.
        self._uid = _next_uid()
        self._packed = (((self.id * 1000003) ^ 0xF7A8) & 0xFFFFFFFF) | (bf << 32)

    def __repr__(self):
        return "<FVar id={} binder={!r}>".format(self.id, self.binder)


    def str(self):
        return self.binder.name.user_name().str()



    def syntactic_eq(self, other):
        assert isinstance(other, FVar)
        return self.id == other.id and syntactic_eq(self.binder, other.binder)


    def bind_fvar(self, fvar, depth):
        if self.id == fvar.id:
            return _mk_bvar(depth)
        return self


def _utf8_codepoints(s):
    """Decode UTF-8 bytes ``s`` into a list of Unicode codepoints."""
    out = []
    n = len(s)
    i = 0
    while i < n:
        b0 = ord(s[i])
        if b0 < 0x80:
            out.append(b0)
            i += 1
        elif (
            (b0 & 0xE0) == 0xC0
            and i + 1 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            out.append(((b0 & 0x1F) << 6) | (b1 & 0x3F))
            i += 2
        elif (
            (b0 & 0xF0) == 0xE0
            and i + 2 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
            and (ord(s[i + 2]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            b2 = ord(s[i + 2])
            out.append(((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F))
            i += 3
        elif (
            (b0 & 0xF8) == 0xF0
            and i + 3 < n
            and (ord(s[i + 1]) & 0xC0) == 0x80
            and (ord(s[i + 2]) & 0xC0) == 0x80
            and (ord(s[i + 3]) & 0xC0) == 0x80
        ):
            b1 = ord(s[i + 1])
            b2 = ord(s[i + 2])
            b3 = ord(s[i + 3])
            out.append(
                ((b0 & 0x07) << 18)
                | ((b1 & 0x3F) << 12)
                | ((b2 & 0x3F) << 6)
                | (b3 & 0x3F)
            )
            i += 4
        else:
            out.append(b0)
            i += 1
    return out


class LitStr(Expr):
    _attrs_ = ['val']
    _immutable_fields_ = ['val']

    def __init__(self, val):
        assert isinstance(val, str)
        self.val = val
        bf = 0
        self._packed = (((compute_hash(val) * 1000003) ^ 0x57A5) & 0xFFFFFFFF) | (bf << 32)

    def __repr__(self):
        return repr(self.val)

    def str(self):
        result = ['"']
        for c in self.val:
            if c == '"':
                result.append('\\"')
            elif c == "\\":
                result.append("\\\\")
            elif c == "\n":
                result.append("\\n")
            elif c == "\t":
                result.append("\\t")
            elif c == "\r":
                result.append("\\r")
            else:
                result.append(c)
        result.append('"')
        return "".join(result)

    def build_str_expr(self):
        cons = _LIST_CONS_CHAR
        expr = _LIST_NIL_CHAR
        char_of_nat = _CHAR_OF_NAT
        codepoints = _utf8_codepoints(self.val)
        for i in range(len(codepoints) - 1, -1, -1):
            char_expr = char_of_nat.app(LitNat.int(codepoints[i]))
            expr = cons.app(char_expr).app(expr)
        return _STRING_OF_LIST.app(expr)


    def syntactic_eq(self, other):
        assert isinstance(other, LitStr)
        return self.val == other.val


class Sort(Expr):
    _attrs_ = ['level']
    _immutable_fields_ = ['level']

    def __init__(self, level):
        self.level = level
        lp = _LP_BIT if level.has_param else 0
        canon = _CANON_BIT if level._normal is level else 0
        self._packed = (
            (((level.hash() * 1000003) ^ 0x5071) & 0xFFFFFFFF) | lp | canon
        )

    def __repr__(self):
        # No class name here, as we wouldn't want to see <Sort Type>
        return "<%s>" % (self.str(),)


    def str(self):
        """Pretty format this Sort."""
        text, balance = self.level.pretty_parts()

        if balance == 0:
            if not text:
                return "Prop"
            prefix = "Sort"
        else:
            prefix, balance = "Type", balance - 1

        if not text:
            if balance == 0:
                return "Type"
            return "%s %s" % (prefix, balance)

        if balance == 0:
            return "%s %s" % (prefix, text)
        return "%s (%s + %s)" % (prefix, text, balance)

    def subst_levels(self, substs):
        new_level = self.level.subst_levels(substs)
        if new_level is self.level:
            return self
        return new_level.sort()

    def syntactic_eq(self, other):
        assert isinstance(other, Sort)
        return syntactic_eq(self.level, other.level)


PROP = LEVEL_ZERO.sort()
TYPE = LEVEL_ONE.sort()


class Const(Expr):
    _attrs_ = ['name', 'levels']
    _immutable_fields_ = ['name', 'levels']

    def __init__(self, name, levels):
        self.name = name
        lp = 0
        canon = _CANON_BIT
        h = name.hash()
        for each in levels:
            assert isinstance(each, Level), "%s is not a Level" % (each,)
            if each.has_param:
                lp = _LP_BIT
            if each._normal is not each:
                canon = 0
            h = (h * 1000003) ^ each.hash()
        self.levels = levels
        self._packed = (((h * 1000003) ^ 0xC057) & 0xFFFFFFFF) | lp | canon

    def __repr__(self):
        return "`%s" % self.str()

    def child(self, part):
        """
        A child constant of this one.
        """
        return self.name.child(part).const()

    def is_named(self, name):
        return self.name.syntactic_eq(name)

    def def_eq(self, other):
        """
        Whether this is the same constant as ``other`` at definitionally
        equal universe levels.
        """
        assert isinstance(other, Const)
        if not self.name.syntactic_eq(other.name):
            return False
        if len(self.levels) != len(other.levels):
            return False
        for i, level in enumerate(self.levels):
            if not level.eq(other.levels[i]):
                return False
        return True


    def str(self):
        pretty = self.name.str()
        if not self.levels:
            return pretty
        strs = []
        for level in self.levels:
            each = level.str()
            strs.append(each if each else "0")
        return "%s.{%s}" % (pretty, ", ".join(strs))

    def syntactic_eq(self, other):
        assert isinstance(other, Const)
        if not self.name.syntactic_eq(other.name) or len(self.levels) != len(
            other.levels
        ):
            return False
        for i, level in enumerate(self.levels):
            if not syntactic_eq(level, other.levels[i]):
                return False
        return True

    @unroll_safe
    def subst_levels(self, substs):
        levels = self.levels
        if not levels:
            return self
        new_levels = None
        for i in range(len(levels)):
            new_level = levels[i].subst_levels(substs)
            if new_level is not levels[i]:
                if new_levels is None:
                    new_levels = list(levels)
                new_levels[i] = new_level
        if new_levels is None:
            return self
        return self.name.const(new_levels)


NAT = Name.simple("Nat").const()
NAT_ZERO = NAT.child("zero")
NAT_SUCC = NAT.child("succ")
NAT_ADD = NAT.child("add")
NAT_SUB = NAT.child("sub")
NAT_MUL = NAT.child("mul")
NAT_POW = NAT.child("pow")
NAT_GCD = NAT.child("gcd")
NAT_MOD = NAT.child("mod")
NAT_DIV = NAT.child("div")
NAT_BEQ = NAT.child("beq")
NAT_BLE = NAT.child("ble")
NAT_LAND = NAT.child("land")
NAT_LOR = NAT.child("lor")
NAT_XOR = NAT.child("xor")
NAT_SHIFT_LEFT = NAT.child("shiftLeft")
NAT_SHIFT_RIGHT = NAT.child("shiftRight")
STRING = Name.simple("String").const()

BOOL = Name.simple("Bool").const()
BOOL_TRUE = BOOL.child("true")
BOOL_FALSE = BOOL.child("false")

_NAT_NAME = NAT.name
_NAT_SUCC_NAME = NAT_SUCC.name
_NAT_REC_NAME = _NAT_NAME.child("rec")

_BIG_ZERO = rbigint.fromint(0)
_BIG_ONE = rbigint.fromint(1)
# Max exponent for Nat.pow / Nat.shiftLeft to prevent excessive computation
_REDUCE_POW_MAX_EXP = rbigint.fromint(1 << 24)


class LitNat(Expr):
    _attrs_ = ['val']
    _immutable_fields_ = ['val']

    def __init__(self, val):
        self.val = val
        bf = 0
        self._packed = (((val.hash() * 1000003) ^ 0x4A75) & 0xFFFFFFFF) | (bf << 32)

    def __repr__(self):
        return "<LitNat %s>" % (self.val.str(),)

    @staticmethod
    def char(char):
        return _mk_litnat(rbigint.fromint(ord(char)))

    @staticmethod
    def int(i):
        return _mk_litnat(rbigint.fromint(i))

    @staticmethod
    def long(i):
        return _mk_litnat(rbigint.fromlong(i))


    def str(self):
        return self.val.str()

    def syntactic_eq(self, other):
        assert isinstance(other, LitNat)
        return self.val.eq(other.val)

    def one_step_constructor(self):
        """
        Expose one Nat constructor: ``Nat.zero`` if the value is zero,
        otherwise ``Nat.succ (LitNat (val - 1))``.

        Used by iota reduction so the inductive step sees a concrete
        constructor without materialising the full Nat.succ chain.
        """
        if self.val.eq(_BIG_ZERO):
            return NAT_ZERO
        return NAT_SUCC.app(_mk_litnat(self.val.sub(_BIG_ONE)))




NAT_OP_NONE = 0
NAT_OP_ADD = 1
NAT_OP_SUB = 2
NAT_OP_MUL = 3
NAT_OP_POW = 4
NAT_OP_GCD = 5
NAT_OP_MOD = 6
NAT_OP_DIV = 7
NAT_OP_BEQ = 8
NAT_OP_BLE = 9
NAT_OP_LAND = 10
NAT_OP_LOR = 11
NAT_OP_XOR = 12
NAT_OP_SHL = 13
NAT_OP_SHR = 14


def nat_op_id(name):
    """Tag identifying a kernel native binary Nat op, or `NAT_OP_NONE`."""
    # Use `name_eq` (`@elidable`) so a promoted name folds in the JIT.
    if name_eq(name, NAT_ADD.name):
        return NAT_OP_ADD
    if name_eq(name, NAT_SUB.name):
        return NAT_OP_SUB
    if name_eq(name, NAT_MUL.name):
        return NAT_OP_MUL
    if name_eq(name, NAT_POW.name):
        return NAT_OP_POW
    if name_eq(name, NAT_GCD.name):
        return NAT_OP_GCD
    if name_eq(name, NAT_MOD.name):
        return NAT_OP_MOD
    if name_eq(name, NAT_DIV.name):
        return NAT_OP_DIV
    if name_eq(name, NAT_BEQ.name):
        return NAT_OP_BEQ
    if name_eq(name, NAT_BLE.name):
        return NAT_OP_BLE
    if name_eq(name, NAT_LAND.name):
        return NAT_OP_LAND
    if name_eq(name, NAT_LOR.name):
        return NAT_OP_LOR
    if name_eq(name, NAT_XOR.name):
        return NAT_OP_XOR
    if name_eq(name, NAT_SHIFT_LEFT.name):
        return NAT_OP_SHL
    if name_eq(name, NAT_SHIFT_RIGHT.name):
        return NAT_OP_SHR
    return NAT_OP_NONE


def is_nat_binop(name):
    """Whether ``name`` is one of the kernel's native binary Nat ops."""
    return nat_op_id(name) != NAT_OP_NONE


def nat_op_bigint(op_id, v1, v2):
    """Evaluate one of the 12 arithmetic `NAT_OP_*` ops on `rbigint`s, or
    return ``None`` if `op_id` declines (exponent/shift past cap) or is not
    an arithmetic op."""
    if op_id == NAT_OP_ADD:
        return v1.add(v2)
    if op_id == NAT_OP_SUB:
        if v1.lt(v2):
            return _BIG_ZERO
        return v1.sub(v2)
    if op_id == NAT_OP_MUL:
        return v1.mul(v2)
    if op_id == NAT_OP_POW:
        if v2.gt(_REDUCE_POW_MAX_EXP):
            return None
        return v1.pow(v2)
    if op_id == NAT_OP_GCD:
        return v1.gcd(v2)
    if op_id == NAT_OP_MOD:
        if v2.eq(_BIG_ZERO):
            return v1
        return v1.mod(v2)
    if op_id == NAT_OP_DIV:
        if v2.eq(_BIG_ZERO):
            return _BIG_ZERO
        return v1.div(v2)
    if op_id == NAT_OP_LAND:
        return v1.and_(v2)
    if op_id == NAT_OP_LOR:
        return v1.or_(v2)
    if op_id == NAT_OP_XOR:
        return v1.xor(v2)
    if op_id == NAT_OP_SHL:
        if v1.eq(_BIG_ZERO):
            return _BIG_ZERO
        if v2.gt(_REDUCE_POW_MAX_EXP):
            return None
        return v1.lshift(v2.toint())
    if op_id == NAT_OP_SHR:
        if v1.eq(_BIG_ZERO):
            return _BIG_ZERO
        try:
            shift = v2.toint()
        except OverflowError:
            return _BIG_ZERO
        return v1.rshift(shift)
    return None


def nat_binop_value(name, v1, v2):
    """
    The native result of the binary Nat op ``name`` on the literal
    values ``v1`` and ``v2``: a ``LitNat``, a ``Bool`` constant for
    the predicates, or ``None`` when the op declines (a power with an
    exponent past the cap).
    """
    op_id = nat_op_id(name)
    if op_id == NAT_OP_BEQ:
        return BOOL_TRUE if v1.eq(v2) else BOOL_FALSE
    if op_id == NAT_OP_BLE:
        return BOOL_TRUE if v1.le(v2) else BOOL_FALSE
    res = nat_op_bigint(op_id, v1, v2)
    if res is None:
        return None
    return _mk_litnat(res)


class Proj(Expr):
    _attrs_ = ['struct_name', 'field_index', 'struct_expr']
    _immutable_fields_ = ['struct_name', 'field_index', 'struct_expr']

    def __init__(self, struct_name, field_index, struct_expr):
        self.struct_name = struct_name
        self.field_index = field_index
        self.struct_expr = struct_expr
        sp = struct_expr._packed
        h = (struct_name.hash() * 1000003) ^ field_index
        h = (h * 1000003) ^ (sp & 0xFFFFFFFF)
        self._packed = (
            (((h * 1000003) ^ 0x9709) & 0xFFFFFFFF)
            | (sp & _NON_STYLE_UPPER_MASK)
        )


    def incr_free_bvars(self, count, depth):
        if self.loose_bvar_range() <= depth:
            return self
        return self.with_expr(self.struct_expr.incr_free_bvars(count, depth))

    def bind_fvar(self, fvar, depth):
        if not self.has_fvar():
            return self
        new_expr = self.struct_expr.bind_fvar(fvar, depth)
        if new_expr is self.struct_expr:
            return self
        return self.with_expr(new_expr)

    def instantiate(self, expr, depth=0):
        if self.loose_bvar_range() <= depth:
            return self
        return self.with_expr(self.struct_expr.instantiate(expr, depth))

    def subst_levels(self, substs):
        if not self.has_level_param():
            return self
        new_expr = self.struct_expr.subst_levels(substs)
        if new_expr is self.struct_expr:
            return self
        return self.with_expr(new_expr)

    def with_expr(self, expr):
        return self.struct_name.proj(self.field_index, expr)


    def syntactic_eq(self, other):
        assert isinstance(other, Proj)
        return (
            self.struct_name.syntactic_eq(other.struct_name)
            and self.field_index == other.field_index
            and syntactic_eq(self.struct_expr, other.struct_expr)
        )


# Used to abstract over ForAll and Lambda (which are often handled the same way)
class FunBase(Expr):
    _attrs_ = ['name', 'type', 'body', '_binder']
    _immutable_fields_ = ['name', 'type', 'body']

    # Subclasses set this to a distinct tag so structurally-equal
    # lambdas and foralls don't collide in the content hash.
    _hash_tag = 0

    @always_inline
    def __init__(self, binder, body):
        if not we_are_translated():
            assert body is not None
            assert isinstance(binder, Binder)
        self._init_flat(
            binder.name, binder.type, body, binder._pos_style & 3, binder,
        )

    @always_inline
    def _init_flat(self, name, btype, body, style, binder):
        self._cache = 0
        self.name = name
        self.type = btype
        self.body = body
        self._binder = binder
        tp = btype._packed
        bp = body._packed
        body_range = ((bp >> 33) & _LOOSE_MASK) - 1
        if body_range < 0:
            body_range = 0
        binder_range = (tp >> 33) & _LOOSE_MASK
        loose = binder_range if binder_range > body_range else body_range
        flags = (tp | bp) & ((1 << 32) | _LP_BIT)
        # Content hash: mix binder's name + type + body.
        h = (name.hash() * 1000003) ^ (tp & 0xFFFFFFFF)
        h = (h * 1000003) ^ (bp & 0xFFFFFFFF)
        self._packed = (
            (((h * 1000003) ^ self._hash_tag) & 0xFFFFFFFF)
            | (loose << 33)
            | ((style & 3) << _STYLE_SHIFT)
            | flags
        )

    @always_inline
    def binder_style(self):
        return (self._packed >> _STYLE_SHIFT) & 3

    def is_default_binder(self):
        return self.binder_style() == _BINDER_DEFAULT

    def is_instance_binder(self):
        return self.binder_style() == _BINDER_INSTANCE

    def get_binder(self):
        b = self._binder
        if b is None:
            b = Binder(self.name, self.type, style=self.binder_style())
            self._binder = b
        return b

    @not_rpython
    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return (
            self.binder_style() == other.binder_style()
            and self.name == other.name
            and self.type == other.type
            and self.body == other.body
        )

    def _rebuild(self, new_type, new_body):
        raise NotImplementedError

    def syntactic_eq(self, other):
        assert isinstance(other, FunBase)
        return (
            self.binder_style() == other.binder_style()
            and syntactic_eq(self.name, other.name)
            and syntactic_eq(self.type, other.type)
            and syntactic_eq(self.body, other.body)
        )

    def bind_fvar(self, fvar, depth):
        if not self.has_fvar():
            return self
        new_type = self.type.bind_fvar(fvar, depth)
        new_body = self.body.bind_fvar(fvar, depth + 1)
        if new_type is self.type and new_body is self.body:
            return self
        return self._rebuild(new_type, new_body)

    def instantiate(self, expr, depth=0):
        if self.loose_bvar_range() <= depth:
            return self
        new_type = self.type.instantiate(expr, depth)
        new_body = self.body.instantiate(expr, depth + 1)
        if new_type is self.type and new_body is self.body:
            return self
        return self._rebuild(new_type, new_body)

    def incr_free_bvars(self, count, depth):
        if self.loose_bvar_range() <= depth:
            return self
        return self._rebuild(
            self.type.incr_free_bvars(count, depth),
            self.body.incr_free_bvars(count, depth + 1),
        )

    def subst_levels(self, substs):
        if not self.has_level_param():
            return self
        new_type = self.type.subst_levels(substs)
        new_body = self.body.subst_levels(substs)
        if new_type is self.type and new_body is self.body:
            return self
        return self._rebuild(new_type, new_body)


class ForAll(FunBase):
    _attrs_ = []

    _hash_tag = 0xF0A1

    def _rebuild(self, new_type, new_body):
        b = self._binder
        if b is not None:
            new_b = b if new_type is self.type else b.with_type(new_type)
            return _mk_forall(new_b, new_body)
        return _mk_forall_flat(self.name, self.binder_style(), new_type, new_body)

class Lambda(FunBase):
    _attrs_ = []

    _hash_tag = 0x1A3B

    def _rebuild(self, new_type, new_body):
        b = self._binder
        if b is not None:
            new_b = b if new_type is self.type else b.with_type(new_type)
            return _mk_lambda(new_b, new_body)
        return _mk_lambda_flat(self.name, self.binder_style(), new_type, new_body)

class Let(Expr):
    _attrs_ = ['name', 'type', 'value', 'body']
    _immutable_fields_ = ['name', 'type', 'value', 'body']

    def __init__(self, name, type, value, body):
        self.name = name
        self.type = type
        self.value = value
        self.body = body
        body_range = body.loose_bvar_range() - 1
        if body_range < 0:
            body_range = 0
        r = type.loose_bvar_range()
        vr = value.loose_bvar_range()
        if vr > r:
            r = vr
        if body_range > r:
            r = body_range
        fvar = type.has_fvar() or value.has_fvar() or body.has_fvar()
        bf = (r << 1) | (1 if fvar else 0)
        lp = (type._packed | value._packed | body._packed) & _LP_BIT
        h = (name.hash() * 1000003) ^ type.hash()
        h = (h * 1000003) ^ value.hash()
        h = (h * 1000003) ^ body.hash()
        self._packed = (((h * 1000003) ^ 0x1ED7) & 0xFFFFFFFF) | (bf << 32) | lp

    def instantiate(self, expr, depth=0):
        if self.loose_bvar_range() <= depth:
            return self
        return self.name.let(
            type=self.type.instantiate(expr, depth),
            value=self.value.instantiate(expr, depth),
            body=self.body.instantiate(expr, depth + 1),
        )

    def incr_free_bvars(self, count, depth):
        if self.loose_bvar_range() <= depth:
            return self
        return self.name.let(
            type=self.type.incr_free_bvars(count, depth),
            value=self.value.incr_free_bvars(count, depth),
            body=self.body.incr_free_bvars(count, depth + 1),
        )

    def bind_fvar(self, fvar, depth):
        if not self.has_fvar():
            return self
        new_type = self.type.bind_fvar(fvar, depth)
        new_value = self.value.bind_fvar(fvar, depth)
        new_body = self.body.bind_fvar(fvar, depth + 1)
        if (new_type is self.type
                and new_value is self.value
                and new_body is self.body):
            return self
        return self.name.let(
            type=new_type, value=new_value, body=new_body,
        )

    def syntactic_eq(self, other):
        assert isinstance(other, Let)
        return (
            syntactic_eq(self.name, other.name)
            and syntactic_eq(self.type, other.type)
            and syntactic_eq(self.value, other.value)
            and syntactic_eq(self.body, other.body)
        )


    def subst_levels(self, substs):
        if not self.has_level_param():
            return self
        new_type = self.type.subst_levels(substs)
        new_value = self.value.subst_levels(substs)
        new_body = self.body.subst_levels(substs)
        if (new_type is self.type
                and new_value is self.value
                and new_body is self.body):
            return self
        return self.name.let(
            type=new_type, value=new_value, body=new_body,
        )


class App(Expr):
    _attrs_ = ['fn', 'arg']
    _immutable_fields_ = ['fn', 'arg']

    @always_inline
    def __init__(self, fn, arg):
        self.fn = fn
        self.arg = arg
        fp = fn._packed
        ap = arg._packed
        fn_range = (fp >> 33) & _LOOSE_MASK
        arg_range = (ap >> 33) & _LOOSE_MASK
        loose = fn_range if fn_range > arg_range else arg_range
        flags = (fp | ap) & ((1 << 32) | _LP_BIT)
        h = ((fp & 0xFFFFFFFF) * 1000003) ^ (ap & 0xFFFFFFFF)
        self._packed = (((h * 1000003) ^ 0xAB30) & 0xFFFFFFFF) | (loose << 33) | flags


    def __repr__(self):
        current, args = self.unapp()
        args.reverse()
        return "<App fn={!r} args={!r}>".format(current, args)


    def syntactic_eq(self, other):
        # Iterative spine walk to avoid stack overflow on deep App trees
        lhs = self
        rhs = other
        while isinstance(lhs, App) and isinstance(rhs, App):
            if not syntactic_eq(lhs.arg, rhs.arg):
                return False
            lhs = lhs.fn
            rhs = rhs.fn
        return syntactic_eq(lhs, rhs)

    _QUOT_LIFT = Name.from_str("Quot.lift")
    _QUOT_MK = Name.from_str("Quot.mk")


    def bind_fvar(self, fvar, depth):
        if not self.has_fvar():
            return self
        new_fn = self.fn.bind_fvar(fvar, depth)
        new_arg = self.arg.bind_fvar(fvar, depth)
        if new_fn is self.fn and new_arg is self.arg:
            return self
        return new_fn.app(new_arg)

    def instantiate(self, expr, depth=0):
        if self.loose_bvar_range() <= depth:
            return self
        new_fn = self.fn.instantiate(expr, depth)
        new_arg = self.arg.instantiate(expr, depth)
        if new_fn is self.fn and new_arg is self.arg:
            return self
        return new_fn.app(new_arg)

    def incr_free_bvars(self, count, depth):
        if self.loose_bvar_range() <= depth:
            return self
        return self.fn.incr_free_bvars(count, depth).app(self.arg.incr_free_bvars(count, depth),
        )

    def subst_levels(self, substs):
        if not self.has_level_param():
            return self
        new_fn = self.fn.subst_levels(substs)
        new_arg = self.arg.subst_levels(substs)
        if new_fn is self.fn and new_arg is self.arg:
            return self
        return new_fn.app(new_arg)


_CHAR_CONST = Name.simple("Char").const()
_LIST_CONS_CHAR = Name.from_str("List.cons").const([LEVEL_ZERO]).app(_CHAR_CONST)
_LIST_NIL_CHAR = Name.from_str("List.nil").const([LEVEL_ZERO]).app(_CHAR_CONST)
_CHAR_OF_NAT = Name.from_str("Char.ofNat")
_STRING_OF_LIST = Name.from_str("String.ofList")


def _bvar_key_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _bvar_key_hash(k):
    return k[0].hash() ^ (k[1] * 1000003)


def _expr_has_bvar_lt_iter(e, k, depth):
    stack = [(e, depth)]
    seen = None
    steps = 0
    while stack:
        cur, d = stack.pop()
        if cur.loose_bvar_range() <= d:
            continue
        if d > 256:
            return True
        if isinstance(cur, BVar):
            if d <= cur.id < d + k:
                return True
            continue
        steps += 1
        if steps > 8:
            if seen is None:
                seen = r_dict(_bvar_key_eq, _bvar_key_hash)
            key = (cur, d)
            if key in seen:
                continue
            if len(seen) >= 8192:
                return True
            seen[key] = True
        if isinstance(cur, App):
            stack.append((cur.arg, d))
            stack.append((cur.fn, d))
        elif isinstance(cur, FunBase):
            stack.append((cur.body, d + 1))
            stack.append((cur.type, d))
        elif isinstance(cur, Let):
            stack.append((cur.body, d + 1))
            stack.append((cur.value, d))
            stack.append((cur.type, d))
        elif isinstance(cur, Proj):
            stack.append((cur.struct_expr, d))
    return False


def expr_has_bvar_lt(e, k, depth):
    """Whether ``e`` contains a bound variable referring to indices
    ``[depth, depth + k)``."""
    if k <= 0 or e.loose_bvar_range() <= depth:
        return False
    while isinstance(e, Proj):
        e = e.struct_expr
        if e.loose_bvar_range() <= depth:
            return False
    if isinstance(e, BVar):
        return depth <= e.id < depth + k
    if isinstance(e, App):
        fn = e.fn
        arg = e.arg
        if fn.loose_bvar_range() <= depth:
            if isinstance(arg, BVar):
                return depth <= arg.id < depth + k
        elif arg.loose_bvar_range() <= depth:
            if isinstance(fn, BVar):
                return depth <= fn.id < depth + k
    return _expr_has_bvar_lt_iter(e, k, depth)


class RecRule(_Item):
    _attrs_ = ['ctor_name', 'num_fields', 'rhs', '_simple_minor', '_rec_fields']
    _immutable_fields_ = ['ctor_name', 'num_fields', 'rhs']

    def __init__(self, ctor_name, num_fields, rhs):
        self.ctor_name = ctor_name
        self.num_fields = num_fields
        self.rhs = rhs
        #: Cached 0-based minor index when `rhs` has the standard shape
        #: `λ params... motives... minors... fields... =>
        #:    minor_i f0..f{nf-1} (rec params... motives... minors... f_{r0})...`,
        #: -2 = unchecked, -1 = general.
        self._simple_minor = -2
        #: List of 0-based recursive field indices for standard non-indexed
        #: recursive rules (e.g. `[1]` for `List.cons`, `[0]` for `Nat.succ`),
        #: or `None` when non-recursive / general.
        self._rec_fields = None


#: How much of an inductive block is already in scope during a check.
STAGE_ALL = 0
STAGE_PRE_BLOCK = 1
STAGE_IND_ONLY = 2

class Declaration(_Item):
    _attrs_ = [
        'name', 'type', 'kind', 'levels', 'safety', 'index', 'group',
        '_prop_mask',
    ]
    _immutable_fields_ = ['name', 'type', 'kind', 'levels', 'safety']

    def __init__(self, name, type, kind, levels, safety=SAFETY_SAFE):
        self.name = name
        self.type = type
        self.kind = kind
        for each in levels:
            assert isinstance(each, Name), "%s is not a level name" % (each,)
        self.levels = levels
        #: One of the `SAFETY_*` constants: `DefinitionVal.safety` for a
        #: definition, `isUnsafe` (unsafe or safe) for every other kind.
        self.safety = safety
        #: Position in declaration order, or -1 when the order is unknown.
        #: A declaration may use only constants declared before it, so
        #: nothing can rest on itself or on something not yet checked.
        self.index = -1
        #: Members of one inductive block, or of one unsafe or partial
        #: mutual block, share a group and may use each other regardless
        #: of `index`. -1 when the declaration belongs to no block.
        self.group = -1
        #: Cached prop-argument bitmask across store resets:
        #:   0   = uncomputed
        #:   >0  = permanent level-independent `_PROP_MASK_DONE | mask`
        #:   -1  = requires dynamic computation
        #:   <=-2 = level-dependent static plan at `_PROP_MASK_PLANS[(-m) - 2]`
        self._prop_mask = 0

    @not_rpython
    def __eq__(self, other):
        # Where a declaration sits (`index`, `group`) is a property of
        # the environment it was registered in, not of the declaration.
        if self.__class__ is not other.__class__:
            return NotImplemented
        return (
            self.name == other.name
            and self.type == other.type
            and self.kind == other.kind
            and self.levels == other.levels
            and self.safety == other.safety
        )

    def is_unsafe(self):
        return self.safety == SAFETY_UNSAFE

    def group_key(self):
        """
        The name identifying this declaration's block, or ``None`` when
        it may only use what precedes it.
        """
        return self.kind.group_key(self.name, self.safety)

    def const(self, levels=None):
        """
        Create a constant referring to this declaration by name.
        """
        return self.name.const(levels=levels)

    @unroll_safe
    def app(self, arg, *more):
        """
        Apply a monomorphic constant referring to this declaration to the given
        argument(s). Universe-polymorphic declarations should use
        ``decl.const(levels).app(...)``.
        """
        return self.const().app(arg, *more)

    def proj(self, field_index, struct_expr):
        """
        Construct a projection for this structure declaration.
        """
        return self.name.proj(field_index, struct_expr)

    def const_with_level_params(self):
        """
        Create a constant referring to this declaration at its level params.

        The returned const carries one ``LevelParam`` per declared level
        parameter, so substituting the declaration's value through this const
        leaves the value unchanged (the identity reference to this decl).
        """
        levels = []
        for param in self.levels:
            # Narrow the type for RPython's annotator: other classes (e.g.
            # Sort) also expose a ``.level`` member, and without this the
            # loop variable would unify to a wider type than Name.
            assert isinstance(param, Name)
            levels.append(param.as_level_param())
        return self.name.const(levels=levels)


class DeclarationKind(_Item):
    _attrs_ = []

    def group_key(self, name, safety):
        """
        The name identifying the block a declaration of this kind with
        the given name and safety belongs to (see `Declaration.group`),
        or ``None`` when it belongs to none.
        """
        return None

    # Returns the value associated with this declaration kind.
    # This is the def value for a Definition, and `None` for things like Inductive
    def get_delta_reduce_target(self):
        return None

    def drop_checked_value(self):
        """
        Release any value expression that is dead once this declaration
        has been type-checked, so its (often large) sub-tree can be
        reclaimed mid-run. No-op by default; only kinds that are never
        delta-unfolded — whose value the checker therefore never touches
        again — override it (see ``Theorem``). A no-op for definitions,
        whose value must survive for delta-reduction.
        """

    def is_constructor(self):
        """Polymorphic predicate: `Constructor` overrides to True."""
        return False

    def allows_warm_cache(self):
        """Whether checking a declaration of this kind may reuse a warm
        `Machine` across consecutive declarations (the declaration only calls
        `check_value` and never modifies inductive-block `stage`)."""
        return False

    def field_name(self, index):
        """The name of the field at ``index``, or None."""
        return None


#: Reducibility hints. For regular we use positive ints.
HINT_OPAQUE = -2
HINT_ABBREV = -1


class Definition(DeclarationKind):
    _attrs_ = [
        'value', 'hint', 'all', '_ctor_body', '_cases_body',
        '_simple_proj', '_simple_proj_name',
    ]
    _immutable_fields_ = ['value', 'hint', 'all']

    def __init__(self, value, hint, all=None):
        self.value = value
        self.hint = hint
        #: The members of this definition's mutual block (`DefinitionVal.
        #: all`), or ``None`` when it stands alone.
        self.all = all
        self._ctor_body = None
        self._cases_body = None
        self._simple_proj = -2
        self._simple_proj_name = None

    def group_key(self, name, safety):
        # An unsafe definition enters the environment before its value is
        # checked, so it may use itself and its mutual block; a partial
        # one may use only a mutual block it shares.
        if safety == SAFETY_UNSAFE:
            return name if self.all is None else self.all[0]
        if safety == SAFETY_PARTIAL and self.all is not None:
            return self.all[0]
        return None

    def get_delta_reduce_target(self):
        return self.value

    def allows_warm_cache(self):
        return True


class Opaque(DeclarationKind):
    """
    An Opaque definition.

    Like a definition with hint 'opaque', except the kernel will never unfold
    it — so just like `Theorem`, its value is dead once checked and can be
    dropped via `drop_checked_value`.
    """

    _attrs_ = ['value']
    _immutable_fields_ = ['value?']

    def __init__(self, value):
        self.value = value

    def drop_checked_value(self):
        self.value = None

    def allows_warm_cache(self):
        return True


class Theorem(DeclarationKind):
    # `value` is `None` once `drop_checked_value` has run: a theorem is
    # never delta-unfolded, so nothing reads its proof term after its own
    # check, and `None` (impossible for a real expr) is a value the reader
    # sites below must — and do — prove absent before use. It is also
    # quasi-immutable (`?`): set once, read only during this theorem's
    # check, then dropped.
    _attrs_ = ['value']
    _immutable_fields_ = ['value?']

    def __init__(self, value):
        self.value = value

    def drop_checked_value(self):
        # The proof term is dead now: a theorem is never a delta-reduce
        # target, so no later declaration's check can reach it. Drop the
        # reference so its sub-tree becomes collectable. `None` — not a
        # stand-in expr — so that any read after the drop is a loud crash
        # (or the assertions below), never a silently-wrong expression.
        self.value = None

    def allows_warm_cache(self):
        return True


class Axiom(DeclarationKind):
    _attrs_ = []


class Quotient(DeclarationKind):
    """
    A Quot kernel axiom. Lean's `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`
    are kernel-builtin constants; the kernel treats them specially for
    `Quot.lift` reduction. ``kind`` distinguishes which of the four.
    """

    _attrs_ = ['kind']
    _immutable_fields_ = ['kind']

    KIND_TYPE = 0  # `Quot`
    KIND_CTOR = 1  # `Quot.mk`
    KIND_LIFT = 2  # `Quot.lift`
    KIND_IND = 3   # `Quot.ind`

    def __init__(self, kind):
        # `kind` is one of the `KIND_*` constants above; the integer values
        # match Lean's `QuotKind` ctor tags so the FFI walker can pass the
        # raw byte through.
        self.kind = kind

    def kind_str(self):
        if self.kind == Quotient.KIND_TYPE:
            return "type"
        if self.kind == Quotient.KIND_CTOR:
            return "ctor"
        if self.kind == Quotient.KIND_LIFT:
            return "lift"
        if self.kind == Quotient.KIND_IND:
            return "ind"
        raise ValueError("unknown quot kind: %d" % self.kind)

    @staticmethod
    def kind_from_str(s):
        if s == "type":
            return Quotient.KIND_TYPE
        if s == "ctor":
            return Quotient.KIND_CTOR
        if s == "lift":
            return Quotient.KIND_LIFT
        if s == "ind":
            return Quotient.KIND_IND
        raise ValueError("unknown quot kind: %s" % s)


class _CowFlag(object):
    """Process-wide toggle disabling intrusive `Expr._cache` writes during
    multi-process fork checking so workers never dirty shared parent pages."""

    _attrs_ = ['enabled']

    def __init__(self):
        self.enabled = False


_COW_FLAG = _CowFlag()


class Inductive(DeclarationKind):
    _attrs_ = [
        'name', 'all', 'constructors', 'recursors',
        'num_nested', 'num_params', 'num_indices',
        'is_reflexive', 'is_recursive', 'ctor_names',
        '_proj_ctor', '_proj_fields', '_proj_field_uses_earlier',
        '_proj_result_sort',
    ]

    def group_key(self, name, safety):
        return self.all[0] if self.all else None
    # `constructors` is appended to by the parser when registering
    # mutual-inductive blocks; everything else is set-once at construction.
    _immutable_fields_ = [
        'name', 'all', 'recursors',
        'num_nested', 'num_params', 'num_indices',
        'is_reflexive', 'is_recursive', 'ctor_names',
    ]

    def __init__(
        self,
        name,
        all,
        constructors,
        recursors,
        num_nested,
        num_params,
        num_indices,
        is_reflexive,
        is_recursive,
        ctor_names=None,
    ):
        #: This inductive's own name. NOT `all[0]`: in a mutual block
        #: every member shares the same `all` list, so constructor
        #: validation keyed on `all[0]` would reject every member but
        #: the first.
        self.name = name
        #: All inductives in this mutual block (just `[self]` for a
        #: non-mutual inductive). Matches Lean's `InductiveVal.all`.
        self.all = all
        self.constructors = constructors
        self.recursors = recursors
        self.num_nested = num_nested
        self.num_params = num_params
        self.num_indices = num_indices
        self.is_reflexive = is_reflexive
        self.is_recursive = is_recursive
        #: The constructor names in their source-declaration order, as
        #: stored on Lean's `InductiveVal.ctors`. This is authoritative
        #: for "what constructors does this inductive have, in what
        #: order?". `self.constructors` is the same set but as walked
        #: `Declaration`s (and is sometimes empty for the FFI walker
        #: path, since ctors arrive as separate `each_constant` items).
        if ctor_names is None:
            ctor_names = [c.name for c in constructors]
        self.ctor_names = ctor_names
        self._proj_ctor = None
        self._proj_fields = None
        self._proj_field_uses_earlier = None
        self._proj_result_sort = None

    def is_non_recursive_structure(self):
        """
        Whether this inductive is a *structure* whose recursor admits
        struct-eta reduction on a stuck major: exactly one constructor,
        no indices, and not (mutually) recursive.
        """
        return (
            len(self.ctor_names) == 1
            and self.num_indices == 0
            and not self.is_recursive
        )

    def field_name(self, index):
        if len(self.constructors) != 1:
            return None
        return self.constructors[0].type.binder_name(self.num_params + index)


class Constructor(DeclarationKind):
    _attrs_ = ['induct', 'num_params', 'num_fields', 'cidx']
    _immutable_fields_ = ['induct', 'num_params', 'num_fields', 'cidx']

    def __init__(self, num_params, num_fields, cidx=0, induct=Name.ANONYMOUS):
        self.induct = induct
        self.num_params = num_params
        self.num_fields = num_fields
        #: This constructor's index within its parent inductive's
        #: source-order ctor list. From `ConstructorVal.cidx`.
        self.cidx = cidx

    def is_constructor(self):
        return True


class Recursor(DeclarationKind):
    _attrs_ = [
        'k', 'num_params', 'num_indices', 'num_motives', 'num_minors',
        '_rules_by_ctor', 'all', 'rules',
    ]

    def group_key(self, name, safety):
        return self.all[0] if self.all else None
    _immutable_fields_ = [
        'k', 'num_params', 'num_indices', 'num_motives', 'num_minors',
        'all', 'rules',
    ]

    def __init__(
        self,
        all,
        rules,
        num_motives,
        num_params,
        num_indices,
        num_minors,
        k,
    ):
        self.k = k
        self.num_params = num_params
        self.num_indices = num_indices
        self.num_motives = num_motives
        self.num_minors = num_minors
        # Lazy {ctor_name → RecRule} index, populated on first
        # `rule_for_ctor` call so iota lookup is O(1) instead of a
        # linear scan over `rules`.
        self._rules_by_ctor = None
        #: The inductives this recursor targets (just `[parent]` for a
        #: non-mutual recursor like `Foo.rec` → `[Foo]`). Matches
        #: Lean's `RecursorVal.all`.
        self.all = all
        self.rules = rules

    def major_induct_name(self, rec_type):
        """
        The name of this recursor's major-premise inductive, read off
        the recursor's type: skip the params/motives/minors/indices
        binders, then take the head constant of the major's domain.
        Mirrors lean4's ``recursor_val::get_major_induct``
        (declaration.cpp). ``None`` if the type isn't the expected pi
        chain (malformed exports).

        For an ordinary recursor this is `all[0]`; for the split
        recursors of a nested block it's the nested container (e.g.
        `Lean.Syntax.rec_1`'s major is an `Array Lean.Syntax`).
        """
        n = (
            self.num_params
            + self.num_motives
            + self.num_minors
            + self.num_indices
        )
        t = rec_type
        for _ in range(n):
            if not isinstance(t, ForAll):
                return None
            t = t.body
        if not isinstance(t, ForAll):
            return None
        head = t.type.head()
        if not isinstance(head, Const):
            return None
        return head.name

    def rule_for_ctor(self, ctor_name):
        """The rec rule matching ``ctor_name``, or None if no rule does.

        Populates an internal ctor-name-keyed index on first call so
        subsequent lookups during iota reduction are O(1).
        """
        if self._rules_by_ctor is None:
            index = name_dict()
            for r in self.rules:
                index[r.ctor_name] = r
            self._rules_by_ctor = index
        return self._rules_by_ctor.get(ctor_name, None)


def syntactic_eq(expr1, expr2):
    """
    Check if two expressions are syntactically equal.
    """
    if expr1 is expr2:
        return True
    if expr1.__class__ is not expr2.__class__:
        return False
    return expr1.syntactic_eq(expr2)


def _expr_depth_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _expr_depth_hash(a):
    return (a[0].hash() * 1000003) ^ a[1]


class _DepthMemo(object):
    """Intrusive `Expr._cache` memo keyed by `(expr, depth)`: avoids `r_dict`,
    2-tuple keys, and GC identity-hash shadow allocations on the common
    single-depth path, falling back to `r_dict` only on multi-depth DAG
    collisions or cache-generation exhaustion."""

    _attrs_ = ['base_gen', 'gens', 'results', 'overflow']

    def __init__(self):
        self.base_gen = 0
        self.gens = []
        self.results = []
        self.overflow = None
        self.reset()

    def reset(self):
        g0 = 0 if _COW_FLAG.enabled else _next_cache_gen()
        self.base_gen = g0
        del self.gens[:]
        self.gens.append(g0)
        del self.results[:]
        self.overflow = None

    def gen(self, depth):
        if self.base_gen <= 0:
            return -1
        gens = self.gens
        while depth >= len(gens):
            gens.append(0)
        g = gens[depth]
        if g == 0:
            g = _next_cache_gen()
            gens[depth] = g
        return g

    def put_overflow(self, expr, depth, res):
        ov = self.overflow
        if ov is None:
            ov = self.overflow = r_dict(_expr_depth_eq, _expr_depth_hash)
        ov[(expr, depth)] = res

    @always_inline
    def get(self, expr, depth, dgen):
        if dgen > 0:
            c = expr._cache
            cg = c >> 32
            if cg == dgen:
                return self.results[c & 0xFFFFFFFF]
            if cg >= self.base_gen and self.overflow is not None:
                return self.overflow.get((expr, depth), None)
        elif self.overflow is not None:
            return self.overflow.get((expr, depth), None)
        return None

    @always_inline
    def put(self, expr, depth, dgen, res):
        if dgen > 0:
            cg = expr._cache >> 32
            if cg < self.base_gen:
                idx = len(self.results)
                self.results.append(res)
                expr._cache = (dgen << 32) | idx
            elif cg != dgen:
                self.put_overflow(expr, depth, res)
        else:
            self.put_overflow(expr, depth, res)


def _bind_fvars_prefix(expr, fvar_idx, limit, depth, dgen, memo):
    """DAG-memoized substitution of `fvars[0..limit-1]` with de Bruijn indices
    starting at ``depth`` (innermost `fvars[limit-1]` -> ``depth``)."""
    if limit <= 0 or not expr.has_fvar():
        return expr
    if isinstance(expr, FVar):
        k = fvar_idx.get(expr.id, -1)
        if 0 <= k < limit:
            return _mk_bvar(depth + limit - 1 - k)
        return expr
    cached = memo.get(expr, depth, dgen)
    if cached is not None:
        return cached
    if isinstance(expr, App):
        new_fn = _bind_fvars_prefix(expr.fn, fvar_idx, limit, depth, dgen, memo)
        new_arg = _bind_fvars_prefix(expr.arg, fvar_idx, limit, depth, dgen, memo)
        if new_fn is expr.fn and new_arg is expr.arg:
            res = expr
        else:
            res = new_fn.app(new_arg)
    elif isinstance(expr, FunBase):
        new_bt = _bind_fvars_prefix(expr.type, fvar_idx, limit, depth, dgen, memo)
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _bind_fvars_prefix(
            expr.body, fvar_idx, limit, ndepth, ndgen, memo,
        )
        if new_bt is expr.type and new_body is expr.body:
            res = expr
        else:
            res = expr._rebuild(new_bt, new_body)
    elif isinstance(expr, Let):
        new_type = _bind_fvars_prefix(expr.type, fvar_idx, limit, depth, dgen, memo)
        new_val = _bind_fvars_prefix(expr.value, fvar_idx, limit, depth, dgen, memo)
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _bind_fvars_prefix(
            expr.body, fvar_idx, limit, ndepth, ndgen, memo,
        )
        if (new_type is expr.type
                and new_val is expr.value
                and new_body is expr.body):
            res = expr
        else:
            res = expr.name.let(type=new_type, value=new_val, body=new_body)
    elif isinstance(expr, Proj):
        new_se = _bind_fvars_prefix(
            expr.struct_expr, fvar_idx, limit, depth, dgen, memo,
        )
        res = expr if new_se is expr.struct_expr else expr.with_expr(new_se)
    else:
        res = expr
    memo.put(expr, depth, dgen, res)
    return res


def _mk_binders(fvars, body, is_pi):
    n = len(fvars)
    if n == 0:
        return body
    fvar_idx = {}
    for i in range(n):
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        assert fvar.id not in fvar_idx
        fvar_idx[fvar.id] = i
    memo = _DepthMemo()
    body = _bind_fvars_prefix(body, fvar_idx, n, 0, memo.base_gen, memo)
    i = n - 1
    while i >= 0:
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        binder = fvar.binder
        if i > 0 and binder.type.has_fvar():
            memo.reset()
            new_type = _bind_fvars_prefix(
                binder.type, fvar_idx, i, 0, memo.base_gen, memo,
            )
            if new_type is not binder.type:
                binder = binder.with_type(new_type)
        body = _mk_forall(binder, body) if is_pi else _mk_lambda(binder, body)
        i -= 1
    return body


def forall_fvars(fvars, body):
    """Abstract ``fvars`` (a list of `FVar`s, outermost first) over ``body``
    as nested `ForAll` binders, turning matching free variables into de Bruijn
    indices."""
    return _mk_binders(fvars, body, True)


def fun_fvars(fvars, body):
    """Abstract ``fvars`` (a list of `FVar`s, outermost first) over ``body``
    as nested `Lambda` binders, turning matching free variables into de Bruijn
    indices."""
    return _mk_binders(fvars, body, False)


def _arrow(dom, cod):
    """Non-dependent function type ``dom → cod``, shifting free `BVar`s in
    ``cod`` by 1 for the anonymous binder."""
    return _mk_forall(Name.ANONYMOUS.binder(dom), cod.incr_free_bvars(1, 0))


@not_rpython
def arrow(dom, cod, *more):
    """Right-associative non-dependent function type ``dom → cod → ...``,
    shifting free `BVar`s in each codomain for its enclosing anonymous
    binder."""
    types = (dom, cod) + more
    result = types[-1]
    for i in range(len(types) - 2, -1, -1):
        result = _arrow(types[i], result)
    return result


class Telescope(object):
    """Build nested `ForAll` or `Lambda` expressions from a sequence of
    `Binder` and/or `FVar` items (outermost first).

    Any `FVar` item contributes its `binder` and abstracts occurrences of that
    free variable in later binder types and the body into de Bruijn indices.
    Plain `Binder` items bind without abstracting any free variable.
    """

    @not_rpython
    def __init__(self, *items):
        assert len(items) > 0
        self._items = list(items)

    @not_rpython
    def _build(self, body, is_pi):
        items = self._items
        n = len(items)
        fvar_idx = {}
        for i in range(n):
            item = items[i]
            if isinstance(item, FVar):
                if item.id in fvar_idx:
                    raise ValueError(
                        "duplicate FVar in telescope: %s"
                        % (item.binder.name.str(),),
                    )
                fvar_idx[item.id] = i
        if not fvar_idx:
            result = body
            for i in range(n - 1, -1, -1):
                binder = items[i]
                assert isinstance(binder, Binder)
                result = _mk_forall(binder, result) if is_pi else _mk_lambda(binder, result)
            return result
        memo = _DepthMemo()
        result = _bind_fvars_prefix(body, fvar_idx, n, 0, memo.base_gen, memo)
        for i in range(n - 1, -1, -1):
            item = items[i]
            binder = item.binder if isinstance(item, FVar) else item
            assert isinstance(binder, Binder)
            if i > 0 and binder.type.has_fvar():
                memo.reset()
                new_type = _bind_fvars_prefix(
                    binder.type, fvar_idx, i, 0, memo.base_gen, memo,
                )
                if new_type is not binder.type:
                    binder = binder.with_type(new_type)
            result = _mk_forall(binder, result) if is_pi else _mk_lambda(binder, result)
        return result

    @not_rpython
    def forall(self, body):
        return self._build(body, True)

    @not_rpython
    def fun(self, body):
        return self._build(body, False)


@not_rpython
def forall(*binders):
    return Telescope(*binders).forall


@not_rpython
def fun(*binders):
    return Telescope(*binders).fun
