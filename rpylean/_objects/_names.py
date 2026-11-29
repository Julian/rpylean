"""
Core Lean `Name` representation, global hash-consed name tables, base
`_Item` class, safety/cache-generation/COW flags, and `syntactic_eq`.
"""

from rpython.rlib.jit import elidable
from rpython.rlib.objectmodel import (
    always_inline, compute_hash, dont_inline, not_rpython, specialize,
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


# 30-bit cap: COW caches in `rpylean._kernel._ll` reserve bits 62..63 (`_COW_OVF_BIT`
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



class _CowFlag(object):
    """Process-wide toggle disabling intrusive `Expr._cache` writes during
    multi-process fork checking so workers never dirty shared parent pages."""

    _attrs_ = ['enabled']

    def __init__(self):
        self.enabled = False


_COW_FLAG = _CowFlag()


def syntactic_eq(expr1, expr2):
    """
    Check if two expressions are syntactically equal.
    """
    if expr1 is expr2:
        return True
    if expr1.__class__ is not expr2.__class__:
        return False
    return expr1.syntactic_eq(expr2)


def _attach_methods(cls, holder):
    for k, v in holder.__dict__.iteritems():
        if not k.startswith("__"):
            setattr(cls, k, v)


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

    def _insert_index(self, h, idx):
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


# A process-global monotonic id stamped on every `Expr` at
# construction: a cheap, stable per-node integer for identity-keyed
# tables (the kernel's import memo), where the GC's identity hash would
# force a shadow object and an address lookup per node. Two
# structurally-equal-but-distinct nodes get distinct uids.
_EXPR_UID = count(1)


@always_inline
def _next_uid():
    return _EXPR_UID.next()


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
    table._insert_index(h, idx)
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
    e = NumName(parent, idx, h)
    entry_idx = len(entries)
    entries.append(e)
    table._insert_index(h, entry_idx)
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
                assert isinstance(cand, _BigNumName)
                if cand._big_idx.eq(idx):
                    return cand
        slot = (slot + 1) & mask
    e = _BigNumName(parent, idx, h)
    entry_idx = len(entries)
    entries.append(e)
    table._insert_index(h, entry_idx)
    return e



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
        '_empty_const', 'parent', '_hash',
        'is_internal', 'is_private',
        '_decl_dict', '_decl_cached',
    ]
    _immutable_fields_ = ['parent', '_hash', 'is_internal', 'is_private']

    def __init__(self):
        # Lazy cache for `const()` with no universe levels.
        self._empty_const = None
        # Inline cache for `get_decl`: the declarations dict this name
        # was last resolved in, and the declaration it resolved to.
        # Names are interned, so this turns the hot Name-keyed dict
        # probe into two field reads. Sound for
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
            parts.append(cur.part_str())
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

    def part_str(self):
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

    def part_str(self):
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
    ``_small_idx`` without an ``rbigint`` slot; larger indices use the
    `_BigNumName` subclass.
    """

    _attrs_ = ['_small_idx']
    _immutable_fields_ = ['_small_idx']

    def __init__(self, parent, small_idx, h):
        Name.__init__(self)
        self.parent = parent
        self._small_idx = small_idx
        self._hash = h
        # Lean's `isInternal` / private-name checks: num parts don't
        # trigger themselves but they don't block parent propagation.
        self.is_internal = parent.is_internal
        self.is_private = parent.is_private

    def has_macro_scopes(self):
        # Lean: `.num n _ => hasMacroScopes n`
        return self.parent.has_macro_scopes()

    def idx_str(self):
        return str(self._small_idx)

    def idx_int(self):
        return self._small_idx

    def small_idx(self):
        """Machine-word index if non-negative, or -1 for `_BigNumName`."""
        return self._small_idx

    def part_str(self):
        return self.idx_str()


class _BigNumName(NumName):
    """A `NumName` whose numeric component exceeds a signed machine int."""

    _attrs_ = ['_big_idx']
    _immutable_fields_ = ['_big_idx']

    def __init__(self, parent, big_idx, h):
        NumName.__init__(self, parent, -1, h)
        self._big_idx = big_idx

    def idx_str(self):
        return self._big_idx.str()

    def idx_int(self):
        return self._big_idx.toint()


def names(*many):
    """
    Create a bunch of names at once.
    """
    return [Name.from_str(each) for each in many]


#: The anonymous name.
Name.ANONYMOUS = _AnonymousName()
