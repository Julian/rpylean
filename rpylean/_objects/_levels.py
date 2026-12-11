"""
Lean universe `Level` hierarchy, normalization, inequality (`leq`),
and global level interning tables.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.jit import elidable
from rpython.rlib.objectmodel import dont_inline
from rpython.rtyper.lltypesystem import rffi

from rpylean._objects._names import (
    Name,
    _Item,
    _attach_methods,
    _mix1,
    _mix2,
    name_dict,
    syntactic_eq,
)

# 1-byte substitution fast-path tag packed alongside `has_param` in `Level`
# struct padding (zero object growth):
#   0 = closed (`not has_param`), 1 = `LevelParam`, 2 = `LevelSucc(LevelParam)`,
#   3 = compound level with params (`LevelMax`, `LevelIMax`, deeper `LevelSucc`).
_LVL_CLOSED = rffi.cast(rffi.UCHAR, 0)
_LVL_PARAM = rffi.cast(rffi.UCHAR, 1)
_LVL_SUCC_PARAM = rffi.cast(rffi.UCHAR, 2)
_LVL_COMPLEX = rffi.cast(rffi.UCHAR, 3)


_INTERN_LEVEL_SUCC = {}    # int -> list[LevelSucc]
_INTERN_LEVEL_MAX = {}     # int -> list[LevelMax]
_INTERN_LEVEL_IMAX = {}    # int -> list[LevelIMax]
# Tiny table (~20 entries across Mathlib) mapping universe-param Names to
# their canonical `LevelParam`, keeping `Name` free of an extra word slot and
# free of COW mutations during parallel checking.
_LEVEL_PARAM_CACHE = name_dict()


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
    lp = _LEVEL_PARAM_CACHE.get(name, None)
    if lp is None:
        lp = LevelParam(name)
        _LEVEL_PARAM_CACHE[name] = lp
    return lp



def _leq(fn):
    def leq(self, other, balance=0):
        if self is other or syntactic_eq(self, other):
            return balance >= 0
        return fn(self, other, balance)

    return leq


# Based on https://github.com/gebner/trepplein/blob/c704ffe81941779dacf9efa20a75bf22832f98a9/src/main/scala/trepplein/level.scala#L100
class Level(_Item):
    _attrs_ = [
        '_hash', '_normal', '_sort_cache', '_succ_cache', '_param_name',
        '_singleton_list', 'has_param', '_subst_tag',
    ]
    _immutable_fields_ = [
        '_hash', '_param_name', '_singleton_list', 'has_param', '_subst_tag',
    ]

    #: The normal form, once computed (levels are immutable and
    #: interned, so it never changes).
    _normal = None
    _sort_cache = None
    _succ_cache = None
    #: Parameter `Name` for `LevelParam` and `LevelSucc(LevelParam)` (None
    #: otherwise), enabling branchless fast-path substitution without subclass
    #: downcasts.
    _param_name = None
    #: Whether `LevelSucc(self)` is already in normal form when `self` is.
    _normal_under_succ = True

    def _init_singleton(self):
        lst = [self]
        make_sure_not_resized(lst)
        self._singleton_list = lst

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

    def succ(self):
        """
        Return the level which is successor to this one.
        """
        s = self._succ_cache
        if s is None:
            s = _mk_level_succ(self)
            self._succ_cache = s
        return s

    @dont_inline
    def _succ_miss(self):
        """Out-of-line slow path for `_subst_level_fast` (lives in
        `rpylean__objects.c` so clang never inlines it into `_ll.py`)."""
        return self.succ()

    @dont_inline
    def _subst_slow(self, params, clevels):
        """Out-of-line slow path for `_subst_level_fast` on compound levels."""
        return self.subst_levels_lists(params, clevels)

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
        self._subst_tag = _LVL_CLOSED
        self._normal = self
        self._init_singleton()

    def __repr__(self):
        return "<Level 0>"

    @_leq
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
        if not parent.has_param:
            self._subst_tag = _LVL_CLOSED
        elif isinstance(parent, LevelParam):
            self._subst_tag = _LVL_SUCC_PARAM
            self._param_name = parent._param_name
        else:
            self._subst_tag = _LVL_COMPLEX
        self._hash = ((parent.hash() * 1000003) ^ 0x53C7) & 0xFFFFFFFF
        if parent._normal is parent and parent._normal_under_succ:
            self._normal = self
        self._init_singleton()

    def check_params(self, allowed):
        if not self.has_param:
            return None
        return self.parent.check_params(allowed)

    def __repr__(self):
        joined = " + ".join(str(part) for part in self.pretty_parts() if part)
        return "<Level {}>".format(joined)

    @_leq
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
    _normal_under_succ = False

    def __init__(self, lhs, rhs):
        self.lhs = lhs
        self.rhs = rhs
        hp = lhs.has_param or rhs.has_param
        self.has_param = hp
        self._subst_tag = _LVL_COMPLEX if hp else _LVL_CLOSED
        h = (lhs.hash() * 1000003) ^ rhs.hash()
        self._hash = ((h * 1000003) ^ 0x6D4A) & 0xFFFFFFFF
        self._init_singleton()

    def check_params(self, allowed):
        if not self.has_param:
            return None
        bad = self.lhs.check_params(allowed)
        if bad is not None:
            return bad
        return self.rhs.check_params(allowed)

    def __repr__(self):
        return "<Level max({!r} {!r})>".format(self.lhs, self.rhs)

    @_leq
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

    @dont_inline
    def is_not_zero(self):
        return self.lhs.is_not_zero() or self.rhs.is_not_zero()

    # Keep `@dont_inline` + `insert_stack_check_here` on recursive subclasses so
    # backendopt does not inline them into the virtual dispatcher and make the
    # dispatcher itself self-recursive (which would put a stack check on every
    # `Level.is_not_zero()` call).
    is_not_zero.insert_stack_check_here = True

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
    _normal_under_succ = False

    def __init__(self, lhs, rhs):
        self.lhs = lhs
        self.rhs = rhs
        hp = lhs.has_param or rhs.has_param
        self.has_param = hp
        self._subst_tag = _LVL_COMPLEX if hp else _LVL_CLOSED
        h = (lhs.hash() * 1000003) ^ rhs.hash()
        self._hash = ((h * 1000003) ^ 0x694D) & 0xFFFFFFFF
        self._init_singleton()

    def check_params(self, allowed):
        if not self.has_param:
            return None
        bad = self.lhs.check_params(allowed)
        if bad is not None:
            return bad
        return self.rhs.check_params(allowed)

    def __repr__(self):
        return "<Level imax({!r} {!r})>".format(self.lhs, self.rhs)

    @_leq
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

    @dont_inline
    def is_not_zero(self):
        return self.rhs.is_not_zero()

    is_not_zero.insert_stack_check_here = True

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
        self._param_name = name
        self.has_param = True
        self._subst_tag = _LVL_PARAM
        self._hash = ((name.hash() * 1000003) ^ 0x5041) & 0xFFFFFFFF
        self._normal = self
        self._init_singleton()

    def check_params(self, allowed):
        for each in allowed:
            if self.name.syntactic_eq(each):
                return None
        return self.name

    def __repr__(self):
        return "<Level {}>".format(self.name.str())

    @_leq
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
        if n == 2:
            if name is params[0]:
                return levels[0]
            if name is params[1]:
                return levels[1]
            return self
        if n == 3:
            if name is params[0]:
                return levels[0]
            if name is params[1]:
                return levels[1]
            if name is params[2]:
                return levels[2]
            return self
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


class _NameLevelMethods(object):
    def as_level_param(self):
        """
        Return this name's `LevelParam`. Cached in `_LEVEL_PARAM_CACHE`
        so every reader sees the same canonical instance without storing
        a cache slot on `Name` or mutating `Name` in COW mode.

        Spelled `as_level_param` rather than `level` because the
        latter would shadow `Sort.level` in RPython's annotator
        (both are read as `.level`; the union of an instancemethod
        PBC and `Level` is then unanalysable).
        """
        return _mk_level_param(self)

    # Kept for backwards-compat with test fixtures that call `.level()`
    # — they don't run through the annotator in the same way, so the
    # name collision is harmless there.
    level = as_level_param



_attach_methods(Name, _NameLevelMethods)
