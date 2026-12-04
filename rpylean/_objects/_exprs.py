"""
Lean kernel `Expr` & `Binder` AST hierarchy, native `Nat` operations,
AST sharing/caching helpers, and `Telescope` / `arrow` builders.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.jit import unroll_safe
from rpython.rlib.objectmodel import (
    always_inline, compute_hash, instantiate, newlist_hint,
    not_rpython, r_dict, specialize, we_are_translated,
)
from rpython.rlib.rbigint import rbigint

from rpylean._objects._levels import (
    LEVEL_ONE,
    LEVEL_ZERO,
    Level,
)
from rpylean._objects._names import (
    Name,
    StrName,
    _COW_FLAG,
    _Item,
    _attach_methods,
    _mix1,
    _next_cache_gen,
    _next_uid,
    name_dict,
    name_eq,
    syntactic_eq,
)
from rpylean._rlib import count
from rpylean._rlib.rutf8 import decode_codepoints


_EMPTY_LEVELS = []         # shared empty list[Level] for monomorphic Const
_LEVEL_PAIR_SIZE = 1 << 12
_LEVEL_PAIR_MASK = _LEVEL_PAIR_SIZE - 1
_LEVEL_PAIR_CACHE = [None] * _LEVEL_PAIR_SIZE


def _level_pair(l0, l1):
    """Return a shared fixed-size 2-element `list[Level]` for `(l0, l1)`."""
    h = (l0.hash() * 1000003) ^ l1.hash()
    slot = (h ^ (h >> 12)) & _LEVEL_PAIR_MASK
    pair = _LEVEL_PAIR_CACHE[slot]
    if pair is not None and pair[0] is l0 and pair[1] is l1:
        return pair
    pair = [l0, l1]
    make_sure_not_resized(pair)
    _LEVEL_PAIR_CACHE[slot] = pair
    return pair


def _freeze_levels(levels):
    """Copy a resizable `list[Level]` into a fixed-size RPython `GcArray`
    so `Const.levels` avoids `listStruct` indirection and extra GC headers."""
    n = len(levels)
    if n == 0:
        return _EMPTY_LEVELS
    if n == 1:
        return levels[0]._singleton_list
    if n == 2:
        return _level_pair(levels[0], levels[1])
    out = [LEVEL_ZERO] * n
    i = 0
    while i < n:
        out[i] = levels[i]
        i += 1
    make_sure_not_resized(out)
    return out
_CONST_CACHE_SIZE = 1 << 16
_CONST_CACHE_MASK = _CONST_CACHE_SIZE - 1
_CONST_CACHE = [None] * _CONST_CACHE_SIZE
_NON_STR_EMPTY_CONST = name_dict()
_INTERN_SORT = {}        # int -> list[Sort]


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
    n = len(levels)
    if n == 1:
        return _mk_const1(name, levels[0])
    if n == 2:
        return _mk_const2(name, levels[0], levels[1])
    h = name.hash()
    for lvl in levels:
        assert isinstance(lvl, Level)
        h = (h * 1000003) ^ lvl.hash()
    slot = (h ^ (h >> 16)) & _CONST_CACHE_MASK
    existing = _CONST_CACHE[slot]
    if existing is not None and existing.name is name:
        el = existing.levels
        if len(el) == n:
            match = True
            for i in range(n):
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
        if el is l0._singleton_list or (len(el) == 1 and el[0] is l0):
            return existing
    e = instantiate(Const)
    e.name = name
    e.levels = l0._singleton_list
    lp = _LP_BIT if l0.has_param else 0
    canon = _CANON_BIT if l0._normal is l0 else 0
    e._packed = (((h * 1000003) ^ 0xC057) & 0xFFFFFFFF) | lp | canon
    e._cache = 0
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
    e = instantiate(Const)
    e.name = name
    e.levels = _level_pair(l0, l1)
    lp = _LP_BIT if (l0.has_param or l1.has_param) else 0
    canon = _CANON_BIT if (l0._normal is l0 and l1._normal is l1) else 0
    e._packed = (((h * 1000003) ^ 0xC057) & 0xFFFFFFFF) | lp | canon
    e._cache = 0
    _CONST_CACHE[slot] = e
    return e


# Binders are NOT hash-consed. Each `Binder` instance carries a
# mutable `_fvar` slot used by `binder.fvar()` to hand out a stable
# `FVar` for that *binding occurrence*. Interning would collapse two
# distinct binding positions that happen to share `(name, type)` into
# one instance, so both positions would receive the *same* FVar — the
# type-checker uses FVar identity to distinguish enclosing binders, so
# this silently corrupts inferred types (e.g. `∀ p p, Eq p p` checks
# even where the declared signature was `∀ p a, Eq p a`).

def _mk_app(fn, arg):
    """Allocate a `App(fn, arg)`."""
    assert isinstance(fn, Expr)
    assert isinstance(arg, Expr)
    return App(fn, arg)


def _mk_lambda(binder, body):
    return _BoundLambda(binder, body)


def _mk_forall(binder, body):
    return _BoundForAll(binder, body)


_LP_BIT = 1 << 62
_STYLE_SHIFT = 60
_CANON_BIT = 1 << 59
#: Reuses bit 59 on compound AST nodes (`App`/`Lambda`/`ForAll`/`Let`/`Proj`),
#: where `_CANON_BIT` is unused: set by default, cleared only by the RC parser
#: for newly constructed nodes with refcount == 1 (unique AST parent). Single-
#: call import passes (`_import_fvars_rec` / `_import_const_subst_rec`) skip
#: cache lookups and writes on unshared nodes since no DAG path can revisit
#: them at the same depth.
_SHARED_BIT = _CANON_BIT
_LOOSE_MASK = 0x03FFFFFF
_LOOSE_SHIFTED_MASK = _LOOSE_MASK << 33
_CLOSED_GROUND_MASK = _LOOSE_SHIFTED_MASK | _LP_BIT
_NON_STYLE_UPPER_MASK = _LOOSE_SHIFTED_MASK | (1 << 32) | _LP_BIT


@always_inline
def _mk_lambda_flat(name, style, btype, body, shared_bit=_SHARED_BIT):
    e = instantiate(Lambda)
    e._init_flat(name, btype, body, style, shared_bit)
    return e


@always_inline
def _mk_forall_flat(name, style, btype, body, shared_bit=_SHARED_BIT):
    e = instantiate(ForAll)
    e._init_flat(name, btype, body, style, shared_bit)
    return e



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
        return Binder(name, type, style=_BINDER_DEFAULT)

    @staticmethod
    def implicit(name, type):
        """
        An implicit style binder.
        """
        return Binder(name, type, style=_BINDER_IMPLICIT)

    @staticmethod
    def instance(name, type):
        """
        An instance-implicit style binder.
        """
        return Binder(name, type, style=_BINDER_INSTANCE)

    @staticmethod
    def strict_implicit(name, type):
        """
        A strict implicit style binder.
        """
        return Binder(name, type, style=_BINDER_STRICT_IMPLICIT)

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

    def fvar_id(self):
        return self._pos_style >> 2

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



class ExprVisitor(object):
    """Double-dispatch visitor over `Expr` subclasses (void/stateful for RPython).

    `visit_forall` and `visit_lambda` default to `visit_fun` so visitors
    that handle `FunBase` uniformly only need to override `visit_fun`.
    """

    _attrs_ = []

    def visit_bvar(self, expr):
        raise NotImplementedError

    def visit_fvar(self, expr):
        raise NotImplementedError

    def visit_sort(self, expr):
        raise NotImplementedError

    def visit_const(self, expr):
        raise NotImplementedError

    def visit_app(self, expr):
        raise NotImplementedError

    def visit_fun(self, expr):
        raise NotImplementedError

    def visit_forall(self, expr):
        self.visit_fun(expr)

    def visit_lambda(self, expr):
        self.visit_fun(expr)

    def visit_let(self, expr):
        raise NotImplementedError

    def visit_proj(self, expr):
        raise NotImplementedError

    def visit_lit_nat(self, expr):
        raise NotImplementedError

    def visit_lit_str(self, expr):
        raise NotImplementedError


class ExprWalker(ExprVisitor):
    """`ExprVisitor` with no-op defaults for sparse AST traversals."""

    _attrs_ = []

    def visit_bvar(self, expr):
        pass

    def visit_fvar(self, expr):
        pass

    def visit_sort(self, expr):
        pass

    def visit_const(self, expr):
        pass

    def visit_app(self, expr):
        pass

    def visit_fun(self, expr):
        pass

    def visit_let(self, expr):
        pass

    def visit_proj(self, expr):
        pass

    def visit_lit_nat(self, expr):
        pass

    def visit_lit_str(self, expr):
        pass


class Expr(_Item):
    # Five per-node immutable scalars are packed into one `_packed` word:
    #
    #   bits  0-31 : the content `hash()` (already masked to 32 bits)
    #   bit     32 : `has_fvar` (does any free variable occur)
    #   bits 33-58 : `loose_bvar_range` (largest loose de-Bruijn index + 1)
    #   bit     59 : `_CANON_BIT` on `Const`/`Sort` (levels already normal);
    #                `_SHARED_BIT` on compound nodes (may have in-degree > 1)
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
    #: `ExprArena.import_expr`, `leaf_for`, and `_import_with_levels` (0 = empty).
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

    @always_inline
    def is_shared(self):
        """Whether this compound AST node may be shared (in-degree != 1)."""
        return (self._packed & _SHARED_BIT) != 0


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

    def whnf(self, env):
        """The weak head normal form of this expression in ``env``."""
        return env.whnf(self)

    def infer(self, env):
        """The type of this expression in ``env``, checking it along the way."""
        return env.infer(self)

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

    def accept(self, visitor):
        raise NotImplementedError

    def as_forall(self):
        return None

    def as_lambda(self):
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

    def accept(self, visitor):
        visitor.visit_bvar(self)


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

    def accept(self, visitor):
        visitor.visit_fvar(self)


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
        codepoints = decode_codepoints(self.val)
        for i in range(len(codepoints) - 1, -1, -1):
            char_expr = char_of_nat.app(LitNat.int(codepoints[i]))
            expr = cons.app(char_expr).app(expr)
        return _STRING_OF_LIST.app(expr)


    def syntactic_eq(self, other):
        assert isinstance(other, LitStr)
        return self.val == other.val

    def accept(self, visitor):
        visitor.visit_lit_str(self)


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

    def accept(self, visitor):
        visitor.visit_sort(self)



class _LevelExprMethods(object):
    def sort(self):
        """
        Return a Sort for this level.
        """
        s = self._sort_cache
        if s is None:
            s = _mk_sort(self)
            self._sort_cache = s
        return s



_attach_methods(Level, _LevelExprMethods)


PROP = LEVEL_ZERO.sort()
TYPE = LEVEL_ONE.sort()


class Const(Expr):
    _attrs_ = ['name', 'levels']
    _immutable_fields_ = ['name', 'levels']

    def __init__(self, name, levels):
        make_sure_not_resized(levels)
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
        n = len(levels)
        if n == 0:
            return self
        if n == 1:
            l0 = levels[0]
            nl0 = l0.subst_levels(substs)
            if nl0 is l0:
                return self
            return _mk_const1(self.name, nl0)
        if n == 2:
            l0 = levels[0]
            l1 = levels[1]
            nl0 = l0.subst_levels(substs)
            nl1 = l1.subst_levels(substs)
            if nl0 is l0 and nl1 is l1:
                return self
            return _mk_const2(self.name, nl0, nl1)
        new_levels = None
        for i in range(n):
            new_level = levels[i].subst_levels(substs)
            if new_level is not levels[i]:
                if new_levels is None:
                    new_levels = [LEVEL_ZERO] * n
                    j = 0
                    while j < n:
                        new_levels[j] = levels[j]
                        j += 1
                new_levels[i] = new_level
        if new_levels is None:
            return self
        return self.name.const(new_levels)

    def accept(self, visitor):
        visitor.visit_const(self)



class _NameExprMethods(object):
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
        if isinstance(self, StrName):
            c = self._empty_const
            if c is None:
                c = Const(name=self, levels=_EMPTY_LEVELS)
                self._empty_const = c
            return c
        c = _NON_STR_EMPTY_CONST.get(self, None)
        if c is None:
            c = Const(name=self, levels=_EMPTY_LEVELS)
            _NON_STR_EMPTY_CONST[self] = c
        return c

    @unroll_safe
    def const(self, levels=None):
        """
        Construct a constant expression for this name.
        """
        if levels is None or len(levels) == 0:
            return self.const_empty()
        return _mk_const(self, levels)


    def let(self, type, value, body):
        """
        Construct a let expression with this name.
        """
        assert isinstance(type, Expr)
        assert isinstance(value, Expr)
        assert isinstance(body, Expr)
        return Let(name=self, type=type, value=value, body=body)

    def proj(self, field_index, struct_expr):
        """
        Construct a projection with this name.
        """
        assert isinstance(struct_expr, Expr)
        return Proj(self, field_index, struct_expr)



_attach_methods(Name, _NameExprMethods)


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
_QUOT_LIFT_NAME = Name.from_str("Quot.lift")
_QUOT_MK_NAME = Name.from_str("Quot.mk")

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

    def accept(self, visitor):
        visitor.visit_lit_nat(self)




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
    # Use `name_eq` (`@always_inline` pointer identity) so a promoted name folds in the JIT.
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
            | _SHARED_BIT
        )


    def incr_free_bvars(self, count, depth):
        if self.loose_bvar_range() <= depth:
            return self
        return self.with_expr(self.struct_expr.incr_free_bvars(count, depth))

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

    def accept(self, visitor):
        visitor.visit_proj(self)


# Used to abstract over ForAll and Lambda (which are often handled the same way)
class FunBase(Expr):
    _attrs_ = ['name', 'type', 'body']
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
            binder.name, binder.type, body, binder._pos_style & 3,
        )

    @always_inline
    def _init_flat(self, name, btype, body, style, shared_bit=_SHARED_BIT):
        self._cache = 0
        self.name = name
        self.type = btype
        self.body = body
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
            | shared_bit
        )

    @always_inline
    def binder_style(self):
        return (self._packed >> _STYLE_SHIFT) & 3

    def is_default_binder(self):
        return self.binder_style() == _BINDER_DEFAULT

    def is_instance_binder(self):
        return self.binder_style() == _BINDER_INSTANCE

    def get_binder(self):
        b = _FUN_BINDER_CACHE.get(self, None)
        if b is None:
            b = Binder(self.name, self.type, style=self.binder_style())
            _FUN_BINDER_CACHE[self] = b
        return b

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

    @not_rpython
    def __eq__(self, other):
        if not isinstance(other, ForAll):
            return NotImplemented
        return (
            self.binder_style() == other.binder_style()
            and self.name == other.name
            and self.type == other.type
            and self.body == other.body
        )

    def _same_kind_cross(self, other):
        return isinstance(other, ForAll)

    def accept(self, visitor):
        visitor.visit_forall(self)

    def as_forall(self):
        return self

    def _rebuild(self, new_type, new_body):
        return _mk_forall_flat(self.name, self.binder_style(), new_type, new_body)


class _BoundForAll(ForAll):
    """`ForAll` constructed with an explicit `Binder` whose object identity
    must survive `get_binder()` (for pretty-printer error marks and tests)."""

    _attrs_ = ['_binder']
    _immutable_fields_ = ['_binder']

    def __init__(self, binder, body):
        ForAll.__init__(self, binder, body)
        self._binder = binder

    def get_binder(self):
        return self._binder

    def _rebuild(self, new_type, new_body):
        b = self._binder
        new_b = b if new_type is self.type else b.with_type(new_type)
        return _BoundForAll(new_b, new_body)


class Lambda(FunBase):
    _attrs_ = []

    _hash_tag = 0x1A3B

    @not_rpython
    def __eq__(self, other):
        if not isinstance(other, Lambda):
            return NotImplemented
        return (
            self.binder_style() == other.binder_style()
            and self.name == other.name
            and self.type == other.type
            and self.body == other.body
        )

    def _same_kind_cross(self, other):
        return isinstance(other, Lambda)

    def accept(self, visitor):
        visitor.visit_lambda(self)

    def as_lambda(self):
        return self

    def _rebuild(self, new_type, new_body):
        return _mk_lambda_flat(self.name, self.binder_style(), new_type, new_body)


class _BoundLambda(Lambda):
    """`Lambda` constructed with an explicit `Binder` whose object identity
    must survive `get_binder()` (for pretty-printer error marks and tests)."""

    _attrs_ = ['_binder']
    _immutable_fields_ = ['_binder']

    def __init__(self, binder, body):
        Lambda.__init__(self, binder, body)
        self._binder = binder

    def get_binder(self):
        return self._binder

    def _rebuild(self, new_type, new_body):
        b = self._binder
        new_b = b if new_type is self.type else b.with_type(new_type)
        return _BoundLambda(new_b, new_body)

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
        self._packed = (
            (((h * 1000003) ^ 0x1ED7) & 0xFFFFFFFF)
            | (bf << 32)
            | lp
            | _SHARED_BIT
        )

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

    def accept(self, visitor):
        visitor.visit_let(self)


class App(Expr):
    _attrs_ = ['fn', 'arg']
    _immutable_fields_ = ['fn', 'arg']

    @always_inline
    def __init__(self, fn, arg, shared_bit=_SHARED_BIT):
        self.fn = fn
        self.arg = arg
        fp = fn._packed
        ap = arg._packed
        fl = fp & _LOOSE_SHIFTED_MASK
        al = ap & _LOOSE_SHIFTED_MASK
        loose_sh = fl if fl > al else al
        flags = (fp | ap) & ((1 << 32) | _LP_BIT)
        h = ((fp & 0xFFFFFFFF) * 1000003) ^ (ap & 0xFFFFFFFF)
        self._packed = (
            (((h * 1000003) ^ 0xAB30) & 0xFFFFFFFF)
            | loose_sh
            | flags
            | shared_bit
        )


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

    def accept(self, visitor):
        visitor.visit_app(self)


_CHAR_CONST = Name.simple("Char").const()
_LIST_CONS_CHAR = Name.from_str("List.cons").const([LEVEL_ZERO]).app(_CHAR_CONST)
_LIST_NIL_CHAR = Name.from_str("List.nil").const([LEVEL_ZERO]).app(_CHAR_CONST)
_CHAR_OF_NAT = Name.from_str("Char.ofNat")
_STRING_OF_LIST = Name.from_str("String.ofList")


def _expr_is(a, b):
    return a is b


def _expr_id_hash(e):
    return e.hash()


@specialize.call_location()
def expr_id_dict():
    """A fresh empty identity-keyed `r_dict` for `Expr` DAG memos."""
    return r_dict(_expr_is, _expr_id_hash)


def _fun_is(a, b):
    return a is b


def _fun_id_hash(e):
    return e.hash()


#: Side-table caching materialized `Binder`s for plain 48-byte `ForAll`/`Lambda`
#: nodes (used only on cold inductive/recursor/error/trace paths) so repeated
#: `get_binder()` calls return the same `Binder` identity without adding a field
#: to every `FunBase` instance. Uses `_fun_is`/`_fun_id_hash` so it never
#: writes GC identity-hash flags onto COW-shared parent pages.
_FUN_BINDER_CACHE = r_dict(_fun_is, _fun_id_hash)


def _trim_fun_binder_cache():
    """Bound `_FUN_BINDER_CACHE` memory between top-level declaration checks."""
    if len(_FUN_BINDER_CACHE) > 4096:
        _FUN_BINDER_CACHE.clear()


def _canonical_const(const):
    """
    ``const`` with its universe levels in normal form, so constants at
    equal universes written differently share one leaf.
    """
    if (const._packed & _CANON_BIT) != 0:
        return const
    levels = const.levels
    n = len(levels)
    normalized = None
    i = 0
    while i < n:
        level = levels[i]
        nl = level.normalize()
        if nl is not level:
            if normalized is None:
                normalized = [LEVEL_ZERO] * n
                j = 0
                while j < n:
                    normalized[j] = levels[j]
                    j += 1
            normalized[i] = nl
        i += 1
    return const if normalized is None else const.name.const(normalized)


def _canonical_sort(sort):
    """``sort`` with its level in normal form (see `_canonical_const`)."""
    if (sort._packed & _CANON_BIT) != 0:
        return sort
    n = sort.level.normalize()
    return sort if n is sort.level else n.sort()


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
