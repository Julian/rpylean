"""
Lean kernel `Declaration` & `DeclarationKind` classes (`Inductive`,
`Constructor`, `Recursor`, `RecRule`, `Definition`, `Opaque`, `Theorem`,
`Axiom`, `Quotient`) and `Name` declaration builders.
"""

from rpython.rlib.debug import make_sure_not_resized
from rpython.rlib.jit import unroll_safe
from rpython.rlib.objectmodel import always_inline, not_rpython

from rpylean._objects._exprs import Const, ForAll, _mk_const1, _mk_const2
from rpylean._objects._levels import LEVEL_ZERO
from rpylean._objects._names import (
    Name,
    SAFETY_PARTIAL,
    SAFETY_SAFE,
    SAFETY_UNSAFE,
    _Item,
    _attach_methods,
    _safety_of,
    name_dict,
)


_EMPTY_LEVEL_NAMES = []    # shared empty list[Name] for monomorphic Declaration
_LEVEL_NAME1_CACHE = name_dict()
_LEVEL_NAME2_SIZE = 1 << 8
_LEVEL_NAME2_MASK = _LEVEL_NAME2_SIZE - 1
_LEVEL_NAME2_CACHE = [None] * _LEVEL_NAME2_SIZE


def _level_name1(n0):
    """Return a shared fixed-size 1-element `list[Name]` for `(n0,)`."""
    lst = _LEVEL_NAME1_CACHE.get(n0, None)
    if lst is not None:
        return lst
    lst = [n0]
    make_sure_not_resized(lst)
    _LEVEL_NAME1_CACHE[n0] = lst
    return lst


def _level_name2(n0, n1):
    """Return a shared fixed-size 2-element `list[Name]` for `(n0, n1)`."""
    h = (n0.hash() * 1000003) ^ n1.hash()
    slot = (h ^ (h >> 8)) & _LEVEL_NAME2_MASK
    pair = _LEVEL_NAME2_CACHE[slot]
    if pair is not None and pair[0] is n0 and pair[1] is n1:
        return pair
    pair = [n0, n1]
    make_sure_not_resized(pair)
    _LEVEL_NAME2_CACHE[slot] = pair
    return pair


def _freeze_level_names(levels):
    """Copy a resizable `list[Name]` into a fixed-size RPython `GcArray`
    so `Declaration.levels` avoids `listStruct` indirection."""
    n = len(levels)
    if n == 0:
        return _EMPTY_LEVEL_NAMES
    if n == 1:
        return _level_name1(levels[0])
    if n == 2:
        return _level_name2(levels[0], levels[1])
    out = [Name.ANONYMOUS] * n
    i = 0
    while i < n:
        out[i] = levels[i]
        i += 1
    make_sure_not_resized(out)
    return out


class RecRule(_Item):
    _attrs_ = ['ctor_name', 'num_fields', 'rhs', 'rhs_id', '_simple_minor', '_rec_fields']
    _immutable_fields_ = ['ctor_name', 'num_fields', 'rhs']

    def __init__(self, ctor_name, num_fields, rhs, rhs_id=-1):
        self.ctor_name = ctor_name
        self.num_fields = num_fields
        self.rhs = rhs
        self.rhs_id = rhs_id
        #: Cached 0-based minor index when `rhs` has the standard shape
        #: `λ params... motives... minors... fields... =>
        #:    minor_i f0..f{nf-1} (rec params... motives... minors... f_{r0})...`,
        #: -2 = unchecked, -1 = general.
        self._simple_minor = -2
        #: List of 0-based recursive field indices for standard non-indexed
        #: recursive rules (e.g. `[1]` for `List.cons`, `[0]` for `Nat.succ`),
        #: or `None` when non-recursive / general.
        self._rec_fields = None


#: Sentinel passed as ``group=`` to `Environment.register_declaration` to
#: keep a declaration ungrouped (``decl.group = -1``) without consulting or
#: updating `Environment._groups`.
NO_GROUP = -2

_DECL_SAFETY_MASK = 3
_DECL_INDEX_SHIFT = 2
_DECL_INDEX_MASK = 0x3FFFFFFF
_DECL_GROUP_SHIFT = 32
_DECL_GROUP_MASK = 0x3FFFFFFF
_DECL_INDEX_CLEAR = ~(_DECL_INDEX_MASK << _DECL_INDEX_SHIFT)
_DECL_GROUP_CLEAR = ~(_DECL_GROUP_MASK << _DECL_GROUP_SHIFT)


class Declaration(_Item):
    _attrs_ = [
        'name', 'type', 'kind', 'levels', '_meta', '_prop_mask', 'type_id',
    ]
    _immutable_fields_ = ['name', 'type', 'kind?', 'levels']

    def __init__(self, name, type, kind, levels, safety=SAFETY_SAFE, type_id=-1):
        make_sure_not_resized(levels)
        self.name = name
        self.type = type
        self.type_id = type_id
        self.kind = kind
        for each in levels:
            assert isinstance(each, Name), "%s is not a level name" % (each,)
        self.levels = levels
        #: Packed metadata word (saves 16B per `Declaration` and keeps
        #: visibility/safety checks to a single load):
        #:   bits  0..1 : `safety` (`SAFETY_*`)
        #:   bits  2..31: `index + 1` (0 == -1 unknown; max ~1B decls)
        #:   bits 32..61: `group + 1` (0 == -1 ungrouped; max ~1B groups)
        self._meta = safety & _DECL_SAFETY_MASK
        #: Cached prop-argument bitmask across arena resets:
        #:   0   = uncomputed
        #:   >0  = permanent level-independent `_PROP_MASK_DONE | mask`
        #:   -1  = requires dynamic computation
        #:   <=-2 = level-dependent static plan at `env.prop_masks.plans[(-m) - 2]`
        self._prop_mask = 0

    @property
    def safety(self):
        """One of the `SAFETY_*` constants."""
        return self._meta & _DECL_SAFETY_MASK

    @property
    def index(self):
        """Position in declaration order, or -1 when unknown."""
        return ((self._meta >> _DECL_INDEX_SHIFT) & _DECL_INDEX_MASK) - 1

    @property
    def group(self):
        """Mutual/inductive block id, or -1 when belonging to no block."""
        return ((self._meta >> _DECL_GROUP_SHIFT) & _DECL_GROUP_MASK) - 1

    @always_inline
    def set_index(self, idx):
        self._meta = (
            (self._meta & _DECL_INDEX_CLEAR)
            | (((idx + 1) & _DECL_INDEX_MASK) << _DECL_INDEX_SHIFT)
        )

    @always_inline
    def set_group(self, grp):
        self._meta = (
            (self._meta & _DECL_GROUP_CLEAR)
            | (((grp + 1) & _DECL_GROUP_MASK) << _DECL_GROUP_SHIFT)
        )

    def drop_checked_value(self):
        """Release a checked theorem/opaque proof term and replace `kind`
        with a shared singleton so per-theorem wrappers are collected."""
        new_kind = self.kind.checked_replacement()
        if new_kind is not self.kind:
            self.kind = new_kind

    def materialize(self, dag):
        """Return a declaration with AST `type` and `kind` values materialized
        from ``dag`` (for diagnostics/formatting), or ``self`` if already
        materialized."""
        if self.type is not None or self.type_id < 0 or dag is None:
            return self
        ty = dag.materialize(self.type_id)
        kind = self.kind.materialize(dag)
        return Declaration(
            name=self.name, type=ty, kind=kind,
            levels=self.levels, safety=self.safety,
            type_id=self.type_id,
        )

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
        dlvls = self.levels
        n = len(dlvls)
        if n == 0:
            return self.name.const_empty()
        if n == 1:
            p0 = dlvls[0]
            assert isinstance(p0, Name)
            return _mk_const1(self.name, p0.as_level_param())
        if n == 2:
            p0 = dlvls[0]
            p1 = dlvls[1]
            assert isinstance(p0, Name)
            assert isinstance(p1, Name)
            return _mk_const2(
                self.name, p0.as_level_param(), p1.as_level_param(),
            )
        levels = [LEVEL_ZERO] * n
        i = 0
        while i < n:
            param = dlvls[i]
            # Narrow the type for RPython's annotator: other classes (e.g.
            # Sort) also expose a ``.level`` member, and without this the
            # loop variable would unify to a wider type than Name.
            assert isinstance(param, Name)
            levels[i] = param.as_level_param()
            i += 1
        return self.name.const(levels=levels)


class DeclKindVisitor(object):
    """Double-dispatch visitor over `DeclarationKind` subclasses (void/stateful for RPython)."""

    _attrs_ = []

    def visit_definition(self, kind):
        raise NotImplementedError

    def visit_theorem(self, kind):
        raise NotImplementedError

    def visit_opaque(self, kind):
        raise NotImplementedError

    def visit_axiom(self, kind):
        raise NotImplementedError

    def visit_quotient(self, kind):
        raise NotImplementedError

    def visit_inductive(self, kind):
        raise NotImplementedError

    def visit_constructor(self, kind):
        raise NotImplementedError

    def visit_recursor(self, kind):
        raise NotImplementedError


class DeclKindWalker(DeclKindVisitor):
    """`DeclKindVisitor` with no-op defaults for sparse kind dispatch."""

    _attrs_ = []

    def visit_definition(self, kind):
        pass

    def visit_theorem(self, kind):
        pass

    def visit_opaque(self, kind):
        pass

    def visit_axiom(self, kind):
        pass

    def visit_quotient(self, kind):
        pass

    def visit_inductive(self, kind):
        pass

    def visit_constructor(self, kind):
        pass

    def visit_recursor(self, kind):
        pass


class DeclarationKind(_Item):
    _attrs_ = []

    def accept(self, visitor):
        raise NotImplementedError

    def group_key(self, name, safety):
        """
        The name identifying the block a declaration of this kind with
        the given name and safety belongs to (see `Declaration.group`),
        or ``None`` when it belongs to none.
        """
        return None

    # Returns the value associated with this declaration kind.
    # This is the def value for a Definition, and `None` for things like Inductive
    def get_delta_reduce_target(self, dag=None):
        return None

    def has_delta_reduce_target(self):
        return False

    def get_delta_reduce_target_id(self):
        return -1

    def get_value(self):
        """The value expression of this declaration kind (`Definition`,
        `Theorem`, or `Opaque`), or ``None`` if absent/dropped."""
        return None

    def get_value_id(self):
        return -1

    def get_constructors(self):
        """The walked constructor `Declaration`s if this is an `Inductive`,
        or ``None`` otherwise."""
        return None

    def is_opaque_type_head(self):
        """Whether a constant of this kind can never WHNF-unfold into a `ForAll`."""
        return False

    def checked_replacement(self):
        """Shared singleton replacement once checked, or ``self`` if the kind
        must stay intact."""
        return self

    def materialize(self, dag):
        """Return a copy with AST sub-expressions materialized from ``dag``,
        or ``self`` when nothing needs materialization."""
        return self

    def intern_into(self, dag):
        """Intern any AST value/rule expressions into ``dag``."""

    def drop_checked_value(self):
        """
        Release any value expression that is dead once this declaration
        has been type-checked, so its (often large) sub-tree can be
        reclaimed mid-run. No-op by default; only kinds that are never
        delta-unfolded — whose value the checker therefore never touches
        again — override it (see ``Theorem``). A no-op for definitions,
        whose value must survive for delta-reduction.
        """

    def allows_warm_cache(self):
        """Whether checking a declaration of this kind may reuse a warm
        `KernelChecker` across consecutive declarations (the declaration only
        calls `check_value` and never modifies inductive-block `stage`)."""
        return False


#: Reducibility hints. For regular we use positive ints.
HINT_OPAQUE = -2
HINT_ABBREV = -1


class _DefCache(object):
    """Lazily-allocated kernel analysis cache for an unfolded/projected `Definition`.

    Keeping these 4 slots off `Definition` itself shrinks regular definitions
    from 64B (5 GC pointers) to 32B (2 GC pointers), since >90% of definitions
    are never delta-unfolded or analyzed for projection/cases shortcuts.
    """

    _attrs_ = ['ctor_body', 'cases_body', 'simple_proj', 'simple_proj_name']

    def __init__(self):
        self.ctor_body = None
        self.cases_body = None
        self.simple_proj = -2
        self.simple_proj_name = None


class Definition(DeclarationKind):
    _attrs_ = ['value', 'hint', '_cache', 'value_id']
    _immutable_fields_ = ['value?', 'hint']

    def __init__(self, value, hint, value_id=-1):
        self.value = value
        self.hint = hint
        self._cache = None
        self.value_id = value_id

    def _get_all(self):
        return None

    @property
    def all(self):
        return self._get_all()

    @always_inline
    def _ensure_cache(self):
        c = self._cache
        if c is None:
            c = _DefCache()
            self._cache = c
        return c

    @not_rpython
    def __eq__(self, other):
        if not isinstance(other, Definition):
            return NotImplemented
        return (
            self.value == other.value
            and self.hint == other.hint
            and self.all == other.all
        )

    def group_key(self, name, safety):
        # An unsafe definition enters the environment before its value is
        # checked, so it may use itself and its mutual block; a partial
        # one may use only a mutual block it shares.
        all_names = self._get_all()
        if safety == SAFETY_UNSAFE:
            return name if all_names is None else all_names[0]
        if safety == SAFETY_PARTIAL and all_names is not None:
            return all_names[0]
        return None

    def accept(self, visitor):
        visitor.visit_definition(self)

    def get_delta_reduce_target(self, dag=None):
        v = self.value
        if v is not None:
            return v
        if self.value_id >= 0 and dag is not None:
            v = dag.materialize(self.value_id)
            self.value = v
            return v
        return None

    def has_delta_reduce_target(self):
        return self.value is not None or self.value_id >= 0

    def get_delta_reduce_target_id(self):
        return self.value_id

    def get_value(self):
        return self.value

    def get_value_id(self):
        return self.value_id

    def allows_warm_cache(self):
        return True

    def materialize(self, dag):
        if self.value_id >= 0:
            return Definition(
                dag.materialize(self.value_id), self.hint, value_id=self.value_id,
            )
        return self

    def intern_into(self, dag):
        if self.value is not None:
            self.value_id = dag.intern_expr(self.value)
            # Clear stale `_DefCache` if a test reused the same `Definition`
            # object across multiple `Environment` instances.
            if self._cache is not None:
                self._cache = None


class _MutualDefinition(Definition):
    """`Definition` belonging to a mutual block (`DefinitionVal.all` non-empty)."""

    _attrs_ = ['_all']
    _immutable_fields_ = ['_all']

    def __init__(self, value, hint, all, value_id=-1):
        Definition.__init__(self, value, hint, value_id=value_id)
        self._all = all

    def _get_all(self):
        return self._all

    def materialize(self, dag):
        if self.value_id >= 0:
            return _MutualDefinition(
                dag.materialize(self.value_id), self.hint, self._all,
                value_id=self.value_id,
            )
        return self


class Opaque(DeclarationKind):
    """
    An Opaque definition.

    Like a definition with hint 'opaque', except the kernel will never unfold
    it — so just like `Theorem`, its value is dead once checked and can be
    dropped via `drop_checked_value`.
    """

    _attrs_ = ['value', 'value_id']
    _immutable_fields_ = ['value?']

    def __init__(self, value, value_id=-1):
        self.value = value
        self.value_id = value_id

    def accept(self, visitor):
        visitor.visit_opaque(self)

    def get_value(self):
        return self.value

    def get_value_id(self):
        return self.value_id

    def is_opaque_type_head(self):
        return True

    def checked_replacement(self):
        return _CHECKED_OPAQUE

    def materialize(self, dag):
        if self.value_id >= 0:
            return Opaque(dag.materialize(self.value_id), value_id=self.value_id)
        return self

    def intern_into(self, dag):
        if self.value is not None:
            self.value_id = dag.intern_expr(self.value)

    def drop_checked_value(self):
        self.value = None
        self.value_id = -1

    def allows_warm_cache(self):
        return True


class Theorem(DeclarationKind):
    # `value` is `None` once `drop_checked_value` has run: a theorem is
    # never delta-unfolded, so nothing reads its proof term after its own
    # check, and `None` (impossible for a real expr) is a value the reader
    # sites below must — and do — prove absent before use. It is also
    # quasi-immutable (`?`): set once, read only during this theorem's
    # check, then dropped.
    _attrs_ = ['value', 'value_id']
    _immutable_fields_ = ['value?']

    def __init__(self, value, value_id=-1):
        self.value = value
        self.value_id = value_id

    def accept(self, visitor):
        visitor.visit_theorem(self)

    def get_value(self):
        return self.value

    def get_value_id(self):
        return self.value_id

    def checked_replacement(self):
        return _CHECKED_THEOREM

    def materialize(self, dag):
        if self.value_id >= 0:
            return Theorem(dag.materialize(self.value_id), value_id=self.value_id)
        return self

    def intern_into(self, dag):
        if self.value is not None:
            self.value_id = dag.intern_expr(self.value)

    def drop_checked_value(self):
        # The proof term is dead now: a theorem is never a delta-reduce
        # target, so no later declaration's check can reach it. Drop the
        # reference so its sub-tree becomes collectable. `None` — not a
        # stand-in expr — so that any read after the drop is a loud crash
        # (or the assertions below), never a silently-wrong expression.
        self.value = None
        self.value_id = -1

    def allows_warm_cache(self):
        return True


class Axiom(DeclarationKind):
    _attrs_ = []

    def accept(self, visitor):
        visitor.visit_axiom(self)

    def is_opaque_type_head(self):
        return True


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

    def accept(self, visitor):
        visitor.visit_quotient(self)

    def is_opaque_type_head(self):
        return self.kind == Quotient.KIND_TYPE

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



class Inductive(DeclarationKind):
    _attrs_ = [
        'name', 'all', 'constructors', 'recursors',
        'num_nested', 'num_params', 'num_indices',
        'is_reflexive', 'is_recursive', 'ctor_names',
        '_proj_ctor', '_proj_field_ids',
        '_proj_field_uses_earlier', '_proj_result_sort',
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
        self._proj_field_ids = None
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

    def accept(self, visitor):
        visitor.visit_inductive(self)

    def get_constructors(self):
        return self.constructors

    def materialize(self, dag):
        ctors = [c.materialize(dag) for c in self.constructors]
        recs = [r.materialize(dag) for r in self.recursors]
        return Inductive(
            name=self.name,
            all=self.all,
            constructors=ctors,
            recursors=recs,
            num_nested=self.num_nested,
            num_params=self.num_params,
            num_indices=self.num_indices,
            is_reflexive=self.is_reflexive,
            is_recursive=self.is_recursive,
            ctor_names=self.ctor_names,
        )

    def is_opaque_type_head(self):
        return True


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

    def accept(self, visitor):
        visitor.visit_constructor(self)

    def is_opaque_type_head(self):
        return True


class Recursor(DeclarationKind):
    _attrs_ = [
        'k', 'num_params', 'num_indices', 'num_motives', 'num_minors',
        '_rules_by_ctor', 'all', 'rules',
    ]

    def accept(self, visitor):
        visitor.visit_recursor(self)

    def materialize(self, dag):
        rules = [
            RecRule(
                r.ctor_name,
                r.num_fields,
                r.rhs if r.rhs is not None else dag.materialize(r.rhs_id),
                rhs_id=r.rhs_id,
            )
            for r in self.rules
        ]
        return Recursor(
            all=self.all, rules=rules, num_motives=self.num_motives,
            num_params=self.num_params, num_indices=self.num_indices,
            num_minors=self.num_minors, k=self.k,
        )

    def intern_into(self, dag):
        for rule in self.rules:
            if rule.rhs is not None:
                rule.rhs_id = dag.intern_expr(rule.rhs)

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


_CHECKED_THEOREM = Theorem(None)
_CHECKED_OPAQUE = Opaque(None)
_AXIOM = Axiom()
_QUOTIENTS = [
    Quotient(Quotient.KIND_TYPE),
    Quotient(Quotient.KIND_CTOR),
    Quotient(Quotient.KIND_LIFT),
    Quotient(Quotient.KIND_IND),
]


class _NameDeclMethods(object):
    def declaration(self, type, kind, levels=None, safety=SAFETY_SAFE, type_id=-1):
        """
        Make a declaration with this name.
        """
        return Declaration(
            name=self,
            type=type,
            levels=_EMPTY_LEVEL_NAMES if (levels is None or len(levels) == 0) else levels,
            kind=kind,
            safety=safety,
            type_id=type_id,
        )

    def constructor(self, type, num_params=0, num_fields=-1, cidx=0,
                    levels=None, is_unsafe=False, induct=None, type_id=-1):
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
            safety=_safety_of(is_unsafe), type_id=type_id,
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
        type_id=-1,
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
            safety=_safety_of(is_unsafe), type_id=type_id,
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
                   safety=SAFETY_SAFE, all=None, value_id=-1, type_id=-1):
        """
        Make a definition of the given type and value with this name.

        ``all`` lists the members of the definition's mutual block when
        it has one (`DefinitionVal.all`).
        """
        if all is None:
            definition = Definition(value=value, hint=hint, value_id=value_id)
        else:
            definition = _MutualDefinition(
                value=value, hint=hint, all=all, value_id=value_id,
            )
        return self.declaration(type=type, kind=definition, levels=levels,
                                safety=safety, type_id=type_id)

    def opaque(self, type, value, levels=None, is_unsafe=False, value_id=-1, type_id=-1):
        """
        Make an opaque declaration with this name.
        """
        opaque = Opaque(value=value, value_id=value_id)
        return self.declaration(type=type, kind=opaque, levels=levels,
                                safety=_safety_of(is_unsafe), type_id=type_id)

    def axiom(self, type, levels=None, is_unsafe=False, type_id=-1):
        """
        Make an axiom with this name.
        """
        return self.declaration(type=type, kind=_AXIOM, levels=levels,
                                safety=_safety_of(is_unsafe), type_id=type_id)

    def quotient(self, type, kind, levels=None, type_id=-1):
        """
        Make a Quot kernel-axiom declaration with this name.
        ``kind`` is one of the ``Quotient.KIND_*`` constants
        (type/ctor/lift/ind).
        """
        q = _QUOTIENTS[kind] if 0 <= kind < 4 else Quotient(kind=kind)
        return self.declaration(type=type, kind=q, levels=levels, type_id=type_id)

    def theorem(self, type, value, levels=None, value_id=-1, type_id=-1):
        """
        Make a theorem with this name.
        """
        theorem = Theorem(value=value, value_id=value_id)
        return self.declaration(type=type, kind=theorem, levels=levels,
                                type_id=type_id)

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
        type_id=-1,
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
            safety=_safety_of(is_unsafe), type_id=type_id,
        )



_attach_methods(Name, _NameDeclMethods)
