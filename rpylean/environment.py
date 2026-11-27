from __future__ import print_function

import os
from sys import stderr
from time import clock
from traceback import print_exc

from rpython.rlib import rgc
from rpython.rlib.listsort import make_timsort_class
from rpython.rlib.objectmodel import dont_inline, not_rpython, we_are_translated

from rpylean._eval import eval_closed_scalar
from rpylean._inductive import (
    check_constructor,
    check_inductive,
    check_recursor,
    recursors_of,
)
from rpylean._lookup import find_decl, get_decl
from rpylean._rlib import r_dict_eq, rgcstats
from rpylean._tracer import StreamTracer, Tracer  # noqa: F401 (re-exported)
from rpylean.exceptions import (
    AlreadyDeclared,
    DuplicateLevels,
    IncorrectLevelCount,
    LooseBoundVariable,
    UndeclaredLevelParam,
    CheckError,
    KernelError,
    InvalidDeclaration,
    InvalidInductive,
    InvalidQuotient,
    MemoryExceeded,
    NotASort,
    NotYetDeclared,
    UnsafeReference,
    WallTimeExceeded,
)
from rpylean.exporter import Exporter
from rpylean.machine import acquire, release
from rpylean.objects import (
    PROP,
    SAFETY_SAFE,
    STAGE_IND_ONLY,
    STAGE_PRE_BLOCK,
    Name,
    Axiom,
    Constructor,
    Definition,
    Inductive,
    Opaque,
    Quotient,
    Recursor,
    Theorem,
    _arrow,
    forall_fvars,
    name_dict,
    name_eq,
)


_QUOT_NAME = Name.simple("Quot")
_QUOT_MK_NAME = _QUOT_NAME.child("mk")
_QUOT_LIFT_NAME = _QUOT_NAME.child("lift")
_QUOT_IND_NAME = _QUOT_NAME.child("ind")
_EQ_NAME = Name.simple("Eq")

#: Sentinel passed as ``group=`` to `Environment.register_declaration` to
#: keep a declaration ungrouped (``decl.group = -1``) without consulting or
#: updating `Environment._groups`.
NO_GROUP = -2


def _check_eq_for_quot(tc):
    """Verify ``Eq`` and its single constructor match Lean's prelude ``Eq``,
    as required by Lean's kernel before introducing ``Quot.lift``."""
    eq_decl = find_decl(tc.declarations, _EQ_NAME)
    if eq_decl is None:
        return "missing inductive `Eq`"
    eq_ind = eq_decl.kind
    if not isinstance(eq_ind, Inductive):
        return "missing inductive `Eq`"
    if len(eq_decl.levels) != 1:
        return "`Eq` must have 1 universe parameter"
    eq_u = eq_decl.levels[0].as_level_param()
    tc.check_reference(_EQ_NAME.const([eq_u]), eq_decl)
    if len(eq_ind.ctor_names) != 1:
        return "`Eq` must have 1 constructor"
    alpha = Name.simple("α").implicit_binder(eq_u.sort()).fvar()
    expected_eq_type = forall_fvars([alpha], _arrow(alpha, _arrow(alpha, PROP)))
    if not tc.def_eq(eq_decl.type, expected_eq_type):
        return "`Eq` does not have the expected type"
    eq_refl = find_decl(tc.declarations, eq_ind.ctor_names[0])
    if (
        eq_refl is None
        or not isinstance(eq_refl.kind, Constructor)
        or (
            tc.decl is not None
            and (
                (tc.decl.index >= 0 and eq_refl.index >= tc.decl.index)
                or eq_refl.safety > tc.decl.safety
            )
        )
    ):
        return "missing constructor for `Eq`"
    if len(eq_refl.levels) != 1:
        return "`Eq` constructor must have 1 universe parameter"
    refl_u = eq_refl.levels[0].as_level_param()
    refl_alpha = Name.simple("α").implicit_binder(refl_u.sort()).fvar()
    a = Name.simple("a").binder(refl_alpha).fvar()
    expected_refl_type = forall_fvars(
        [refl_alpha, a], _EQ_NAME.const([refl_u]).app(refl_alpha, a, a),
    )
    if not tc.def_eq(eq_refl.type, expected_refl_type):
        return "`Eq` constructor does not have the expected type"
    return None


def _check_quotient(quot, type, tc):
    err = tc.ensure_sort(type)
    if err is not None:
        return err
    decl = tc.decl
    if decl is None:
        return None
    if decl.safety != SAFETY_SAFE:
        return InvalidQuotient(
            tc.declarations, "quotient declaration must be safe", type,
        )
    kind = quot.kind
    if kind == Quotient.KIND_TYPE:
        expected_name = _QUOT_NAME
        expected_nlevels = 1
    elif kind == Quotient.KIND_CTOR:
        expected_name = _QUOT_MK_NAME
        expected_nlevels = 1
    elif kind == Quotient.KIND_LIFT:
        expected_name = _QUOT_LIFT_NAME
        expected_nlevels = 2
    elif kind == Quotient.KIND_IND:
        expected_name = _QUOT_IND_NAME
        expected_nlevels = 1
    else:
        return InvalidQuotient(tc.declarations, "unknown quotient kind", type)

    if not name_eq(decl.name, expected_name):
        return InvalidQuotient(
            tc.declarations, "quotient kind does not match declaration name", type,
        )
    if len(decl.levels) != expected_nlevels:
        return InvalidQuotient(
            tc.declarations, "unexpected number of universe parameters", type,
        )

    u = decl.levels[0].as_level_param()
    sort_u = u.sort()
    alpha = Name.simple("α").implicit_binder(sort_u).fvar()
    r_type = _arrow(alpha, _arrow(alpha, PROP))

    if kind == Quotient.KIND_TYPE:
        r = Name.simple("r").binder(r_type).fvar()
        expected = forall_fvars([alpha, r], sort_u)
    else:
        quot_decl = find_decl(tc.declarations, _QUOT_NAME)
        if quot_decl is None:
            return InvalidQuotient(
                tc.declarations, "missing quotient type declaration `Quot`", type,
            )
        quot_kind = quot_decl.kind
        if (
            not isinstance(quot_kind, Quotient)
            or quot_kind.kind != Quotient.KIND_TYPE
            or len(quot_decl.levels) != 1
        ):
            return InvalidQuotient(
                tc.declarations, "missing quotient type declaration `Quot`", type,
            )
        quot_u = _QUOT_NAME.const([u])
        tc.check_reference(quot_u, quot_decl)
        if kind == Quotient.KIND_CTOR:
            r = Name.simple("r").binder(r_type).fvar()
            a = Name.simple("a").binder(alpha).fvar()
            expected = forall_fvars([alpha, r, a], quot_u.app(alpha, r))
        elif kind == Quotient.KIND_LIFT:
            eq_err = _check_eq_for_quot(tc)
            if eq_err is not None:
                return InvalidQuotient(tc.declarations, eq_err, type)
            v = decl.levels[1].as_level_param()
            r = Name.simple("r").implicit_binder(r_type).fvar()
            beta = Name.simple("β").implicit_binder(v.sort()).fvar()
            f = Name.simple("f").binder(_arrow(alpha, beta)).fvar()
            a = Name.simple("a").binder(alpha).fvar()
            b = Name.simple("b").binder(alpha).fvar()
            eq_v = _EQ_NAME.const([v])
            sanity = forall_fvars(
                [a, b], _arrow(r.app(a, b), eq_v.app(beta, f.app(a), f.app(b))),
            )
            expected = forall_fvars(
                [alpha, r, beta, f],
                _arrow(sanity, _arrow(quot_u.app(alpha, r), beta)),
            )
        else:
            mk_decl = find_decl(tc.declarations, _QUOT_MK_NAME)
            if mk_decl is None:
                return InvalidQuotient(
                    tc.declarations, "missing quotient constructor `Quot.mk`", type,
                )
            mk_kind = mk_decl.kind
            if (
                not isinstance(mk_kind, Quotient)
                or mk_kind.kind != Quotient.KIND_CTOR
                or len(mk_decl.levels) != 1
            ):
                return InvalidQuotient(
                    tc.declarations, "missing quotient constructor `Quot.mk`", type,
                )
            quot_mk_u = _QUOT_MK_NAME.const([u])
            tc.check_reference(quot_mk_u, mk_decl)
            r = Name.simple("r").implicit_binder(r_type).fvar()
            quot_a_r = quot_u.app(alpha, r)
            beta = Name.simple("β").implicit_binder(_arrow(quot_a_r, PROP)).fvar()
            a = Name.simple("a").binder(alpha).fvar()
            mk_hyp = forall_fvars([a], beta.app(quot_mk_u.app(alpha, r, a)))
            q = Name.simple("q").binder(quot_a_r).fvar()
            expected = forall_fvars(
                [alpha, r, beta],
                _arrow(mk_hyp, forall_fvars([q], beta.app(q))),
            )

    if not tc.def_eq(type, expected):
        return InvalidQuotient(
            tc.declarations, "quotient type does not match Lean's specification", type,
        )
    return None


def check_declaration(decl, tc):
    """Type-check ``decl`` using ``tc``; returns a `CheckError` or ``None``."""
    if decl.type.loose_bvar_range() > 0:
        raise LooseBoundVariable(decl.type.loose_bvar_range() - 1)
    wk = decl.kind
    try:
        if isinstance(wk, Definition):
            error = tc.machine.check_value(decl.type, wk.value, False)
        elif isinstance(wk, Theorem):
            value = wk.value
            assert value is not None
            error = tc.machine.check_value(decl.type, value, True)
        elif isinstance(wk, Opaque):
            value = wk.value
            assert value is not None
            error = tc.machine.check_value(decl.type, value, False)
        elif isinstance(wk, Axiom):
            error = tc.ensure_sort(decl.type)
        elif isinstance(wk, Quotient):
            error = _check_quotient(wk, decl.type, tc)
        elif isinstance(wk, Inductive):
            error = check_inductive(wk, decl.type, tc)
        elif isinstance(wk, Constructor):
            error = check_constructor(wk, decl.type, tc)
        elif isinstance(wk, Recursor):
            error = check_recursor(wk, decl.type, tc)
        else:
            error = None
    except CheckError as error:
        error.name = decl.name
        error.declaration = decl
        return error
    if error is not None:
        error.name = decl.name
        error.declaration = decl
    return error


def _check_duplicate_levels(name, levels):
    nl = len(levels)
    if nl == 2:
        if levels[0] is levels[1]:
            raise DuplicateLevels(name, levels, levels[1])
    elif nl == 3:
        l0, l1, l2 = levels[0], levels[1], levels[2]
        if l0 is l1:
            raise DuplicateLevels(name, levels, l1)
        if l0 is l2 or l1 is l2:
            raise DuplicateLevels(name, levels, l2)
    elif nl > 3:
        seen = {}
        for level in levels:
            if level in seen:
                raise DuplicateLevels(name, levels, level)
            seen[level] = True


def _decl_lt(a, b):
    """Order declarations by registration index (ordered first), then name."""
    ai = a.index
    bi = b.index
    if ai >= 0:
        if bi < 0:
            return True
        if ai != bi:
            return ai < bi
    elif bi >= 0:
        return False
    return a.name.str() < b.name.str()


_DeclTimSort = make_timsort_class(lt=_decl_lt)


def _link_inductive_groups(env, declarations):
    """
    Place each inductive's constructors and recursors in its block when
    constructed programmatically via `Environment.having` (where members
    are passed as separate declarations without an explicit `group=`).
    """
    groups = env._groups
    if groups is None:
        groups = name_dict()
        env._groups = groups
    for each in declarations:
        kind = each.kind
        if isinstance(kind, Inductive):
            groups[each.name] = each.group
            for member in kind.constructors:
                member.group = each.group
            for member in kind.recursors:
                member.group = each.group
    for each in declarations:
        kind = each.kind
        if isinstance(kind, Constructor):
            group = groups.get(kind.induct, -1)
            if group >= 0:
                each.group = group


class TypeChecker(object):
    """
    The checker for one declaration: the machine reducing, inferring
    and comparing that declaration's terms, plus the per-declaration
    limits (wall time, memory) and the reference rules its position
    and safety impose.
    """

    _attrs_ = [
        'env', 'decl', 'machine',
        'declarations', 'tracer',
        'max_wall_time', 'max_memory', 'has_limits', 'def_eq_hooked', 'start_time', 'start_peak',
        '_whnf_tick', '_released', '_keep_warm', 'stage_block',
        'allowed_levels',
    ]
    _immutable_fields_ = [
        'env', 'decl', 'machine', 'declarations', 'tracer',
        'max_wall_time', 'max_memory',
        'has_limits', 'def_eq_hooked', 'start_time', 'start_peak',
    ]

    # Mask for the wall-time sampling: `clock()` is read every 1024th
    # tick so the per-tick cost stays a counter bump and a mask test.
    _WALL_TIME_SAMPLE_MASK = 1023

    def __init__(self, env, decl=None, allow_warm=False):
        self.env = env
        self.decl = decl
        self.declarations = env.declarations
        self.tracer = env.tracer
        self.max_wall_time = env.max_wall_time
        self.max_memory = env.max_memory
        self.has_limits = env.max_wall_time > 0.0 or env.max_memory > 0
        self.def_eq_hooked = self.has_limits or self.tracer.recording
        self.start_time = clock() if env.max_wall_time > 0.0 else 0.0
        self.start_peak = rgcstats.peak_memory() if env.max_memory > 0 else 0
        self._whnf_tick = 0
        self._keep_warm = allow_warm
        self.machine = acquire(self, allow_warm)
        self._released = False
        self.stage_block = None
        self.allowed_levels = decl.levels if decl is not None else None

    def check_level(self, level):
        """Verify every universe parameter in ``level`` is declared on the
        declaration currently under check."""
        if not level.has_param:
            return
        allowed = self.allowed_levels
        if allowed is None:
            return
        bad = level.check_params(allowed)
        if bad is not None:
            raise UndeclaredLevelParam(bad)

    def free(self, failed=False):
        """Release the machine once the check is over."""
        if self._released:
            return
        self._released = True
        release(self.machine, failed, self._keep_warm and not failed)

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.free(exc_type is not None)

    def tick_wall_time(self):
        """
        Count a reduction step; every 1024th one, check whether
        `max_wall_time` or `max_memory` has been exceeded.
        """
        self._whnf_tick += 1
        if (self._whnf_tick & self._WALL_TIME_SAMPLE_MASK) != 0:
            return
        max_wall_time = self.max_wall_time
        max_memory = self.max_memory
        if max_wall_time <= 0.0 and max_memory <= 0:
            return
        if max_wall_time > 0.0:
            elapsed = clock() - self.start_time
            if elapsed > max_wall_time:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise WallTimeExceeded(name, elapsed, max_wall_time)
        if max_memory > 0:
            # Two triggers: live heap above the cap (even a major
            # collection can't shrink below this), or this decl pushing
            # the process-wide footprint high-water mark up by more
            # than the cap (`TOTAL_MEMORY` oscillates with the major
            # collection cycle, so it alone misses footprint spikes —
            # the thing that actually drives the machine into swap).
            live = rgcstats.live_memory()
            if live > max_memory:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise MemoryExceeded(name, live, max_memory)
            growth = rgcstats.peak_memory() - self.start_peak
            if growth > max_memory:
                name = self.decl.name if self.decl is not None else Name.ANONYMOUS
                raise MemoryExceeded(name, growth, max_memory)

    @dont_inline
    def _raise_level_count(self, const, target):
        raise IncorrectLevelCount(
            const.name, len(target.levels), len(const.levels),
        )

    @dont_inline
    def _raise_not_yet_declared(self, const):
        raise NotYetDeclared(self.declarations, const)

    @dont_inline
    def _raise_unsafe_reference(self, const, target):
        raise UnsafeReference(self.declarations, const, target.safety)

    @dont_inline
    def _check_grouped_reference(self, const, current, target):
        block = self.stage_block
        if target.group == current.group:
            if block is not None:
                if block.stage == STAGE_PRE_BLOCK:
                    raise NotYetDeclared(self.declarations, const)
                if block.stage == STAGE_IND_ONLY:
                    if not isinstance(target.kind, Inductive):
                        raise NotYetDeclared(self.declarations, const)
                    if not block.is_declared_name(target.name):
                        raise NotYetDeclared(self.declarations, const)
            return
        if block is not None and block.block_min_index >= 0:
            if target.index >= block.block_min_index:
                raise NotYetDeclared(self.declarations, const)
        elif current.index >= 0 and target.index >= current.index:
            raise NotYetDeclared(self.declarations, const)

    def check_reference(self, const, target):
        """
        ``const``, occurring in the declaration under check, names the
        declaration ``target``: verify the declaration may use it.

        It must supply the exact number of universe levels ``target``
        declares; it may not use anything declared after it, nor itself,
        except within its own block (and only what is already in scope at
        the current stage of checking an inductive block); and it may not
        use anything less safe than it is.
        """
        if len(const.levels) != len(target.levels):
            self._raise_level_count(const, target)
        current = self.decl
        if current is None:
            return
        if current.group >= 0:
            self._check_grouped_reference(const, current, target)
        elif current.index >= 0 and target.index >= current.index:
            self._raise_not_yet_declared(const)
        if target.safety > current.safety:
            self._raise_unsafe_reference(const, target)

    def whnf(self, expr):
        """The weak head normal form of ``expr``."""
        machine = self.machine
        h = machine.store.import_term(expr)
        result = machine.whnf(h)
        if result == h:
            return expr
        return machine.export(result)

    def infer(self, expr):
        """The type of ``expr``, checking it along the way."""
        machine = self.machine
        return machine.export(
            machine.infer(machine.store.import_term(expr), True),
        )

    def infer_sort(self, expr):
        """Infer the type of ``expr`` and WHNF it inside the machine without an
        intermediate export/import round-trip, returning its `Sort` or ``None``."""
        machine = self.machine
        store = machine.store
        t = machine.infer(store.import_term(expr), True)
        s = store.sort_leaf(t)
        if s is not None:
            return s
        return store.sort_leaf(machine.whnf(t))

    def ensure_sort(self, expr):
        """Verify ``expr`` has a `Sort` type, returning ``None`` on success
        or a `NotASort` error without an intermediate export/import round-trip."""
        machine = self.machine
        store = machine.store
        t = machine.infer(store.import_term(expr), True)
        if store.sort_leaf(t) is not None or store.sort_leaf(machine.whnf(t)) is not None:
            return None
        return NotASort(
            self.declarations, expr, inferred_type=machine.export(t), name=None,
        )

    def def_eq(self, expr1, expr2):
        """Whether ``expr1`` and ``expr2`` are definitionally equal."""
        machine = self.machine
        store = machine.store
        return machine.def_eq(
            store.import_term(expr1), store.import_term(expr2),
        )

    def eval_scalar(self, expr):
        """Evaluate a closed expression to a `LitNat` or `Bool` constant
        via the call-by-need evaluator, or return ``None`` if evaluation
        bails or yields a non-scalar."""
        machine = self.machine
        h = machine.store.import_term(expr)
        res = eval_closed_scalar(machine, h)
        if res == 0:
            return None
        return machine.export(res)


class CheckResult(object):
    """
    The outcome of type-checking a single declaration.

    `elapsed` is wall/CPU clock; `gc_elapsed` is the time the runtime
    spent in GC during this check (subtract for "real work" time);
    `bytes_allocated` is the cumulative bytes allocated by the runtime
    during the check (most of which are short-lived and reclaimed by GC);
    `live_memory` is the live heap size at the *end* of the check —
    a sequence of decls whose `live_memory` keeps climbing is
    permanently growing the working set, vs. churning through
    ephemeral allocations that the GC reclaims back to a stable
    plateau.
    `peak_growth` is how much this decl pushed the process-wide peak
    heap up: 0 means the decl fit within previously-seen high-water
    headroom; positive means the run needed *more* memory to clear it.
    """

    _attrs_ = [
        'elapsed', 'gc_elapsed', 'bytes_allocated', 'live_memory',
        'peak_growth', 'error',
    ]

    def __init__(
        self,
        elapsed=0.0,
        gc_elapsed=0.0,
        bytes_allocated=0,
        live_memory=0,
        peak_growth=0,
        error=None,
    ):
        self.elapsed = elapsed
        self.gc_elapsed = gc_elapsed
        self.bytes_allocated = bytes_allocated
        self.live_memory = live_memory
        self.peak_growth = peak_growth
        self.error = error


_DEFAULT_TRACER = Tracer()


class Environment(object):
    """
    A Lean environment with its declarations.
    """

    _attrs_ = [
        'declarations', 'tracer',
        'max_wall_time', 'max_memory',
        'cow_mode',
        '_code_cache', '_groups',
        '_inductive_cache_first', '_inductive_cache_specs',
    ]
    # `declarations` is fully immutable: the reference is set in
    # `__init__` and never reassigned (the dict's *contents* are
    # mutated as decls are parsed, but the reference isn't). The
    # limits change only at run-setup time (CLI options) or at REPL
    # command boundaries — never inside the check loop.
    _immutable_fields_ = [
        'declarations',
        'tracer?',
        'max_wall_time?',
        'max_memory?',
        'cow_mode?',
        '_code_cache?',
    ]

    def __init__(self, declarations=None, tracer=None):
        self.declarations = name_dict() if declarations is None else declarations
        self.tracer = _DEFAULT_TRACER if tracer is None else tracer
        self.max_wall_time = 0.0
        self.max_memory = 0
        self.cow_mode = False
        self._code_cache = None
        # Block name (see `Declaration.group_key`) -> group id, created
        # lazily when ordered registration encounters a block member.
        self._groups = None
        self._inductive_cache_first = None
        self._inductive_cache_specs = None

    @not_rpython
    def __getitem__(self, value):
        name = value if isinstance(value, Name) else Name.from_str(value)
        return self.declarations[name]

    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return r_dict_eq(self.declarations, other.declarations)

    def __ne__(self, other):
        return not self == other

    def __repr__(self):
        return "<Environment with %s declarations>" % (len(self.declarations),)

    def check_name(self, name):
        """
        Lean's ``environment.check_name``: nothing may already be
        declared under ``name``.
        """
        if name in self.declarations:
            raise AlreadyDeclared(name, self.declarations)

    def register_declaration(self, decl, group=-1, ordered=True):
        """
        Validate and register ``decl`` in this environment.

        When ``ordered`` is True (export streams and `Environment.having`),
        records declaration order (`decl.index`) and block membership
        (`decl.group`), using ``group`` when the caller is registering a
        whole inductive block. Pass ``ordered=False`` when declarations
        arrive out of dependency order (e.g. demand-loaded via FFI).
        """
        env_decls = self.declarations
        dname = decl.name
        cached_dict = dname._decl_dict
        if cached_dict is not None:
            if cached_dict is env_decls or dname in env_decls:
                raise AlreadyDeclared(dname, env_decls)
        elif dname in env_decls:
            raise AlreadyDeclared(dname, env_decls)
        _check_duplicate_levels(dname, decl.levels)
        if ordered:
            self._place(decl, group)
        env_decls[dname] = decl
        dname._decl_dict = env_decls
        dname._decl_cached = decl

    def _place(self, decl, group):
        index = len(self.declarations)
        decl.index = index
        if group == NO_GROUP:
            return
        key = decl.group_key()
        if group < 0:
            if key is None:
                return
            if self._groups is None:
                self._groups = name_dict()
            group = self._groups.get(key, -1)
            if group < 0:
                group = index
        if key is not None:
            if self._groups is None:
                self._groups = name_dict()
            if key not in self._groups:
                self._groups[key] = group
        decl.group = group

    @staticmethod
    def having(declarations, tracer=None):
        """
        Construct an environment with the given declarations.

        Constructors and recursors attached to an `Inductive` declaration are
        registered automatically unless also passed explicitly in
        ``declarations``.
        """
        env = Environment(tracer=tracer)
        decls = list(declarations)
        explicit = name_dict()
        for each in decls:
            explicit[each.name] = True
        has_inductive = False
        for each in decls:
            env.register_declaration(each)
            kind = each.kind
            if isinstance(kind, Inductive):
                has_inductive = True
                for member in kind.constructors:
                    if (member.name not in explicit
                            and member.name not in env.declarations):
                        env.register_declaration(member, group=each.group)
                for member in kind.recursors:
                    if (member.name not in explicit
                            and member.name not in env.declarations):
                        env.register_declaration(member, group=each.group)
        if has_inductive:
            _link_inductive_groups(env, decls)
        return env

    def checker(self, decl=None):
        """Return a `TypeChecker` for this environment (use as a context manager)."""
        return TypeChecker(self, decl)

    def _first_inductive(self, ind_decl):
        kind = ind_decl.kind
        assert isinstance(kind, Inductive)
        if not kind.all:
            raise InvalidInductive(self.declarations, "inductive block is empty")
        first = get_decl(self.declarations, kind.all[0])
        if not isinstance(first.kind, Inductive):
            raise InvalidInductive(
                self.declarations,
                "%s is not an inductive type" % kind.all[0].str(),
            )
        return first

    def recursors_for(self, ind_decl):
        """Generate the kernel recursor `Declaration`s for ``ind_decl``."""
        first = self._first_inductive(ind_decl)
        with self.checker(first) as tc:
            specs = recursors_of(first, tc)
        return [spec.to_declaration(first) for spec in specs]

    def add_recursors(self, ind_decl):
        """Generate and register the kernel recursors for ``ind_decl``,
        returning the registered `Declaration`s.

        In an ordered environment, call before registering declarations
        that reference the generated recursors.
        """
        first = self._first_inductive(ind_decl)
        with self.checker(first) as tc:
            specs = recursors_of(first, tc)
        recs = [spec.to_declaration(first) for spec in specs]
        ordered = first.index >= 0
        for rec in recs:
            self.register_declaration(rec, group=first.group, ordered=ordered)
        return recs

    def export(self, stream, names=None):
        """Write this environment as lean4export NDJSON to ``stream``."""
        decls = self.declarations.values()
        _DeclTimSort(decls).sort()
        exporter = Exporter(stream)
        exporter.register_all(decls)
        exporter.export(names)

    @not_rpython
    def to_export_str(self, names=None):
        """Serialize this environment to a lean4export NDJSON string."""
        from StringIO import StringIO

        buf = StringIO()
        self.export(buf, names)
        return buf.getvalue()

    def type_check(self, declarations=None, printer=None):
        """
        Type check each declaration, yielding only the errors.
        """
        if declarations is None:
            declarations = self.declarations.values()
        measure = printer is not None
        for each in declarations:
            result = self.type_check_one(each, printer=printer, measure=measure)
            if result.error is not None:
                yield result.error

    def check_decl(self, decl):
        """
        Type-check a single declaration without the `CheckResult`
        bookkeeping `type_check_one` does — returns the `KernelError` (or
        ``None`` on success) directly. Convenience for tests and
        scripts that want a one-shot check; production paths should
        use `type_check_one`.
        """
        with self.checker(decl) as tc:
            return check_declaration(decl, tc)

    def type_check_one(self, decl, printer=None, measure=True):
        """
        Type check a single declaration, returning a `CheckResult`.
        """
        if printer is not None:
            printer.before(self, decl)
        allow_warm = (
            decl.index >= 0
            and decl.group < 0
            and decl.kind.allows_warm_cache()
            and not self.tracer.recording
            and self.max_memory == 0
        )
        result = self._run_type_check_one(
            decl, measure or printer is not None, allow_warm,
        )
        if printer is not None:
            printer.after(self, decl, result)
        return result

    def _run_type_check_one(self, decl, measure, allow_warm):
        if measure:
            gc_start = rgcstats.gc_time_seconds()
            bytes_start = rgcstats.bytes_allocated()
            peak_start = rgcstats.peak_memory()
            start = clock()
        else:
            gc_start = 0.0
            bytes_start = 0
            peak_start = 0
            start = 0.0

        tc = TypeChecker(self, decl, allow_warm=allow_warm)
        error = None
        try:
            error = check_declaration(decl, tc)
        except CheckError as err:
            if err.name is None:
                err.name = decl.name
            error = err
        except KernelError as err:
            error = InvalidDeclaration(decl, err, self.declarations)
        except Exception:
            if not we_are_translated():
                print_exc(None, stderr)
                stderr.write("\nwhile checking ")
                stderr.write(decl.name.str())
                stderr.write("\n\n")
                if os.environ.get("RPYLEAN_PDB"):
                    import pdb
                    pdb.post_mortem()
            tc.free(True)
            raise
        finally:
            if measure:
                elapsed = clock() - start
                gc_elapsed = rgcstats.gc_time_seconds() - gc_start
                bytes_allocated = rgcstats.bytes_allocated() - bytes_start
            else:
                elapsed = 0.0
                gc_elapsed = 0.0
                bytes_allocated = 0
            recheck = tc.machine.recheck_on_error
            tc.free(error is not None)
            if self.tracer.recording:
                self.tracer.reset_decl()
        if (error is not None and recheck
                and not isinstance(error, WallTimeExceeded)
                and not isinstance(error, MemoryExceeded)):
            # Re-check on a clean cold machine so error diagnostics keep exact
            # binder names and original Expr highlight spans.
            return self._run_type_check_one(decl, measure, False)
        if isinstance(error, MemoryExceeded):
            # The decl blew the memory cap: clear persistent caches and
            # collect now so the next decl starts from a shrunken heap
            # instead of riding the high-water mark into swap.
            self._code_cache = None
            self._inductive_cache_first = None
            self._inductive_cache_specs = None
            rgc.collect()
        if measure:
            live_memory = rgcstats.live_memory()
            peak_growth = rgcstats.peak_memory() - peak_start
        else:
            live_memory = 0
            peak_growth = 0
        return CheckResult(
            elapsed, gc_elapsed, bytes_allocated, live_memory,
            peak_growth, error,
        )

    def all(self):
        """
        All declarations in the environment.
        """
        return _AllDeclarations(self.declarations)

    def only(self, names):
        """
        Yield declarations whose name is in the given collection.
        """
        if not names:
            return self.all()
        return _NamedDeclarations(self.declarations, names)

    def public(self):
        """
        All public declarations in the environment.
        """
        return self.all().public()

    def def_eq(self, expr1, expr2):
        """
        Definitional equality, with a transient `TypeChecker`.

        Each call gets its own checker, outside any declaration, so
        nothing accumulates across calls: for tests and REPL paths that
        need a single comparison. A declaration's check constructs one
        checker and uses it throughout, so its memos are scoped to the
        declaration.
        """
        with self.checker() as tc:
            return tc.def_eq(expr1, expr2)

    def infer(self, expr):
        """
        Type inference, with a transient `TypeChecker`. See `def_eq`.
        """
        with self.checker() as tc:
            return tc.infer(expr)

    def whnf(self, expr):
        """
        Weak head normal form, with a transient `TypeChecker`. See
        `def_eq`.
        """
        with self.checker() as tc:
            return tc.whnf(expr)

    def eval_scalar(self, expr):
        """
        Evaluate a closed expression to a `LitNat` or `Bool` constant, with a
        transient `TypeChecker`, or return ``None``. See `def_eq`.
        """
        with self.checker() as tc:
            return tc.eval_scalar(expr)


#: The empty environment.
Environment.EMPTY = Environment.having([])


class _Declarations(object):
    _attrs_ = []

    def __iter__(self):
        return self

    def public(self):
        return _PublicDeclarations(self)


class _AllDeclarations(_Declarations):
    _attrs_ = ['declarations', 'iter']

    def __init__(self, declarations):
        self.declarations = declarations
        self.iter = iter(self.declarations.itervalues())

    def next(self):
        return next(self.iter)


class _NamedDeclarations(_Declarations):
    _attrs_ = ['declarations', 'names', 'iter']

    def __init__(self, declarations, names):
        self.declarations = declarations
        self.names = names
        self.iter = iter(self.names)

    def next(self):
        name = next(self.iter)
        assert name in self.declarations, name.str()
        return self.declarations[name]


class _PublicDeclarations(_Declarations):
    _attrs_ = ['iter']

    def __init__(self, iterator):
        self.iter = iterator

    def next(self):
        for declaration in self.iter:
            if declaration.name.is_private:
                continue
            return declaration
        raise StopIteration
