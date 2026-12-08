"""
Shared inductive/recursor `ExprId` helpers, data structures (`_Member`, `_Ctor`,
`RecursorSpec`), and recursor synthesis mixin (`_RecursorGenMixin`).
"""

from rpython.rlib.objectmodel import specialize

from rpylean._env._lookup import find_decl
from rpylean._kernel._ll import (
    KIND_APP,
    _ANON_BINDER,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)
from rpylean.objects import (
    Inductive,
    LEVEL_ZERO,
    Name,
    RecRule,
    Recursor,
    syntactic_eq,
)


@specialize.call_location()
def _names_eq(xs, ys):
    if len(xs) != len(ys):
        return False
    for i in range(len(xs)):
        if not xs[i].syntactic_eq(ys[i]):
            return False
    return True


def _local_id(checker, domain_h):
    """Allocate a fresh anonymous FVar leaf in ``checker.arena`` with type
    ``domain_h`` pre-populated in `leaf_infer` / `leaf_checked`."""
    arena = checker.arena
    fv = arena._new_anon_fvar_leaf()
    j = leaf_index(fv)
    arena.leaf_infer[j] = _u32(domain_h)
    arena.leaf_checked[j] = _u32(checker.check_gen)
    return fv


def _local_type_id(arena, fv):
    return _s32(arena.leaf_infer[leaf_index(fv)])


def _inst_multi_id(arena, h, vals):
    """Simultaneously instantiate outer bound variables `BVar(n-1)..BVar(0)`
    with `vals[0..n-1]` (outermost first) in `ExprArena`."""
    n = len(vals)
    if n == 0 or arena.loose_bvar_range(h) == 0:
        return h
    if n == 1:
        return arena.instantiate(h, vals[0])
    mark = arena._spine_top
    arena.ensure_spine_room(n)
    buf = arena._spine_buf
    i = 0
    while i < n:
        buf[mark + i] = _u32(vals[n - 1 - i])
        i += 1
    arena._spine_top = mark + n
    try:
        return arena.instantiate_multi_buf(h, mark, n, 0)
    finally:
        arena.unapp_pop(mark)


def _mk_binders_id(arena, fvars, body_h, is_forall):
    """Abstract ``fvars[0..n-1]`` (outermost first) into nested `ForAll` or
    `Lambda` records in ``arena``."""
    n = len(fvars)
    if n == 0:
        return body_h
    body_h = arena.bind_fvars(body_h, fvars)
    i = n - 1
    while i >= 0:
        ty_h = _s32(arena.leaf_infer[leaf_index(fvars[i])])
        if i > 0:
            ty_h = arena.bind_fvars(ty_h, fvars, 0, i)
        if is_forall:
            body_h = arena.forall(_ANON_BINDER, ty_h, body_h)
        else:
            body_h = arena.lam(_ANON_BINDER, ty_h, body_h)
        i -= 1
    return body_h


def _mk_app_id(arena, fn_h, args):
    for each in args:
        fn_h = arena.cons_app(fn_h, each)
    return fn_h


def _args_of_id(arena, h):
    """The head `ExprId` and (in order) the argument `ExprId`s of an app."""
    args = []
    while not is_leaf(h) and arena.kind(h) == KIND_APP:
        args.append(arena.field_b(h))
        h = arena.field_a(h)
    args.reverse()
    return h, args


def _take(args, n):
    assert n >= 0
    return args[:n]


def _drop(args, n):
    assert n >= 0
    return args[n:]


@specialize.call_location()
def _levels_eq(levels, others):
    if len(levels) != len(others):
        return False
    for i in range(len(levels)):
        if not syntactic_eq(levels[i], others[i]):
            return False
    return True


def _decl_type(decl, dag):
    """Materialize ``decl``'s persistent `Expr` type (used only on cold error
    diagnostics)."""
    if decl.type is not None:
        return decl.type
    assert dag is not None and decl.type_id >= 0
    return dag.materialize(decl.type_id)


def _decl_type_id(checker, decl, levels=None):
    """Import ``decl``'s type directly as an `ExprId` in ``checker.arena``,
    optionally instantiating ``decl.levels`` -> ``levels``."""
    arena = checker.arena
    dag = checker.env.dag
    if levels is None:
        if decl.type_id >= 0 and dag is not None:
            return arena.import_dag(dag, decl.type_id)
        assert decl.type is not None
        return arena.import_expr(decl.type)
    const = decl.name.const(levels)
    if decl.type_id >= 0 and dag is not None:
        return arena.import_const_dag(const, decl, dag, decl.type_id)
    assert decl.type is not None
    return arena.import_const_expr(const, decl, decl.type)


class _Member(object):
    """
    A type of the block: one being declared, applied to the block's
    parameters, or a container some member occurs nested within,
    applied to the arguments it occurs at.
    """

    _attrs_ = [
        'decl', 'decl_type_h', 'kind', 'name', 'levels', 'args', 'rec_name',
        'ctors', 'indices', 'major', 'motive',
    ]

    def __init__(self, decl, decl_type_h, levels, args, rec_name):
        kind = decl.kind
        assert isinstance(kind, Inductive)
        self.decl = decl
        self.decl_type_h = decl_type_h
        self.kind = kind
        self.name = decl.name
        self.levels = levels
        self.args = args
        self.rec_name = rec_name
        self.ctors = []
        self.indices = []
        self.major = 0
        self.motive = 0

    def const_id(self, arena):
        return arena.leaf_for(self.name.const(self.levels))


class _Ctor(object):
    """A constructor of a member, its type instantiated at the member."""

    _attrs_ = [
        'decl', 'decl_type_h', 'name', 'levels', 'type_h', 'fields',
        'rec_fields', 'rec_xs', 'rec_member', 'rec_indices',
        'result_indices',
    ]

    def __init__(self, decl, decl_type_h, levels, type_h):
        self.decl = decl
        self.decl_type_h = decl_type_h
        self.name = decl.name
        self.levels = levels
        self.type_h = type_h
        self.fields = []
        #: For each recursive field: the field `ExprId`, the variable `ExprId`s
        #: its type quantifies over, and the member and index `ExprId`s it lands in.
        self.rec_fields = []
        self.rec_xs = []
        self.rec_member = []
        self.rec_indices = []
        self.result_indices = []


class RecursorSpec(object):
    """A recursor as its inductive block determines it."""

    _attrs_ = [
        'name', 'elim_name', 'type', 'rules', 'k',
        'num_params', 'num_indices', 'num_motives', 'num_minors',
    ]

    def __init__(self, name, elim_name, type, rules, k,
                 num_params, num_indices, num_motives, num_minors):
        self.name = name
        #: The universe parameter eliminated into, or None for a
        #: recursor which eliminates only into `Prop`.
        self.elim_name = elim_name
        self.type = type
        self.rules = rules
        self.k = k
        self.num_params = num_params
        self.num_indices = num_indices
        self.num_motives = num_motives
        self.num_minors = num_minors

    def to_declaration(self, ind_decl):
        """Materialize this spec as a `Recursor` `Declaration` for ``ind_decl``."""
        kind = ind_decl.kind
        assert isinstance(kind, Inductive)
        if self.elim_name is not None:
            n = len(ind_decl.levels)
            levels = [Name.ANONYMOUS] * (n + 1)
            levels[0] = self.elim_name
            i = 0
            while i < n:
                levels[i + 1] = ind_decl.levels[i]
                i += 1
        else:
            levels = ind_decl.levels
        return self.name.recursor(
            type=self.type,
            rules=list(self.rules),
            num_motives=self.num_motives,
            num_params=self.num_params,
            num_indices=self.num_indices,
            num_minors=self.num_minors,
            k=self.k,
            all=list(kind.all),
            levels=levels,
            is_unsafe=ind_decl.is_unsafe(),
        )


class _RecursorGenMixin(object):
    """Recursor universe/K-target/rule synthesis methods mixed into `_Block`."""

    def elim_only_into_prop(self):
        if self.result_level.is_not_zero():
            return False
        if len(self.members) > 1:
            return True
        ctors = self.members[0].ctors
        if len(ctors) > 1:
            return True
        if len(ctors) == 0:
            return False
        ctor = ctors[0]
        checker = self.checker
        arena = checker.arena
        for field in ctor.fields:
            sort = checker.infer_sort(_local_type_id(arena, field))
            if sort is None:
                raise self.fail(
                    "a field of %s is not a type" % ctor.name.str(),
                )
            if sort.level.eq(LEVEL_ZERO):
                continue
            found = False
            for each in ctor.result_indices:
                if each == field:
                    found = True
                    break
            if not found:
                return True
        return False

    def init_elim_level(self):
        if self.elim_only_into_prop():
            return
        name = Name.simple("u")
        i = 1
        while self.is_level_name(name):
            name = Name.simple("u_%d" % i)
            i += 1
        self.elim_name = name
        self.elim_level = name.as_level_param()

    def is_level_name(self, name):
        for each in self.level_names:
            if each.syntactic_eq(name):
                return True
        return False

    def is_k_target(self):
        if len(self.members) != 1:
            return False
        if not self.result_level.eq(LEVEL_ZERO):
            return False
        ctors = self.members[0].ctors
        return len(ctors) == 1 and len(ctors[0].fields) == 0

    # -- the recursors ------------------------------------------------

    def recursors(self):
        checker = self.checker
        arena = checker.arena
        members = self.members
        elim_sort_h = arena.leaf_for(self.elim_level.sort())
        for i in range(len(members)):
            member = members[i]
            major_type_h = _mk_app_id(
                arena,
                _mk_app_id(arena, member.const_id(arena), member.args),
                member.indices,
            )
            member.major = _local_id(checker, major_type_h)
            motive_type_h = _mk_binders_id(
                arena, member.indices + [member.major], elim_sort_h, True,
            )
            member.motive = _local_id(checker, motive_type_h)

        motives = [each.motive for each in members]
        minors = []
        for member in members:
            for ctor in member.ctors:
                ihs = []
                for j in range(len(ctor.rec_fields)):
                    target = members[ctor.rec_member[j]]
                    xs = ctor.rec_xs[j]
                    ih_body = arena.cons_app(
                        _mk_app_id(arena, target.motive, ctor.rec_indices[j]),
                        _mk_app_id(arena, ctor.rec_fields[j], xs),
                    )
                    ih_type_h = _mk_binders_id(arena, xs, ih_body, True)
                    ihs.append(_local_id(checker, ih_type_h))
                built_h = _mk_app_id(
                    arena,
                    _mk_app_id(
                        arena,
                        arena.leaf_for(ctor.name.const(ctor.levels)),
                        member.args,
                    ),
                    ctor.fields,
                )
                result_h = arena.cons_app(
                    _mk_app_id(arena, member.motive, ctor.result_indices),
                    built_h,
                )
                minor_type_h = _mk_binders_id(
                    arena, ctor.fields + ihs, result_h, True,
                )
                minors.append(_local_id(checker, minor_type_h))

        if self.elim_name is None:
            rec_levels = self.levels
        else:
            n_rl = len(self.levels)
            rec_levels = [LEVEL_ZERO] * (n_rl + 1)
            rec_levels[0] = self.elim_level
            i = 0
            while i < n_rl:
                rec_levels[i + 1] = self.levels[i]
                i += 1

        specs = []
        minor_index = 0
        k = self.is_k_target()
        prefix_binders = self.params + motives + minors
        for member in members:
            type_h = arena.cons_app(
                _mk_app_id(arena, member.motive, member.indices),
                member.major,
            )
            type_h = _mk_binders_id(
                arena,
                prefix_binders + member.indices + [member.major],
                type_h,
                True,
            )

            rules = []
            for ctor in member.ctors:
                ihs = []
                for j in range(len(ctor.rec_fields)):
                    target = members[ctor.rec_member[j]]
                    xs = ctor.rec_xs[j]
                    rec_h = arena.leaf_for(target.rec_name.const(rec_levels))
                    rec_h = _mk_app_id(arena, rec_h, self.params)
                    rec_h = _mk_app_id(arena, rec_h, motives)
                    rec_h = _mk_app_id(arena, rec_h, minors)
                    rec_h = _mk_app_id(arena, rec_h, ctor.rec_indices[j])
                    rec_h = arena.cons_app(
                        rec_h, _mk_app_id(arena, ctor.rec_fields[j], xs),
                    )
                    ihs.append(_mk_binders_id(arena, xs, rec_h, False))
                rhs_h = _mk_app_id(
                    arena,
                    _mk_app_id(arena, minors[minor_index], ctor.fields),
                    ihs,
                )
                rhs_h = _mk_binders_id(
                    arena, prefix_binders + ctor.fields, rhs_h, False,
                )
                rules.append(
                    RecRule(ctor.name, len(ctor.fields), arena.export_expr(rhs_h)),
                )
                minor_index += 1

            existing = find_decl(self.checker.declarations, member.rec_name)
            if existing is not None:
                ek = existing.kind
                if (not isinstance(ek, Recursor)
                        or not _names_eq(ek.all, self.first_kind.all)
                        or (self.first.group >= 0
                            and existing.group != self.first.group)):
                    raise self.fail(
                        "recursor name %s is already used by another "
                        "declaration" % member.rec_name.str(),
                    )
            specs.append(RecursorSpec(
                name=member.rec_name,
                elim_name=self.elim_name,
                type=arena.export_expr(type_h),
                rules=rules,
                k=k,
                num_params=self.num_params,
                num_indices=len(member.indices),
                num_motives=len(motives),
                num_minors=len(minors),
            ))
        return specs
