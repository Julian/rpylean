"""
Inductive block validation (`_Block`): member collection, positivity /
uniform-parameter checking, nested inductive discovery, and constructor checks.
"""

from rpython.rlib.objectmodel import import_from_mixin

from rpylean._env._lookup import _decl_visible, find_decl, get_decl
from rpylean._env._recursor_gen import (
    _Ctor,
    _Member,
    _RecursorGenMixin,
    _args_of,
    _decl_type,
    _drop,
    _instantiate_dag,
    _instantiate_multi_dag,
    _level_substs,
    _levels_eq,
    _local,
    _mk_app,
    _mk_pi,
    _names_eq,
    _take,
    alpha_eq,
)
from rpylean.exceptions import (
    ConstructorFieldCountMismatch,
    InvalidConstructorResult,
    InvalidInductive,
    NonPositiveOccurrence,
    UniverseTooHigh,
    UnknownDeclaration,
)
from rpylean.objects import (
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    FVar,
    ForAll,
    FunBase,
    Inductive,
    LEVEL_ZERO,
    Lambda,
    Let,
    Name,
    Proj,
    Sort,
    _COW_FLAG,
    _next_cache_gen,
    expr_id_dict,
    name_dict,
)


#: How much of an inductive block is already in scope during a check.
STAGE_ALL = 0
STAGE_PRE_BLOCK = 1
STAGE_IND_ONLY = 2


_OPT_PARAM = Name.simple("optParam")
_AUTO_PARAM = Name.simple("autoParam")
_OUT_PARAM = Name.simple("outParam")
_SEMI_OUT_PARAM = Name.simple("semiOutParam")


def _is_verified_type_annotation(head, arity, declarations, current, dag=None):
    """True only when ``head`` names a visible, safe-enough transparent
    definition whose body is literally ``λ α, α`` (arity 1) or ``λ α _, α``
    (arity 2) at matching universe arity."""
    decl = find_decl(declarations, head.name)
    if decl is None or not _decl_visible(current, decl):
        return False
    if current is not None and decl.safety > current.safety:
        return False
    if len(head.levels) != len(decl.levels):
        return False
    dk = decl.kind
    if not isinstance(dk, Definition):
        return False
    v = dk.get_delta_reduce_target(dag)
    if v is None:
        return False
    if isinstance(v, Lambda):
        b1 = v.body
        if arity == 1:
            return isinstance(b1, BVar) and b1.id == 0
        if isinstance(b1, Lambda):
            b2 = b1.body
            return isinstance(b2, BVar) and b2.id == 1
    return False


def _consume_type_annotations(type, declarations, current, dag=None):
    """``type`` without any verified `optParam`, `autoParam`, `outParam`,
    or `semiOutParam` identity wrapper at its head."""
    while isinstance(type, App):
        fn = type.fn
        if isinstance(fn, App):
            head = fn.fn
            if (isinstance(head, Const)
                    and (head.name.syntactic_eq(_OPT_PARAM)
                         or head.name.syntactic_eq(_AUTO_PARAM))
                    and _is_verified_type_annotation(
                        head, 2, declarations, current, dag,
                    )):
                type = fn.arg
                continue
            return type
        if (isinstance(fn, Const)
                and (fn.name.syntactic_eq(_OUT_PARAM)
                     or fn.name.syntactic_eq(_SEMI_OUT_PARAM))
                and _is_verified_type_annotation(
                    fn, 1, declarations, current, dag,
                )):
            type = type.arg
            continue
        return type
    return type


def _local_for(binder, declarations, current, dag=None):
    """A free variable standing for what ``binder`` binds."""
    type = _consume_type_annotations(binder.type, declarations, current, dag)
    if type is not binder.type:
        binder = binder.with_type(type)
    return binder.fvar()


_OCC_KNOWN = 1
_OCC_TRUE = 2
_UNIFORM_SEEN = 4
_NESTED_SEEN = 8


class _Block(object):
    import_from_mixin(_RecursorGenMixin)
    _attrs_ = [
        'checker', 'env', 'first', 'first_kind', 'num_params', 'unsafe',
        'level_names', 'levels', 'params', 'members', 'num_declared',
        'result_level', 'elim_name', 'elim_level', '_occ_gen',
        'block_min_index', 'stage',
    ]

    def __init__(self, first, checker):
        self.checker = checker
        self.env = checker.env
        self.first = first
        kind = first.kind
        assert isinstance(kind, Inductive)
        self.first_kind = kind
        self.num_params = kind.num_params
        self.unsafe = first.is_unsafe()
        self.level_names = first.levels
        n_lvls = len(first.levels)
        lvls = [LEVEL_ZERO] * n_lvls
        i = 0
        while i < n_lvls:
            lvls[i] = first.levels[i].as_level_param()
            i += 1
        self.levels = lvls
        self.params = []
        self.members = []
        self.num_declared = 0
        self.result_level = LEVEL_ZERO
        self.elim_name = None
        self.elim_level = LEVEL_ZERO
        self._occ_gen = 0 if _COW_FLAG.enabled else _next_cache_gen()
        self.block_min_index = first.index
        self.stage = STAGE_ALL

    def fail(self, summary):
        return InvalidInductive(self.env.declarations, summary)

    # -- the block's members ------------------------------------------

    def is_declared_name(self, name):
        for i in range(self.num_declared):
            if self.members[i].name.syntactic_eq(name):
                return True
        return False

    def _has_occurrence_memo(self, expr, seen):
        if expr in seen:
            return False
        if isinstance(expr, Const):
            if self.is_declared_name(expr.name):
                return True
        elif isinstance(expr, App):
            if (self._has_occurrence_memo(expr.fn, seen)
                    or self._has_occurrence_memo(expr.arg, seen)):
                return True
        elif isinstance(expr, FunBase):
            if (self._has_occurrence_memo(expr.type, seen)
                    or self._has_occurrence_memo(expr.body, seen)):
                return True
        elif isinstance(expr, Let):
            if (self._has_occurrence_memo(expr.type, seen)
                    or self._has_occurrence_memo(expr.value, seen)
                    or self._has_occurrence_memo(expr.body, seen)):
                return True
        elif isinstance(expr, Proj):
            if self._has_occurrence_memo(expr.struct_expr, seen):
                return True
        seen[expr] = True
        return False

    def _has_occurrence_gen(self, expr, gen):
        c = expr._cache
        if (c >> 32) == gen and (c & _OCC_KNOWN) != 0:
            return (c & _OCC_TRUE) != 0
        found = False
        if isinstance(expr, Const):
            found = self.is_declared_name(expr.name)
        elif isinstance(expr, App):
            found = (
                self._has_occurrence_gen(expr.fn, gen)
                or self._has_occurrence_gen(expr.arg, gen)
            )
        elif isinstance(expr, FunBase):
            found = (
                self._has_occurrence_gen(expr.type, gen)
                or self._has_occurrence_gen(expr.body, gen)
            )
        elif isinstance(expr, Let):
            found = (
                self._has_occurrence_gen(expr.type, gen)
                or self._has_occurrence_gen(expr.value, gen)
                or self._has_occurrence_gen(expr.body, gen)
            )
        elif isinstance(expr, Proj):
            found = self._has_occurrence_gen(expr.struct_expr, gen)
        old = expr._cache
        bits = (old & (_UNIFORM_SEEN | _NESTED_SEEN)) if (old >> 32) == gen else 0
        expr._cache = (gen << 32) | bits | _OCC_KNOWN | (_OCC_TRUE if found else 0)
        return found

    def has_occurrence(self, expr):
        """Whether ``expr`` mentions a type being declared."""
        gen = self._occ_gen
        if gen > 0:
            return self._has_occurrence_gen(expr, gen)
        return self._has_occurrence_memo(expr, expr_id_dict())

    def collect_members(self):
        declarations = self.checker.declarations
        all = self.first_kind.all
        if not all or not all[0].syntactic_eq(self.first.name):
            raise self.fail("the block does not begin with its first type")
        for name in all:
            decl = get_decl(declarations, name)
            if not _decl_visible(self.first, decl):
                raise self.fail("%s is not declared" % name.str())
            if self.first.group >= 0 and decl.group != self.first.group:
                raise self.fail("%s does not belong to its block" % name.str())
            kind = decl.kind
            if not isinstance(kind, Inductive):
                raise self.fail("%s is not an inductive type" % name.str())
            if decl.safety != self.first.safety:
                raise self.fail(
                    "the types of the block differ in safety",
                )
            if kind.num_params != self.num_params:
                raise self.fail(
                    "the types of the block differ in their number of "
                    "parameters",
                )
            if not _names_eq(kind.all, all):
                raise self.fail("the types of the block disagree on it")
            if not _names_eq(decl.levels, self.level_names):
                raise self.fail(
                    "the types of the block differ in universe parameters",
                )
            if decl.index >= 0 and (
                self.block_min_index < 0 or decl.index < self.block_min_index
            ):
                self.block_min_index = decl.index
            for cname in kind.ctor_names:
                cdecl = find_decl(declarations, cname)
                if cdecl is not None and cdecl.index >= 0 and (
                    self.block_min_index < 0
                    or cdecl.index < self.block_min_index
                ):
                    self.block_min_index = cdecl.index
            self.members.append(
                _Member(
                    decl, _decl_type(decl, self.env.dag),
                    self.levels, [], name.child("rec"),
                ),
            )
        self.num_declared = len(self.members)

        checker = self.checker
        prev_block = checker.stage_block
        prev_levels = checker.allowed_levels
        prev_stage = self.stage
        self.stage = STAGE_PRE_BLOCK
        checker.stage_block = self
        checker.allowed_levels = self.level_names
        try:
            for i in range(self.num_declared):
                member_decl = self.members[i].decl
                decl_type = self.members[i].decl_type
                if self.first.group < 0 and self.has_occurrence(decl_type):
                    raise self.fail(
                        "the type of an inductive may not mention the "
                        "types being declared",
                    )
                if member_decl.type is None and member_decl.type_id >= 0 and self.env.dag is not None:
                    err = checker.ensure_sort_dag(self.env.dag, member_decl.type_id)
                else:
                    err = checker.ensure_sort_expr(decl_type)
                if err is not None:
                    raise err
        finally:
            self.stage = prev_stage
            checker.allowed_levels = prev_levels
            checker.stage_block = prev_block

        cur = self.members[0].decl_type
        pending = []
        for _ in range(self.num_params):
            if not isinstance(cur, ForAll):
                if pending:
                    cur = _instantiate_multi_dag(cur, pending)
                    del pending[:]
                cur = self.checker.whnf_expr(cur)
            if not isinstance(cur, ForAll):
                raise self.fail("the type has fewer binders than parameters")
            binder = cur.get_binder()
            if pending:
                btype = _instantiate_multi_dag(binder.type, pending)
                if btype is not binder.type:
                    binder = binder.with_type(btype)
            param = _local_for(binder, declarations, self.first, self.env.dag)
            self.params.append(param)
            pending.append(param)
            cur = cur.body
        for i in range(self.num_declared):
            self.members[i].args = self.params

        qhead = 0
        while qhead < len(self.members):
            member = self.members[qhead]
            declared = qhead < self.num_declared
            substs = (
                None if declared
                else _level_substs(member.decl.levels, member.levels)
            )
            seen_ctors = name_dict()
            ctor_idx = 0
            for ctor_name in member.kind.ctor_names:
                if declared:
                    if ctor_name in seen_ctors:
                        raise self.fail(
                            "duplicate constructor %s" % ctor_name.str(),
                        )
                    seen_ctors[ctor_name] = True
                ctor_decl = get_decl(declarations, ctor_name)
                if declared:
                    if not _decl_visible(self.first, ctor_decl):
                        raise self.fail("%s is not declared" % ctor_name.str())
                    if (
                        self.first.group >= 0
                        and ctor_decl.group != self.first.group
                    ):
                        raise self.fail(
                            "%s does not belong to its block"
                            % ctor_name.str(),
                        )
                ctor_kind = ctor_decl.kind
                if not isinstance(ctor_kind, Constructor):
                    raise self.fail(
                        "%s is not a constructor" % ctor_name.str(),
                    )
                ctor_decl_type = _decl_type(ctor_decl, self.env.dag)
                if declared:
                    if ctor_decl.safety != self.first.safety:
                        raise self.fail(
                            "%s differs in safety from its inductive"
                            % ctor_name.str(),
                        )
                    if (
                        not ctor_kind.induct.is_anonymous()
                        and not ctor_kind.induct.syntactic_eq(member.name)
                    ):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl_type,
                        )
                    if ctor_kind.num_params != self.num_params:
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl_type,
                        )
                    if ctor_kind.cidx != ctor_idx:
                        raise self.fail(
                            "%s has constructor index %d, expected %d"
                            % (ctor_name.str(), ctor_kind.cidx, ctor_idx),
                        )
                    if not _names_eq(ctor_decl.levels, self.level_names):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl_type,
                        )
                ctor_idx += 1
                type = ctor_decl_type
                if substs is not None:
                    type = type.subst_levels(substs)
                nargs = len(member.args)
                cur = type
                peeled = 0
                while peeled < nargs and isinstance(cur, ForAll):
                    cur = cur.body
                    peeled += 1
                if peeled == nargs:
                    type = (
                        _instantiate_multi_dag(cur, member.args)
                        if nargs > 0 else cur
                    )
                else:
                    type = (
                        _instantiate_multi_dag(cur, member.args[:peeled])
                        if peeled > 0 else cur
                    )
                    for idx_a in range(peeled, nargs):
                        if not isinstance(type, ForAll):
                            if declared:
                                raise InvalidConstructorResult(
                                    self.env.declarations, ctor_decl_type,
                                )
                            raise self.fail(
                                "%s has fewer binders than parameters"
                                % ctor_name.str(),
                            )
                        type = _instantiate_dag(type.body, member.args[idx_a])
                occ_gen = self._occ_gen
                if declared:
                    self.check_uniform_occurrences(
                        type, ctor_decl_type,
                        None if occ_gen > 0 else expr_id_dict(),
                    )
                self.find_nested(
                    type,
                    None if occ_gen > 0 else expr_id_dict(),
                )
                member.ctors.append(
                    _Ctor(ctor_decl, ctor_decl_type, member.levels, type),
                )
            qhead += 1

    def _mark_seen(self, expr, bit, seen):
        if seen is None:
            gen = self._occ_gen
            c = expr._cache
            if (c >> 32) == gen:
                if (c & bit) != 0:
                    return True
                expr._cache = c | bit
            else:
                expr._cache = (gen << 32) | bit
            return False
        if expr in seen:
            return True
        seen[expr] = True
        return False

    def check_uniform_occurrences(self, expr, ctor_type, seen):
        """
        Every occurrence of a type being declared must be applied to
        the block's universe levels and parameters.
        """
        if self._mark_seen(expr, _UNIFORM_SEEN, seen):
            return
        if isinstance(expr, App) or isinstance(expr, Const):
            head, args = _args_of(expr)
            if isinstance(head, Const) and self.is_declared_name(head.name):
                ok = (
                    len(args) >= self.num_params
                    and _levels_eq(head.levels, self.levels)
                )
                if ok:
                    for i in range(self.num_params):
                        if args[i] is not self.params[i]:
                            ok = False
                            break
                if not ok:
                    raise InvalidConstructorResult(
                        self.env.declarations, ctor_type,
                    )
                for i in range(self.num_params, len(args)):
                    self.check_uniform_occurrences(args[i], ctor_type, seen)
                return
            if not isinstance(head, Const):
                self.check_uniform_occurrences(head, ctor_type, seen)
            for each in args:
                self.check_uniform_occurrences(each, ctor_type, seen)
        elif isinstance(expr, FunBase):
            self.check_uniform_occurrences(expr.type, ctor_type, seen)
            self.check_uniform_occurrences(expr.body, ctor_type, seen)
        elif isinstance(expr, Let):
            self.check_uniform_occurrences(expr.type, ctor_type, seen)
            self.check_uniform_occurrences(expr.value, ctor_type, seen)
            self.check_uniform_occurrences(expr.body, ctor_type, seen)
        elif isinstance(expr, Proj):
            self.check_uniform_occurrences(expr.struct_expr, ctor_type, seen)

    def find_nested(self, expr, seen):
        """Add a member for each container the block occurs nested in."""
        if self._mark_seen(expr, _NESTED_SEEN, seen):
            return
        if isinstance(expr, App):
            if self.add_if_nested(expr):
                return
            self.find_nested(expr.fn, seen)
            self.find_nested(expr.arg, seen)
        elif isinstance(expr, FunBase):
            self.find_nested(expr.type, seen)
            self.find_nested(expr.body, seen)
        elif isinstance(expr, Let):
            self.find_nested(expr.type, seen)
            self.find_nested(expr.value, seen)
            self.find_nested(expr.body, seen)
        elif isinstance(expr, Proj):
            self.find_nested(expr.struct_expr, seen)

    def add_if_nested(self, expr):
        head, args = _args_of(expr)
        if not isinstance(head, Const):
            return False
        if self.is_declared_name(head.name):
            return False
        decl = find_decl(self.checker.declarations, head.name)
        if decl is None:
            return False
        if self.block_min_index >= 0 and decl.index >= self.block_min_index:
            return False
        kind = decl.kind
        if not isinstance(kind, Inductive):
            return False
        num_params = kind.num_params
        if num_params > len(args):
            return False
        nested = False
        loose = False
        for i in range(num_params):
            if args[i].loose_bvar_range() > 0:
                loose = True
            if self.has_occurrence(args[i]):
                nested = True
        if not nested:
            return False
        if loose:
            raise self.fail(
                "the parameters %s is nested at mention local variables"
                % head.name.str(),
            )
        container_args = _take(args, num_params)
        if self.find_member(head, container_args) >= 0:
            return True
        if len(head.levels) != len(decl.levels):
            raise self.fail(
                "%s occurs at the wrong number of universe levels"
                % head.name.str(),
            )
        declarations = self.checker.declarations
        for name in kind.all:
            sibling = get_decl(declarations, name)
            if not isinstance(sibling.kind, Inductive):
                raise self.fail("%s is not an inductive type" % name.str())
            if len(sibling.levels) != len(head.levels):
                raise self.fail(
                    "%s occurs at the wrong number of universe levels"
                    % name.str(),
                )
            index = len(self.members) - self.num_declared + 1
            rec_name = self.first.name.child("rec_%d" % index)
            self.members.append(
                _Member(
                    sibling, _decl_type(sibling, self.env.dag),
                    head.levels, container_args, rec_name,
                ),
            )
        return True

    def _member_matches(self, member, head, args, num_args):
        if not member.name.syntactic_eq(head.name):
            return False
        if not _levels_eq(member.levels, head.levels):
            return False
        if len(member.args) != num_args:
            return False
        for j in range(num_args):
            if not alpha_eq(member.args[j], args[j]):
                return False
        return True

    def find_member(self, head, args):
        """The index of the member which is ``head`` applied to ``args``."""
        n = len(args)
        for i in range(len(self.members)):
            if self._member_matches(self.members[i], head, args, n):
                return i
        return -1

    def valid_app(self, expr):
        """
        The index of the member ``expr`` is a full application of, its
        indices free of the types being declared, or -1.
        """
        head, args = _args_of(expr)
        if not isinstance(head, Const):
            return -1
        for i in range(len(self.members)):
            member = self.members[i]
            num_args = len(member.args)
            if len(args) != num_args + len(member.indices):
                continue
            if not self._member_matches(member, head, args, num_args):
                continue
            for j in range(num_args, len(args)):
                if self.has_occurrence(args[j]):
                    return -1
            return i
        return -1

    # -- the types ----------------------------------------------------

    def check_types(self):
        for i in range(len(self.members)):
            member = self.members[i]
            type = member.decl_type
            if i >= self.num_declared:
                type = type.subst_levels(
                    _level_substs(member.decl.levels, member.levels),
                )
            cur = type
            pending = []
            for arg in member.args:
                if not isinstance(cur, ForAll):
                    if pending:
                        cur = _instantiate_multi_dag(cur, pending)
                        del pending[:]
                    cur = self.checker.whnf_expr(cur)
                if not isinstance(cur, ForAll):
                    raise self.fail(
                        "%s has fewer binders than parameters"
                        % member.name.str(),
                    )
                if 0 < i < self.num_declared:
                    assert isinstance(arg, FVar)
                    dom = (
                        _instantiate_multi_dag(cur.type, pending)
                        if pending else cur.type
                    )
                    if not self.checker.def_eq_expr(
                        _consume_type_annotations(
                            dom, self.checker.declarations, self.first,
                            self.env.dag,
                        ),
                        arg.binder.type,
                    ):
                        raise self.fail(
                            "the types of the block differ in parameter types",
                        )
                pending.append(arg)
                cur = cur.body
            type = _instantiate_multi_dag(cur, pending) if pending else cur
            type = self.checker.whnf_expr(type)
            while isinstance(type, ForAll):
                index = _local_for(
                    type.get_binder(), self.checker.declarations, self.first,
                    self.env.dag,
                )
                member.indices.append(index)
                type = self.checker.whnf_expr(_instantiate_dag(type.body, index))
            if not isinstance(type, Sort):
                raise self.fail(
                    "%s is not a family of types" % member.name.str(),
                )
            if len(member.indices) != member.kind.num_indices:
                raise self.fail(
                    "%s has %d indices, not %d" % (
                        member.name.str(),
                        len(member.indices),
                        member.kind.num_indices,
                    ),
                )
            if i == 0:
                self.result_level = type.level
            elif not type.level.eq(self.result_level):
                raise self.fail(
                    "the types of the block live in different universes",
                )
        actual_nested = len(self.members) - self.num_declared
        for i in range(self.num_declared):
            if self.members[i].kind.num_nested != actual_nested:
                raise self.fail(
                    "the block has %d nested occurrences, not %d" % (
                        actual_nested,
                        self.members[i].kind.num_nested,
                    ),
                )

    # -- the constructors ---------------------------------------------

    def check_constructors(self):
        checker = self.checker
        recursive = False
        for i in range(len(self.members)):
            member = self.members[i]
            declared = i < self.num_declared
            for ctor in member.ctors:
                ctor_kind = ctor.decl.kind
                assert isinstance(ctor_kind, Constructor)
                orig = ctor.decl_type
                if declared:
                    for _ in range(len(member.args)):
                        assert isinstance(orig, ForAll)
                        orig = orig.body
                cur = ctor.type
                fields = ctor.fields
                number = 0
                while isinstance(cur, ForAll):
                    number += 1
                    field_type = (
                        _instantiate_multi_dag(cur.type, fields)
                        if fields else cur.type
                    )
                    orig_field_type = field_type
                    if declared and isinstance(orig, ForAll):
                        orig_field_type = orig.type
                        orig = orig.body
                    binder = cur.get_binder()
                    if field_type is not binder.type:
                        binder = binder.with_type(field_type)
                    field = _local_for(
                        binder, self.checker.declarations, self.first,
                        self.env.dag,
                    )
                    fields.append(field)
                    if self.has_occurrence(field_type):
                        recursive = True
                        self.check_field(
                            ctor, field, field_type, orig_field_type,
                            number, declared,
                        )
                    cur = cur.body
                type = _instantiate_multi_dag(cur, fields) if fields else cur
                if declared and len(ctor.fields) != ctor_kind.num_fields:
                    raise ConstructorFieldCountMismatch(
                        self.env.declarations, ctor.decl_type,
                        declared=ctor_kind.num_fields,
                        actual=len(ctor.fields),
                    )
                if self.valid_app(type) != i:
                    if declared:
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor.decl_type,
                        )
                    raise self.fail(
                        "%s does not construct %s"
                        % (ctor.name.str(), member.name.str()),
                    )
                if declared:
                    prev_block = checker.stage_block
                    prev_levels = checker.allowed_levels
                    prev_stage = self.stage
                    self.stage = STAGE_IND_ONLY
                    checker.stage_block = self
                    checker.allowed_levels = self.level_names
                    try:
                        if ctor.decl.type is None and ctor.decl.type_id >= 0 and self.env.dag is not None:
                            err = checker.ensure_sort_dag(self.env.dag, ctor.decl.type_id)
                        else:
                            err = checker.ensure_sort_expr(ctor.decl_type)
                        if err is not None:
                            raise err
                        if not self.result_level.eq(LEVEL_ZERO):
                            for field in ctor.fields:
                                assert isinstance(field, FVar)
                                f_sort = checker.infer_sort_expr(field.binder.type)
                                if f_sort is None:
                                    raise self.fail(
                                        "a field of %s is not a type"
                                        % ctor.name.str(),
                                    )
                                if not f_sort.level.leq(self.result_level):
                                    raise UniverseTooHigh(
                                        self.env.declarations, ctor.decl_type,
                                        field.binder.type,
                                        field_level=f_sort.level,
                                        inductive_level=self.result_level,
                                    )
                    finally:
                        self.stage = prev_stage
                        checker.allowed_levels = prev_levels
                        checker.stage_block = prev_block
                _, args = _args_of(type)
                ctor.result_indices = _drop(args, len(member.args))
        for i in range(self.num_declared):
            if self.members[i].kind.is_recursive != recursive:
                raise self.fail(
                    "%s is wrong about whether it is recursive"
                    % self.members[i].name.str(),
                )

    def check_field(self, ctor, field, type, orig_field_type, number, declared):
        """
        A field mentioning the block must mention it strictly
        positively; a field which ends in a member is a recursive one.
        """
        checker = self.checker
        xs = []
        type = checker.whnf_expr(type)
        while self.has_occurrence(type):
            if isinstance(type, ForAll):
                if self.has_occurrence(type.type) and not self.unsafe:
                    if declared:
                        raise NonPositiveOccurrence(
                            self.env.declarations, orig_field_type,
                            field_number=number,
                        )
                    raise self.fail(
                        "field #%d of %s has a non-positive occurrence of "
                        "the types being declared" % (number, ctor.name.str()),
                    )
                x = _local_for(
                    type.get_binder(), self.checker.declarations, self.first,
                    self.env.dag,
                )
                xs.append(x)
                type = checker.whnf_expr(_instantiate_dag(type.body, x))
                continue
            index = self.valid_app(type)
            if index < 0:
                if self.unsafe:
                    return
                if declared:
                    head, _ = _args_of(type)
                    if (
                        isinstance(head, Const)
                        and self.is_declared_name(head.name)
                    ):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor.decl_type,
                        )
                    raise NonPositiveOccurrence(
                        self.env.declarations, orig_field_type,
                        field_number=number,
                    )
                raise self.fail(
                    "field #%d of %s has an invalid occurrence of the "
                    "types being declared" % (number, ctor.name.str()),
                )
            _, args = _args_of(type)
            ctor.rec_fields.append(field)
            ctor.rec_xs.append(xs)
            ctor.rec_member.append(index)
            ctor.rec_indices.append(
                _drop(args, len(self.members[index].args)),
            )
            return

    # -- the universe eliminated into ---------------------------------
