"""
Inductive block validation (`_Block`): member collection, positivity /
uniform-parameter checking, nested inductive discovery, and constructor checks,
operating directly on `ExprId` handles in `checker.arena`.
"""

from rpython.rlib.objectmodel import import_from_mixin

from rpylean._env._lookup import _decl_visible, find_decl, get_decl
from rpylean._kernel._ll import (
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    _s32,
    is_leaf,
    leaf_index,
)
from rpylean._kernel._recursor_gen import (
    _Ctor,
    _Member,
    _RecursorGenMixin,
    _args_of_id,
    _decl_type,
    _decl_type_id,
    _drop,
    _inst_multi_id,
    _levels_eq,
    _local_id,
    _local_type_id,
    _names_eq,
    _take,
)
from rpylean._objects._dag import (
    DAG_BVAR,
    DAG_LAM,
    DAG_TAG_MASK,
)
from rpylean.exceptions import (
    ConstructorFieldCountMismatch,
    InvalidConstructorResult,
    InvalidInductive,
    NonPositiveOccurrence,
    UniverseTooHigh,
)
from rpylean.objects import (
    Const,
    Constructor,
    Definition,
    ForAll,
    Inductive,
    LEVEL_ZERO,
    Name,
    name_dict,
)


def _ctor_field_type_expr(ctor_decl, num_params, field_number, dag):
    """Extract the exact sub-`Expr` for constructor field ``field_number``
    (1-based) from ``ctor_decl``'s type (cold error diagnostic path only)."""
    cur = _decl_type(ctor_decl, dag)
    skip = num_params + field_number - 1
    while skip > 0 and isinstance(cur, ForAll):
        cur = cur.body
        skip -= 1
    if isinstance(cur, ForAll):
        return cur.type
    return cur


#: How much of an inductive block is already in scope during a check.
STAGE_ALL = 0
STAGE_PRE_BLOCK = 1
STAGE_IND_ONLY = 2

_BLK_OK = 0
_BLK_MISSING = 1
_BLK_NOT_IND = 2
_BLK_SAFETY = 3
_BLK_MISMATCH = 4
_BLK_GROUP = 5


def _validate_block_decl(decls, name, viewer, all_names, check_safety,
                         group_from_target, raise_unknown=False):
    """Look up inductive block declaration ``name`` in ``decls`` and verify
    visibility, `Inductive` kind, safety, block list, and declaration group."""
    target = get_decl(decls, name) if raise_unknown else find_decl(decls, name)
    if target is None or not _decl_visible(viewer, target):
        return None, _BLK_MISSING
    kind = target.kind
    if not isinstance(kind, Inductive):
        return None, _BLK_NOT_IND
    if check_safety and viewer is not None and viewer.safety != target.safety:
        return None, _BLK_SAFETY
    if not _names_eq(kind.all, all_names):
        return None, _BLK_MISMATCH
    if viewer is not None:
        ref_group = target.group if group_from_target else viewer.group
        other_group = viewer.group if group_from_target else target.group
        if ref_group >= 0 and other_group != ref_group:
            return None, _BLK_GROUP
    return target, _BLK_OK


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
    if dk.value_id < 0 or dag is None:
        return False
    nodes = dag.nodes
    v = dk.value_id
    if (_s32(nodes[v * 3]) & DAG_TAG_MASK) != DAG_LAM:
        return False
    b1 = _s32(nodes[v * 3 + 2])
    if arity == 1:
        return (
            (_s32(nodes[b1 * 3]) & DAG_TAG_MASK) == DAG_BVAR
            and _s32(nodes[b1 * 3 + 1]) == 0
        )
    if (_s32(nodes[b1 * 3]) & DAG_TAG_MASK) != DAG_LAM:
        return False
    b2 = _s32(nodes[b1 * 3 + 2])
    return (
        (_s32(nodes[b2 * 3]) & DAG_TAG_MASK) == DAG_BVAR
        and _s32(nodes[b2 * 3 + 1]) == 1
    )


def _consume_type_annotations_id(arena, h, declarations, current, dag=None):
    """``h`` without any verified `optParam`, `autoParam`, `outParam`,
    or `semiOutParam` identity wrapper at its head."""
    while not is_leaf(h):
        hk = arena.kind(h)
        if hk == KIND_APPS:
            if arena.info(h) != 2:
                return h
            head = arena.field_a(h)
            if is_leaf(head):
                he = arena.leaves[leaf_index(head)]
                if (isinstance(he, Const)
                        and (he.name.syntactic_eq(_OPT_PARAM)
                             or he.name.syntactic_eq(_AUTO_PARAM))
                        and _is_verified_type_annotation(
                            he, 2, declarations, current, dag,
                        )):
                    h = _s32(arena.app_args[arena.field_b(h) + 1])
                    continue
            return h
        if hk != KIND_APP:
            return h
        fn = arena.field_a(h)
        if is_leaf(fn):
            fe = arena.leaves[leaf_index(fn)]
            if (isinstance(fe, Const)
                    and (fe.name.syntactic_eq(_OUT_PARAM)
                         or fe.name.syntactic_eq(_SEMI_OUT_PARAM))
                    and _is_verified_type_annotation(
                        fe, 1, declarations, current, dag,
                    )):
                h = arena.field_b(h)
                continue
        return h
    return h


def _local_for_id(checker, domain_h, declarations, current, dag=None):
    """A free variable `ExprId` standing for a binder of type ``domain_h``."""
    stripped = _consume_type_annotations_id(
        checker.arena, domain_h, declarations, current, dag,
    )
    return _local_id(checker, stripped)


_OCC_KNOWN = 1
_OCC_TRUE = 2
_UNIFORM_SEEN = 4
_NESTED_SEEN = 8


class _Block(object):
    import_from_mixin(_RecursorGenMixin)
    _attrs_ = [
        'checker', 'env', 'first', 'first_kind', 'num_params', 'unsafe',
        'level_names', 'levels', 'params', 'members', 'num_declared',
        'result_level', 'elim_name', 'elim_level', '_occ_bits',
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
        self._occ_bits = {}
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

    def has_occurrence(self, h):
        """Whether ``h`` mentions a type being declared."""
        occ = self._occ_bits
        bits = occ.get(h, 0)
        if (bits & _OCC_KNOWN) != 0:
            return (bits & _OCC_TRUE) != 0
        arena = self.checker.arena
        found = False
        if is_leaf(h):
            e = arena.leaves[leaf_index(h)]
            if isinstance(e, Const):
                found = self.is_declared_name(e.name)
        else:
            k = arena.kind(h)
            if k == KIND_APPS:
                found = self.has_occurrence(arena.field_a(h))
                if not found:
                    off = arena.field_b(h)
                    n = arena.info(h)
                    i = 0
                    while i < n:
                        if self.has_occurrence(_s32(arena.app_args[off + i])):
                            found = True
                            break
                        i += 1
            elif k == KIND_APP or k == KIND_LAMBDA or k == KIND_FORALL:
                found = (
                    self.has_occurrence(arena.field_a(h))
                    or self.has_occurrence(arena.field_b(h))
                )
            elif k == KIND_LET:
                pair = arena.field_b(h)
                found = (
                    self.has_occurrence(arena.field_a(h))
                    or self.has_occurrence(arena.field_a(pair))
                    or self.has_occurrence(arena.field_b(pair))
                )
            elif k == KIND_PROJ:
                found = self.has_occurrence(arena.field_a(h))
        occ[h] = occ.get(h, 0) | _OCC_KNOWN | (_OCC_TRUE if found else 0)
        return found

    def _mark_seen(self, h, bit):
        occ = self._occ_bits
        bits = occ.get(h, 0)
        if (bits & bit) != 0:
            return True
        occ[h] = bits | bit
        return False

    def collect_members(self):
        checker = self.checker
        arena = checker.arena
        declarations = checker.declarations
        all = self.first_kind.all
        if not all or not all[0].syntactic_eq(self.first.name):
            raise self.fail("the block does not begin with its first type")
        seen_all = name_dict()
        for name in all:
            if name in seen_all:
                raise self.fail("%s appears more than once in its block" % name.str())
            seen_all[name] = True
            decl, err_code = _validate_block_decl(
                declarations, name, self.first, all, True, False,
                raise_unknown=True,
            )
            if err_code != _BLK_OK:
                if err_code == _BLK_MISSING:
                    raise self.fail("%s is not declared" % name.str())
                if err_code == _BLK_NOT_IND:
                    raise self.fail("%s is not an inductive type" % name.str())
                if err_code == _BLK_SAFETY:
                    raise self.fail("the types of the block differ in safety")
                if err_code == _BLK_MISMATCH:
                    raise self.fail("the types of the block disagree on it")
                raise self.fail("%s does not belong to its block" % name.str())
            assert decl is not None
            kind = decl.kind
            assert isinstance(kind, Inductive)
            if kind.num_params != self.num_params:
                raise self.fail(
                    "the types of the block differ in their number of "
                    "parameters",
                )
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
                    decl, _decl_type_id(checker, decl),
                    self.levels, [], name.child("rec"),
                ),
            )
        self.num_declared = len(self.members)

        prev_block = checker.stage_block
        prev_levels = checker.allowed_levels
        prev_stage = self.stage
        self.stage = STAGE_PRE_BLOCK
        checker.stage_block = self
        checker.allowed_levels = self.level_names
        try:
            for i in range(self.num_declared):
                member_decl = self.members[i].decl
                decl_type_h = self.members[i].decl_type_h
                if self.first.group < 0 and self.has_occurrence(decl_type_h):
                    raise self.fail(
                        "the type of an inductive may not mention the "
                        "types being declared",
                    )
                err = checker.ensure_sort_decl(member_decl)
                if err is not None:
                    raise err
        finally:
            self.stage = prev_stage
            checker.allowed_levels = prev_levels
            checker.stage_block = prev_block

        cur = self.members[0].decl_type_h
        pending = []
        for _ in range(self.num_params):
            if is_leaf(cur) or arena.kind(cur) != KIND_FORALL:
                if pending:
                    cur = _inst_multi_id(arena, cur, pending)
                    del pending[:]
                cur = checker.whnf(cur)
            if is_leaf(cur) or arena.kind(cur) != KIND_FORALL:
                raise self.fail("the type has fewer binders than parameters")
            btype_h = arena.field_a(cur)
            if pending:
                btype_h = _inst_multi_id(arena, btype_h, pending)
            param = _local_for_id(
                checker, btype_h, declarations, self.first, self.env.dag,
            )
            self.params.append(param)
            pending.append(param)
            cur = arena.field_b(cur)
        for i in range(self.num_declared):
            self.members[i].args = self.params

        qhead = 0
        while qhead < len(self.members):
            member = self.members[qhead]
            declared = qhead < self.num_declared
            seen_ctors = name_dict()
            for ctor_idx, ctor_name in enumerate(member.kind.ctor_names):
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
                            self.env.declarations,
                            _decl_type(ctor_decl, self.env.dag),
                        )
                    if ctor_kind.num_params != self.num_params:
                        raise InvalidConstructorResult(
                            self.env.declarations,
                            _decl_type(ctor_decl, self.env.dag),
                        )
                    if ctor_kind.cidx != ctor_idx:
                        raise self.fail(
                            "%s has constructor index %d, expected %d"
                            % (ctor_name.str(), ctor_kind.cidx, ctor_idx),
                        )
                    if not _names_eq(ctor_decl.levels, self.level_names):
                        raise InvalidConstructorResult(
                            self.env.declarations,
                            _decl_type(ctor_decl, self.env.dag),
                        )
                ctor_decl_type_h = _decl_type_id(
                    checker, ctor_decl, None if declared else member.levels,
                )
                nargs = len(member.args)
                cur = ctor_decl_type_h
                peeled = 0
                while peeled < nargs and not is_leaf(cur) and arena.kind(cur) == KIND_FORALL:
                    cur = arena.field_b(cur)
                    peeled += 1
                if peeled == nargs:
                    type_h = (
                        _inst_multi_id(arena, cur, member.args)
                        if nargs > 0 else cur
                    )
                else:
                    type_h = (
                        _inst_multi_id(arena, cur, member.args[:peeled])
                        if peeled > 0 else cur
                    )
                    for idx_a in range(peeled, nargs):
                        if is_leaf(type_h) or arena.kind(type_h) != KIND_FORALL:
                            if declared:
                                raise InvalidConstructorResult(
                                    self.env.declarations,
                                    _decl_type(ctor_decl, self.env.dag),
                                )
                            raise self.fail(
                                "%s has fewer binders than parameters"
                                % ctor_name.str(),
                            )
                        type_h = arena.instantiate(
                            arena.field_b(type_h), member.args[idx_a],
                        )
                if declared:
                    self.check_uniform_occurrences(type_h, ctor_decl)
                self.find_nested(type_h)
                member.ctors.append(
                    _Ctor(ctor_decl, member.levels, type_h),
                )
            qhead += 1

    def check_uniform_occurrences(self, h, ctor_decl):
        """
        Every occurrence of a type being declared must be applied to
        the block's universe levels and parameters.
        """
        if self._mark_seen(h, _UNIFORM_SEEN):
            return
        arena = self.checker.arena
        if is_leaf(h):
            e = arena.leaves[leaf_index(h)]
            if isinstance(e, Const) and self.is_declared_name(e.name):
                if self.num_params > 0 or not _levels_eq(e.levels, self.levels):
                    raise InvalidConstructorResult(
                        self.env.declarations,
                        _decl_type(ctor_decl, self.env.dag),
                    )
            return
        k = arena.kind(h)
        if k == KIND_APP or k == KIND_APPS:
            head_h, args = _args_of_id(arena, h)
            if is_leaf(head_h):
                he = arena.leaves[leaf_index(head_h)]
                if isinstance(he, Const) and self.is_declared_name(he.name):
                    ok = (
                        len(args) >= self.num_params
                        and _levels_eq(he.levels, self.levels)
                    )
                    if ok:
                        for i in range(self.num_params):
                            if args[i] != self.params[i]:
                                ok = False
                                break
                    if not ok:
                        raise InvalidConstructorResult(
                            self.env.declarations,
                            _decl_type(ctor_decl, self.env.dag),
                        )
                    for i in range(self.num_params, len(args)):
                        self.check_uniform_occurrences(args[i], ctor_decl)
                    return
                if not isinstance(he, Const):
                    self.check_uniform_occurrences(head_h, ctor_decl)
            else:
                self.check_uniform_occurrences(head_h, ctor_decl)
            for each in args:
                self.check_uniform_occurrences(each, ctor_decl)
        elif k == KIND_LAMBDA or k == KIND_FORALL:
            self.check_uniform_occurrences(arena.field_a(h), ctor_decl)
            self.check_uniform_occurrences(arena.field_b(h), ctor_decl)
        elif k == KIND_LET:
            pair = arena.field_b(h)
            self.check_uniform_occurrences(arena.field_a(h), ctor_decl)
            self.check_uniform_occurrences(arena.field_a(pair), ctor_decl)
            self.check_uniform_occurrences(arena.field_b(pair), ctor_decl)
        elif k == KIND_PROJ:
            self.check_uniform_occurrences(arena.field_a(h), ctor_decl)

    def find_nested(self, h):
        """Add a member for each container the block occurs nested in."""
        if is_leaf(h) or self._mark_seen(h, _NESTED_SEEN):
            return
        arena = self.checker.arena
        k = arena.kind(h)
        if k == KIND_APP:
            if self.add_if_nested(h):
                return
            self.find_nested(arena.field_a(h))
            self.find_nested(arena.field_b(h))
        elif k == KIND_APPS:
            if self.add_if_nested(h):
                return
            self.find_nested(arena.field_a(h))
            off = arena.field_b(h)
            n = arena.info(h)
            i = 0
            while i < n:
                self.find_nested(_s32(arena.app_args[off + i]))
                i += 1
        elif k == KIND_LAMBDA or k == KIND_FORALL:
            self.find_nested(arena.field_a(h))
            self.find_nested(arena.field_b(h))
        elif k == KIND_LET:
            pair = arena.field_b(h)
            self.find_nested(arena.field_a(h))
            self.find_nested(arena.field_a(pair))
            self.find_nested(arena.field_b(pair))
        elif k == KIND_PROJ:
            self.find_nested(arena.field_a(h))

    def add_if_nested(self, h):
        checker = self.checker
        arena = checker.arena
        head_h, args = _args_of_id(arena, h)
        if not is_leaf(head_h):
            return False
        head = arena.leaves[leaf_index(head_h)]
        if not isinstance(head, Const):
            return False
        if self.is_declared_name(head.name):
            return False
        decl = find_decl(checker.declarations, head.name)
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
            if arena.loose_bvar_range(args[i]) > 0:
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
        declarations = checker.declarations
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
                    sibling, _decl_type_id(checker, sibling, head.levels),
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
            if member.args[j] != args[j]:
                return False
        return True

    def find_member(self, head, args):
        """The index of the member which is ``head`` applied to ``args``."""
        n = len(args)
        for i in range(len(self.members)):
            if self._member_matches(self.members[i], head, args, n):
                return i
        return -1

    def valid_app(self, h):
        """
        The index of the member ``h`` is a full application of, its
        indices free of the types being declared, or -1.
        """
        arena = self.checker.arena
        head_h, args = _args_of_id(arena, h)
        if not is_leaf(head_h):
            return -1
        head = arena.leaves[leaf_index(head_h)]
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
        checker = self.checker
        arena = checker.arena
        for i in range(len(self.members)):
            member = self.members[i]
            cur = member.decl_type_h
            pending = []
            for arg in member.args:
                if is_leaf(cur) or arena.kind(cur) != KIND_FORALL:
                    if pending:
                        cur = _inst_multi_id(arena, cur, pending)
                        del pending[:]
                    cur = checker.whnf(cur)
                if is_leaf(cur) or arena.kind(cur) != KIND_FORALL:
                    raise self.fail(
                        "%s has fewer binders than parameters"
                        % member.name.str(),
                    )
                if 0 < i < self.num_declared:
                    dom = (
                        _inst_multi_id(arena, arena.field_a(cur), pending)
                        if pending else arena.field_a(cur)
                    )
                    if not checker.def_eq(
                        _consume_type_annotations_id(
                            arena, dom, checker.declarations, self.first,
                            self.env.dag,
                        ),
                        _local_type_id(arena, arg),
                    ):
                        raise self.fail(
                            "the types of the block differ in parameter types",
                        )
                pending.append(arg)
                cur = arena.field_b(cur)
            type_h = _inst_multi_id(arena, cur, pending) if pending else cur
            type_h = checker.whnf(type_h)
            while not is_leaf(type_h) and arena.kind(type_h) == KIND_FORALL:
                index = _local_for_id(
                    checker, arena.field_a(type_h), checker.declarations,
                    self.first, self.env.dag,
                )
                member.indices.append(index)
                type_h = checker.whnf(
                    arena.instantiate(arena.field_b(type_h), index),
                )
            sort = arena.sort_leaf(type_h)
            if sort is None:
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
                self.result_level = sort.level
            elif not sort.level.eq(self.result_level):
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
        arena = checker.arena
        recursive = False
        for i in range(len(self.members)):
            member = self.members[i]
            declared = i < self.num_declared
            for ctor in member.ctors:
                ctor_kind = ctor.decl.kind
                assert isinstance(ctor_kind, Constructor)
                cur = ctor.type_h
                fields = ctor.fields
                number = 0
                while not is_leaf(cur) and arena.kind(cur) == KIND_FORALL:
                    number += 1
                    field_type_h = (
                        _inst_multi_id(arena, arena.field_a(cur), fields)
                        if fields else arena.field_a(cur)
                    )
                    field = _local_for_id(
                        checker, field_type_h, checker.declarations,
                        self.first, self.env.dag,
                    )
                    fields.append(field)
                    if self.has_occurrence(field_type_h):
                        recursive = True
                        self.check_field(
                            ctor, field, field_type_h, number, declared,
                        )
                    cur = arena.field_b(cur)
                type_h = _inst_multi_id(arena, cur, fields) if fields else cur
                if declared and len(ctor.fields) != ctor_kind.num_fields:
                    raise ConstructorFieldCountMismatch(
                        self.env.declarations,
                        _decl_type(ctor.decl, self.env.dag),
                        declared=ctor_kind.num_fields,
                        actual=len(ctor.fields),
                    )
                if self.valid_app(type_h) != i:
                    if declared:
                        raise InvalidConstructorResult(
                            self.env.declarations,
                            _decl_type(ctor.decl, self.env.dag),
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
                        err = checker.ensure_sort_decl(ctor.decl)
                        if err is not None:
                            raise err
                        if not self.result_level.eq(LEVEL_ZERO):
                            for field in ctor.fields:
                                fty_h = _local_type_id(arena, field)
                                f_sort = checker.infer_sort(fty_h)
                                if f_sort is None:
                                    raise self.fail(
                                        "a field of %s is not a type"
                                        % ctor.name.str(),
                                    )
                                if not f_sort.level.leq(self.result_level):
                                    raise UniverseTooHigh(
                                        self.env.declarations,
                                        _decl_type(ctor.decl, self.env.dag),
                                        arena.export_expr(fty_h),
                                        field_level=f_sort.level,
                                        inductive_level=self.result_level,
                                    )
                    finally:
                        self.stage = prev_stage
                        checker.allowed_levels = prev_levels
                        checker.stage_block = prev_block
                _, args = _args_of_id(arena, type_h)
                ctor.result_indices = _drop(args, len(member.args))
        for i in range(self.num_declared):
            if self.members[i].kind.is_recursive != recursive:
                raise self.fail(
                    "%s is wrong about whether it is recursive"
                    % self.members[i].name.str(),
                )

    def check_field(self, ctor, field, type_h, number, declared):
        """
        A field mentioning the block must mention it strictly
        positively; a field which ends in a member is a recursive one.
        """
        checker = self.checker
        arena = checker.arena
        xs = []
        type_h = checker.whnf(type_h)
        while self.has_occurrence(type_h):
            if not is_leaf(type_h) and arena.kind(type_h) == KIND_FORALL:
                dom_h = arena.field_a(type_h)
                if self.has_occurrence(dom_h) and not self.unsafe:
                    if declared:
                        raise NonPositiveOccurrence(
                            self.env.declarations,
                            _ctor_field_type_expr(
                                ctor.decl, self.num_params, number, self.env.dag,
                            ),
                            field_number=number,
                        )
                    raise self.fail(
                        "field #%d of %s has a non-positive occurrence of "
                        "the types being declared" % (number, ctor.name.str()),
                    )
                x = _local_for_id(
                    checker, dom_h, checker.declarations, self.first,
                    self.env.dag,
                )
                xs.append(x)
                type_h = checker.whnf(
                    arena.instantiate(arena.field_b(type_h), x),
                )
                continue
            index = self.valid_app(type_h)
            if index < 0:
                if self.unsafe:
                    return
                if declared:
                    head_h, _ = _args_of_id(arena, type_h)
                    if is_leaf(head_h):
                        head = arena.leaves[leaf_index(head_h)]
                        if (isinstance(head, Const)
                                and self.is_declared_name(head.name)):
                            raise InvalidConstructorResult(
                                self.env.declarations,
                                _decl_type(ctor.decl, self.env.dag),
                            )
                    raise NonPositiveOccurrence(
                        self.env.declarations,
                        _ctor_field_type_expr(
                            ctor.decl, self.num_params, number, self.env.dag,
                        ),
                        field_number=number,
                    )
                raise self.fail(
                    "field #%d of %s has an invalid occurrence of the "
                    "types being declared" % (number, ctor.name.str()),
                )
            _, args = _args_of_id(arena, type_h)
            ctor.rec_fields.append(field)
            ctor.rec_xs.append(xs)
            ctor.rec_member.append(index)
            ctor.rec_indices.append(
                _drop(args, len(self.members[index].args)),
            )
            return
