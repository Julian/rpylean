"""
Inductive block checking and kernel recursor generation facade.

Entry points (`generate`, `recursors_of`, `check_inductive`,
`check_constructor`, `check_recursor`) over:
- `_recursor_gen`: shared DAG/alpha-eq helpers, `_Member`, `_Ctor`,
  `RecursorSpec`, and `_RecursorGenMixin`
- `_inductive_block`: `_Block` validation and nested inductive discovery
"""

from rpylean._kernel._inductive_block import (  # noqa: F401
    STAGE_ALL,
    STAGE_IND_ONLY,
    STAGE_PRE_BLOCK,
    _Block,
)
from rpylean._env._lookup import _decl_visible, find_decl, get_decl
from rpylean._kernel._recursor_gen import (  # noqa: F401
    RecursorSpec,
    _decl_type,
    _names_eq,
)
from rpylean.exceptions import (
    InvalidConstructorResult,
    InvalidInductive,
    InvalidRecursorRule,
    UnknownDeclaration,
)
from rpylean.objects import (
    Inductive,
    Recursor,
)


def generate(first, checker):
    """
    The recursors of the block whose first type is the declaration
    ``first``, or a `InvalidInductive` raised if it can have none.
    """
    block = _Block(first, checker)
    block.collect_members()
    block.check_types()
    block.check_constructors()
    block.init_elim_level()
    return block.recursors()


def recursors_of(first, checker):
    """`generate`, remembering the last block checked in ``checker.env``."""
    env = checker.env
    specs = env.cached_recursors(first)
    if specs is None:
        specs = generate(first, checker)
        env.cache_recursors(first, specs)
    return specs


def check_inductive(kind, type, checker):
    """Type-check an `Inductive` declaration kind."""
    decls = checker.declarations
    if checker.decl is not None and not kind.name.syntactic_eq(checker.decl.name):
        return InvalidInductive(
            decls,
            "%s does not match its declaration name" % kind.name.str(),
        )
    if not kind.all:
        return InvalidInductive(decls, "inductive block is empty")
    in_block = False
    for name in kind.all:
        if name.syntactic_eq(kind.name):
            in_block = True
            break
    if not in_block:
        return InvalidInductive(
            decls,
            "%s is not listed in its own block" % kind.name.str(),
        )
    first = find_decl(decls, kind.all[0])
    if first is None or not _decl_visible(checker.decl, first):
        return InvalidInductive(
            decls,
            "%s is not declared" % kind.all[0].str(),
        )
    first_kind = first.kind
    if not isinstance(first_kind, Inductive):
        return InvalidInductive(
            decls,
            "%s is not an inductive type" % kind.all[0].str(),
        )
    if not _names_eq(first_kind.all, kind.all):
        return InvalidInductive(
            decls,
            "%s disagrees with its block" % kind.name.str(),
        )
    if checker.decl is not None and checker.decl.safety != first.safety:
        return InvalidInductive(
            decls,
            "%s differs in safety from its block" % kind.name.str(),
        )
    if (checker.decl is not None
            and first.group >= 0
            and checker.decl.group != first.group):
        return InvalidInductive(
            decls,
            "%s does not belong to %s's block"
            % (kind.name.str(), kind.all[0].str()),
        )
    recursors_of(first, checker)
    return None


def check_constructor(kind, type, checker):
    """Type-check a `Constructor` declaration kind."""
    decls = checker.declarations
    ind_decl = find_decl(decls, kind.induct)
    if ind_decl is None or not _decl_visible(checker.decl, ind_decl):
        return InvalidConstructorResult(
            decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
        )
    ind_kind = ind_decl.kind
    if not isinstance(ind_kind, Inductive):
        return InvalidConstructorResult(
            decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
        )
    if not ind_kind.all:
        return InvalidInductive(decls, "inductive block is empty")
    first = find_decl(decls, ind_kind.all[0])
    if first is None or not _decl_visible(checker.decl, first):
        return InvalidConstructorResult(
            decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
        )
    first_kind = first.kind
    if not isinstance(first_kind, Inductive) or not _names_eq(first_kind.all, ind_kind.all):
        return InvalidConstructorResult(
            decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
        )
    if (checker.decl is not None
            and first.group >= 0
            and checker.decl.group != first.group):
        return InvalidConstructorResult(
            decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
        )
    for i in range(len(ind_kind.ctor_names)):
        if ind_kind.ctor_names[i].syntactic_eq(checker.decl.name):
            if kind.cidx != i:
                return InvalidInductive(
                    decls,
                    "%s has constructor index %d, expected %d"
                    % (checker.decl.name.str(), kind.cidx, i),
                )
            return None
    return InvalidConstructorResult(
        decls, type if type is not None else _decl_type(checker.decl, checker.env.dag),
    )


def check_recursor(kind, type, checker):
    """Type-check a `Recursor` declaration kind."""
    decls = checker.declarations
    if not kind.all:
        return InvalidRecursorRule(
            decls, "recursor targets no inductive types",
        )
    try:
        first = get_decl(decls, kind.all[0])
    except UnknownDeclaration:
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not declared"
            % kind.all[0].str(),
        )
    if not _decl_visible(checker.decl, first):
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not declared"
            % kind.all[0].str(),
        )
    first_kind = first.kind
    if not isinstance(first_kind, Inductive):
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not an inductive"
            % kind.all[0].str(),
        )
    if checker.decl.safety != first.safety:
        return InvalidRecursorRule(
            decls, "recursor and inductive differ in safety",
        )
    if not _names_eq(first_kind.all, kind.all):
        return InvalidRecursorRule(
            decls, "recursor and inductive disagree on their block",
        )
    if first.group >= 0 and checker.decl.group != first.group:
        return InvalidRecursorRule(
            decls,
            "recursor %s is not in %s's inductive block"
            % (checker.decl.name.str(), kind.all[0].str()),
        )

    specs = recursors_of(first, checker)
    spec = None
    for each in specs:
        if each.name.syntactic_eq(checker.decl.name):
            spec = each
            break
    if spec is None:
        return InvalidRecursorRule(
            decls,
            "recursor %s is not a name the kernel generates for %s"
            % (checker.decl.name.str(), kind.all[0].str()),
        )
    # Nested inductives generate auxiliary recursors (`T.rec_1`, ...) that
    # `T.rec`'s rules reference directly. Require every generated nested
    # recursor to be declared as a matching Recursor in the same block so a
    # later declaration cannot hijack `T.rec_1`.
    num_declared = len(first_kind.all)
    if len(specs) > num_declared:
        for i in range(num_declared, len(specs)):
            aux_name = specs[i].name
            aux = find_decl(decls, aux_name)
            if aux is None or not _decl_visible(checker.decl, aux):
                return InvalidRecursorRule(
                    decls,
                    "nested recursor %s is missing or invalid for %s"
                    % (aux_name.str(), kind.all[0].str()),
                )
            aux_kind = aux.kind
            if (not isinstance(aux_kind, Recursor)
                    or aux.safety != first.safety
                    or not _names_eq(aux_kind.all, first_kind.all)
                    or (first.group >= 0 and aux.group != first.group)):
                return InvalidRecursorRule(
                    decls,
                    "nested recursor %s is missing or invalid for %s"
                    % (aux_name.str(), kind.all[0].str()),
                )

    levels = checker.decl.levels
    expected_type = spec.type
    substs = None
    offset = 0
    if spec.elim_name is not None:
        offset = 1
        if len(levels) != len(first.levels) + 1:
            return InvalidRecursorRule(
                decls,
                "recursor does not take a universe to eliminate into",
            )
        elim = levels[0]
        for each in first.levels:
            if each.syntactic_eq(elim):
                return InvalidRecursorRule(
                    decls, "recursor repeats a universe parameter",
                )
        if not elim.syntactic_eq(spec.elim_name):
            substs = {spec.elim_name: elim.as_level_param()}
            expected_type = expected_type.subst_levels(substs)
    elif len(levels) != len(first.levels):
        return InvalidRecursorRule(
            decls, "recursor may only eliminate into Prop",
        )
    for i in range(len(first.levels)):
        if not levels[i + offset].syntactic_eq(first.levels[i]):
            return InvalidRecursorRule(
                decls,
                "recursor and inductive differ in universe parameters",
            )

    if (
        kind.num_params != spec.num_params
        or kind.num_indices != spec.num_indices
        or kind.num_motives != spec.num_motives
        or kind.num_minors != spec.num_minors
    ):
        return InvalidRecursorRule(
            decls,
            "recursor should have %d param(s), %d index(es), "
            "%d motive(s) and %d minor(s)" % (
                spec.num_params, spec.num_indices,
                spec.num_motives, spec.num_minors,
            ),
        )
    if kind.k != spec.k:
        return InvalidRecursorRule(
            decls, "recursor is wrong about supporting K-like reduction",
        )
    arena = checker.arena
    dag = checker.env.dag
    if type is not None:
        type_h = arena.import_expr(type)
    else:
        assert dag is not None and checker.decl.type_id >= 0
        type_h = arena.import_dag(dag, checker.decl.type_id)
    expected_h = arena.import_expr(expected_type)
    if type_h != expected_h:
        if checker.infer_sort(type_h) is None or not checker.def_eq(
            type_h, expected_h,
        ):
            return InvalidRecursorRule(
                decls,
                "recursor type is not the one its inductive gives rise to",
            )
    if len(kind.rules) != len(spec.rules):
        return InvalidRecursorRule(
            decls,
            "recursor has %d rule(s) but should have %d"
            % (len(kind.rules), len(spec.rules)),
        )
    for i in range(len(kind.rules)):
        rule = kind.rules[i]
        expected = spec.rules[i]
        if not rule.ctor_name.syntactic_eq(expected.ctor_name):
            return InvalidRecursorRule(
                decls,
                "rule #%d is for %s but should be for %s" % (
                    i + 1,
                    rule.ctor_name.str(),
                    expected.ctor_name.str(),
                ),
            )
        if rule.num_fields != expected.num_fields:
            return InvalidRecursorRule(
                decls,
                "rule for %s claims %d fields but the ctor has %d" % (
                    rule.ctor_name.str(),
                    rule.num_fields,
                    expected.num_fields,
                ),
            )
        rhs = expected.rhs
        if substs is not None:
            rhs = rhs.subst_levels(substs)
        rhs_h = arena.import_expr(rhs)
        if rule.rhs is not None:
            rule_rhs_h = arena.import_expr(rule.rhs)
        else:
            assert dag is not None and rule.rhs_id >= 0
            rule_rhs_h = arena.import_dag(dag, rule.rhs_id)
        if rule_rhs_h != rhs_h:
            rhs_type = checker.infer(rule_rhs_h, True)
            if (not checker.def_eq(rhs_type, checker.infer(rhs_h, True))
                    or not checker.def_eq(rule_rhs_h, rhs_h)):
                return InvalidRecursorRule(
                    decls,
                    "rule for %s is not the one its inductive gives "
                    "rise to" % rule.ctor_name.str(),
                )
    return None
