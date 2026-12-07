"""
Declaration-level kernel checking (`check_declaration` and quotient rules).
"""

from rpython.rlib.rstackovf import StackOverflow, check_stack_overflow

from rpylean._env._inductive import (
    check_constructor,
    check_inductive,
    check_recursor,
)
from rpylean._env._lookup import find_decl
from rpylean.exceptions import (
    CheckError,
    DeepRecursion,
    InvalidQuotient,
    LooseBoundVariable,
)
from rpylean.objects import (
    PROP,
    SAFETY_SAFE,
    Axiom,
    Constructor,
    Declaration,
    Definition,
    Inductive,
    Name,
    Opaque,
    Quotient,
    RecRule,
    Recursor,
    Theorem,
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
    _arrow,
    _trim_fun_binder_cache,
    forall_fvars,
    name_eq,
)


_QUOT_NAME = Name.simple("Quot")
_QUOT_IND_NAME = _QUOT_NAME.child("ind")
_EQ_NAME = Name.simple("Eq")


def _check_eq_for_quot(checker):
    """Verify ``Eq`` and its single constructor match Lean's prelude ``Eq``,
    as required by Lean's kernel before introducing ``Quot.lift``."""
    eq_decl = find_decl(checker.declarations, _EQ_NAME)
    if eq_decl is None:
        return "missing inductive `Eq`"
    eq_ind = eq_decl.kind
    if not isinstance(eq_ind, Inductive):
        return "missing inductive `Eq`"
    if len(eq_decl.levels) != 1:
        return "`Eq` must have 1 universe parameter"
    eq_u = eq_decl.levels[0].as_level_param()
    checker.check_reference(_EQ_NAME.const([eq_u]), eq_decl)
    if len(eq_ind.ctor_names) != 1:
        return "`Eq` must have 1 constructor"
    alpha = Name.simple("α").implicit_binder(eq_u.sort()).fvar()
    expected_eq_type = forall_fvars([alpha], _arrow(alpha, _arrow(alpha, PROP)))
    eq_type = eq_decl.type
    if eq_type is None:
        dag = checker.env.dag
        assert dag is not None
        eq_type = dag.materialize(eq_decl.type_id)
    if not checker.def_eq_expr(eq_type, expected_eq_type):
        return "`Eq` does not have the expected type"
    eq_refl = find_decl(checker.declarations, eq_ind.ctor_names[0])
    if (
        eq_refl is None
        or not isinstance(eq_refl.kind, Constructor)
        or (
            checker.decl is not None
            and (
                (checker.decl.index >= 0 and eq_refl.index >= checker.decl.index)
                or eq_refl.safety > checker.decl.safety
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
    refl_type = eq_refl.type
    if refl_type is None:
        dag = checker.env.dag
        assert dag is not None
        refl_type = dag.materialize(eq_refl.type_id)
    if not checker.def_eq_expr(refl_type, expected_refl_type):
        return "`Eq` constructor does not have the expected type"
    return None


def _check_quotient(quot, type, checker):
    err = checker.ensure_sort_expr(type)
    if err is not None:
        return err
    decl = checker.decl
    if decl is None:
        return None
    if decl.safety != SAFETY_SAFE:
        return InvalidQuotient(
            checker.declarations, "quotient declaration must be safe", type,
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
        return InvalidQuotient(
            checker.declarations, "unknown quotient kind", type,
        )

    if not name_eq(decl.name, expected_name):
        return InvalidQuotient(
            checker.declarations,
            "quotient kind does not match declaration name",
            type,
        )
    if len(decl.levels) != expected_nlevels:
        return InvalidQuotient(
            checker.declarations,
            "unexpected number of universe parameters",
            type,
        )

    u = decl.levels[0].as_level_param()
    sort_u = u.sort()
    alpha = Name.simple("α").implicit_binder(sort_u).fvar()
    r_type = _arrow(alpha, _arrow(alpha, PROP))

    if kind == Quotient.KIND_TYPE:
        r = Name.simple("r").binder(r_type).fvar()
        expected = forall_fvars([alpha, r], sort_u)
    else:
        quot_decl = find_decl(checker.declarations, _QUOT_NAME)
        if quot_decl is None:
            return InvalidQuotient(
                checker.declarations,
                "missing quotient type declaration `Quot`",
                type,
            )
        quot_kind = quot_decl.kind
        if (
            not isinstance(quot_kind, Quotient)
            or quot_kind.kind != Quotient.KIND_TYPE
            or len(quot_decl.levels) != 1
        ):
            return InvalidQuotient(
                checker.declarations,
                "missing quotient type declaration `Quot`",
                type,
            )
        quot_u = _QUOT_NAME.const([u])
        checker.check_reference(quot_u, quot_decl)
        if kind == Quotient.KIND_CTOR:
            r = Name.simple("r").binder(r_type).fvar()
            a = Name.simple("a").binder(alpha).fvar()
            expected = forall_fvars([alpha, r, a], quot_u.app(alpha, r))
        elif kind == Quotient.KIND_LIFT:
            eq_err = _check_eq_for_quot(checker)
            if eq_err is not None:
                return InvalidQuotient(checker.declarations, eq_err, type)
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
            mk_decl = find_decl(checker.declarations, _QUOT_MK_NAME)
            if mk_decl is None:
                return InvalidQuotient(
                    checker.declarations,
                    "missing quotient constructor `Quot.mk`",
                    type,
                )
            mk_kind = mk_decl.kind
            if (
                not isinstance(mk_kind, Quotient)
                or mk_kind.kind != Quotient.KIND_CTOR
                or len(mk_decl.levels) != 1
            ):
                return InvalidQuotient(
                    checker.declarations,
                    "missing quotient constructor `Quot.mk`",
                    type,
                )
            quot_mk_u = _QUOT_MK_NAME.const([u])
            checker.check_reference(quot_mk_u, mk_decl)
            r = Name.simple("r").implicit_binder(r_type).fvar()
            quot_a_r = quot_u.app(alpha, r)
            beta = Name.simple("β").implicit_binder(
                _arrow(quot_a_r, PROP),
            ).fvar()
            a = Name.simple("a").binder(alpha).fvar()
            mk_hyp = forall_fvars([a], beta.app(quot_mk_u.app(alpha, r, a)))
            q = Name.simple("q").binder(quot_a_r).fvar()
            expected = forall_fvars(
                [alpha, r, beta],
                _arrow(mk_hyp, forall_fvars([q], beta.app(q))),
            )

    if not checker.def_eq_expr(type, expected):
        return InvalidQuotient(
            checker.declarations,
            "quotient type does not match Lean's specification",
            type,
        )
    return None


def _materialize_decl_for_error(decl, dag):
    if decl.type is not None or decl.type_id < 0 or dag is None:
        return decl
    ty = dag.materialize(decl.type_id)
    wk = decl.kind
    if isinstance(wk, Definition) and wk.value_id >= 0:
        kind = Definition(dag.materialize(wk.value_id), wk.hint)
    elif isinstance(wk, Theorem) and wk.value_id >= 0:
        kind = Theorem(dag.materialize(wk.value_id))
    elif isinstance(wk, Opaque) and wk.value_id >= 0:
        kind = Opaque(dag.materialize(wk.value_id))
    elif isinstance(wk, Inductive):
        ctors = [_materialize_decl_for_error(c, dag) for c in wk.constructors]
        kind = Inductive(
            name=wk.name,
            all=wk.all,
            constructors=ctors,
            recursors=wk.recursors,
            num_nested=wk.num_nested,
            num_params=wk.num_params,
            num_indices=wk.num_indices,
            is_reflexive=wk.is_reflexive,
            is_recursive=wk.is_recursive,
            ctor_names=wk.ctor_names,
        )
    elif isinstance(wk, Recursor):
        rules = [
            RecRule(
                r.ctor_name,
                r.num_fields,
                r.rhs if r.rhs is not None else dag.materialize(r.rhs_id),
            )
            for r in wk.rules
        ]
        kind = Recursor(
            all=wk.all, rules=rules, num_motives=wk.num_motives,
            num_params=wk.num_params, num_indices=wk.num_indices,
            num_minors=wk.num_minors, k=wk.k,
        )
    else:
        kind = wk
    return Declaration(
        name=decl.name, type=ty, kind=kind,
        levels=decl.levels, safety=decl.safety,
    )


def check_declaration(decl, checker):
    """Type-check ``decl`` using ``checker``; returns a `CheckError` or ``None``."""
    _trim_fun_binder_cache()
    if decl.type is not None:
        if decl.type.loose_bvar_range() > 0:
            raise LooseBoundVariable(decl.type.loose_bvar_range() - 1)
    elif decl.type_id >= 0:
        dag = checker.env.dag
        assert dag is not None
        tlbr = dag.loose_bvar_range(decl.type_id)
        if tlbr > 0:
            raise LooseBoundVariable(tlbr - 1)
    wk = decl.kind
    try:
        if isinstance(wk, Definition):
            if wk.value_id >= 0:
                dag = checker.env.dag
                assert dag is not None
                error = checker.check_value_dag(
                    dag, decl.type_id, wk.value_id, False,
                )
            else:
                error = checker.check_value(decl.type, wk.value, False)
        elif isinstance(wk, Theorem):
            if wk.value_id >= 0:
                dag = checker.env.dag
                assert dag is not None
                error = checker.check_value_dag(
                    dag, decl.type_id, wk.value_id, True,
                )
            else:
                value = wk.value
                assert value is not None
                error = checker.check_value(decl.type, value, True)
        elif isinstance(wk, Opaque):
            if wk.value_id >= 0:
                dag = checker.env.dag
                assert dag is not None
                error = checker.check_value_dag(
                    dag, decl.type_id, wk.value_id, False,
                )
            else:
                value = wk.value
                assert value is not None
                error = checker.check_value(decl.type, value, False)
        elif isinstance(wk, Axiom):
            if decl.type is not None:
                error = checker.ensure_sort_expr(decl.type)
            else:
                dag = checker.env.dag
                assert dag is not None
                error = checker.ensure_sort_dag(dag, decl.type_id)
        elif isinstance(wk, Quotient):
            error = _check_quotient(wk, decl.type, checker)
        elif isinstance(wk, Inductive):
            error = check_inductive(wk, decl.type, checker)
        elif isinstance(wk, Constructor):
            error = check_constructor(wk, decl.type, checker)
        elif isinstance(wk, Recursor):
            rec_type = decl.type
            if rec_type is None:
                dag = checker.env.dag
                assert dag is not None
                rec_type = dag.materialize(decl.type_id)
            error = check_recursor(wk, rec_type, checker)
        else:
            error = None
    except CheckError as error:
        error.name = decl.name
        error.declaration = _materialize_decl_for_error(decl, checker.env.dag)
        return error
    except StackOverflow:
        check_stack_overflow()
        error = DeepRecursion("kernel")
        error.name = decl.name
        error.declaration = _materialize_decl_for_error(decl, checker.env.dag)
        return error
    if error is not None:
        error.name = decl.name
        error.declaration = _materialize_decl_for_error(decl, checker.env.dag)
    return error
