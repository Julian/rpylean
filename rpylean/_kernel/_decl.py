"""
Declaration-level kernel checking (`check_declaration` and quotient rules).
"""

from rpython.rlib.rstackovf import StackOverflow, check_stack_overflow

from rpylean._env._lookup import find_decl
from rpylean._kernel._inductive import (
    check_constructor,
    check_inductive,
    check_recursor,
)
from rpylean._kernel._ll import KIND_FORALL
from rpylean._objects._exprs import (
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
)
from rpylean.exceptions import (
    CheckError,
    DeepRecursion,
    InvalidQuotient,
    LooseBoundVariable,
)
from rpylean.objects import (
    LEVEL_ONE,
    PROP,
    SAFETY_SAFE,
    Binder,
    Constructor,
    DeclKindVisitor,
    Inductive,
    Name,
    Quotient,
    name_eq,
)

_QUOT_NAME = Name.simple("Quot")
_QUOT_IND_NAME = _QUOT_NAME.child("ind")
_EQ_NAME = Name.simple("Eq")

_B_ALPHA_IMP = Binder.implicit(Name.simple("α"), PROP)
_B_R = Binder.default(Name.simple("r"), PROP)
_B_R_IMP = Binder.implicit(Name.simple("r"), PROP)
_B_A = Binder.default(Name.simple("a"), PROP)
_B_B = Binder.default(Name.simple("b"), PROP)
_B_BETA_IMP = Binder.implicit(Name.simple("β"), PROP)
_B_F = Binder.default(Name.simple("f"), PROP)
_B_Q = Binder.default(Name.simple("q"), PROP)


def _import_decl_type(arena, env, decl):
    if decl.type is not None:
        return arena.import_expr(decl.type)
    dag = env.dag
    assert dag is not None
    return arena.import_dag(dag, decl.type_id)


def _expected_eq_type_h(arena, prop_h, u):
    """Build ``∀ {α : Sort u}, α → α → Prop`` directly in ``arena``."""
    b0 = arena.bvar(0)
    b1 = arena.bvar(1)
    return arena.forall(
        _B_ALPHA_IMP, arena.sort_for(u),
        arena.cons(KIND_FORALL, b0, arena.cons(KIND_FORALL, b1, prop_h)),
    )


def _expected_eq_refl_type_h(arena, u):
    """Build ``∀ {α : Sort u} (a : α), Eq.{u} α a a`` directly in ``arena``."""
    b0 = arena.bvar(0)
    b1 = arena.bvar(1)
    eq_u_h = arena._const_leaf1(_EQ_NAME, u)
    body_h = arena.cons_app(arena.cons_app(arena.cons_app(eq_u_h, b1), b0), b0)
    return arena.forall(
        _B_ALPHA_IMP, arena.sort_for(u),
        arena.forall(_B_A, b0, body_h),
    )


def _expected_quot_type_h(arena, prop_h, kind, u, v=None):
    """Build the expected specification type for quotient kind ``kind``
    directly in ``arena`` without allocating compound AST `Expr`s."""
    b0 = arena.bvar(0)
    b1 = arena.bvar(1)
    sort_u_h = arena.sort_for(u)
    r_type_h = arena.cons(KIND_FORALL, b0, arena.cons(KIND_FORALL, b1, prop_h))
    if kind == Quotient.KIND_TYPE:
        # Lean PR #15023: ∀ {α : Sort u} (r : α → α → Prop), Sort (max 1 u)
        return arena.forall(
            _B_ALPHA_IMP, sort_u_h,
            arena.forall(_B_R, r_type_h, arena.sort_for(LEVEL_ONE.max(u))),
        )
    b2 = arena.bvar(2)
    quot_u_h = arena._const_leaf1(_QUOT_NAME, u)
    if kind == Quotient.KIND_CTOR:
        # ∀ {α : Sort u} (r : α → α → Prop) (a : α), Quot.{u} α r
        body_h = arena.cons_app(arena.cons_app(quot_u_h, b2), b1)
        return arena.forall(
            _B_ALPHA_IMP, sort_u_h,
            arena.forall(_B_R, r_type_h, arena.forall(_B_A, b1, body_h)),
        )
    b3 = arena.bvar(3)
    if kind == Quotient.KIND_LIFT:
        assert v is not None
        b4 = arena.bvar(4)
        sort_v_h = arena.sort_for(v)
        eq_v_h = arena._const_leaf1(_EQ_NAME, v)
        # f : α → β under {α} {r} {β}
        f_type_h = arena.cons(KIND_FORALL, b2, b1)
        # ∀ (a : α) (b : α), r a b → Eq.{v} β (f a) (f b)
        r_ab_h = arena.cons_app(arena.cons_app(b4, b1), b0)
        fa_h = arena.cons_app(b3, b2)
        fb_h = arena.cons_app(b3, b1)
        eq_fa_fb_h = arena.cons_app(
            arena.cons_app(arena.cons_app(eq_v_h, b4), fa_h), fb_h,
        )
        sanity_h = arena.forall(
            _B_A, b3,
            arena.forall(_B_B, b4, arena.cons(KIND_FORALL, r_ab_h, eq_fa_fb_h)),
        )
        quot_ar_h = arena.cons_app(arena.cons_app(quot_u_h, b4), b3)
        tail_h = arena.cons(
            KIND_FORALL, sanity_h, arena.cons(KIND_FORALL, quot_ar_h, b3),
        )
        return arena.forall(
            _B_ALPHA_IMP, sort_u_h,
            arena.forall(
                _B_R_IMP, r_type_h,
                arena.forall(
                    _B_BETA_IMP, sort_v_h,
                    arena.forall(_B_F, f_type_h, tail_h),
                ),
            ),
        )
    # Quotient.KIND_IND:
    # ∀ {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop},
    #   (∀ (a : α), β (Quot.mk.{u} α r a)) → ∀ (q : Quot.{u} α r), β q
    quot_mk_u_h = arena._const_leaf1(_QUOT_MK_NAME, u)
    beta_type_h = arena.cons(
        KIND_FORALL, arena.cons_app(arena.cons_app(quot_u_h, b1), b0), prop_h,
    )
    mk_app_h = arena.cons_app(
        arena.cons_app(arena.cons_app(quot_mk_u_h, b3), b2), b0,
    )
    mk_hyp_h = arena.forall(_B_A, b2, arena.cons_app(b1, mk_app_h))
    quot_ar_h = arena.cons_app(arena.cons_app(quot_u_h, b3), b2)
    concl_h = arena.forall(_B_Q, quot_ar_h, arena.cons_app(b2, b0))
    return arena.forall(
        _B_ALPHA_IMP, sort_u_h,
        arena.forall(
            _B_R_IMP, r_type_h,
            arena.forall(
                _B_BETA_IMP, beta_type_h,
                arena.cons(KIND_FORALL, mk_hyp_h, concl_h),
            ),
        ),
    )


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
    arena = checker.arena
    eq_type_h = _import_decl_type(arena, checker.env, eq_decl)
    if not checker.def_eq(eq_type_h, _expected_eq_type_h(arena, checker.h_prop, eq_u)):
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
    refl_type_h = _import_decl_type(arena, checker.env, eq_refl)
    if not checker.def_eq(refl_type_h, _expected_eq_refl_type_h(arena, refl_u)):
        return "`Eq` constructor does not have the expected type"
    return None


def _quot_err_type(decl, checker):
    if decl.type is not None:
        return decl.type
    dag = checker.env.dag
    if dag is not None and decl.type_id >= 0:
        return dag.materialize(decl.type_id)
    return None


def _check_quotient(quot, decl, checker):
    err = checker.ensure_sort_decl(decl)
    if err is not None:
        return err
    if checker.decl is None:
        return None
    if decl.safety != SAFETY_SAFE:
        return InvalidQuotient(
            checker.declarations, "quotient declaration must be safe",
            _quot_err_type(decl, checker),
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
            checker.declarations, "unknown quotient kind",
            _quot_err_type(decl, checker),
        )

    if not name_eq(decl.name, expected_name):
        return InvalidQuotient(
            checker.declarations,
            "quotient kind does not match declaration name",
            _quot_err_type(decl, checker),
        )
    if len(decl.levels) != expected_nlevels:
        return InvalidQuotient(
            checker.declarations,
            "unexpected number of universe parameters",
            _quot_err_type(decl, checker),
        )

    u = decl.levels[0].as_level_param()
    v = None

    if kind != Quotient.KIND_TYPE:
        quot_decl = find_decl(checker.declarations, _QUOT_NAME)
        if quot_decl is None:
            return InvalidQuotient(
                checker.declarations,
                "missing quotient type declaration `Quot`",
                _quot_err_type(decl, checker),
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
                _quot_err_type(decl, checker),
            )
        checker.check_reference(_QUOT_NAME.const([u]), quot_decl)
        if kind == Quotient.KIND_LIFT:
            eq_err = _check_eq_for_quot(checker)
            if eq_err is not None:
                return InvalidQuotient(
                    checker.declarations, eq_err, _quot_err_type(decl, checker),
                )
            v = decl.levels[1].as_level_param()
        elif kind != Quotient.KIND_CTOR:
            mk_decl = find_decl(checker.declarations, _QUOT_MK_NAME)
            if mk_decl is None:
                return InvalidQuotient(
                    checker.declarations,
                    "missing quotient constructor `Quot.mk`",
                    _quot_err_type(decl, checker),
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
                    _quot_err_type(decl, checker),
                )
            checker.check_reference(_QUOT_MK_NAME.const([u]), mk_decl)

    arena = checker.arena
    type_h = _import_decl_type(arena, checker.env, decl)
    expected_h = _expected_quot_type_h(arena, checker.h_prop, kind, u, v)
    if not checker.def_eq(type_h, expected_h):
        return InvalidQuotient(
            checker.declarations,
            "quotient type does not match Lean's specification",
            _quot_err_type(decl, checker),
        )
    return None


class _DeclChecker(DeclKindVisitor):
    """Reusable per-`KernelChecker` visitor dispatching `check_declaration` by kind."""

    _attrs_ = ['checker', 'decl', 'error']

    def __init__(self, checker):
        self.checker = checker
        self.decl = None
        self.error = None

    def _check_value(self, kind, prop):
        decl = self.decl
        checker = self.checker
        val = kind.get_value()
        val_id = kind.get_value_id()
        if (decl.type is None or val is None) and decl.type_id >= 0 and val_id >= 0:
            dag = checker.env.dag
            assert dag is not None
            self.error = checker.check_value_dag(
                dag, decl.type_id, val_id, prop,
            )
        else:
            assert val is not None
            self.error = checker.check_value(decl.type, val, prop)

    def visit_definition(self, kind):
        self._check_value(kind, False)

    def visit_theorem(self, kind):
        self._check_value(kind, True)

    def visit_opaque(self, kind):
        self._check_value(kind, False)

    def visit_axiom(self, kind):
        self.error = self.checker.ensure_sort_decl(self.decl)

    def visit_quotient(self, kind):
        self.error = _check_quotient(kind, self.decl, self.checker)

    def visit_inductive(self, kind):
        self.error = check_inductive(kind, self.checker)

    def visit_constructor(self, kind):
        self.error = check_constructor(kind, self.checker)

    def visit_recursor(self, kind):
        self.error = check_recursor(kind, self.checker)


def check_declaration(decl, checker):
    """Type-check ``decl`` using ``checker``; returns a `CheckError` or ``None``."""
    if decl.type is not None:
        if decl.type.loose_bvar_range() > 0:
            raise LooseBoundVariable(decl.type.loose_bvar_range() - 1)
    elif decl.type_id >= 0:
        dag = checker.env.dag
        assert dag is not None
        tlbr = dag.loose_bvar_range(decl.type_id)
        if tlbr > 0:
            raise LooseBoundVariable(tlbr - 1)
    visitor = checker._decl_checker
    visitor.decl = decl
    visitor.error = None
    try:
        decl.kind.accept(visitor)
        error = visitor.error
    except CheckError as error:
        visitor.decl = None
        visitor.error = None
        error.name = decl.name
        error.declaration = decl.materialize(checker.env.dag)
        return error
    except StackOverflow:
        visitor.decl = None
        visitor.error = None
        check_stack_overflow()
        error = DeepRecursion("kernel")
        error.name = decl.name
        error.declaration = decl.materialize(checker.env.dag)
        return error
    visitor.decl = None
    visitor.error = None
    if error is not None:
        error.name = decl.name
        error.declaration = decl.materialize(checker.env.dag)
    return error
