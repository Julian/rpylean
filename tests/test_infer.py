"""
Type inference of Lean objects.
"""

import pytest

from rpylean.environment import Environment, StreamTracer
from rpylean.exceptions import (
    InvalidProjection,
    NotAFunction,
    NotASort,
    TypeMismatch,
)
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    PROP,
    STRING,
    TYPE,
    Name,
    BVar,
    LitNat,
    LitStr,
    arrow,
    forall,
    fun,
    names,
)


Empty, T, true, a, f, x = names("Empty", "T", "True", "a", "f", "x")
EMPTY = Empty.inductive(type=TYPE)
u, v = Name.simple("u").level(), Name.simple("v").level()
b0, b1 = BVar(0), BVar(1)


def test_fvar():
    Foo = Name.simple("foo").const()
    fvar = Name.simple("x").binder(type=Foo).fvar()
    assert fvar.infer(Environment.EMPTY) == Foo


class TestSort(object):
    def test_prop(self):
        Prop = LEVEL_ZERO.sort()
        assert Prop.infer(Environment.EMPTY) == TYPE


def test_nat():
    assert LitNat.int(37).infer(Environment.EMPTY) is NAT


def test_str():
    assert LitStr("hello").infer(Environment.EMPTY) is STRING


class TestLet(object):
    def test_simple(self):
        env = Environment.having([Name.simple("Nat").inductive(type=TYPE)])

        zero = LitNat.int(0)
        let = x.let(type=NAT, value=zero, body=b0)
        assert let.infer(env) == NAT

    def test_body(self):
        env = Environment.having([Name.simple("Nat").inductive(type=TYPE)])
        zero = LitNat.int(0)
        let = x.let(type=NAT, value=zero, body=LitStr("hi"))
        assert let.infer(env) == STRING


class TestLambda(object):
    def test_simple(self):
        intro = true.child("intro").constructor(type=true.const())
        TRUE = true.structure(type=TYPE, constructor=intro)

        env = Environment.having([T.inductive(type=TYPE), TRUE])
        X = x.binder(type=T.const())
        f = fun(X)(intro.const())
        assert f.infer(env) == forall(X)(true.const())

    def test_with_dependent_body(self):
        env = Environment.having([EMPTY])
        X = x.binder(type=Empty.const())
        f = fun(X)(BVar(0))
        assert f.infer(env) == forall(X)(Empty.const())


class TestConst(object):
    def test_level_param_substitution(self):
        decl = a.axiom(type=u.sort(), levels=[u.name])
        env = Environment.having([decl])
        assert decl.const(levels=[u]).infer(env) == u.sort()

    def test_level_max_substitution(self):
        uv = u.max(v).sort()
        decl = a.axiom(type=uv, levels=[u.name, v.name])
        env = Environment.having([decl])
        assert decl.const(levels=[u, v]).infer(env) == uv

    def test_level_imax_substitution(self):
        uv = u.imax(v).sort()
        decl = a.axiom(type=uv, levels=[u.name, v.name])
        env = Environment.having([decl])
        assert decl.const(levels=[u, v]).infer(env) == uv


class TestProj(object):
    def test_returns_field_type(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, nat_decl])
        proj = Foo_decl.proj(0, mk.app(LitNat.int(0)))
        inferred = proj.infer(env)
        assert inferred == NAT

    def test_out_of_bounds_1(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, nat_decl])
        proj = Foo_decl.proj(1, mk.app(LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.1: Foo has only 1 field"

    def test_out_of_bounds_0(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk").constructor(type=Foo.const())
        Foo_decl = Foo.structure(type=TYPE, constructor=mk)
        env = Environment.having([Foo_decl])
        proj = Foo_decl.proj(0, mk.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.0: Foo has no fields"

    def test_out_of_bounds_3(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, nat_decl])
        proj = Foo_decl.proj(3, mk.app(LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.3: Foo has only 1 field"

    def test_with_dependent_body(self):
        """
        structure T where
          n : Nat
          val : Fin n
        #check T.val -- T.val (self : T) : Fin self.n
        """
        Fin = Name.simple("Fin")
        x_fv = x.binder(type=NAT).fvar()
        mk = T.child("mk").constructor(
            type=forall(x_fv, a.binder(type=Fin.app(x_fv)))(T.const()),
        )
        T_decl = T.structure(type=TYPE, constructor=mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        Fin_decl = Fin.axiom(type=arrow(NAT, TYPE))
        fin5_decl = Name.simple("fin5").axiom(type=Fin.app(LitNat.int(5)))
        env = Environment.having([T_decl, nat_decl, Fin_decl, fin5_decl])
        struct_expr = mk.app(LitNat.int(5), fin5_decl.const())
        proj = T_decl.proj(1, struct_expr)
        assert proj.infer(env) == Fin.app(T_decl.proj(0, struct_expr))

    def test_not_a_structure(self):
        N = Name.simple("N")
        zero_decl = N.child("zero").constructor(type=N.const())
        succ_decl = N.child("succ").constructor(type=arrow(N.const(), N.const()))
        N_decl = N.inductive(type=TYPE, constructors=[zero_decl, succ_decl])
        env = Environment.having([N_decl])
        proj = N_decl.proj(0, zero_decl.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection N.0: N is not a structure (it has 2 constructors)"

    def test_mismatched_structure(self):
        """
        A projection whose structure name isn't the type of the value
        being projected (leanprover/lean4#14576).
        """
        Foo = Name.simple("Foo")
        Bar = Name.simple("Bar")
        foo_mk = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        bar_mk = Bar.child("mk").constructor(type=arrow(NAT, Bar.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=foo_mk)
        Bar_decl = Bar.structure(type=TYPE, constructor=bar_mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, Bar_decl, nat_decl])
        proj = Foo_decl.proj(0, bar_mk.app(LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == (
            "invalid projection Foo.0: "
            "expected a value of type Foo, got one of type Bar"
        )

    def test_not_a_structure_type(self):
        """The projected value's type isn't headed by a constant at all."""
        Foo = Name.simple("Foo")
        mk = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        Foo_decl = Foo.structure(type=TYPE, constructor=mk)
        nat_decl = NAT.name.axiom(type=TYPE)
        # `q : Nat → Nat`, so the projected value's type is a pi.
        q = Name.simple("q").axiom(type=arrow(NAT, NAT))
        env = Environment.having([Foo_decl, nat_decl, q])
        proj = Foo_decl.proj(0, q.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == (
            "invalid projection Foo.0: "
            "the projected value's type is not Foo"
        )

    def test_not_an_inductive(self):
        """The projection names a non-inductive declaration."""
        Foo = Name.simple("Foo")
        Foo_decl = Foo.axiom(type=TYPE)
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, q])
        proj = Foo_decl.proj(0, q.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == (
            "invalid projection Foo.0: Foo is not an inductive type"
        )

    def test_unknown_structure(self):
        Foo = Name.simple("Foo")
        Bar = Name.simple("Bar")
        bar_decl = Bar.axiom(type=Foo.const())
        env = Environment.having([bar_decl])
        proj = Foo.proj(0, bar_decl.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection Foo.0: unknown structure Foo"

    def test_prop_projection_of_prop_field_allowed(self):
        Foo = Name.simple("Foo")
        # Field type is Foo itself, which lives in Prop, so sort_of(Foo) = Prop.
        mk = Foo.child("mk").constructor(type=arrow(Foo.const(), Foo.const()))
        Foo_decl = Foo.structure(type=PROP, constructor=mk)
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, q])
        proj = Foo_decl.proj(0, mk.app(q.const()))
        assert proj.infer(env) == Foo.const()

    def test_prop_projection_of_non_prop_field_rejected(self):
        Foo = Name.simple("Foo")
        # Two independent fields; the second (TYPE-kinded) is not propositional.
        mk = Foo.child("mk").constructor(type=arrow(Foo.const(), TYPE, Foo.const()))
        Foo_decl = Foo.structure(type=PROP, constructor=mk)
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, q])
        proj = Foo_decl.proj(1, mk.app(q.const(), PROP))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert (
            str(e.value)
            == "invalid projection Foo.1: cannot project a non-propositional field from a propositional structure"
        )

    def test_prop_projection_through_dependent_non_prop_field_rejected(self):
        Foo = Name.simple("Foo")
        Bar = Name.simple("Bar")
        # Field 0: TYPE (non-Prop). Field 1: Bar applied to field 0.
        # Projecting field 1 requires traversing field 0, which is non-Prop and depended
        # upon -- this must be rejected even though field 1 itself could be Prop.
        a_fv = a.binder(type=TYPE).fvar()
        mk = Foo.child("mk").constructor(
            type=forall(a_fv, x.binder(type=Bar.app(a_fv)))(Foo.const()),
        )
        Foo_decl = Foo.structure(type=PROP, constructor=mk)
        Bar_decl = Bar.axiom(type=arrow(TYPE, TYPE))
        b = Name.simple("b").axiom(type=Bar.app(PROP))
        env = Environment.having([Foo_decl, Bar_decl, b])
        proj = Foo_decl.proj(1, mk.app(PROP, b.const()))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert (
            str(e.value)
            == "invalid projection Foo.1: cannot project a non-propositional field from a propositional structure"
        )

    def test_parametric_and_dependent_structure_projections(self):
        # Prod-like structure: params α β, fields (fst : α) (snd : β) (tag : α → β)
        b, y = names("b", "y")
        A = Name.simple("A")
        B = Name.simple("B")
        P = Name.simple("P")
        a_fv = a.binder(type=TYPE).fvar()
        b_fv = b.binder(type=TYPE).fvar()
        Pmk_decl = P.child("mk").constructor(
            type=forall(
                a_fv,
                b_fv,
                x.binder(type=a_fv),
                y.binder(type=b_fv),
                Name.simple("f").binder(type=arrow(a_fv, b_fv)),
            )(P.app(a_fv, b_fv)),
            num_params=2,
        )
        P_decl = P.structure(type=arrow(TYPE, TYPE, TYPE), constructor=Pmk_decl)
        A_decl = A.axiom(type=TYPE)
        B_decl = B.axiom(type=TYPE)
        p_decl = Name.simple("p").axiom(type=P.app(A.const(), B.const()))

        # Dependent Sigma-like structure: param α, pred : α → Type,
        # field 0 (fst : α), field 1 (snd : pred fst)
        Sig = Name.simple("Sig")
        pred = Name.simple("pred")
        s_a = a.binder(type=TYPE).fvar()
        s_pred = pred.binder(type=arrow(s_a, TYPE)).fvar()
        s_x = x.binder(type=s_a).fvar()
        Sig_type = forall(s_a, s_pred)(TYPE)
        Smk_decl = Sig.child("mk").constructor(
            type=forall(s_a, s_pred, s_x, y.binder(type=s_pred.app(s_x)))(
                Sig.app(s_a, s_pred),
            ),
            num_params=2,
        )
        Sig_decl = Sig.structure(type=Sig_type, constructor=Smk_decl)
        Q = Name.simple("Q")
        Q_decl = Q.axiom(type=arrow(A.const(), TYPE))
        s_decl = Name.simple("s").axiom(type=Sig.app(A.const(), Q.const()))

        env = Environment.having([
            A_decl, B_decl, P_decl, p_decl, Sig_decl, Q_decl, s_decl,
        ])
        assert P_decl.proj(0, p_decl.const()).infer(env) == A.const()
        assert P_decl.proj(1, p_decl.const()).infer(env) == B.const()
        assert P_decl.proj(2, p_decl.const()).infer(env) == arrow(A.const(), B.const())
        assert Sig_decl.proj(0, s_decl.const()).infer(env) == A.const()
        assert Sig_decl.proj(1, s_decl.const()).infer(env) == Q.app(Sig_decl.proj(0, s_decl.const()))

    def test_parameterized_prop_projection_non_prop_field_rejected(self):
        """Issue #37: projecting witness (non-Prop field) out of Exists is rejected."""
        u = Name.simple("u")
        u_lvl = u.as_level_param()
        Ex = Name.simple("Exists")
        a_fv = a.binder(type=u_lvl.sort()).fvar()
        p_fv = Name.simple("p").binder(type=arrow(a_fv, PROP)).fvar()
        w_fv = x.binder(type=a_fv).fvar()
        # Exists.{u} : (α : Sort u) → (p : α → Prop) → Prop
        Ex_type = forall(a_fv, p_fv)(PROP)
        # Exists.intro.{u} : (α : Sort u) → (p : α → Prop) → (w : α) → p w → Exists.{u} α p
        Ex_intro_decl = Ex.child("intro").constructor(
            levels=[u],
            type=forall(a_fv, p_fv, w_fv, Name.simple("h").binder(type=p_fv.app(w_fv)))(
                Ex.const([u_lvl]).app(a_fv, p_fv),
            ),
            num_params=2,
        )
        Ex_decl = Ex.structure(levels=[u], type=Ex_type, constructor=Ex_intro_decl)
        True_ = Name.simple("True")
        True_decl = True_.inductive(type=PROP)
        nat_decl = NAT.name.inductive(type=TYPE)
        ex_nat_true = Ex.const([LEVEL_ONE]).app(
            NAT, fun(x.binder(type=NAT))(True_.const()),
        )
        h_decl = Name.simple("h").axiom(type=ex_nat_true)
        env = Environment.having([nat_decl, True_decl, Ex_decl, h_decl])

        # Field 0 (witness : Nat) is non-Prop -> rejected
        with pytest.raises(InvalidProjection) as e:
            Ex_decl.proj(0, h_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e.value)

        # Field 1 (proof : p h.0) depends on non-Prop field 0 -> rejected too
        with pytest.raises(InvalidProjection) as e2:
            Ex_decl.proj(1, h_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e2.value)

    def test_parameterized_prop_projection_prop_field_allowed(self):
        """And (parameterized Prop structure with Prop fields) still projects cleanly."""
        b, h1, h2 = names("b", "h1", "h2")
        And = Name.simple("And")
        a_fv = a.binder(type=PROP).fvar()
        b_fv = b.binder(type=PROP).fvar()
        And_intro_decl = And.child("intro").constructor(
            type=forall(a_fv, b_fv, h1.binder(type=a_fv), h2.binder(type=b_fv))(
                And.app(a_fv, b_fv),
            ),
            num_params=2,
        )
        And_decl = And.structure(type=arrow(PROP, PROP, PROP), constructor=And_intro_decl)
        P_decl = Name.simple("P").axiom(type=PROP)
        Q_decl = Name.simple("Q").axiom(type=PROP)
        pq_decl = Name.simple("pq").axiom(type=And.app(P_decl.const(), Q_decl.const()))
        env = Environment.having([And_decl, P_decl, Q_decl, pq_decl])
        assert And_decl.proj(0, pq_decl.const()).infer(env) == P_decl.const()
        assert And_decl.proj(1, pq_decl.const()).infer(env) == Q_decl.const()

    def test_whnf_aliased_parameterized_prop_projection_rejected(self):
        """A parameterized Prop structure whose type goes through a def alias is caught."""
        MyPred = Name.simple("MyPred").definition(
            type=LEVEL_ONE.succ().sort(),
            value=arrow(TYPE, PROP),
        )
        Box = Name.simple("Box")
        a_fv = a.binder(type=TYPE).fvar()
        Box_mk_decl = Box.child("mk").constructor(
            type=forall(a_fv, x.binder(type=a_fv))(Box.app(a_fv)),
            num_params=1,
        )
        Box_decl = Box.structure(type=MyPred.const(), constructor=Box_mk_decl)
        nat_decl = NAT.name.inductive(type=TYPE)
        b_decl = Name.simple("b").axiom(type=Box.app(NAT))
        env = Environment.having([nat_decl, MyPred, Box_decl, b_decl])
        with pytest.raises(InvalidProjection) as e:
            Box_decl.proj(0, b_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e.value)

    def test_indexed_inductive_projection_rejected(self):
        """Projecting from a single-ctor indexed inductive is rejected."""
        nat_decl = NAT.name.inductive(type=TYPE)
        Idx = Name.simple("Idx")
        x_fv = x.binder(type=NAT).fvar()
        Idx_mk_decl = Idx.child("mk").constructor(
            type=forall(x_fv)(Idx.app(x_fv)),
        )
        Idx_decl = Idx.inductive(
            type=arrow(NAT, TYPE), constructors=[Idx_mk_decl], num_indices=1,
        )
        v_decl = Name.simple("v").axiom(type=Idx.app(LitNat.int(0)))
        env = Environment.having([nat_decl, Idx_decl, v_decl])
        with pytest.raises(InvalidProjection) as e:
            Idx_decl.proj(0, v_decl.const()).infer(env)
        assert "index" in str(e.value)

    def test_polymorphic_sort_structure_projection(self):
        """Wrap.{u} (α : Sort u) : Sort u allows Type at u=1 and Prop at u=0."""
        u = Name.simple("u")
        u_lvl = u.as_level_param()
        Wrap = Name.simple("Wrap")
        a_fv = a.binder(type=u_lvl.sort()).fvar()
        Wrap_mk_decl = Wrap.child("mk").constructor(
            levels=[u],
            type=forall(a_fv, x.binder(type=a_fv))(Wrap.const([u_lvl]).app(a_fv)),
            num_params=1,
        )
        Wrap_decl = Wrap.structure(
            levels=[u], type=arrow(u_lvl.sort(), u_lvl.sort()), constructor=Wrap_mk_decl,
        )
        nat_decl = NAT.name.inductive(type=TYPE)
        P_decl = Name.simple("P").axiom(type=PROP)
        w_nat = Name.simple("wn").axiom(type=Wrap.const([LEVEL_ONE]).app(NAT))
        w_prop = Name.simple("wp").axiom(type=Wrap.const([LEVEL_ZERO]).app(P_decl.const()))
        env = Environment.having([nat_decl, P_decl, Wrap_decl, w_nat, w_prop])
        assert Wrap_decl.proj(0, w_nat.const()).infer(env) == NAT
        assert Wrap_decl.proj(0, w_prop.const()).infer(env) == P_decl.const()

    def test_invalid_projection_from_code_messages(self):
        S = Name.simple("S")
        Other = Name.simple("Other")
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.UNKNOWN_STRUCTURE, S, 0, NAT,
            ),
        ) == "invalid projection S.0: unknown structure S"
        assert str(InvalidProjection.unknown_structure(S, 0, NAT)) == (
            "invalid projection S.0: unknown structure S"
        )
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.NOT_A_STRUCTURE_TYPE, S, 0, NAT,
            ),
        ) == "invalid projection S.0: the projected value's type is not S"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.MISMATCHED_STRUCTURE, S, 0, NAT, 0, 0, Other,
            ),
        ) == "invalid projection S.0: expected a value of type S, got one of type Other"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.NOT_AN_INDUCTIVE, S, 0, NAT,
            ),
        ) == "invalid projection S.0: S is not an inductive type"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.NOT_A_STRUCTURE, S, 0, NAT, 2,
            ),
        ) == "invalid projection S.0: S is not a structure (it has 2 constructors)"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.INDEXED_STRUCTURE, S, 0, NAT, 1,
            ),
        ) == "invalid projection S.0: S is not a structure (it has 1 index)"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.INDEXED_STRUCTURE, S, 0, NAT, 2,
            ),
        ) == "invalid projection S.0: S is not a structure (it has 2 indices)"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.PARAM_COUNT_MISMATCH, S, 0, NAT, 1, 0,
            ),
        ) == "invalid projection S.0: S expects 1 parameter, got 0"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.PARAM_COUNT_MISMATCH, S, 0, NAT, 2, 1,
            ),
        ) == "invalid projection S.0: S expects 2 parameters, got 1"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.OUT_OF_BOUNDS, S, 0, NAT, 0,
            ),
        ) == "invalid projection S.0: S has no fields"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.OUT_OF_BOUNDS, S, 1, NAT, 1,
            ),
        ) == "invalid projection S.1: S has only 1 field"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.OUT_OF_BOUNDS, S, 3, NAT, 2,
            ),
        ) == "invalid projection S.3: S has only 2 fields"
        assert str(
            InvalidProjection.from_code(
                InvalidProjection.NON_PROP_FIELD, S, 0, NAT,
            ),
        ) == "invalid projection S.0: cannot project a non-propositional field from a propositional structure"


class TestInferOpen(object):
    def test_infer_mixin_exposes_open_methods(self):
        from rpylean._kernel._checker import KernelChecker
        from rpylean._kernel._infer import _InferMixin
        from rpylean._kernel._infer_open import _InferOpenMixin

        expected = (
            "_push",
            "_pop",
            "_materialize",
            "_infer_open",
            "_infer_open_not_a_function",
            "_infer_open_app",
            "_infer_open_lambda",
            "_infer_open_forall",
            "_infer_open_let",
        )
        for name in expected:
            assert name in _InferOpenMixin.__dict__, name
            assert name in _InferMixin.__dict__, name
            assert name in KernelChecker.__dict__, name
        assert getattr(
            _InferMixin.__dict__["_infer_open_not_a_function"],
            "_dont_inline_",
            False,
        )
        assert getattr(
            KernelChecker.__dict__["_infer_open_not_a_function"],
            "_dont_inline_",
            False,
        )

    def test_open_lambda_forall_let_app_and_errors(self):
        nat_decl = NAT.name.inductive(type=TYPE)
        str_decl = STRING.name.inductive(type=TYPE)
        f_decl = f.axiom(type=arrow(NAT, NAT))
        env = Environment.having([nat_decl, str_decl, f_decl])

        with env.checker() as m:
            store = m.arena
            X = x.binder(type=NAT)

            # _infer_open_lambda
            h_lam = store.import_expr(fun(X)(f_decl.const().app(b0)))
            ty_lam = m._infer_open_lambda(h_lam, [], 0, True)
            assert m.export_expr(ty_lam) == forall(X)(NAT)

            # _infer_open_forall (valid + NotASort error)
            h_pi = store.import_expr(forall(X)(NAT))
            ty_pi = m._infer_open_forall(h_pi, [], 0, True)
            assert m.export_expr(ty_pi) == TYPE

            h_bad_pi = store.import_expr(forall(X)(b0))
            with pytest.raises(NotASort):
                m._infer_open_forall(h_bad_pi, [], 0, True)

            # _infer_open_let (valid + TypeMismatch error)
            h_let = store.import_expr(
                x.let(type=NAT, value=LitNat.int(0), body=f_decl.const().app(b0)),
            )
            ty_let = m._infer_open_let(h_let, [], 0, True)
            assert m.export_expr(ty_let) == NAT

            h_bad_let = store.import_expr(
                x.let(type=NAT, value=LitStr("bad"), body=b0),
            )
            with pytest.raises(TypeMismatch):
                m._infer_open_let(h_bad_let, [], 0, True)

            # _infer_open_app (valid, TypeMismatch, and NotAFunction + spine cleanup)
            ctx = []
            h_zero = store.import_expr(LitNat.int(0))
            chain = m._push(ctx, 0, h_zero)
            h_app = store.import_expr(f_decl.const().app(b0))
            assert m.export_expr(m._infer_open_app(h_app, ctx, chain, True)) == NAT
            m._pop(ctx, 1)

            h_str = store.import_expr(LitStr("bad"))
            chain = m._push(ctx, 0, h_str)
            with pytest.raises(TypeMismatch):
                m._infer_open_app(h_app, ctx, chain, True)
            m._pop(ctx, 1)

            fv_nat = store.import_expr(X.fvar())
            chain = m._push(ctx, 0, fv_nat)
            h_bad_app = store.import_expr(b0.app(LitNat.int(0)))
            with pytest.raises(NotAFunction):
                m._infer_open_app(h_bad_app, ctx, chain, True)
            assert store._spine_top == 0
            m._pop(ctx, 1)

            # Multi-arg NotAFunction (n=3, fails at intermediate i=1) + spine cleanup
            chain = m._push(ctx, 0, h_zero)
            h_bad_multi = store.import_expr(
                f_decl.const().app(b0, LitNat.int(1), LitNat.int(2)),
            )
            with pytest.raises(NotAFunction) as exc_info:
                m._infer_open_app(h_bad_multi, ctx, chain, True)
            assert exc_info.value.expr == f_decl.const().app(LitNat.int(0))
            assert exc_info.value.inferred_type == NAT
            assert store._spine_top == 0
            m._pop(ctx, 1)

        # _infer_open_app under tracer.recording (_def_eq_argcheck_traced branch)
        tracer = StreamTracer()
        traced_env = Environment.having([nat_decl, str_decl, f_decl], tracer=tracer)
        with traced_env.checker() as tm:
            tstore = tm.arena
            tctx = []
            tchain = tm._push(tctx, 0, tstore.import_expr(LitNat.int(0)))
            th_app = tstore.import_expr(f_decl.const().app(b0))
            assert tm.export_expr(tm._infer_open_app(th_app, tctx, tchain, True)) == NAT
            assert "f #0" in tracer.argchecks
            tm._pop(tctx, 1)
