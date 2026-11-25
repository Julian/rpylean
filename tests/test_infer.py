"""
Type inference of Lean objects.
"""

import pytest

from rpylean.environment import Environment
from rpylean.exceptions import InvalidProjection
from rpylean.objects import (
    NAT,
    PROP,
    STRING,
    TYPE,
    W_LEVEL_ZERO,
    W_NotASort,
    Name,
    W_BVar,
    W_LitNat,
    W_LitStr,
    forall,
    fun,
    names,
)


Empty, T, true, a, f, x = names("Empty", "T", "True", "a", "f", "x")
EMPTY = Empty.inductive(type=TYPE)
u, v = Name.simple("u").level(), Name.simple("v").level()
b0, b1 = W_BVar(0), W_BVar(1)


def test_fvar():
    Foo = Name.simple("foo").const()
    fvar = Name.simple("x").binder(type=Foo).fvar()
    assert fvar.infer(Environment.EMPTY) == Foo


class TestSort(object):
    def test_prop(self):
        Prop = W_LEVEL_ZERO.sort()
        assert Prop.infer(Environment.EMPTY) == TYPE

    def test_expect_sort_on_prop(self):
        Prop = W_LEVEL_ZERO.sort()
        assert Prop.expect_sort(Environment.EMPTY) == W_LEVEL_ZERO

    def test_expect_sort_on_type(self):
        Type = W_LEVEL_ZERO.succ().sort()
        assert Type.expect_sort(Environment.EMPTY) == W_LEVEL_ZERO.succ()


def test_nat():
    assert W_LitNat.int(37).infer(Environment.EMPTY) is NAT


def test_str():
    assert W_LitStr("hello").infer(Environment.EMPTY) is STRING


class TestLet(object):
    def test_simple(self):
        env = Environment.having([Name.simple("Nat").inductive(type=TYPE)])

        zero = W_LitNat.int(0)
        let = x.let(type=NAT, value=zero, body=b0)
        assert let.infer(env) == NAT

    def test_body(self):
        env = Environment.having([Name.simple("Nat").inductive(type=TYPE)])
        zero = W_LitNat.int(0)
        let = x.let(type=NAT, value=zero, body=W_LitStr("hi"))
        assert let.infer(env) == STRING


class TestLambda(object):
    def test_simple(self):
        intro = true.child("intro").constructor(type=true.const())
        TRUE = true.inductive(type=TYPE, constructors=[intro])

        env = Environment.having([T.inductive(type=TYPE), TRUE, intro])
        X = x.binder(type=T.const())
        f = fun(X)(true.child("intro").const())
        assert f.infer(env) == forall(X)(true.const())

    def test_with_dependent_body(self):
        env = Environment.having([EMPTY])
        X = x.binder(type=Empty.const())
        f = fun(X)(W_BVar(0))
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
        mk = Foo.child("mk")
        mk_decl = mk.constructor(type=forall(a.binder(type=NAT))(Foo.const()))
        Foo_decl = Foo.inductive(type=TYPE, constructors=[mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, mk_decl, nat_decl])
        proj = Foo.proj(0, mk.app(W_LitNat.int(0)))
        inferred = proj.infer(env)
        assert inferred == NAT

    def test_out_of_bounds_1(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk")
        ctor_type = forall(a.binder(type=NAT))(Foo.const())
        mk_decl = mk.constructor(type=ctor_type)
        Foo_decl = Foo.inductive(type=TYPE, constructors=[mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, mk_decl, nat_decl])
        proj = Foo.proj(1, mk.app(W_LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.1: Foo has only 1 field"

    def test_out_of_bounds_0(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk")
        mk_decl = mk.constructor(type=Foo.const())
        Foo_decl = Foo.inductive(type=TYPE, constructors=[mk_decl])
        env = Environment.having([Foo_decl, mk_decl])
        proj = Foo.proj(0, mk.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.0: Foo has no fields"

    def test_out_of_bounds_3(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk")
        ctor_type = forall(a.binder(type=NAT))(Foo.const())
        mk_decl = mk.constructor(type=ctor_type)
        Foo_decl = Foo.inductive(type=TYPE, constructors=[mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([Foo_decl, mk_decl, nat_decl])
        proj = Foo.proj(3, mk.app(W_LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)

        assert str(e.value) == "invalid projection Foo.3: Foo has only 2 fields"

    def test_with_dependent_body(self):
        """
        structure T where
          n : Nat
          val : Fin n
        #check T.val -- T.val (self : T) : Fin self.n
        """
        Fin = Name.simple("Fin")
        mk = T.child("mk")
        mk_decl = mk.constructor(
            type=forall(
                x.binder(type=NAT),
                a.binder(type=Fin.app(b0)),
            )(T.const()),
        )
        T_decl = T.inductive(type=TYPE, constructors=[mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        Fin_decl = Fin.axiom(type=forall(x.binder(type=NAT))(TYPE))
        fin5 = Name.simple("fin5")
        fin5_decl = fin5.axiom(type=Fin.app(W_LitNat.int(5)))
        env = Environment.having([T_decl, mk_decl, nat_decl, Fin_decl, fin5_decl])
        struct_expr = mk.app(W_LitNat.int(5), fin5.const())
        proj = T.proj(1, struct_expr)
        assert proj.infer(env) == Fin.app(T.proj(0, struct_expr))

    def test_not_a_structure(self):
        N = Name.simple("N")
        zero = N.child("zero")
        succ = N.child("succ")
        zero_decl = zero.constructor(type=N.const())
        succ_decl = succ.constructor(type=forall(a.binder(type=N.const()))(N.const()))
        N_decl = N.inductive(type=TYPE, constructors=[zero_decl, succ_decl])
        env = Environment.having([N_decl, zero_decl, succ_decl])
        proj = N.proj(0, zero.const())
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
        foo_mk, bar_mk = Foo.child("mk"), Bar.child("mk")
        foo_mk_decl = foo_mk.constructor(
            type=forall(a.binder(type=NAT))(Foo.const()),
        )
        bar_mk_decl = bar_mk.constructor(
            type=forall(a.binder(type=NAT))(Bar.const()),
        )
        Foo_decl = Foo.inductive(type=TYPE, constructors=[foo_mk_decl])
        Bar_decl = Bar.inductive(type=TYPE, constructors=[bar_mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        env = Environment.having([
            Foo_decl, foo_mk_decl, Bar_decl, bar_mk_decl, nat_decl,
        ])
        proj = Foo.proj(0, bar_mk.app(W_LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == (
            "invalid projection Foo.0: "
            "expected a value of type Foo, got one of type Bar"
        )

    def test_not_a_structure_type(self):
        """The projected value's type isn't headed by a constant at all."""
        Foo = Name.simple("Foo")
        mk = Foo.child("mk")
        mk_decl = mk.constructor(type=forall(a.binder(type=NAT))(Foo.const()))
        Foo_decl = Foo.inductive(type=TYPE, constructors=[mk_decl])
        nat_decl = NAT.name.axiom(type=TYPE)
        # `q : Nat → Nat`, so the projected value's type is a pi.
        q = Name.simple("q").axiom(type=forall(a.binder(type=NAT))(NAT))
        env = Environment.having([Foo_decl, mk_decl, nat_decl, q])
        proj = Foo.proj(0, q.const())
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
        proj = Foo.proj(0, q.const())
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
        mk = Foo.child("mk")
        # Field type is Foo itself, which lives in Prop, so sort_of(Foo) = Prop.
        mk_decl = mk.constructor(type=forall(a.binder(type=Foo.const()))(Foo.const()))
        Foo_decl = Foo.inductive(type=PROP, constructors=[mk_decl])
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, mk_decl, q])
        proj = Foo.proj(0, mk.app(q.const()))
        assert proj.infer(env) == Foo.const()

    def test_prop_projection_of_non_prop_field_rejected(self):
        Foo = Name.simple("Foo")
        mk = Foo.child("mk")
        # Two independent fields; the second (TYPE-kinded) is not propositional.
        mk_decl = mk.constructor(
            type=forall(a.binder(type=Foo.const()), x.binder(type=TYPE))(Foo.const())
        )
        Foo_decl = Foo.inductive(type=PROP, constructors=[mk_decl])
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, mk_decl, q])
        proj = Foo.proj(1, mk.app(q.const(), PROP))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert (
            str(e.value)
            == "invalid projection Foo.1: cannot project a non-propositional field from a propositional structure"
        )

    def test_prop_projection_through_dependent_non_prop_field_rejected(self):
        Foo = Name.simple("Foo")
        Bar = Name.simple("Bar")
        mk = Foo.child("mk")
        # Field 0: TYPE (non-Prop). Field 1: Bar applied to bvar 0 (depends on field 0).
        # Projecting field 1 requires traversing field 0, which is non-Prop and depended
        # upon -- this must be rejected even though field 1 itself could be Prop.
        mk_decl = mk.constructor(
            type=forall(a.binder(type=TYPE), x.binder(type=Bar.app(b0)))(Foo.const())
        )
        Foo_decl = Foo.inductive(type=PROP, constructors=[mk_decl])
        Bar_decl = Bar.axiom(type=forall(a.binder(type=TYPE))(TYPE))
        b = Name.simple("b").axiom(type=Bar.app(PROP))
        env = Environment.having([Foo_decl, mk_decl, Bar_decl, b])
        proj = Foo.proj(1, mk.app(PROP, b.const()))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert (
            str(e.value)
            == "invalid projection Foo.1: cannot project a non-propositional field from a propositional structure"
        )

    def test_parametric_and_dependent_structure_projections(self):
        # Prod-like structure: params α β, fields (fst : α) (snd : β) (tag : α → β)
        b, y = names("b", "y")
        b2, b3, b4 = W_BVar(2), W_BVar(3), W_BVar(4)
        A = Name.simple("A")
        B = Name.simple("B")
        P = Name.simple("P")
        Pmk = P.child("mk")
        P_type = forall(a.binder(type=TYPE), b.binder(type=TYPE))(TYPE)
        # Under α (bvar 1), β (bvar 0):
        #   field 0 (fst) : α   = bvar 1
        #   field 1 (snd) : β   = bvar 1 (under fst)
        #   field 2 (fn)  : α → β = forall(_ : bvar 3)(bvar 3)
        Pmk_type = forall(
            a.binder(type=TYPE),
            b.binder(type=TYPE),
            x.binder(type=b1),
            y.binder(type=b1),
            Name.simple("f").binder(type=forall(Name.simple("_").binder(type=b3))(b3)),
        )(P.app(b4, b3))
        Pmk_decl = Pmk.constructor(type=Pmk_type, num_params=2, num_fields=3, induct=P)
        P_decl = P.inductive(type=P_type, constructors=[Pmk_decl], num_params=2)
        A_decl = A.axiom(type=TYPE)
        B_decl = B.axiom(type=TYPE)
        p_decl = Name.simple("p").axiom(type=P.app(A.const(), B.const()))

        # Dependent Sigma-like structure: param α, pred : α → Type,
        # field 0 (fst : α), field 1 (snd : pred fst)
        Sig = Name.simple("Sig")
        Smk = Sig.child("mk")
        pred = Name.simple("pred")
        Sig_type = forall(
            a.binder(type=TYPE),
            pred.binder(type=forall(x.binder(type=b0))(TYPE)),
        )(TYPE)
        Smk_type = forall(
            a.binder(type=TYPE),
            pred.binder(type=forall(x.binder(type=b0))(TYPE)),
            x.binder(type=b1),
            y.binder(type=b1.app(b0)),
        )(Sig.app(b3, b2))
        Smk_decl = Smk.constructor(type=Smk_type, num_params=2, num_fields=2, induct=Sig)
        Sig_decl = Sig.inductive(type=Sig_type, constructors=[Smk_decl], num_params=2)
        Q = Name.simple("Q")
        Q_decl = Q.axiom(type=forall(x.binder(type=A.const()))(TYPE))
        s_decl = Name.simple("s").axiom(type=Sig.app(A.const(), Q.const()))

        env = Environment.having([
            A_decl, B_decl, P_decl, Pmk_decl, p_decl,
            Sig_decl, Smk_decl, Q_decl, s_decl,
        ])
        assert P.proj(0, p_decl.const()).infer(env) == A.const()
        assert P.proj(1, p_decl.const()).infer(env) == B.const()
        assert P.proj(2, p_decl.const()).infer(env) == forall(
            Name.simple("_").binder(type=A.const()),
        )(B.const())
        assert Sig.proj(0, s_decl.const()).infer(env) == A.const()
        assert Sig.proj(1, s_decl.const()).infer(env) == Q.app(Sig.proj(0, s_decl.const()))

    def test_parameterized_prop_projection_non_prop_field_rejected(self):
        """Issue #37: projecting witness (non-Prop field) out of Exists is rejected."""
        u = Name.simple("u")
        u_lvl = u.as_level_param()
        pred = Name.simple("p")
        b2, b3 = W_BVar(2), W_BVar(3)
        Ex = Name.simple("Exists")
        Ex_intro = Ex.child("intro")
        # Exists.{u} : (α : Sort u) → (p : α → Prop) → Prop
        Ex_type = forall(
            a.binder(type=u_lvl.sort()),
            pred.binder(type=forall(x.binder(type=b0))(PROP)),
        )(PROP)
        # Exists.intro.{u} : (α : Sort u) → (p : α → Prop) → (w : α) → p w → Exists.{u} α p
        Ex_intro_type = forall(
            a.binder(type=u_lvl.sort()),
            pred.binder(type=forall(x.binder(type=b0))(PROP)),
            x.binder(type=b1),
            Name.simple("h").binder(type=b1.app(b0)),
        )(Ex.const([u_lvl]).app(b3, b2))
        Ex_intro_decl = Ex_intro.constructor(
            levels=[u], type=Ex_intro_type, num_params=2, num_fields=2, induct=Ex,
        )
        Ex_decl = Ex.inductive(
            levels=[u], type=Ex_type, constructors=[Ex_intro_decl], num_params=2,
        )
        True_ = Name.simple("True")
        True_decl = True_.inductive(type=PROP)
        nat_decl = NAT.name.inductive(type=TYPE)
        ex_nat_true = Ex.const([W_LEVEL_ZERO.succ()]).app(
            NAT, fun(x.binder(type=NAT))(True_.const()),
        )
        h_decl = Name.simple("h").axiom(type=ex_nat_true)
        env = Environment.having([nat_decl, True_decl, Ex_decl, Ex_intro_decl, h_decl])

        # Field 0 (witness : Nat) is non-Prop -> rejected
        with pytest.raises(InvalidProjection) as e:
            Ex.proj(0, h_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e.value)

        # Field 1 (proof : p h.0) depends on non-Prop field 0 -> rejected too
        with pytest.raises(InvalidProjection) as e2:
            Ex.proj(1, h_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e2.value)

    def test_parameterized_prop_projection_prop_field_allowed(self):
        """And (parameterized Prop structure with Prop fields) still projects cleanly."""
        b, h1, h2 = names("b", "h1", "h2")
        b2, b3 = W_BVar(2), W_BVar(3)
        And = Name.simple("And")
        And_intro = And.child("intro")
        And_type = forall(a.binder(type=PROP), b.binder(type=PROP))(PROP)
        And_intro_type = forall(
            a.binder(type=PROP),
            b.binder(type=PROP),
            h1.binder(type=b1),
            h2.binder(type=b1),
        )(And.app(b3, b2))
        And_intro_decl = And_intro.constructor(
            type=And_intro_type, num_params=2, num_fields=2, induct=And,
        )
        And_decl = And.inductive(
            type=And_type, constructors=[And_intro_decl], num_params=2,
        )
        P_decl = Name.simple("P").axiom(type=PROP)
        Q_decl = Name.simple("Q").axiom(type=PROP)
        pq_decl = Name.simple("pq").axiom(type=And.app(P_decl.const(), Q_decl.const()))
        env = Environment.having([And_decl, And_intro_decl, P_decl, Q_decl, pq_decl])
        assert And.proj(0, pq_decl.const()).infer(env) == P_decl.const()
        assert And.proj(1, pq_decl.const()).infer(env) == Q_decl.const()

    def test_whnf_aliased_parameterized_prop_projection_rejected(self):
        """A parameterized Prop structure whose type goes through a def alias is caught."""
        MyPred = Name.simple("MyPred").definition(
            type=W_LEVEL_ZERO.succ().succ().sort(),
            value=forall(a.binder(type=TYPE))(PROP),
        )
        Box = Name.simple("Box")
        Box_mk = Box.child("mk")
        Box_mk_type = forall(a.binder(type=TYPE), x.binder(type=b0))(Box.app(b1))
        Box_mk_decl = Box_mk.constructor(
            type=Box_mk_type, num_params=1, num_fields=1, induct=Box,
        )
        Box_decl = Box.inductive(
            type=MyPred.const(), constructors=[Box_mk_decl], num_params=1,
        )
        nat_decl = NAT.name.inductive(type=TYPE)
        b_decl = Name.simple("b").axiom(type=Box.app(NAT))
        env = Environment.having([nat_decl, MyPred, Box_decl, Box_mk_decl, b_decl])
        with pytest.raises(InvalidProjection) as e:
            Box.proj(0, b_decl.const()).infer(env)
        assert "cannot project a non-propositional field" in str(e.value)

    def test_indexed_inductive_projection_rejected(self):
        """Projecting from a single-ctor indexed inductive is rejected."""
        nat_decl = NAT.name.inductive(type=TYPE)
        Idx = Name.simple("Idx")
        Idx_mk = Idx.child("mk")
        Idx_type = forall(x.binder(type=NAT))(TYPE)
        Idx_mk_type = forall(x.binder(type=NAT))(Idx.app(b0))
        Idx_mk_decl = Idx_mk.constructor(
            type=Idx_mk_type, num_params=0, num_fields=1, induct=Idx,
        )
        Idx_decl = Idx.inductive(
            type=Idx_type, constructors=[Idx_mk_decl], num_params=0, num_indices=1,
        )
        v_decl = Name.simple("v").axiom(type=Idx.app(W_LitNat.int(0)))
        env = Environment.having([nat_decl, Idx_decl, Idx_mk_decl, v_decl])
        with pytest.raises(InvalidProjection) as e:
            Idx.proj(0, v_decl.const()).infer(env)
        assert "index" in str(e.value)

    def test_polymorphic_sort_structure_projection(self):
        """Wrap.{u} (α : Sort u) : Sort u allows Type at u=1 and Prop at u=0."""
        u = Name.simple("u")
        u_lvl = u.as_level_param()
        Wrap = Name.simple("Wrap")
        Wrap_mk = Wrap.child("mk")
        Wrap_type = forall(a.binder(type=u_lvl.sort()))(u_lvl.sort())
        Wrap_mk_type = forall(a.binder(type=u_lvl.sort()), x.binder(type=b0))(
            Wrap.const([u_lvl]).app(b1),
        )
        Wrap_mk_decl = Wrap_mk.constructor(
            levels=[u], type=Wrap_mk_type, num_params=1, num_fields=1, induct=Wrap,
        )
        Wrap_decl = Wrap.inductive(
            levels=[u], type=Wrap_type, constructors=[Wrap_mk_decl], num_params=1,
        )
        nat_decl = NAT.name.inductive(type=TYPE)
        P_decl = Name.simple("P").axiom(type=PROP)
        w_nat = Name.simple("wn").axiom(type=Wrap.const([W_LEVEL_ZERO.succ()]).app(NAT))
        w_prop = Name.simple("wp").axiom(type=Wrap.const([W_LEVEL_ZERO]).app(P_decl.const()))
        env = Environment.having([nat_decl, P_decl, Wrap_decl, Wrap_mk_decl, w_nat, w_prop])
        assert Wrap.proj(0, w_nat.const()).infer(env) == NAT
        assert Wrap.proj(0, w_prop.const()).infer(env) == P_decl.const()
