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
    BVar,
    LitNat,
    LitStr,
    Name,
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

    def test_infer_lambda_skips_open_and_bind_on_unused_body(self):
        y, z = names("y", "z")
        nat_decl = NAT.name.inductive(type=TYPE)
        P = Name.simple("P").axiom(type=arrow(NAT, TYPE))
        mkP = Name.simple("mkP").axiom(
            type=forall(x.binder(NAT))(P.const().app(b0)),
        )
        p0 = Name.simple("p0").axiom(type=P.const().app(LitNat.int(0)))
        env = Environment.having([nat_decl, P, mkP, p0])

        with env.checker() as m:
            store = m.arena
            # 1. Direct single unused lambda skips `_open_fvar` (no new fvar leaf
            #    and no entry in `m._fvars`).
            store.import_expr(TYPE)
            lam_direct = fun(x.binder(NAT))(LitNat.int(0))
            h_direct = store.import_expr(lam_direct)
            nleaves_before = store.nleaves
            fvars_before = m._fvars.size
            ty_direct = m.infer(h_direct, True)
            assert store.nleaves == nleaves_before
            assert m._fvars.size == fvars_before
            assert m.export_expr(ty_direct) == forall(x.binder(NAT))(NAT)

            # 2. Single unused lambda separated from outer lambda by a `let`
            #    (so the inner `fun y` genuinely takes the single-lambda fast
            #    path with `loose_bvar_range(body) == 0` while its inferred
            #    body type `P x` still mentions the outer fvar!).
            lam_let_inner = fun(x.binder(NAT))(
                z.let(
                    type=NAT,
                    value=LitNat.int(0),
                    body=fun(y.binder(NAT))(mkP.const().app(BVar(2))),
                ),
            )
            h_let_inner = store.import_expr(lam_let_inner)
            ty_let_inner = m.infer(h_let_inner, True)
            assert m.export_expr(ty_let_inner) == forall(x.binder(NAT))(
                forall(y.binder(NAT))(P.const().app(BVar(1))),
            )

            # 3. Single unused lambda still checks that its domain is a Sort!
            bad_single = fun(x.binder(LitNat.int(0)))(LitNat.int(1))
            with pytest.raises(NotASort):
                m.infer(store.import_expr(bad_single), True)

            # 4. Multi-lambda telescope with dependent domain (`P x`) and closed body.
            lam_multi = fun(x.binder(NAT), y.binder(P.const().app(b0)))(p0.const())
            ty_multi = m.infer(store.import_expr(lam_multi), True)
            assert m.export_expr(ty_multi) == forall(
                x.binder(NAT), y.binder(P.const().app(b0)),
            )(P.const().app(LitNat.int(0)))

            # 5. Nested multi-lambda inside an outer lambda + `let`, where the
            #    inner telescope body is closed w.r.t. its own 2 binders (`lbr == 0`)
            #    but references the outer fvar (so its inferred type depends on `x`).
            lam_nested_multi = fun(x.binder(NAT))(
                z.let(
                    type=NAT,
                    value=LitNat.int(0),
                    body=fun(y.binder(NAT), x.binder(NAT))(
                        mkP.const().app(BVar(3)),
                    ),
                ),
            )
            ty_nested_multi = m.infer(store.import_expr(lam_nested_multi), True)
            assert m.export_expr(ty_nested_multi) == forall(x.binder(NAT))(
                forall(y.binder(NAT), x.binder(NAT))(P.const().app(BVar(2))),
            )

            # 6. Multi-lambda telescope with invalid dependent domain still fails!
            bad_multi = fun(x.binder(NAT), y.binder(LitNat.int(0)))(LitNat.int(1))
            with pytest.raises(NotASort):
                m.infer(store.import_expr(bad_multi), True)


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
        N_decl = N.inductive(
            type=TYPE, constructors=[zero_decl, succ_decl], has_projections=True,
        )
        env = Environment.having([N_decl])
        proj = N_decl.proj(0, zero_decl.const())
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection N.0: N is not a structure (it has 2 constructors)"

    def test_no_projections_flag_rejected(self):
        N = Name.simple("N")
        mk = N.child("mk").constructor(type=arrow(NAT, N.const()))
        N_decl = N.inductive(type=TYPE, constructors=[mk], has_projections=False)
        env = Environment.having([NAT.name.axiom(type=TYPE), N_decl])
        proj = N_decl.proj(0, mk.app(LitNat.int(0)))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection N.0: N does not support projections"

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
        # Declaring `hasProjections=true` on a Prop inductive with a Type field is rejected.
        bad_decl = Foo.structure(
            type=PROP, constructor=mk, is_impredicative=True,
        )
        assert list(Environment.having([bad_decl]).type_check()) != []
        # With `hasProjections=false`, projecting any field is rejected.
        Foo_decl = Foo.structure(
            type=PROP, constructor=mk, is_impredicative=True,
            has_projections=False, has_eta=False, has_large_elim=False,
        )
        q = Name.simple("q").axiom(type=Foo.const())
        env = Environment.having([Foo_decl, q])
        proj = Foo_decl.proj(1, mk.app(q.const(), PROP))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection Foo.1: Foo does not support projections"

    def test_prop_projection_through_dependent_non_prop_field_rejected(self):
        Foo = Name.simple("Foo")
        Bar = Name.simple("Bar")
        a_fv = a.binder(type=TYPE).fvar()
        mk = Foo.child("mk").constructor(
            type=forall(a_fv, x.binder(type=Bar.app(a_fv)))(Foo.const()),
        )
        Bar_decl = Bar.axiom(type=arrow(TYPE, TYPE))
        bad_decl = Foo.structure(
            type=PROP, constructor=mk, is_impredicative=True,
        )
        assert list(Environment.having([Bar_decl, bad_decl]).type_check()) != []
        Foo_decl = Foo.structure(
            type=PROP, constructor=mk, is_impredicative=True,
            has_projections=False, has_eta=False, has_large_elim=False,
        )
        b = Name.simple("b").axiom(type=Bar.app(PROP))
        env = Environment.having([Foo_decl, Bar_decl, b])
        proj = Foo_decl.proj(1, mk.app(PROP, b.const()))
        with pytest.raises(InvalidProjection) as e:
            proj.infer(env)
        assert str(e.value) == "invalid projection Foo.1: Foo does not support projections"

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
        bad_ex = Ex.structure(
            levels=[u], type=Ex_type, constructor=Ex_intro_decl,
            is_impredicative=True,
        )
        assert list(Environment.having([bad_ex]).type_check()) != []
        Ex_decl = Ex.structure(
            levels=[u], type=Ex_type, constructor=Ex_intro_decl,
            is_impredicative=True, has_projections=False,
            has_eta=False, has_large_elim=False,
        )
        True_ = Name.simple("True")
        True_decl = True_.inductive(type=PROP)
        nat_decl = NAT.name.inductive(type=TYPE)
        ex_nat_true = Ex.const([LEVEL_ONE]).app(
            NAT, fun(x.binder(type=NAT))(True_.const()),
        )
        h_decl = Name.simple("h").axiom(type=ex_nat_true)
        env = Environment.having([nat_decl, True_decl, Ex_decl, h_decl])

        # Field 0 and Field 1 both rejected because `Exists` has `hasProjections=false`.
        with pytest.raises(InvalidProjection) as e:
            Ex_decl.proj(0, h_decl.const()).infer(env)
        assert "does not support projections" in str(e.value)

        with pytest.raises(InvalidProjection) as e2:
            Ex_decl.proj(1, h_decl.const()).infer(env)
        assert "does not support projections" in str(e2.value)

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
        bad_box = Box.structure(
            type=MyPred.const(), constructor=Box_mk_decl, is_impredicative=True,
        )
        nat_decl = NAT.name.inductive(type=TYPE)
        assert list(Environment.having([nat_decl, MyPred, bad_box]).type_check()) != []
        Box_decl = Box.structure(
            type=MyPred.const(), constructor=Box_mk_decl,
            is_impredicative=True, has_projections=False,
            has_eta=False, has_large_elim=False,
        )
        b_decl = Name.simple("b").axiom(type=Box.app(NAT))
        env = Environment.having([nat_decl, MyPred, Box_decl, b_decl])
        with pytest.raises(InvalidProjection) as e:
            Box_decl.proj(0, b_decl.const()).infer(env)
        assert "does not support projections" in str(e.value)

    def test_indexed_inductive_projection_rejected(self):
        """Projecting from a single-ctor indexed inductive is rejected."""
        nat_decl = NAT.name.inductive(type=TYPE)
        Idx = Name.simple("Idx")
        x_fv = x.binder(type=NAT).fvar()
        Idx_mk_decl = Idx.child("mk").constructor(
            type=forall(x_fv)(Idx.app(x_fv)),
        )
        Idx_decl = Idx.inductive(
            type=arrow(NAT, TYPE), constructors=[Idx_mk_decl],
            num_indices=1, has_projections=True,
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
                InvalidProjection.NO_PROJECTIONS, S, 0, NAT,
            ),
        ) == "invalid projection S.0: S does not support projections"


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
            "_raise_open_arg_mismatch",
            "_infer_open_app",
            "_infer_open_lambda",
            "_infer_open_forall",
            "_infer_open_let",
        )
        for name in expected:
            assert name in _InferOpenMixin.__dict__, name
            assert name in _InferMixin.__dict__, name
            assert name in KernelChecker.__dict__, name
        for cold_name in ("_infer_open_not_a_function", "_raise_open_arg_mismatch"):
            assert getattr(
                _InferMixin.__dict__[cold_name],
                "_dont_inline_",
                False,
            )
            assert getattr(
                KernelChecker.__dict__[cold_name],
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

    def test_open_app_dependent_plen_batching_and_whnf(self):
        from rpylean.objects import HINT_ABBREV, Name

        y = Name.simple("y")
        nat_decl = NAT.name.inductive(type=TYPE)
        str_decl = STRING.name.inductive(type=TYPE)
        # Dependent telescope returning a BVar, a dependent App, and a WHNF Pi.
        # `idT : ∀ (A : Type) (x : A), A`
        A = Name.simple("A").binder(type=TYPE)
        id_t = Name.simple("idT").axiom(type=forall(A, x.binder(type=b0))(b1))
        # `P : Nat -> Type` and `mkP : ∀ (a : Nat) (b : Nat) (h : P a), P b`
        P = Name.simple("P").axiom(type=arrow(NAT, TYPE))
        mk_p = Name.simple("mkP").axiom(
            type=forall(
                x.binder(type=NAT),
                y.binder(type=NAT),
                Name.simple("h").binder(type=P.const().app(b1)),
            )(P.const().app(b1)),
        )
        # `mkP_alias : ∀ (a : Nat), Alias a` where `Alias a := ∀ (b : Nat), P a -> P b`
        alias_decl = Name.simple("Alias").definition(
            type=arrow(NAT, TYPE),
            value=fun(x.binder(type=NAT))(
                forall(y.binder(type=NAT))(arrow(P.const().app(b1), P.const().app(b0))),
            ),
            hint=HINT_ABBREV,
        )
        mk_p_whnf = Name.simple("mkPWhnf").axiom(
            type=forall(x.binder(type=NAT))(alias_decl.const().app(b0)),
        )
        p0 = Name.simple("p0").axiom(type=P.const().app(LitNat.int(0)))
        env = Environment.having(
            [nat_decl, str_decl, id_t, P, mk_p, alias_decl, mk_p_whnf, p0],
        )

        with env.checker() as m:
            store = m.arena
            ctx = []
            h_nat = store.import_expr(NAT)
            h_zero = store.import_expr(LitNat.int(0))
            chain = m._push(ctx, 0, h_zero)
            chain = m._push(ctx, chain, h_nat)
            # ctx = [Nat (b0), 0 (b1)]

            # BVar domain + BVar return type with plen > 1
            h_id = store.import_expr(id_t.const().app(b0, b1))
            assert m.export_expr(m._infer_open_app(h_id, ctx, chain, True)) == NAT
            assert m.export_expr(m._infer_open_app(h_id, ctx, chain, False)) == NAT

            # Dependent domain checked via inst_eq_buf + dependent return type
            h_mkp = store.import_expr(
                mk_p.const().app(b1, LitNat.int(1), p0.const()),
            )
            assert m.export_expr(m._infer_open_app(h_mkp, ctx, chain, True)) == (
                P.const().app(LitNat.int(1))
            )

            # Dependent domain mismatch raises TypeMismatch with materialized arg
            h_bad_mkp = store.import_expr(
                mk_p.const().app(LitNat.int(1), b1, p0.const()),
            )
            with pytest.raises(TypeMismatch):
                m._infer_open_app(h_bad_mkp, ctx, chain, True)

            # Pending plen flushed before WHNF unfolding of `Alias a`
            h_whnf = store.import_expr(
                mk_p_whnf.const().app(b1, LitNat.int(1), p0.const()),
            )
            assert m.export_expr(m._infer_open_app(h_whnf, ctx, chain, True)) == (
                P.const().app(LitNat.int(1))
            )

            # NotAFunction after a dependent argument was materialized in-place
            h_over = store.import_expr(
                id_t.const().app(b0, b1, LitNat.int(2)),
            )
            with pytest.raises(NotAFunction) as exc_info:
                m._infer_open_app(h_over, ctx, chain, True)
            assert exc_info.value.expr == id_t.const().app(NAT, LitNat.int(0))
            assert exc_info.value.inferred_type == NAT
            assert store._spine_top == 0

            # Multi-arg NotAFunction when check=False after dependent arg
            with pytest.raises(NotAFunction):
                m._infer_open_app(h_over, ctx, chain, False)
            assert store._spine_top == 0
            m._pop(ctx, 2)

    def test_open_app_heavy_non_dependent_arg_whnf_plen2_defeq_and_traced(self):
        from rpylean.objects import HINT_ABBREV, BVar, Name

        y = Name.simple("y")
        nat_decl = NAT.name.inductive(type=TYPE)
        P = Name.simple("P").axiom(type=arrow(NAT, TYPE))
        # `idNat x := x` for def_eq unfolding after inst_eq_buf miss.
        id_nat = Name.simple("idNat").definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(b0),
            hint=HINT_ABBREV,
        )
        # `mkP2 : ∀ (a : Nat) (b : Nat) (h : P (idNat a)), P b`
        mk_p2 = Name.simple("mkP2").axiom(
            type=forall(
                x.binder(type=NAT),
                y.binder(type=NAT),
                Name.simple("h").binder(type=P.const().app(id_nat.const().app(b1))),
            )(P.const().app(b1)),
        )
        # `Alias2 a b := P a -> P b` (forces flushing plen == 2 before WHNF).
        alias2 = Name.simple("Alias2").definition(
            type=arrow(NAT, NAT, TYPE),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                arrow(P.const().app(b1), P.const().app(b0)),
            ),
            hint=HINT_ABBREV,
        )
        mk_whnf2 = Name.simple("mkWhnf2").axiom(
            type=forall(x.binder(type=NAT), y.binder(type=NAT))(
                alias2.const().app(b1, b0),
            ),
        )
        # `useFn : ∀ (T : Type) (f : T) (x : Nat), Nat` (BVar fn_type before WHNF).
        use_fn = Name.simple("useFn").axiom(
            type=forall(
                Name.simple("T").binder(type=TYPE),
                Name.simple("fn").binder(type=b0),
            )(b1),
        )
        # `choose : ∀ (a : Nat) (b : Nat) (h1 : P a) (h2 : P b), P a`
        # Note `h1` is non-dependent even though `a` and `b` are pending!
        choose = Name.simple("choose").axiom(
            type=forall(
                x.binder(type=NAT),
                y.binder(type=NAT),
                Name.simple("h1").binder(type=P.const().app(b1)),
                Name.simple("h2").binder(type=P.const().app(b1)),
            )(P.const().app(BVar(3))),
        )
        p0 = Name.simple("p0").axiom(type=P.const().app(LitNat.int(0)))
        step_p = Name.simple("stepP").axiom(
            type=forall(x.binder(type=NAT))(
                arrow(P.const().app(b0), P.const().app(b0)),
            ),
        )
        fn_nat = Name.simple("fnNat").axiom(type=arrow(NAT, NAT))
        env = Environment.having([
            nat_decl, P, id_nat, mk_p2, alias2, mk_whnf2,
            use_fn, choose, p0, step_p, fn_nat,
        ])

        with env.checker() as m:
            store = m.arena
            ctx = []
            h_zero = store.import_expr(LitNat.int(0))
            h_nat = store.import_expr(NAT)
            chain = m._push(ctx, 0, h_zero)
            chain = m._push(ctx, chain, h_nat)
            # ctx = [Nat (b0), 0 (b1)]

            # inst_eq_buf miss (`P (idNat 0)` vs `P 0`) falls back to
            # instantiate_multi_buf + def_eq unfolding and succeeds.
            h_defeq = store.import_expr(
                mk_p2.const().app(b1, LitNat.int(1), p0.const()),
            )
            assert m.export_expr(m._infer_open_app(h_defeq, ctx, chain, True)) == (
                P.const().app(LitNat.int(1))
            )

            # Flushing plen == 2 before WHNF unfolding of `Alias2 a b`.
            h_w2 = store.import_expr(
                mk_whnf2.const().app(b1, LitNat.int(1), p0.const()),
            )
            assert m.export_expr(m._infer_open_app(h_w2, ctx, chain, True)) == (
                P.const().app(LitNat.int(1))
            )

            # BVar `fn_type` (with plen == 2) instantiated before WHNF.
            h_bvar_fn = store.import_expr(
                use_fn.const().app(arrow(NAT, NAT), fn_nat.const(), b1),
            )
            assert m.export_expr(m._infer_open_app(h_bvar_fn, ctx, chain, True)) == NAT

            # Heavy open non-dependent proof arg after dependent type params
            # must NOT be materialized (check=True and check=False).
            heavy = p0.const()
            for _ in range(300):
                heavy = step_p.const().app(b1, heavy)
            h_heavy = store.import_expr(heavy)
            assert store.is_heavy(h_heavy)
            assert store.loose_bvar_range(h_heavy) > 0
            h_choose = store.import_expr(
                choose.const().app(b1, b1, heavy, p0.const()),
            )
            from rpylean._kernel._ll import _pack_key

            hk = _pack_key(h_heavy, chain, 0)
            res_true = m._infer_open_app(h_choose, ctx, chain, True)
            assert m.export_expr(res_true) == P.const().app(LitNat.int(0))
            assert store._multi_memo.get_packed(hk, h_heavy, chain, 0) == 0
            res_false = m._infer_open_app(h_choose, ctx, chain, False)
            assert m.export_expr(res_false) == P.const().app(LitNat.int(0))
            assert store._multi_memo.get_packed(hk, h_heavy, chain, 0) == 0

            # `_infer_open_let` with `infer_expected` fast paths (App & Lambda)
            h_let_ok = store.import_expr(
                x.let(
                    type=P.const().app(b1),
                    value=mk_p2.const().app(b1, b1, p0.const()),
                    body=b0,
                ),
            )
            assert m.export_expr(
                m._infer_open_let(h_let_ok, ctx, chain, True),
            ) == P.const().app(LitNat.int(0))
            h_let_lam = store.import_expr(
                x.let(
                    type=arrow(NAT, NAT),
                    value=fun(y.binder(type=NAT))(b0),
                    body=b0,
                ),
            )
            assert m.export_expr(
                m._infer_open_let(h_let_lam, ctx, chain, True),
            ) == arrow(NAT, NAT)
            m._pop(ctx, 2)

        # Traced (`def_eq_hooked=True`) dependent `plen > 0` domain must skip
        # `inst_eq_buf` and record the argcheck trace.
        tracer = StreamTracer()
        traced_env = Environment.having([nat_decl, P, id_nat, mk_p2, p0], tracer=tracer)
        with traced_env.checker() as tm:
            tstore = tm.arena
            tctx = []
            tchain = tm._push(tctx, 0, tstore.import_expr(LitNat.int(0)))
            tchain = tm._push(tctx, tchain, tstore.import_expr(NAT))
            th = tstore.import_expr(mk_p2.const().app(b1, LitNat.int(1), p0.const()))
            assert tm.export_expr(tm._infer_open_app(th, tctx, tchain, True)) == (
                P.const().app(LitNat.int(1))
            )
            assert "mkP2 #2" in tracer.argchecks
            tm._pop(tctx, 2)
