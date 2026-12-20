"""
Tests for weak head normal form (WHNF) reduction.
"""

from textwrap import dedent

from rpylean._display._tokens import BufferTokenWriter
from rpylean.environment import Environment, StreamTracer, Tracer
from rpylean.objects import (
    BOOL_FALSE,
    BOOL_TRUE,
    LEVEL_ONE,
    NAT,
    NAT_ADD,
    NAT_BEQ,
    NAT_BLE,
    NAT_DIV,
    NAT_GCD,
    NAT_LAND,
    NAT_LOR,
    NAT_MOD,
    NAT_MUL,
    NAT_POW,
    NAT_SHIFT_LEFT,
    NAT_SHIFT_RIGHT,
    NAT_SUB,
    NAT_SUCC,
    NAT_XOR,
    NAT_ZERO,
    PROP,
    TYPE,
    App,
    BVar,
    LitNat,
    LitStr,
    Name,
    Quotient,
    arrow,
    forall,
    fun,
    names,
    syntactic_eq,
)


class _CollectingTracer(Tracer):
    """Tracer that records each form seen during WHNF reduction."""

    def __init__(self):
        Tracer.__init__(self)
        self.recording = True
        self.writes = True
        self.steps = []

    def whnf_step(self, expr, declarations):
        self.steps.append(expr)


Quot = Name.simple("Quot")
S, a, b, f, x, y, z = names("S", "a", "b", "f", "x", "y", "z")
b0, b1, b2, b3 = BVar(0), BVar(1), BVar(2), BVar(3)
u, v = Name.simple("u").level(), Name.simple("v").level()


class TestFVar(object):
    def test_already_whnf(self):
        fvar = x.binder(type=NAT).fvar()
        assert fvar.whnf(Environment.EMPTY) is fvar


class TestLitStr(object):
    def test_already_whnf(self):
        lit = LitStr("hello")
        assert lit.whnf(Environment.EMPTY) is lit


class TestLitNat(object):
    def test_already_whnf(self):
        lit = LitNat.int(42)
        assert lit.whnf(Environment.EMPTY) is lit


class TestSort(object):
    def test_already_whnf(self):
        assert TYPE.whnf(Environment.EMPTY) is TYPE
        assert PROP.whnf(Environment.EMPTY) is PROP

        sort_u = u.sort()
        assert sort_u.whnf(Environment.EMPTY) is sort_u


class TestLambda(object):
    def test_already_whnf(self):
        lam = fun(x.binder(type=NAT))(b0)
        assert lam.whnf(Environment.EMPTY) is lam

    def test_body_not_reduced(self):
        # f := fun x ↦ x
        f_decl = Name.simple("f").definition(
            type=forall(x.binder(type=NAT))(NAT),
            value=fun(x.binder(type=NAT))(b0),
        )
        env = Environment.having([f_decl])

        # fun y ↦ f y - the body contains an application that could reduce
        lam = fun(y.binder(type=NAT))(f_decl.const().app(b0))
        assert lam.whnf(env) is lam


class TestForAll(object):
    def test_already_whnf(self):
        fa = forall(x.binder(type=NAT))(NAT)
        assert fa.whnf(Environment.EMPTY) is fa


class TestConst(object):
    def test_axiom_already_whnf(self):
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])
        const = a_decl.const()
        assert const.whnf(env) is const

    def test_definition_unfolds_to_value(self):
        # a := b
        b_decl = b.axiom(type=NAT)
        a_decl = a.definition(type=NAT, value=b_decl.const())
        env = Environment.having([a_decl, b_decl])

        assert syntactic_eq(a_decl.const().whnf(env), b_decl.const())

    def test_nested_definitions_fully_reduce(self):
        # c is an axiom
        # b := c
        # a := b
        # a.whnf gives c
        c_decl = Name.simple("c").axiom(type=NAT)
        b_decl = b.definition(type=NAT, value=c_decl.const())
        a_decl = a.definition(type=NAT, value=b_decl.const())
        env = Environment.having([a_decl, b_decl, c_decl])

        assert syntactic_eq(a_decl.const().whnf(env), c_decl.const())

    def test_opaque_declaration_does_not_unfold(self):
        b_decl = b.axiom(type=NAT)
        a_decl = a.opaque(type=NAT, value=b_decl.const())
        env = Environment.having([a_decl, b_decl])

        const = a_decl.const()
        assert const.whnf(env) is const


class TestApp(object):
    """App.whnf performs beta reduction when head is a lambda."""

    def test_app_of_axiom_is_whnf(self):
        """Application of axiom (non-lambda) is already in WHNF."""
        f_decl = f.axiom(type=forall(x.binder(type=NAT))(NAT))
        a_decl = a.axiom(type=NAT)
        env = Environment.having([f_decl, a_decl])

        app = f_decl.const().app(a_decl.const())
        # Can't reduce - f is an axiom, not a lambda
        assert syntactic_eq(app.whnf(env), app)

    def test_beta_reduction(self):
        """(fun x ↦ x) a reduces to a."""
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])

        identity = fun(x.binder(type=NAT))(b0)
        app = identity.app(a_decl.const())

        assert syntactic_eq(app.whnf(env), a_decl.const())

    def test_beta_reduction_via_delta(self):
        """f a reduces to a when f := fun x ↦ x."""
        a_decl = a.axiom(type=NAT)
        f_decl = f.definition(
            type=forall(x.binder(type=NAT))(NAT),
            value=fun(x.binder(type=NAT))(b0),
        )
        env = Environment.having([f_decl, a_decl])

        app = f_decl.const().app(a_decl.const())

        # f unfolds to identity, then beta reduces
        assert syntactic_eq(app.whnf(env), a_decl.const())

    def test_nested_beta_reduction(self):
        """(fun x ↦ fun y ↦ x) a b reduces to a."""
        a_decl = a.axiom(type=NAT)
        b_decl = b.axiom(type=NAT)
        env = Environment.having([a_decl, b_decl])

        # fun x ↦ fun y ↦ x (returns first argument)
        const_fn = fun(x.binder(type=NAT), y.binder(type=NAT))(b1)
        app = const_fn.app(a_decl.const(), b_decl.const())

        assert syntactic_eq(app.whnf(env), a_decl.const())

    def test_partial_application(self):
        """(fun x y ↦ x) a reduces to fun y ↦ a."""
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])

        const_fn = fun(x.binder(type=NAT), y.binder(type=NAT))(b1)
        partial = const_fn.app(a_decl.const())

        # fun y ↦ a
        expected = fun(y.binder(type=NAT))(a_decl.const())
        assert syntactic_eq(partial.whnf(env), expected)

    def test_app_preserves_reduced_fn_when_not_further_reducible(self):
        """
        When ((fun _ => g) x) beta-reduces to g (an axiom), applying another
        argument should give (g y), not the original expression.

        Regression test: Previously, when the head reduced via beta to a constant
        that couldn't be further delta-reduced, whnf returned the original
        expression instead of the partially-reduced one.
        """
        # g is an axiom (can't be delta-reduced)
        g_decl = Name.simple("g").axiom(type=forall(x.binder(type=NAT))(NAT))
        a_decl = a.axiom(type=NAT)
        env = Environment.having([g_decl, a_decl])

        # ((fun _ => g) a b).whnf should give (g b)
        # First beta: (fun _ => g) a => g
        # Then we have (g b)
        inner = fun(x.binder(type=NAT))(g_decl.const())  # fun _ => g
        app = inner.app(a_decl.const()).app(a_decl.const())  # ((fun _ => g) a) a
        reduced = app.whnf(env)

        expected = g_decl.const().app(a_decl.const())  # g a
        assert syntactic_eq(reduced, expected)


class TestLet(object):
    def test_zeta(self):
        """
        let x := a in x reduces to a.
        """
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])

        let_expr = x.let(type=NAT, value=a_decl.const(), body=b0)

        assert syntactic_eq(let_expr.whnf(env), a_decl.const())

    def test_nested(self):
        """
        let x := a in let y := x in y reduces to a.
        """
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])

        inner_let = y.let(type=NAT, value=b0, body=b0)  # let y := x in y
        outer_let = x.let(type=NAT, value=a_decl.const(), body=inner_let)

        assert syntactic_eq(outer_let.whnf(env), a_decl.const())


class TestProj(object):
    def test_stuck_proj_returns_self(self):
        # Projection on a struct that doesn't reduce to a constructor is
        # already in WHNF — the head is `Proj` over a non-ctor head. The
        # struct's reduction is cached internally so subsequent whnf calls
        # don't redo the work, but the Proj instance itself is unchanged
        # (struct_expr is immutable; required for `Proj` hash-consing).
        a_decl = a.axiom(type=NAT)
        f_decl = f.definition(type=NAT, value=a_decl.const())
        env = Environment.having([a_decl, f_decl])

        proj = S.proj(field_index=0, struct_expr=f_decl.const())

        assert proj.whnf(env) is proj

    def test_extracts_field_from_constructor(self):
        """
        Projection reduction (structural iota) extracts a field from a
        constructor application.

        Model a structure with one type parameter and one field:

            structure Foo (α : Type) where
              val : α

        Then verify that proj(Foo, 0, Foo.mk Nat myVal) reduces to myVal.
        """
        Foo = Name.simple("Foo")
        a_fv = a.implicit_binder(type=TYPE).fvar()
        mk_decl = Foo.child("mk").constructor(
            type=forall(a_fv, x.binder(type=a_fv))(Foo.app(a_fv)),
            num_params=1,
        )
        foo_type = Foo.structure(type=arrow(TYPE, TYPE), constructor=mk_decl)
        myVal_decl = Name.simple("myVal").axiom(type=NAT)

        env = Environment.having([foo_type, myVal_decl])

        ctor_app = mk_decl.app(NAT, myVal_decl.const())
        proj = foo_type.proj(0, ctor_app)

        assert syntactic_eq(proj.whnf(env), myVal_decl.const())

    def test_extracts_second_field_from_constructor(self):
        """
        Verify that projection of field index 1 extracts the second field.

            structure Pair (α β : Type) where
              fst : α
              snd : β

        Then proj(Pair, 1, Pair.mk Nat Nat a b) reduces to b.
        """
        Pair = Name.simple("Pair")
        alpha_fv = Name.simple("alpha").implicit_binder(type=TYPE).fvar()
        beta_fv = Name.simple("beta").implicit_binder(type=TYPE).fvar()
        mk_decl = Pair.child("mk").constructor(
            type=forall(alpha_fv, beta_fv, x.binder(type=alpha_fv), y.binder(type=beta_fv))(
                Pair.app(alpha_fv, beta_fv),
            ),
            num_params=2,
        )
        pair_type = Pair.structure(type=arrow(TYPE, TYPE, TYPE), constructor=mk_decl)

        a_decl = a.axiom(type=NAT)
        b_axiom = b.axiom(type=NAT)
        env = Environment.having([pair_type, a_decl, b_axiom])

        ctor_app = mk_decl.app(NAT, NAT, a_decl.const(), b_axiom.const())

        assert syntactic_eq(pair_type.proj(1, ctor_app).whnf(env), b_axiom.const())
        assert syntactic_eq(pair_type.proj(0, ctor_app).whnf(env), a_decl.const())

    def test_projection_through_definition(self):
        """
        Projection reduces through a definition to extract a field.

        This models the real-world pattern where a typeclass instance
        (like instLTNat) is a definition whose value is a constructor
        application.

            structure Foo where
              val : Nat

            def myInst : Foo := Foo.mk myVal

            proj(Foo, 0, myInst) should reduce to myVal
        """
        Foo = Name.simple("Foo")
        mk_decl = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        foo_type = Foo.structure(type=TYPE, constructor=mk_decl)

        myVal_decl = Name.simple("myVal").axiom(type=NAT)
        myInst_decl = Name.simple("myInst").definition(
            type=Foo.const(),
            value=mk_decl.app(myVal_decl.const()),
        )

        env = Environment.having([foo_type, myVal_decl, myInst_decl])
        proj = foo_type.proj(0, myInst_decl.const())
        assert syntactic_eq(proj.whnf(env), myVal_decl.const())

    def test_multilayer_delegate_ctor_let_and_proj_wrapper_chain(self):
        """
        Exercise multi-layer `DelegateCB` peeling, inner `let_vals` wrapping a
        nested `_CtorBody`, and zero-alloc `simple_proj` wrapper chains inside
        `_try_proj_fused` (both reducing and stuck).
        """
        Inner, Mid, Outer = names("Inner", "Mid", "Outer")

        inner_mk = Inner.child("mk").constructor(type=arrow(NAT, NAT, Inner.const()))
        inner_ty = Inner.structure(type=TYPE, constructor=inner_mk)
        mid_mk = Mid.child("mk").constructor(type=arrow(Inner.const(), NAT, Mid.const()))
        mid_ty = Mid.structure(type=TYPE, constructor=mid_mk)
        outer_mk = Outer.child("mk").constructor(type=arrow(Mid.const(), NAT, Outer.const()))
        outer_ty = Outer.structure(type=TYPE, constructor=outer_mk)

        # DirectCB with a let binding wrapping another DirectCB:
        #   mkInner (x y : Nat) := Inner.mk x y
        #   mkMidLet (x y z : Nat) := let i := mkInner x y; Mid.mk i z
        #   mkOuterDel (x y z w : Nat) := Outer.mk (mkMidLet x y z) w
        #   wrapOuter (x y z w : Nat) := mkOuterDel x y z w
        mkInner = Name.simple("mkInner").definition(
            type=arrow(NAT, NAT, Inner.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(inner_mk.app(b1, b0)),
        )
        mkMidLet = Name.simple("mkMidLet").definition(
            type=arrow(NAT, NAT, NAT, Mid.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT), z.binder(type=NAT))(
                a.let(
                    type=Inner.const(),
                    value=mkInner.app(b2, b1),
                    body=mid_mk.app(b0, b1),
                ),
            ),
        )
        mkOuterDel = Name.simple("mkOuterDel").definition(
            type=arrow(NAT, NAT, NAT, NAT, Outer.const()),
            value=fun(
                x.binder(type=NAT), y.binder(type=NAT),
                z.binder(type=NAT), f.binder(type=NAT),
            )(outer_mk.app(mkMidLet.app(b3, b2, b1), b0)),
        )
        wrapOuter = Name.simple("wrapOuter").definition(
            type=arrow(NAT, NAT, NAT, NAT, Outer.const()),
            value=fun(
                x.binder(type=NAT), y.binder(type=NAT),
                z.binder(type=NAT), f.binder(type=NAT),
            )(mkOuterDel.app(b3, b2, b1, b0)),
        )
        # Projection wrapper & identity argument-picker wrapper
        toMid = Name.simple("toMid").definition(
            type=arrow(Outer.const(), Mid.const()),
            value=fun(x.binder(type=Outer.const()))(Outer.proj(0, b0)),
        )
        toInner = Name.simple("toInner").definition(
            type=arrow(Mid.const(), Inner.const()),
            value=fun(x.binder(type=Mid.const()))(Mid.proj(0, b0)),
        )
        idOuter = Name.simple("idOuter").definition(
            type=arrow(Outer.const(), Outer.const()),
            value=fun(x.binder(type=Outer.const()))(b0),
        )

        a0 = Name.simple("a0").axiom(type=NAT)
        a1 = Name.simple("a1").axiom(type=NAT)
        a2 = Name.simple("a2").axiom(type=NAT)
        a3 = Name.simple("a3").axiom(type=NAT)
        stuck = Name.simple("stuck").axiom(type=Outer.const())

        env = Environment.having([
            inner_ty, mid_ty, outer_ty,
            mkInner, mkMidLet, mkOuterDel, wrapOuter,
            toMid, toInner, idOuter, a0, a1, a2, a3, stuck,
        ])

        w_app = wrapOuter.app(a0.const(), a1.const(), a2.const(), a3.const())
        # Field 0 -> 0 -> 1 through wrapper chain: should pick a1
        expr_f1 = Inner.proj(1, toInner.app(toMid.app(idOuter.app(w_app))))
        assert syntactic_eq(expr_f1.whnf(env), a1.const())
        # Field 0 -> 0 -> 0 through wrapper chain: should pick a0
        expr_f0 = Inner.proj(0, toInner.app(toMid.app(w_app)))
        assert syntactic_eq(expr_f0.whnf(env), a0.const())
        # Field 0 -> 1: should pick a2 (bypasses inner let entirely)
        expr_m1 = Mid.proj(1, toMid.app(w_app))
        assert syntactic_eq(expr_m1.whnf(env), a2.const())
        # Stuck projection through wrapper chain must stay stuck
        stuck_proj = Inner.proj(0, toInner.app(toMid.app(idOuter.app(stuck.const()))))
        assert stuck_proj.whnf(env) is stuck_proj


class TestIotaReduction(object):
    """Iota reduction: recursor applied to a constructor."""

    def _make_mybool_env(self, extra_decls=None):
        """
        Build a minimal environment with a Bool-like inductive type.

            inductive MyBool : Type where
              | false : MyBool
              | true : MyBool

        Plus MyBool.rec with rules for each constructor.
        Returns (env, declarations dict).
        """
        MyBool = Name.simple("MyBool")
        false_decl = MyBool.child("false").constructor(type=MyBool.const(), cidx=0)
        true_decl = MyBool.child("true").constructor(type=MyBool.const(), cidx=1)
        mybool_decl = MyBool.inductive(
            type=TYPE,
            constructors=[false_decl, true_decl],
        )
        decls = [mybool_decl, NAT.name.inductive(type=TYPE)]
        if extra_decls:
            decls.extend(extra_decls)
        env = Environment.having(decls)
        [rec_decl] = env.add_recursors(mybool_decl)
        return env, {
            "MyBool": MyBool,
            "false": false_decl.name,
            "true": true_decl.name,
            "rec": rec_decl.name,
        }

    def test_iota_direct_constructor(self):
        """Recursor applied to a direct constructor reduces."""
        z_val = Name.simple("z_val").axiom(type=NAT)
        t_val = Name.simple("t_val").axiom(type=NAT)
        env, d = self._make_mybool_env([z_val, t_val])

        motive = fun(Name.simple("_").binder(type=d["MyBool"].const()))(NAT)
        app = d["rec"].const([LEVEL_ONE]).app(
            motive, z_val.const(), t_val.const(), d["true"].const(),
        )
        assert syntactic_eq(app.whnf(env), t_val.const())

    def test_iota_major_premise_behind_definition(self):
        """
        Iota reduction succeeds when the major premise is a definition
        that WHNF-reduces to a constructor.

        This is the bug scenario: without WHNF-reducing the major premise,
        the recursor sees a Const (the definition name) instead of the
        constructor, and fails to match any rec rule.
        """
        z_val = Name.simple("z_val").axiom(type=NAT)
        t_val = Name.simple("t_val").axiom(type=NAT)
        MyBool = Name.simple("MyBool")
        myTrue_decl = Name.simple("myTrue").definition(
            type=MyBool.const(),
            value=MyBool.child("true").const(),
        )
        env, d = self._make_mybool_env([z_val, t_val, myTrue_decl])

        motive = fun(Name.simple("_").binder(type=MyBool.const()))(NAT)
        app = d["rec"].const([LEVEL_ONE]).app(
            motive, z_val.const(), t_val.const(), myTrue_decl.const(),
        )
        assert syntactic_eq(app.whnf(env), t_val.const())

    def _make_nat_env(self):
        """Build an environment with Nat, Nat.zero, Nat.succ, Nat.rec."""
        zero_decl = NAT_ZERO.name.constructor(type=NAT, cidx=0)
        succ_decl = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
        nat_decl = NAT.name.inductive(
            type=TYPE,
            constructors=[zero_decl, succ_decl],
            is_recursive=True,
        )
        env = Environment.having([nat_decl])
        [rec_decl] = env.add_recursors(nat_decl)
        return env, rec_decl

    def test_iota_natrec_on_huge_litnat_is_lazy(self):
        """Nat.rec on a huge LitNat does one constructor step instead of building a deep succ chain."""
        env, nat_rec = self._make_nat_env()

        n, ih = names("n", "ih")
        # Step: λ n ih => Nat.succ ih  (uses the IH but does not force its WHNF)
        ms = fun(n.binder(type=NAT), ih.binder(type=NAT))(NAT_SUCC.app(BVar(0)))
        motive = fun(Name.simple("_").binder(type=NAT))(NAT)

        depth = 1000000
        app = nat_rec.const([LEVEL_ONE]).app(
            motive, NAT_ZERO, ms, LitNat.int(depth),
        )

        result = app.whnf(env)
        assert isinstance(result, App) and syntactic_eq(result.fn, NAT_SUCC)


#: Native nat reduction probes only declared constants: the probe runs
#: after `whnf_core` (whose iota path looks the head up in the
#: environment), so the op must exist — as it always does in a real
#: export. The axiom type is irrelevant; only the declaration's
#: presence matters on this path.
NAT_OPS_ENV = Environment.having([
    op.name.axiom(type=NAT)
    for op in [
        NAT_ADD, NAT_SUB, NAT_MUL, NAT_POW, NAT_DIV, NAT_MOD, NAT_GCD,
        NAT_BEQ, NAT_BLE, NAT_LAND, NAT_LOR, NAT_XOR,
        NAT_SHIFT_LEFT, NAT_SHIFT_RIGHT,
    ]
])


class TestNativeNatReduction(object):
    """Native nat kernel operations reduce in WHNF without unfolding definitions."""

    def test_nat_succ_not_natively_reduced(self):
        """Nat.succ is not natively reduced; it stays as a constructor app."""
        app = NAT_SUCC.app(LitNat.int(5))
        assert app.whnf(NAT_OPS_ENV) is app

    def test_nat_add(self):
        result = NAT_ADD.app(LitNat.int(3), LitNat.int(7)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "10"

    def test_nat_sub(self):
        result = NAT_SUB.app(LitNat.int(10), LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "7"

    def test_nat_sub_underflow_is_zero(self):
        result = NAT_SUB.app(LitNat.int(3), LitNat.int(10)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "0"

    def test_nat_mul(self):
        result = NAT_MUL.app(LitNat.int(6), LitNat.int(7)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "42"

    def test_nat_pow(self):
        result = NAT_POW.app(LitNat.int(2), LitNat.int(32)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "4294967296"

    def test_nat_div(self):
        result = NAT_DIV.app(LitNat.int(10), LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "3"

    def test_nat_div_by_zero(self):
        result = NAT_DIV.app(LitNat.int(10), LitNat.int(0)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "0"

    def test_nat_mod(self):
        result = NAT_MOD.app(LitNat.int(10), LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "1"

    def test_nat_mod_by_zero(self):
        result = NAT_MOD.app(LitNat.int(10), LitNat.int(0)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "10"

    def test_nat_beq_true(self):
        result = NAT_BEQ.app(LitNat.int(5), LitNat.int(5)).whnf(NAT_OPS_ENV)
        assert syntactic_eq(result, BOOL_TRUE)

    def test_nat_beq_false(self):
        result = NAT_BEQ.app(LitNat.int(5), LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert syntactic_eq(result, BOOL_FALSE)

    def test_nat_ble_true(self):
        result = NAT_BLE.app(LitNat.int(3), LitNat.int(5)).whnf(NAT_OPS_ENV)
        assert syntactic_eq(result, BOOL_TRUE)

    def test_nat_ble_equal(self):
        result = NAT_BLE.app(LitNat.int(5), LitNat.int(5)).whnf(NAT_OPS_ENV)
        assert syntactic_eq(result, BOOL_TRUE)

    def test_nat_ble_false(self):
        result = NAT_BLE.app(LitNat.int(5), LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert syntactic_eq(result, BOOL_FALSE)

    def test_nat_shift_huge_counts(self):
        huge = LitNat.long(1 << 64)

        res_shr = NAT_SHIFT_RIGHT.app(LitNat.int(42), huge).whnf(NAT_OPS_ENV)
        assert isinstance(res_shr, LitNat)
        assert res_shr.val.str() == "0"

        res_shl_zero = NAT_SHIFT_LEFT.app(LitNat.int(0), huge).whnf(NAT_OPS_ENV)
        assert isinstance(res_shl_zero, LitNat)
        assert res_shl_zero.val.str() == "0"

        # Non-zero shiftLeft past the cap declines cleanly instead of overflowing.
        capped = NAT_SHIFT_LEFT.app(LitNat.int(1), huge)
        assert capped.whnf(NAT_OPS_ENV) is capped

    def test_non_literal_arg_falls_through(self):
        """Native reduction does not fire when an arg isn't a nat value."""
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl, NAT_ADD.name.axiom(type=NAT)])
        app = NAT_ADD.app(a_decl.const(), LitNat.int(3))
        assert app.whnf(env) is app

    def test_succ_of_zero_is_a_nat_value(self):
        """Nat.succ Nat.zero is the value 1 to native reduction."""
        one = NAT_SUCC.app(NAT_ZERO)
        result = NAT_ADD.app(one, LitNat.int(3)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == "4"

    def test_long_succ_chain_is_a_nat_value(self):
        """A long Nat.succ chain is read as its value."""
        expr = NAT_ZERO
        depth = 300
        for _ in range(depth):
            expr = NAT_SUCC.app(expr)
        result = NAT_ADD.app(expr, LitNat.int(1)).whnf(NAT_OPS_ENV)
        assert isinstance(result, LitNat)
        assert result.val.str() == str(depth + 1)

    def test_projection_of_constructor_reduces(self):
        """
        When projecting a field from a constructor application, whnf should
        extract the corresponding argument.

        Given:  structure S where mk :: (fld : Nat)
        Then:   (S.mk a).fld should reduce to a
        """
        S_name = Name.simple("S")
        mk_ctor = S_name.child("mk").constructor(type=arrow(NAT, S_name.const()))
        S_inductive = S_name.structure(type=TYPE, constructor=mk_ctor)

        a_decl = a.axiom(type=NAT)
        env = Environment.having([S_inductive, a_decl])

        proj = S_inductive.proj(0, mk_ctor.app(a_decl.const()))
        assert syntactic_eq(proj.whnf(env), a_decl.const())


def test_quot_lift_reduction():
    """Quot.lift f h (Quot.mk r a) reduces to f a."""
    env = Environment.having([
        NAT.name.axiom(type=TYPE),
        a.axiom(type=NAT),
        f.axiom(type=arrow(NAT, NAT)),
        Name.simple("r").axiom(type=TYPE),
        Name.simple("h").axiom(type=TYPE),
        Quot.child("mk").quotient(
            type=TYPE, kind=Quotient.KIND_CTOR, levels=[u.name],
        ),
        Quot.child("lift").quotient(
            type=TYPE, kind=Quotient.KIND_LIFT, levels=[u.name, v.name],
        ),
    ])

    # Quot.lift {α} {r} {β} f h (Quot.mk {α} r a)
    mk_app = Quot.child("mk").const(levels=[u]).app(
        NAT, Name.simple("r").const(), a.const(),
    )
    lift_app = Quot.child("lift").const(levels=[u, v]).app(
        NAT, Name.simple("r").const(), NAT,
        f.const(), Name.simple("h").const(), mk_app,
    )

    reduced = lift_app.whnf(env)
    assert syntactic_eq(reduced, f.app(a.const()))


def test_struct_eta_reduction_on_stuck_major():
    """
    `S.rec motive minor stuck` reduces to `minor (S.proj_0 stuck) ...`
    when `S` is a single-ctor non-recursive inductive (a structure) and
    `stuck` is not a constructor application — Lean's struct-eta-on-
    casesOn rule. Mirrors the `Prod.casesOn (Poly.cancel ...)` shape
    that stalls in `Nat.Linear.ExprCnstr.denote_toNormPoly`.
    """
    Pair = Name.simple("Pair")
    fst_name, snd_name = names("fst", "snd")
    mk_decl = Pair.child("mk").constructor(type=arrow(NAT, NAT, Pair.const()))
    pair_decl = Pair.structure(type=TYPE, constructor=mk_decl)
    stuck = Name.simple("stuck").axiom(type=Pair.const())
    env = Environment.having([NAT.name.inductive(type=TYPE), pair_decl, stuck])
    [rec_decl] = env.add_recursors(pair_decl)

    # Pair.rec.{1} (fun _ => Nat) (fun fst snd => fst) stuck
    motive_lam = fun(Name.simple("_t").binder(type=Pair.const()))(NAT)
    fst_minor = fun(fst_name.binder(type=NAT), snd_name.binder(type=NAT))(b1)
    rec_app = rec_decl.const([LEVEL_ONE]).app(motive_lam, fst_minor, stuck.const())

    # After struct-eta + beta: stuck.fst (Pair's first projection).
    assert syntactic_eq(rec_app.whnf(env), pair_decl.proj(0, stuck.const()))


def test_struct_eta_inside_outer_recursor_major():
    """
    Struct-eta must also fire when the stuck structure-recursor
    application is itself the *major* of an outer recursor — the
    `_whnf_iota_chain` walk-up path, not `_whnf_core`'s. Mirrors
    `Std.Do.WP.modifyGet_EStateM`, where `EStateM.Result.rec` is stuck
    on a `Prod.casesOn (f s)` major until `(f s)` eta-expands::

        E.rec M ok_case err_case (Pair.rec M' (fun a b ↦ E.ok a) stuck)
          ≡ ok_case stuck.fst
    """
    Pair, E = names("Pair", "E")
    fst_name, snd_name, n_name, t_name = names("fst", "snd", "n", "t")
    pair_mk = Pair.child("mk").constructor(type=arrow(NAT, NAT, Pair.const()))
    pair_decl = Pair.structure(type=TYPE, constructor=pair_mk)

    # E is a two-constructor inductive (Result-like), so struct-eta
    # can never apply to `E.rec` itself: its major has to become a
    # constructor for reduction to proceed.
    ok_decl = E.child("ok").constructor(type=arrow(NAT, E.const()), cidx=0)
    err_decl = E.child("err").constructor(type=arrow(NAT, E.const()), cidx=1)
    e_decl = E.inductive(type=TYPE, constructors=[ok_decl, err_decl])

    stuck = Name.simple("stuck").axiom(type=Pair.const())
    env = Environment.having([NAT.name.inductive(type=TYPE), pair_decl, e_decl, stuck])
    [pair_rec] = env.add_recursors(pair_decl)
    [e_rec] = env.add_recursors(e_decl)

    # Pair.rec.{1} (fun _ => E) (fun fst snd => E.ok fst) stuck —
    # stuck major, so only struct-eta can reduce it (to `E.ok stuck.fst`).
    inner = pair_rec.const([LEVEL_ONE]).app(
        fun(Name.simple("_t").binder(type=Pair.const()))(E.const()),
        fun(fst_name.binder(type=NAT), snd_name.binder(type=NAT))(ok_decl.app(b1)),
        stuck.const(),
    )

    # E.rec.{1} (fun _ => Nat) (fun n => n) (fun n => n) inner
    outer = e_rec.const([LEVEL_ONE]).app(
        fun(t_name.binder(type=E.const()))(NAT),
        fun(n_name.binder(type=NAT))(b0),
        fun(n_name.binder(type=NAT))(b0),
        inner,
    )

    assert syntactic_eq(outer.whnf(env), pair_decl.proj(0, stuck.const()))


class TestTracer(object):
    """The tracer is invoked with each intermediate expression during WHNF."""

    def test_default_tracer_does_not_disturb_reduction(self):
        """WHNF returns the same result whether or not a tracer is observing."""
        a_decl = a.axiom(type=NAT)
        env = Environment.having([a_decl])
        assert syntactic_eq(a_decl.const().whnf(env), a_decl.const())

    def test_already_whnf_records_only_input(self):
        """An expression already in WHNF yields a single trace entry."""
        a_decl = a.axiom(type=NAT)
        tracer = _CollectingTracer()
        env = Environment.having([a_decl], tracer=tracer)

        const = a_decl.const()
        const.whnf(env)

        assert len(tracer.steps) == 1
        assert syntactic_eq(tracer.steps[0], const)

    def test_beta_reduction_records_each_step(self):
        """(fun x ↦ x) a reduces in one step: traces input then result."""
        a_decl = a.axiom(type=NAT)
        tracer = _CollectingTracer()
        env = Environment.having([a_decl], tracer=tracer)

        identity = fun(x.binder(type=NAT))(b0)
        app = identity.app(a_decl.const())
        app.whnf(env)

        assert len(tracer.steps) == 2
        assert syntactic_eq(tracer.steps[0], app)
        assert syntactic_eq(tracer.steps[1], a_decl.const())

    def test_delta_then_beta_records_full_chain(self):
        """f a where f := fun x ↦ x traces f a, (fun x ↦ x) a, then a."""
        a_decl = a.axiom(type=NAT)
        f_decl = f.definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(b0),
        )
        tracer = _CollectingTracer()
        env = Environment.having([f_decl, a_decl], tracer=tracer)

        app = f_decl.app(a_decl.const())
        app.whnf(env)

        assert len(tracer.steps) == 3
        assert syntactic_eq(tracer.steps[0], app)
        assert syntactic_eq(
            tracer.steps[1],
            fun(Name.ANONYMOUS.binder(type=NAT))(b0).app(a_decl.const()),
        )
        assert syntactic_eq(tracer.steps[2], a_decl.const())

    def test_definition_unfold_records_each_step(self):
        """a := b traces a then b."""
        b_decl = b.axiom(type=NAT)
        a_decl = a.definition(type=NAT, value=b_decl.const())
        tracer = _CollectingTracer()
        env = Environment.having([a_decl, b_decl], tracer=tracer)

        a_decl.const().whnf(env)

        assert len(tracer.steps) == 2
        assert syntactic_eq(tracer.steps[0], a_decl.const())
        assert syntactic_eq(tracer.steps[1], b_decl.const())

    def test_proj_nested_whnf_records_inner_steps(self):
        """
        Projection reduction whnfs its struct expression in a nested call,
        and the tracer sees the inner steps as well as the outer ones.
        """
        Foo = Name.simple("Foo")
        a_fv = a.implicit_binder(type=TYPE).fvar()
        mk_decl = Foo.child("mk").constructor(
            type=forall(a_fv, x.binder(type=a_fv))(Foo.app(a_fv)),
            num_params=1,
        )
        foo_type = Foo.structure(type=arrow(TYPE, TYPE), constructor=mk_decl)

        myVal_decl = Name.simple("myVal").axiom(type=NAT)
        # def origin := Foo.mk Nat myVal — forces a nested whnf when projected.
        origin_decl = Name.simple("origin").definition(
            type=Foo.app(NAT),
            value=mk_decl.app(NAT, myVal_decl.const()),
        )
        tracer = _CollectingTracer()
        env = Environment.having([foo_type, myVal_decl, origin_decl], tracer=tracer)

        proj = foo_type.proj(0, origin_decl.const())
        proj.whnf(env)

        # 1: outer proj input
        # 2: nested whnf on `origin` (input)
        # 3: nested whnf — `origin` deltas to `Foo.mk Nat myVal`
        # 4: outer proj iota extracts field, lands on `myVal`
        assert len(tracer.steps) == 4
        assert syntactic_eq(tracer.steps[0], proj)
        assert syntactic_eq(tracer.steps[1], origin_decl.const())
        assert syntactic_eq(tracer.steps[2], mk_decl.app(NAT, myVal_decl.const()))
        assert syntactic_eq(tracer.steps[3], myVal_decl.const())

    def test_stream_tracer_renders_each_step(self):
        """StreamTracer writes one indented `whnf <expr>` line per step."""
        b_decl = b.axiom(type=NAT)
        a_decl = a.definition(type=NAT, value=b_decl.const())
        out = BufferTokenWriter()
        env = Environment.having([a_decl, b_decl], tracer=StreamTracer(out))

        a_decl.const().whnf(env)

        assert out.getvalue().decode("utf-8") == dedent(
            u"""\
            whnf a
            whnf b
            """,
        )

    def test_stream_tracer_whnf_uses_direct_dag_without_export_expr(self):
        """StreamTracer formats WHNF steps directly from FlatDAG without calling
        `ExprArena.export_expr`, matching the AST path byte-for-byte."""
        from rpylean.kernel import ExprArena

        b_decl = b.axiom(type=NAT)
        a_decl = a.definition(type=NAT, value=b_decl.const())
        f_decl = f.definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(b0),
        )
        expr = f_decl.app(x.let(type=NAT, value=a_decl.const(), body=b0))
        decls = [a_decl, b_decl, f_decl]

        out_dag = BufferTokenWriter()
        env_dag = Environment.having(decls, tracer=StreamTracer(out_dag))

        out_ast = BufferTokenWriter()
        tracer_ast = StreamTracer(out_ast)
        tracer_ast.writes_dag = False
        env_ast = Environment.having(decls, tracer=tracer_ast)

        export_calls = [0]
        orig_export = ExprArena.export_expr

        def spy_export(self, h):
            export_calls[0] += 1
            return orig_export(self, h)

        try:
            ExprArena.export_expr = spy_export
            try:
                with env_dag.checker() as checker:
                    h = checker.arena.import_expr(expr)
                    res_h = checker.whnf(h)
                    assert res_h == checker.arena.import_expr(b_decl.const())
            finally:
                ExprArena.export_expr = orig_export

            assert export_calls[0] == 0

            with env_ast.checker() as checker:
                h = checker.arena.import_expr(expr)
                res_h = checker.whnf(h)
                assert res_h == checker.arena.import_expr(b_decl.const())

            assert out_dag.getvalue() == out_ast.getvalue()
            assert "whnf" in out_dag.getvalue()
        finally:
            env_dag.close()
            env_ast.close()


def test_quot_lift_inside_recursor_major():
    """
    A `Quot.lift` redex must reduce when it sits in a recursor's major
    position. `Quot.lift` is not a recursor, so it never becomes a
    frame in `_whnf_iota_chain`'s descent — the chain's inner loop has
    to fire it directly, or the whole major chain dead-ends (the shape
    of every `Polynomial.natDegree (0 : Polynomial R) ≡ 0` obligation
    in Mathlib, which reduces through `Multiset`'s `Quot`).

        E.rec M ok_case err_case (Quot.lift (fun n ↦ E.ok n) h (Quot.mk r a))
          ≡ ok_case a
    """
    E = Name.simple("E")
    n_name, t_name = names("n", "t")
    ok_decl = E.child("ok").constructor(type=arrow(NAT, E.const()), cidx=0)
    err_decl = E.child("err").constructor(type=arrow(NAT, E.const()), cidx=1)
    e_decl = E.inductive(type=TYPE, constructors=[ok_decl, err_decl])

    a_decl = a.axiom(type=NAT)
    r_decl = Name.simple("r").axiom(type=TYPE)
    h_decl = Name.simple("h").axiom(type=TYPE)
    env = Environment.having([
        NAT.name.inductive(type=TYPE),
        e_decl, a_decl, r_decl, h_decl,
        Quot.child("mk").quotient(
            type=TYPE, kind=Quotient.KIND_CTOR, levels=[u.name],
        ),
        Quot.child("lift").quotient(
            type=TYPE, kind=Quotient.KIND_LIFT, levels=[u.name, v.name],
        ),
    ])
    [e_rec] = env.add_recursors(e_decl)

    # Quot.lift {Nat} {r} {E} (fun n ↦ E.ok n) h (Quot.mk {Nat} r a)
    mk_app = Quot.child("mk").const([LEVEL_ONE]).app(
        NAT, r_decl.const(), a_decl.const(),
    )
    lift_app = Quot.child("lift").const([LEVEL_ONE, LEVEL_ONE]).app(
        NAT, r_decl.const(), E.const(),
        fun(n_name.binder(type=NAT))(ok_decl.app(b0)),
        h_decl.const(), mk_app,
    )

    # E.rec.{1} (fun _ ↦ Nat) (fun n ↦ n) (fun n ↦ n) lift_app
    outer = e_rec.const([LEVEL_ONE]).app(
        fun(t_name.binder(type=E.const()))(NAT),
        fun(n_name.binder(type=NAT))(b0),
        fun(n_name.binder(type=NAT))(b0),
        lift_app,
    )

    assert syntactic_eq(outer.whnf(env), a_decl.const())


def test_spoofed_quot_lift_does_not_reduce():
    """Ordinary definitions named `Quot.lift`/`Quot.mk` must NOT fire quotient reduction."""
    one = LitNat.int(1)
    two = LitNat.int(2)
    qmk = Quot.child("mk").opaque(
        type=arrow(NAT, NAT, NAT, NAT),
        value=fun(a.binder(type=NAT), x.binder(type=NAT), y.binder(type=NAT))(LitNat.int(0)),
    )
    qlift = Quot.child("lift").definition(
        type=arrow(NAT, NAT, NAT, arrow(NAT, NAT), NAT, NAT, NAT),
        value=fun(
            a.binder(type=NAT), x.binder(type=NAT), y.binder(type=NAT),
            f.binder(type=arrow(NAT, NAT)),
            Name.simple("h").binder(type=NAT),
            Name.simple("q").binder(type=NAT),
        )(one),
    )
    env = Environment.having([NAT.name.inductive(type=TYPE), qmk, qlift])
    mk_app = qmk.app(LitNat.int(0), LitNat.int(0), LitNat.int(0))
    lift_app = qlift.app(
        LitNat.int(0), LitNat.int(0), LitNat.int(0),
        fun(a.binder(type=NAT))(two),
        LitNat.int(0),
        mk_app,
    )
    # Must delta-unfold to 1, NEVER quotient-reduce to 2!
    assert syntactic_eq(lift_app.whnf(env), one)
    assert env.def_eq(lift_app, one)
    assert not env.def_eq(lift_app, two)


def test_struct_eta_does_not_expand_prop_structure():
    """`_to_cnstr_when_structure` must not synthesize illegal `Proj` on a Prop structure."""
    Ex = Name.simple("Exists")
    P, w, h, t = names("P", "w", "h", "t")
    P_fv = P.binder(type=arrow(NAT, PROP)).fvar()
    w_fv = w.binder(type=NAT).fvar()
    ex_intro_decl = Ex.child("intro").constructor(
        type=forall(P_fv, w_fv, h.binder(type=P_fv.app(w_fv)))(Ex.app(P_fv)),
        num_params=1,
    )
    ex_decl = Ex.structure(
        type=arrow(arrow(NAT, PROP), PROP),
        constructor=ex_intro_decl,
        is_impredicative=True,
        has_projections=False,
        has_eta=False,
        has_large_elim=False,
    )
    pred = Name.simple("pred").axiom(type=arrow(NAT, PROP))
    stuck = Name.simple("e").axiom(type=Ex.app(pred.const()))
    Q = Name.simple("Q").axiom(type=PROP)
    env = Environment.having([NAT.name.inductive(type=TYPE), ex_decl, pred, stuck, Q])
    [ex_rec] = env.add_recursors(ex_decl)

    redex = ex_rec.app(
        pred.const(),
        fun(t.binder(type=Ex.app(pred.const())))(Q.const()),
        fun(w.binder(type=NAT), h.binder(type=pred.app(b0)))(Q.const()),
        stuck.const(),
    )
    # Must stay stuck (no illegal projection `e.0 : Nat` out of Prop `Exists`).
    res = redex.whnf(env)
    assert syntactic_eq(res, redex)
