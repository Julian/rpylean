# -*- coding: utf-8 -*-
"""
Tests for definitional equality of Lean objects.
"""

import pytest

from rpylean._display._tokens import BufferTokenWriter
from rpylean.environment import Environment, StreamTracer
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    NAT_SUCC,
    NAT_ZERO,
    PROP,
    STRING,
    TYPE,
    BVar,
    FVar,
    LitNat,
    LitStr,
    Name,
    arrow,
    forall,
    fun,
    names,
)

env = Environment.having([
    Name.simple("Nat").axiom(type=TYPE),
    Name.simple("String").axiom(type=TYPE),
])
a, f, g, x, y = names("a", "f", "g", "x", "y")
b0, b1, b2 = BVar(0), BVar(1), BVar(2)
u, v = Name.simple("u").level(), Name.simple("v").level()


class TestFVar(object):
    def test_eq(self):
        fvar = FVar(x.binder(type=NAT))
        assert env.def_eq(fvar, fvar)

    def test_not_eq(self):
        binder = x.binder(type=NAT)
        assert not env.def_eq(FVar(binder), FVar(binder))


class TestLitNat(object):
    def test_eq(self):
        assert env.def_eq(LitNat.int(37), LitNat.int(37))

    def test_not_eq(self):
        assert not env.def_eq(LitNat.int(37), LitNat.int(73))

    def test_large_eq(self):
        """Large nat literals (> machine word) compare equal via rbigint.eq."""
        assert env.def_eq(LitNat.long(4294967296), LitNat.long(4294967296))

    def test_large_not_eq(self):
        assert not env.def_eq(LitNat.long(4294967296), LitNat.long(4294967297))

    def test_nonzero_lit_not_eq_nat_zero(self):
        """Comparing a nonzero Nat literal against Nat.zero must terminate
        immediately without ping-ponging between one-step expansion and
        closed-scalar evaluation."""
        nat_ind = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT_ZERO.name.constructor(type=NAT),
                NAT_SUCC.name.constructor(type=arrow(NAT, NAT)),
            ],
            is_recursive=True,
        )
        nat_env = Environment.having([nat_ind])
        assert nat_env.def_eq(LitNat.int(0), NAT_ZERO)
        assert nat_env.def_eq(NAT_ZERO, LitNat.int(0))
        assert not nat_env.def_eq(LitNat.int(1), NAT_ZERO)
        assert not nat_env.def_eq(NAT_ZERO, LitNat.int(1))
        assert not nat_env.def_eq(LitNat.int(5), NAT_ZERO)
        assert not nat_env.def_eq(NAT_ZERO, LitNat.int(5))
        assert not nat_env.def_eq(NAT_SUCC.app(NAT_ZERO), NAT_ZERO)
        assert not nat_env.def_eq(NAT_ZERO, NAT_SUCC.app(NAT_ZERO))
        assert nat_env.def_eq(LitNat.int(1), NAT_SUCC.app(NAT_ZERO))
        assert not nat_env.def_eq(LitNat.int(2), NAT_SUCC.app(NAT_ZERO))


class TestLitStr(object):
    def test_eq(self):
        assert env.def_eq(LitStr("foo"), LitStr("foo"))

    def test_not_eq(self):
        assert not env.def_eq(LitStr("foo"), LitStr("bar"))

    def test_eq_expanded(self):
        """
        "ok" = String.ofByteArray b"ok"
             = String.ofByteArray (ByteArray.mk (Array.mk [UInt8.ofNat 111, UInt8.ofNat 107]))
        """
        from rpylean.objects import BYTE_ARRAY, LitByteArray

        alpha_fv = Name.simple("α").implicit_binder(type=u.succ().sort()).fvar()
        head, tail = names("head", "tail")

        ListFn = Name.simple("List").const(levels=[u])
        nil_ctor = Name.of(["List", "nil"]).constructor(
            type=forall(alpha_fv)(ListFn.app(alpha_fv)),
            levels=[u.name],
            num_params=1,
        )
        cons_ctor = Name.of(["List", "cons"]).constructor(
            type=forall(
                alpha_fv,
                head.binder(type=alpha_fv),
                tail.binder(type=ListFn.app(alpha_fv)),
            )(ListFn.app(alpha_fv)),
            levels=[u.name],
            num_params=1,
        )
        List = Name.simple("List").inductive(
            type=arrow(u.succ().sort(), u.succ().sort()),
            constructors=[nil_ctor, cons_ctor],
            levels=[u.name],
            num_params=1,
            is_recursive=True,
        )

        ArrayFn = Name.simple("Array").const(levels=[u])
        array_mk = Name.of(["Array", "mk"]).constructor(
            type=forall(alpha_fv)(arrow(ListFn.app(alpha_fv), ArrayFn.app(alpha_fv))),
            levels=[u.name],
            num_params=1,
        )
        Array = Name.simple("Array").structure(
            type=arrow(u.succ().sort(), u.succ().sort()),
            constructor=array_mk,
            levels=[u.name],
            num_params=1,
        )

        UInt8, ofNat, ByteArray_mk, String_mk = names(
            "UInt8", "UInt8.ofNat", "ByteArray.mk", "String.ofByteArray",
        )
        Array_UInt8 = Name.simple("Array").const([LEVEL_ZERO]).app(UInt8.const())
        ByteArray = BYTE_ARRAY.name.structure(
            type=TYPE,
            constructor=ByteArray_mk.constructor(type=arrow(Array_UInt8, BYTE_ARRAY)),
        )
        String = Name.simple("String").structure(
            type=TYPE,
            constructor=String_mk.constructor(type=arrow(BYTE_ARRAY, STRING)),
        )

        env = Environment.having([
            List,
            Array,
            ByteArray,
            String,
            UInt8.axiom(type=TYPE),
            NAT.name.axiom(type=TYPE),
            ofNat.axiom(type=arrow(NAT, UInt8.const())),
        ])

        o = ofNat.app(LitNat.char("o"))
        k = ofNat.app(LitNat.char("k"))
        nil = nil_ctor.const([LEVEL_ZERO]).app(UInt8.const())
        cons = cons_ctor.const([LEVEL_ZERO]).app(UInt8.const())
        o_k = array_mk.const([LEVEL_ZERO]).app(UInt8.const(), cons.app(o, cons.app(k, nil)))
        assert env.def_eq(LitStr("ok"), String_mk.app(LitByteArray("ok")))
        assert env.def_eq(LitStr("ok"), String_mk.app(ByteArray_mk.app(o_k)))


class TestSort(object):
    @pytest.mark.parametrize(
        "level1, level2",
        [
            (LEVEL_ZERO, LEVEL_ZERO),
            (LEVEL_ZERO.succ(), LEVEL_ZERO.succ()),
            (u, u),
            (u.succ(), u.succ()),
            (u.max(v), u.max(v)),
            (u.max(v), v.max(u)),
            (u.imax(v), u.imax(v)),
        ],
        ids=[
            "zero",
            "succ",
            "param",
            "param_succ",
            "max",
            "max_comm",
            "imax",
        ],
    )
    def test_eq(self, level1, level2):
        assert level1.eq(level2)
        assert env.def_eq(level1.sort(), level2.sort())

    @pytest.mark.parametrize(
        "level1, level2",
        [
            (LEVEL_ZERO, LEVEL_ZERO.succ()),
            (LEVEL_ZERO, u),
            (u, v),
            (u.succ(), v.succ()),
            (u.max(v), u.max(LEVEL_ZERO)),
            (u.imax(v), v.imax(u)),
            (u.imax(v), u.imax(LEVEL_ZERO)),
        ],
        ids=[
            "zero_succ",
            "zero_param",
            "param_param",
            "param_succ_param_succ",
            "max_ne",
            "not_max_comm",
            "imax_ne",
        ],
    )
    def test_not_eq(self, level1, level2):
        assert not level1.eq(level2)
        assert not env.def_eq(level1.sort(), level2.sort())


class TestConst(object):
    @pytest.mark.parametrize(
        "const1, const2, decls",
        [
            (
                x.const(),
                x.const(),
                [x.axiom(type=TYPE)],
            ),
            (
                x.const(levels=[u]),
                x.const(levels=[u]),
                [x.axiom(type=TYPE, levels=[u.name])],
            ),
            (
                x.const(levels=[u, v]),
                x.const(levels=[u, v]),
                [x.axiom(type=TYPE, levels=[u.name, v.name])],
            ),
        ],
        ids=[
            "same",
            "with_level",
            "multiple_levels",
        ],
    )
    def test_eq(self, const1, const2, decls):
        env = Environment.having(decls)
        assert env.def_eq(const1, const2)

    @pytest.mark.parametrize(
        "const1, const2, decls",
        [
            (
                x.const(),
                y.const(),
                [x.axiom(type=TYPE), y.axiom(type=TYPE)],
            ),
            (
                x.const(levels=[u, v]),
                x.const(levels=[v, u]),
                [x.axiom(type=TYPE, levels=[u.name, v.name])],
            ),
        ],
        ids=[
            "different_name",
            "different_level_order",
        ],
    )
    def test_not_eq(self, const1, const2, decls):
        env = Environment.having(decls)
        assert not env.def_eq(const1, const2)

    def test_mismatched_level_arity(self):
        assert not x.const().def_eq(x.const(levels=[u]))
        assert not x.const(levels=[u]).def_eq(x.const())

    def test_def_eq_via_delta(self):
        """
        If def foo := bar, the two are def eq.
        """
        foo, bar = Name.simple("foo"), Name.simple("bar")
        decls = [
            bar.axiom(type=TYPE),
            foo.definition(type=TYPE, value=bar.const()),
        ]
        env = Environment.having(decls)
        assert env.def_eq(foo.const(), bar.const())

    def test_eq_different_name_identity(self):
        """
        Constants with structurally equal but non-identical Name objects
        are definitionally equal.
        """
        x1 = Name.simple("x")
        x2 = Name.simple("x")
        # Hash-consing collapses to identity, so this used to test
        # structural equality across distinct `Name`s; with hash-consing
        # the equality is now identity.
        assert x1 is x2
        decls = [x1.axiom(type=TYPE)]
        env = Environment.having(decls)
        assert env.def_eq(x1.const(), x2.const())


class TestForAll(object):
    @pytest.mark.parametrize(
        "forall1, forall2, decls",
        [
            (
                forall(x.binder(type=NAT))(NAT),
                forall(x.binder(type=NAT))(NAT),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
            (
                forall(x.binder(type=NAT))(NAT),
                forall(y.binder(type=NAT))(NAT),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
            (
                forall(x.binder(type=NAT))(b0),
                forall(y.binder(type=NAT))(b0),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
            (
                forall(x.binder(type=NAT), y.binder(type=NAT))(b0),
                forall(a.binder(type=NAT), f.binder(type=NAT))(b0),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
        ],
        ids=[
            "same",
            "alpha_equivalent",
            "same_body_reference",
            "nested_same",
        ],
    )
    def test_eq(self, forall1, forall2, decls):
        env = Environment.having(decls)
        assert env.def_eq(forall1, forall2)

    @pytest.mark.parametrize(
        "forall1, forall2, decls",
        [
            (
                forall(x.binder(type=NAT))(NAT),
                forall(x.binder(type=TYPE))(NAT),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
            (
                forall(x.binder(type=NAT))(NAT),
                forall(x.binder(type=NAT))(TYPE),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
            (
                forall(x.binder(type=NAT))(NAT),
                forall(x.binder(type=NAT), y.binder(type=NAT))(NAT),
                [x.axiom(type=TYPE), Name.simple("Nat").axiom(type=TYPE)],
            ),
        ],
        ids=[
            "different_binder_types",
            "different_bodies",
            "different_structure",
        ],
    )
    def test_not_eq(self, forall1, forall2, decls):
        env = Environment.having(decls)
        assert not env.def_eq(forall1, forall2)


class TestApp(object):
    @pytest.mark.parametrize(
        "app1, app2, decls",
        [
            (
                f.app(x.const()),
                f.app(x.const()),
                [
                    x.axiom(type=TYPE),
                    f.axiom(type=forall(x.binder(type=TYPE))(TYPE)),
                ],
            ),
            (
                f.app(x.const(), y.const()),
                f.app(x.const(), y.const()),
                [
                    x.axiom(type=TYPE),
                    y.axiom(type=TYPE),
                    f.axiom(
                        type=forall(x.binder(type=TYPE), y.binder(type=TYPE))(
                            TYPE,
                        ),
                    ),
                ],
            ),
            (
                f.const(levels=[u]).app(x.const()),
                f.const(levels=[u]).app(x.const()),
                [
                    x.axiom(type=TYPE),
                    f.axiom(
                        type=forall(x.binder(type=TYPE))(TYPE),
                        levels=[u.name],
                    ),
                ],
            ),
        ],
        ids=[
            "simple",
            "nested_app",
            "with_levels",
        ],
    )
    def test_eq(self, app1, app2, decls):
        env = Environment.having(decls)
        assert env.def_eq(app1, app2)

    @pytest.mark.parametrize(
        "app1, app2, decls",
        [
            (
                f.app(x.const()),
                g.app(x.const()),
                [
                    x.axiom(type=TYPE),
                    f.axiom(type=forall(x.binder(type=TYPE))(TYPE)),
                    g.axiom(type=forall(x.binder(type=TYPE))(TYPE)),
                ],
            ),
            (
                f.app(x.const()),
                f.app(y.const()),
                [
                    x.axiom(type=TYPE),
                    y.axiom(type=TYPE),
                    f.axiom(type=forall(x.binder(type=TYPE))(TYPE)),
                ],
            ),
            (
                f.app(x.const(), y.const()),
                f.app(y.const(), x.const()),
                [
                    x.axiom(type=TYPE),
                    y.axiom(type=TYPE),
                    f.axiom(
                        type=forall(
                            x.binder(type=TYPE),
                            y.binder(type=TYPE),
                        )(TYPE),
                    ),
                ],
            ),
        ],
        ids=[
            "different_function",
            "different_argument",
            "different_app_order",
        ],
    )
    def test_not_eq(self, app1, app2, decls):
        env = Environment.having(decls)
        assert not env.def_eq(app1, app2)


class TestProj(object):
    def test_eq(self):
        Foo = Name.simple("Foo")
        Nat_decl = NAT.name.axiom(type=TYPE)
        mk_decl = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        foo_type = Foo.structure(type=TYPE, constructor=mk_decl)
        bar = Name.simple("bar")
        x_decl = x.axiom(type=Foo.const())
        bar_def = bar.definition(type=Foo.const(), value=x.const())
        env = Environment.having([foo_type, Nat_decl, x_decl, bar_def])
        proj1 = Foo.proj(0, x.const())
        proj2 = Foo.proj(0, bar.const())
        assert env.def_eq(proj1, proj2)

    def test_not_def_eq(self):
        Foo = Name.simple("Foo")
        Nat_decl = NAT.name.axiom(type=TYPE)
        mk_decl = Foo.child("mk").constructor(type=arrow(NAT, Foo.const()))
        foo_type = Foo.structure(type=TYPE, constructor=mk_decl)
        x_decl = x.axiom(type=Foo.const())
        y_decl = y.axiom(type=Foo.const())
        env = Environment.having([foo_type, Nat_decl, x_decl, y_decl])
        proj1 = Foo.proj(0, x.const())
        proj2 = Foo.proj(0, y.const())
        assert not env.def_eq(proj1, proj2)


class TestStructEta(object):
    """Structure eta: S.mk (S.p₁ x) ... (S.pₙ x) ≡ x."""

    def test_struct_eta_single_field(self):
        """Wrap.mk (Wrap.proj 0 b) is def-eq to b for b : Wrap."""
        Wrap = Name.simple("Wrap")
        mk_decl = Wrap.child("mk").constructor(type=arrow(NAT, Wrap.const()))
        wrap_type = Wrap.structure(type=TYPE, constructor=mk_decl)
        Nat_decl = NAT.name.axiom(type=TYPE)

        b_fvar = Name.simple("b").binder(type=Wrap.const()).fvar()
        ctor_app = mk_decl.app(Wrap.proj(0, b_fvar))

        env = Environment.having([wrap_type, Nat_decl])
        assert env.def_eq(b_fvar, ctor_app)
        assert env.def_eq(ctor_app, b_fvar)

    def test_struct_eta_multiple_fields(self):
        """Pair.mk (Pair.proj 0 p) (Pair.proj 1 p) is def-eq to p."""
        Pair = Name.simple("Pair")
        mk_decl = Pair.child("mk").constructor(type=arrow(NAT, NAT, Pair.const()))
        pair_type = Pair.structure(type=TYPE, constructor=mk_decl)
        Nat_decl = NAT.name.axiom(type=TYPE)

        p_fvar = Name.simple("p").binder(type=Pair.const()).fvar()
        ctor_app = mk_decl.app(Pair.proj(0, p_fvar), Pair.proj(1, p_fvar))

        env = Environment.having([pair_type, Nat_decl])
        assert env.def_eq(p_fvar, ctor_app)
        assert env.def_eq(ctor_app, p_fvar)

    def test_struct_eta_parametric(self):
        """Struct eta skips type parameters, comparing only fields."""
        alpha_fv = Name.simple("alpha").implicit_binder(type=TYPE).fvar()
        Box = Name.simple("Box")
        mk_decl = Box.child("mk").constructor(
            type=forall(alpha_fv, x.binder(type=alpha_fv))(Box.app(alpha_fv)),
            num_params=1,
        )
        box_type = Box.structure(type=arrow(TYPE, TYPE), constructor=mk_decl)
        Nat_decl = NAT.name.axiom(type=TYPE)

        b_fvar = Name.simple("b").binder(type=Box.app(NAT)).fvar()
        ctor_app = mk_decl.app(NAT, Box.proj(0, b_fvar))

        env = Environment.having([box_type, Nat_decl])
        assert env.def_eq(b_fvar, ctor_app)
        assert env.def_eq(ctor_app, b_fvar)

    def test_struct_eta_rejects_recursive_type(self):
        """Struct eta does not apply to recursive inductive types."""
        MyNat = Name.simple("MyNat")
        mk_decl = MyNat.child("mk").constructor(type=arrow(MyNat.const(), MyNat.const()))
        mynat_type = MyNat.inductive(
            type=TYPE,
            constructors=[mk_decl],
            is_recursive=True,
        )

        b_fvar = Name.simple("b").binder(type=MyNat.const()).fvar()
        ctor_app = mk_decl.app(MyNat.proj(0, b_fvar))

        env = Environment.having([mynat_type])
        assert not env.def_eq(b_fvar, ctor_app)

    def test_struct_eta_rejects_wrong_field(self):
        """Struct eta fails when a field does not match the projection."""
        Wrap = Name.simple("Wrap")
        mk_decl = Wrap.child("mk").constructor(type=arrow(NAT, Wrap.const()))
        wrap_type = Wrap.structure(type=TYPE, constructor=mk_decl)
        Nat_decl = NAT.name.axiom(type=TYPE)
        c_decl = Name.simple("c").axiom(type=NAT)

        b_fvar = Name.simple("b").binder(type=Wrap.const()).fvar()
        ctor_app = mk_decl.app(c_decl.const())

        env = Environment.having([wrap_type, Nat_decl, c_decl])
        assert not env.def_eq(b_fvar, ctor_app)

    def test_unit_like_eta(self):
        """Any two values of a zero-field structure are def-eq."""
        MyUnit = Name.simple("MyUnit")
        mk_decl = MyUnit.child("mk").constructor(type=MyUnit.const())
        unit_type = MyUnit.structure(type=TYPE, constructor=mk_decl)
        env = Environment.having([unit_type])
        fvar1 = x.binder(type=MyUnit.const()).fvar()
        fvar2 = y.binder(type=MyUnit.const()).fvar()
        assert env.def_eq(fvar1, fvar2)


def test_beta_reduction():
    env = Environment.having(
        [
            Name.simple("Nat").axiom(type=TYPE),
            f.axiom(type=forall(x.binder(type=NAT), y.binder(type=NAT))(TYPE)),
            a.axiom(type=NAT),
            y.axiom(type=NAT),
        ],
    )

    F = fun(x.binder(type=NAT))(f.app(b0, y.const()))
    assert env.def_eq(F.app(a.const()), f.app(a.const(), y.const()))
    assert env.def_eq(f.app(a.const(), y.const()), F.app(a.const()))


def test_nested_beta_reduction():
    a_decl = a.axiom(type=NAT)
    env = Environment.having([a_decl, Name.simple("Nat").axiom(type=TYPE)])

    # (fun x => (fun y => y) x)
    inner_id = fun(y.binder(type=NAT))(b0)  # fun y => y
    outer = fun(x.binder(type=NAT))(inner_id.app(b0))  # fun x => (fun y => y) x

    # outer a reduces to a via two beta steps
    assert env.def_eq(outer.app(a_decl.const()), a_decl.const())
    assert env.def_eq(a_decl.const(), outer.app(a_decl.const()))


def test_forall_chain_eq_app_of_fun():
    """
    `∀ (z : Nat), (fun T ↦ T) Nat` ≟ `(fun T ↦ ∀ (z : Nat), T) Nat`.

    Both reduce to `∀ (z : Nat), Nat` after beta. The first puts the
    redex inside the forall body; the second has it at the top.
    """
    nat_decl = Name.simple("Nat").axiom(type=TYPE)
    e = Environment.having([nat_decl])
    nat_const = nat_decl.const()

    z_binder = Name.simple("z").binder(type=nat_const)
    inner_fun = fun(Name.simple("T").binder(type=TYPE))(b0)
    lhs = forall(z_binder)(inner_fun.app(nat_const))
    outer_fun = fun(Name.simple("T").binder(type=TYPE))(forall(z_binder)(b1))
    rhs = outer_fun.app(nat_const)

    assert e.def_eq(lhs, rhs)


def test_zeta_reduction():
    env = Environment.having(
        [
            Name.simple("Nat").axiom(type=TYPE),
            a.axiom(type=NAT),
        ],
    )

    let_expr = x.let(type=NAT, value=a.const(), body=b0)
    assert env.def_eq(let_expr, a.const())
    assert env.def_eq(a.const(), let_expr)


def test_succ_max_eq_imax_succ():
    assert (LEVEL_ONE.max(u)).eq(u.imax(LEVEL_ONE))


def test_trace_def_eq():
    """Tracing def_eq writes each comparison to the trace stream."""
    trace = BufferTokenWriter()
    traced_env = Environment.having(
        [NAT.name.axiom(type=TYPE)],
        tracer=StreamTracer(trace),
    )
    traced_env.def_eq(NAT, NAT)
    assert "def_eq" in trace.getvalue()


def test_trace_def_eq_records_whnf_of_each_side():
    """A def_eq trace nests the WHNF reduction of each side under it."""
    trace = BufferTokenWriter()
    # Use a beta-redex on one side and a bare constant on the other:
    # they're def-equal but not syntactically equal, so def_eq has to
    # actually WHNF rather than short-circuit on either pointer- or
    # syntactic-equality. Binder type is `Type` (= `Nat`'s sort) so
    # the redex itself type-checks: `(fun x : Type => x) Nat`.
    beta = fun(x.binder(type=TYPE))(b0).app(NAT)
    traced_env = Environment.having(
        [NAT.name.axiom(type=TYPE)],
        tracer=StreamTracer(trace),
    )
    traced_env.def_eq(beta, NAT)
    output = trace.getvalue().decode("utf-8")
    assert u"whnf" in output
    assert output.rstrip().endswith(u"✓")


def test_trace_def_eq_short_circuits_on_identity():
    """When both sides are the same instance, def_eq skips WHNF."""
    trace = BufferTokenWriter()
    traced_env = Environment.having(
        [NAT.name.axiom(type=TYPE)],
        tracer=StreamTracer(trace),
    )
    traced_env.def_eq(NAT, NAT)
    assert trace.getvalue().decode("utf-8") == u"def_eq Nat ≟ Nat ✓\n"


def test_trace_uses_check_and_cross_marks():
    """Successful comparisons use ✓ and failures use ✗."""
    trace = BufferTokenWriter()
    traced_env = Environment.having(
        [NAT.name.axiom(type=TYPE), STRING.name.axiom(type=TYPE)],
        tracer=StreamTracer(trace),
    )
    traced_env.def_eq(NAT, STRING)
    assert u"✗" in trace.getvalue().decode("utf-8")


def test_trace_nested_result_on_own_line():
    """A parent def_eq shows its result on its own line below children."""
    trace = BufferTokenWriter()
    # A forall whose binder type is a beta-redex def-equal but not
    # syntactically equal to its reduct on the other side. Forces
    # def_eq to recurse into the binder so the parent's ✓ lands on
    # its own line below the children.
    redex_nat = fun(x.binder(type=TYPE))(b0).app(NAT)
    pi_lhs = forall(x.binder(type=redex_nat))(NAT)
    pi_rhs = forall(x.binder(type=NAT))(NAT)
    traced_env = Environment.having(
        [NAT.name.axiom(type=TYPE)],
        tracer=StreamTracer(trace),
    )
    traced_env.def_eq(pi_lhs, pi_rhs)
    output = trace.getvalue().decode("utf-8")
    lines = output.strip().split(u"\n")
    assert lines[-1] == u"✓"


def test_stream_tracer_direct_dag_matches_ast_without_export_expr():
    """StreamTracer renders def_eq and whnf directly from FlatDAG with
    identical output to the AST path and zero `ExprArena.export_expr` calls."""
    from StringIO import StringIO

    from rpylean.kernel import ExprArena
    from rpylean.parser import EnvironmentBuilder, validate_export_metadata

    p_nm, h_nm, n_nm, alpha_nm = names("p", "h", "n", "α")
    P_nm, id_nm, Pair_nm, mkPair_nm = names("P", "idPoly", "Pair", "mkPair")
    fst_nm, snd_nm = names("fst", "snd")

    alpha_fv = alpha_nm.implicit_binder(type=TYPE).fvar()
    x_alpha = x.binder(type=alpha_fv).fvar()
    id_poly = id_nm.definition(
        type=forall(alpha_fv)(arrow(alpha_fv, alpha_fv)),
        value=fun(alpha_fv, x_alpha)(x_alpha),
    )
    P_decl = P_nm.axiom(type=arrow(NAT, PROP))
    pair_mk = Pair_nm.child("mk").constructor(
        type=forall(
            fst_nm.binder(type=NAT), snd_nm.binder(type=NAT),
        )(Pair_nm.const()),
        cidx=0,
    )
    pair_decl = Pair_nm.structure(type=TYPE, constructor=pair_mk)
    n_fv = n_nm.binder(type=NAT).fvar()
    mk_pair = mkPair_nm.definition(
        type=arrow(NAT, Pair_nm.const()),
        value=fun(n_fv)(pair_mk.app(n_fv, n_fv)),
    )
    nat_zero = NAT_ZERO.name.constructor(type=NAT, cidx=0)
    nat_succ = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
    nat_ind = NAT.name.inductive(
        type=TYPE, constructors=[nat_zero, nat_succ], is_recursive=True,
    )
    decls = [nat_ind, P_decl, id_poly, pair_decl, mk_pair]

    p_fv = p_nm.binder(type=PROP).fvar()
    # 1. Prop quantifier + opened FVar with Prop binder type + beta redex
    lhs1 = forall(p_fv)(forall(h_nm.binder(type=p_fv))(p_fv))
    rhs1 = forall(p_fv)(
        forall(h_nm.binder(type=fun(x.binder(type=PROP))(b0).app(p_fv)))(p_fv),
    )
    # 2. Prop quantifier + implicit-arg hiding (`idPoly`) + delta/beta WHNF
    lhs2 = forall(n_fv)(P_decl.app(id_poly.app(NAT, n_fv)))
    rhs2 = forall(n_fv)(P_decl.app(n_fv))
    # 3. Structure projection field name (`.fst`) + delta/proj WHNF
    lhs3 = Pair_nm.proj(0, mk_pair.app(LitNat.int(3)))
    rhs3 = LitNat.int(3)
    # 4. Let expression + zeta WHNF
    lhs4 = x.let(type=NAT, value=LitNat.int(7), body=b0)
    rhs4 = LitNat.int(7)
    pairs = [(lhs1, rhs1), (lhs2, rhs2), (lhs3, rhs3), (lhs4, rhs4)]

    buf_dag = BufferTokenWriter()
    tracer_dag = StreamTracer(buf_dag)
    assert tracer_dag.writes is True
    assert tracer_dag.writes_dag is True
    env_dag = Environment.having(decls, tracer=tracer_dag)

    buf_ast = BufferTokenWriter()
    tracer_ast = StreamTracer(buf_ast)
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
            for lhs, rhs in pairs:
                assert env_dag.def_eq(lhs, rhs)
        finally:
            ExprArena.export_expr = orig_export

        assert export_calls[0] == 0

        for lhs, rhs in pairs:
            assert env_ast.def_eq(lhs, rhs)

        out_dag = buf_dag.getvalue().decode("utf-8")
        out_ast = buf_ast.getvalue().decode("utf-8")
        assert out_dag == out_ast
        assert u"def_eq" in out_dag
        assert u"whnf" in out_dag
        assert u"∀" in out_dag
        assert u"→" in out_dag
        assert u".fst" in out_dag
        assert u"idPoly" in out_dag
        assert u"let" in out_dag
        assert u"✓" in out_dag
    finally:
        env_dag.close()
        env_ast.close()

    # FlatDAG-only environment (`decl.type is None`, `decl.type_id >= 0` in `env.dag`):
    # temporary per-trace FlatDAG must never read `decl.type_id` out-of-bounds
    # and must match the AST trace path with zero `export_expr` calls.
    p_proof = Name.simple("pProof").axiom(type=rhs2)
    t_thm = Name.simple("t").theorem(type=lhs2, value=p_proof.const())
    src_env = Environment.having([
        NAT.name.axiom(type=TYPE), P_decl, id_poly, p_proof, t_thm,
    ])
    try:
        ndjson = src_env.to_export_str()
    finally:
        src_env.close()

    stream = StringIO(ndjson)
    validate_export_metadata(stream)
    builder = EnvironmentBuilder(keep_binder_names=False, materialize_decls=False)
    builder.consume(stream)
    flat_env = builder.env
    try:
        for d in flat_env.declarations.itervalues():
            assert d.type is None and d.type_id >= 0

        fbuf_dag = BufferTokenWriter()
        flat_env.tracer = StreamTracer(fbuf_dag)
        export_calls[0] = 0
        ExprArena.export_expr = spy_export
        try:
            res_dag = flat_env.type_check_one(flat_env[t_thm.name], measure=False)
            assert res_dag.error is None, "unexpected error: %r" % (res_dag.error,)
        finally:
            ExprArena.export_expr = orig_export
        assert export_calls[0] == 0

        fbuf_ast = BufferTokenWriter()
        ftracer_ast = StreamTracer(fbuf_ast)
        ftracer_ast.writes_dag = False
        flat_env.tracer = ftracer_ast
        res_ast = flat_env.type_check_one(flat_env[t_thm.name], measure=False)
        assert res_ast.error is None, "unexpected error: %r" % (res_ast.error,)

        assert fbuf_dag.getvalue() == fbuf_ast.getvalue()
        assert "def_eq" in fbuf_dag.getvalue()
        assert "whnf" in fbuf_dag.getvalue()
    finally:
        flat_env.close()


class TestProofArgSkipping(object):
    """Proof-argument skipping via `ExprArena.leaf_prop_mask` during
    declaration checking must skip proof arguments once earlier arguments
    match, never skip proposition/type/data arguments, respect universe
    polymorphism, and still reject ill-typed proofs."""

    def _base_decls(self):
        P, Q, h, n = names("P", "Q", "h", "n")
        Eq = Name.simple("Eq")
        # Eq.{u} : {α : Sort u} → α → α → Prop
        eq_const = Eq.const(levels=[u])
        alpha_fv = Name.simple("α").implicit_binder(type=u.sort()).fvar()
        a_fv = a.implicit_binder(type=alpha_fv).fvar()
        eq_refl_ctor = Eq.child("refl").constructor(
            type=forall(alpha_fv, a_fv)(eq_const.app(alpha_fv, a_fv, a_fv)),
            levels=[u.name],
            num_params=2,
        )
        eq_ind = Eq.inductive(
            type=forall(alpha_fv, a.binder(type=alpha_fv), Name.simple("b").binder(type=alpha_fv))(PROP),
            constructors=[eq_refl_ctor],
            levels=[u.name],
            num_params=2,
            num_indices=1,
        )
        n_fv = n.binder(type=NAT).fvar()
        A_fv = Name.simple("A").binder(type=PROP).fvar()
        poly_a = Name.simple("α").binder(type=u.sort()).fvar()
        all_Pm = forall(Name.simple("m").binder(type=NAT))(P.app(b0))
        return [
            NAT.name.axiom(type=TYPE),
            Name.simple("z").axiom(type=NAT),
            Name.simple("o").axiom(type=NAT),
            eq_ind,
            P.axiom(type=arrow(NAT, PROP)),
            Q.axiom(type=PROP),
            Name.simple("p1").axiom(type=P.app(Name.simple("z").const())),
            Name.simple("p2").axiom(type=P.app(Name.simple("z").const())),
            Name.simple("q1").axiom(type=Q.const()),
            Name.simple("q2").axiom(type=Q.const()),
            # fn : (n : Nat) → P n → Nat
            Name.simple("fn").axiom(type=forall(n_fv, h.binder(type=P.app(n_fv)))(NAT)),
            # takes_prop : (A : Prop) → A → Nat
            Name.simple("takes_prop").axiom(type=forall(A_fv, h.binder(type=A_fv))(NAT)),
            # poly_id.{u} : (α : Sort u) → α → α
            Name.simple("poly_id").axiom(
                type=forall(poly_a, x.binder(type=poly_a))(poly_a),
                levels=[u.name],
            ),
            # ho : (n : Nat) → (∀ m : Nat, P m) → Nat
            Name.simple("ho").axiom(type=arrow(NAT, all_Pm, NAT)),
            Name.simple("hp1").axiom(type=all_Pm),
            Name.simple("hp2").axiom(type=all_Pm),
        ]

    def test_skips_proof_arg_and_avoids_pi_fallback(self):
        """Comparing `fn z p1` vs `fn z p2` skips the proof arg via
        `leaf_prop_mask` without needing proof-irrelevance fallback."""
        Eq = Name.simple("Eq").const(levels=[LEVEL_ONE])
        refl = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ONE])
        fn = Name.simple("fn").const()
        z = Name.simple("z").const()
        p1 = Name.simple("p1").const()
        p2 = Name.simple("p2").const()
        thm = Name.simple("thm_ok").theorem(
            type=Eq.app(NAT, fn.app(z, p1), fn.app(z, p2)),
            value=refl.app(NAT, fn.app(z, p1)),
        )
        e = Environment.having(self._base_decls() + [thm], tracer=StreamTracer())
        res = e.type_check_one(thm)
        assert res.error is None
        assert e.tracer.pi_hit_count == 0

    def test_never_skips_prop_type_arg(self):
        """`(A : Prop) → A → Nat` must still compare `A`, only skipping the
        proof of `A` once `A` agrees."""
        Eq = Name.simple("Eq").const(levels=[LEVEL_ONE])
        refl = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ONE])
        tp = Name.simple("takes_prop").const()
        P = Name.simple("P").const()
        Q = Name.simple("Q").const()
        z = Name.simple("z").const()
        p1 = Name.simple("p1").const()
        q1 = Name.simple("q1").const()
        q2 = Name.simple("q2").const()
        # Same Prop `Q`, distinct proofs `q1`, `q2` -> succeeds without pi hit.
        ok_thm = Name.simple("ok_tp").theorem(
            type=Eq.app(NAT, tp.app(Q, q1), tp.app(Q, q2)),
            value=refl.app(NAT, tp.app(Q, q1)),
        )
        # Distinct Props `P z` vs `Q` -> MUST fail!
        bad_thm = Name.simple("bad_tp").theorem(
            type=Eq.app(NAT, tp.app(P.app(z), p1), tp.app(Q, q1)),
            value=refl.app(NAT, tp.app(P.app(z), p1)),
        )
        e = Environment.having(
            self._base_decls() + [ok_thm, bad_thm], tracer=StreamTracer(),
        )
        assert e.type_check_one(ok_thm).error is None
        assert e.tracer.pi_hit_count == 0
        assert e.type_check_one(bad_thm).error is not None

    def test_universe_polymorphic_mask_is_per_instantiation(self):
        """`poly_id.{0}` skips its value arg (a proof), whereas `poly_id.{1}`
        and `poly_id.{u}` never do."""
        Eq0 = Name.simple("Eq").const(levels=[LEVEL_ZERO])
        refl0 = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ZERO])
        Eq1 = Name.simple("Eq").const(levels=[LEVEL_ONE])
        refl1 = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ONE])
        pid0 = Name.simple("poly_id").const(levels=[LEVEL_ZERO])
        pid1 = Name.simple("poly_id").const(levels=[LEVEL_ONE])
        Q = Name.simple("Q").const()
        z = Name.simple("z").const()
        o = Name.simple("o").const()
        q1 = Name.simple("q1").const()
        q2 = Name.simple("q2").const()
        ok_thm = Name.simple("ok_pid0").theorem(
            type=Eq0.app(Q, pid0.app(Q, q1), pid0.app(Q, q2)),
            value=refl0.app(Q, pid0.app(Q, q1)),
        )
        bad_thm = Name.simple("bad_pid1").theorem(
            type=Eq1.app(NAT, pid1.app(NAT, z), pid1.app(NAT, o)),
            value=refl1.app(NAT, pid1.app(NAT, z)),
        )
        e = Environment.having(self._base_decls() + [ok_thm, bad_thm])
        assert e.type_check_one(ok_thm).error is None
        assert e.type_check_one(bad_thm).error is not None

    def test_higher_order_proof_arg_and_ill_typed_rejection(self):
        """Higher-order proof args `(∀ m, P m)` are skipped once earlier args
        agree, while an ill-typed proof arg is still rejected by `_infer_app`."""
        Eq = Name.simple("Eq").const(levels=[LEVEL_ONE])
        refl = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ONE])
        ho = Name.simple("ho").const()
        fn = Name.simple("fn").const()
        z = Name.simple("z").const()
        o = Name.simple("o").const()
        hp1 = Name.simple("hp1").const()
        hp2 = Name.simple("hp2").const()
        q1 = Name.simple("q1").const()
        ok_ho = Name.simple("ok_ho").theorem(
            type=Eq.app(NAT, ho.app(z, hp1), ho.app(z, hp2)),
            value=refl.app(NAT, ho.app(z, hp1)),
        )
        bad_earlier = Name.simple("bad_ho_earlier").theorem(
            type=Eq.app(NAT, ho.app(z, hp1), ho.app(o, hp2)),
            value=refl.app(NAT, ho.app(z, hp1)),
        )
        ill_typed = Name.simple("bad_ill_typed_proof").theorem(
            type=Eq.app(NAT, fn.app(z, q1), fn.app(z, q1)),
            value=refl.app(NAT, fn.app(z, q1)),
        )
        e = Environment.having(
            self._base_decls() + [ok_ho, bad_earlier, ill_typed],
            tracer=StreamTracer(),
        )
        assert e.type_check_one(ok_ho).error is None
        assert e.tracer.pi_hit_count == 0
        assert e.type_check_one(bad_earlier).error is not None
        assert e.type_check_one(ill_typed).error is not None

    def test_structure_proj_lazy_skips_proof_field(self):
        """Comparing projections of two structure constructors differing only
        in a proof field succeeds via `_proj_lazy_eq` + `leaf_prop_mask`."""
        Eq = Name.simple("Eq").const(levels=[LEVEL_ONE])
        refl = Name.of(["Eq", "refl"]).const(levels=[LEVEL_ONE])
        Box = Name.simple("Box")
        P = Name.simple("P").const()
        n, h = names("n", "h")
        n_fv = n.binder(type=NAT).fvar()
        mk_ctor = Box.child("mk").constructor(
            type=forall(n_fv, h.binder(type=P.app(n_fv)))(Box.const()),
        )
        box_ind = Box.structure(type=TYPE, constructor=mk_ctor)
        z = Name.simple("z").const()
        p1 = Name.simple("p1").const()
        p2 = Name.simple("p2").const()
        proj1 = box_ind.proj(0, mk_ctor.app(z, p1))
        proj2 = box_ind.proj(0, mk_ctor.app(z, p2))
        thm = Name.simple("box_proj_ok").theorem(
            type=Eq.app(NAT, proj1, proj2),
            value=refl.app(NAT, proj1),
        )
        e = Environment.having(
            self._base_decls() + [box_ind, thm], tracer=StreamTracer(),
        )
        assert e.type_check_one(thm).error is None
        assert e.tracer.pi_hit_count == 0


def test_nat_binop_fallback_avoids_deep_peeling():
    """Closed same-head `Nat.add` comparisons whose arguments differ fall back
    cleanly to scalar evaluation instead of peeling `slowA` one `+ 1` per stack
    frame (regression test for `unfold-before-literal-fallback`)."""
    from rpylean.objects import NAT_ADD

    n, ih, k = names("n", "ih", "k")
    nat_zero = NAT_ZERO.name.constructor(type=NAT, cidx=0)
    nat_succ = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
    nat_ind = NAT.name.inductive(
        type=TYPE,
        constructors=[nat_zero, nat_succ],
        is_recursive=True,
    )
    nat_add_def = NAT_ADD.name.definition(
        type=arrow(NAT, NAT, NAT),
        value=fun(x.binder(NAT), y.binder(NAT))(
            NAT.name.child("rec").const([LEVEL_ONE]).app(
                fun(k.binder(NAT))(NAT),
                BVar(1),
                fun(n.binder(NAT), ih.binder(NAT))(NAT_SUCC.app(BVar(0))),
                BVar(0),
            ),
        ),
    )
    # g n a = a + 2^n via Nat.rec (same shape as unfold-before-literal-fallback)
    g_def = Name.simple("g").definition(
        type=arrow(NAT, NAT, NAT),
        value=fun(n.binder(NAT))(
            NAT.name.child("rec").const([LEVEL_ONE]).app(
                fun(k.binder(NAT))(arrow(NAT, NAT)),
                fun(a.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
                fun(k.binder(NAT), ih.binder(arrow(NAT, NAT)), a.binder(NAT))(
                    BVar(1).app(BVar(1).app(BVar(0))),
                ),
                BVar(0),
            ),
        ),
    )
    # slowA = g 12 0 = 4096 (deep enough to blow symbolic peeling, fast in ScalarVM)
    slowA = Name.simple("slowA").definition(
        type=NAT,
        value=g_def.app(LitNat.int(12), LitNat.int(0)),
    )
    e = Environment.having([nat_ind, nat_add_def, g_def, slowA])
    e.add_recursors(nat_ind)
    sA = slowA.const()

    # 1. Cheap-arg refutation fallback: (slowA + 1) + (1 + 0) = slowA + (2 + 0)
    lhs = NAT_ADD.app(NAT_ADD.app(sA, LitNat.int(1)), NAT_ADD.app(LitNat.int(1), LitNat.int(0)))
    rhs = NAT_ADD.app(sA, NAT_ADD.app(LitNat.int(2), LitNat.int(0)))
    assert e.def_eq(lhs, rhs)
    assert e.def_eq(rhs, lhs)

    # 2. No cheap-arg refutation (depth-capped fallback): (slowA + 1) + (slowA + 0) = slowA + (slowA + 1)
    lhs2 = NAT_ADD.app(NAT_ADD.app(sA, LitNat.int(1)), NAT_ADD.app(sA, LitNat.int(0)))
    rhs2 = NAT_ADD.app(sA, NAT_ADD.app(sA, LitNat.int(1)))
    assert e.def_eq(lhs2, rhs2)

    # 3. Soundness: distinct totals must still be rejected
    bad_rhs = NAT_ADD.app(sA, NAT_ADD.app(LitNat.int(3), LitNat.int(0)))
    assert not e.def_eq(lhs, bad_rhs)
