from rpython.rlib.rbigint import rbigint
import pytest

from rpylean._objects._builders import _arrow
from rpylean.objects import (
    BOOL,
    BOOL_FALSE,
    BOOL_TRUE,
    LEVEL_ONE,
    LEVEL_ZERO,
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
    NAT_XOR,
    NAT_ZERO,
    PROP,
    TYPE,
    App,
    Axiom,
    Binder,
    BVar,
    Const,
    Constructor,
    Declaration,
    Definition,
    ForAll,
    Inductive,
    Lambda,
    Let,
    LevelIMax,
    LevelMax,
    LevelParam,
    LevelSucc,
    LevelZero,
    LitNat,
    LitStr,
    Name,
    Opaque,
    Proj,
    Recursor,
    Sort,
    Theorem,
    arrow,
    forall,
    forall_fvars,
    fun,
    fun_fvars,
    names,
)

Empty, x, y = names("Empty", "x", "y")
u, v = Name.simple("u").level(), Name.simple("v").level()


class TestName(object):
    def test_simple(self):
        assert Name.simple("foo") == Name.of(["foo"])

    def test_simple_hierarchical(self):
        assert Name.simple("foo.bar") == Name.of(["foo.bar"])

    def test_from_str(self):
        assert Name.from_str("foo") == Name.of(["foo"])

    def test_from_str_multipart(self):
        assert Name.from_str("foo.bar") == Name.of(["foo", "bar"])

    def test_child(self):
        assert Name.simple("foo").child("bar") == Name.of(["foo", "bar"])

    def test_child_anonymous(self):
        assert Name.ANONYMOUS.child("foo") == Name.simple("foo")

    def test_is_private_via_prefix(self):
        assert Name.of(["_private", "foo"]).is_private

    def test_is_private_via_nested(self):
        assert Name.from_str("foo._private.bar.0.baz").is_private

    def test_not_private(self):
        assert not Name.of(["foo"]).is_private

    def test_not_private_nested(self):
        assert not Name.of(["foo", "bar"]).is_private

    def test_eq_same_identity_hash_consed(self):
        """Names with equal components are hash-consed to the same instance."""
        n1 = Name.simple("Nat")
        n2 = Name.simple("Nat")
        assert n1 is n2
        assert n1 == n2

    def test_ne_same_identity_hash_consed(self):
        """Names with equal components are hash-consed; `!=` is False."""
        n1 = Name.simple("Nat")
        n2 = Name.simple("Nat")
        assert n1 is n2
        assert not (n1 != n2)  # noqa: SIM202

    def test_app(self):
        bar = Name.of(["foo", "bar"])
        bvar = BVar(0)
        assert bar.app(bvar) == App(bar.const(), bvar)

    def test_const_no_levels(self):
        bar = Name.of(["foo", "bar"])
        assert bar.const() == Const(bar, [])

    def test_const_with_levels(self):
        bar = Name.of(["foo", "bar"])
        assert bar.const([u, v]) == Const(bar, [u, v])

    def test_let(self):
        foo = Name.simple("foo")
        Nat = Name.simple("Nat")
        zero = Nat.child("zero")
        bvar = BVar(0)
        assert foo.let(
            type=Nat.const(),
            value=zero.const(),
            body=bvar,
        ) == Let(
            name=foo,
            type=Nat.const(),
            value=zero.const(),
            body=bvar,
        )

    def test_level(self):
        assert Name.simple("foo").level() == LevelParam(Name.of(["foo"]))

    def test_definition(self):
        foo = Name.simple("foo")
        Nat = Name.simple("Nat")
        zero = Nat.child("zero")
        assert foo.definition(
            type=Nat.const(),
            value=zero.const(),
        ) == Declaration(
            name=foo,
            type=Nat.const(),
            levels=[],
            kind=Definition(value=zero.const(), hint=1),
        )

    def test_axiom(self):
        foo = Name.simple("foo")
        assert foo.axiom(type=NAT) == Declaration(
            name=foo,
            type=NAT,
            levels=[],
            kind=Axiom(),
        )

    def test_theorem(self):
        foo = Name.simple("foo")
        # FIXME: this theorem is not a Prop, but that's too annoying to make
        theorem = foo.theorem(type=NAT, value=NAT_ZERO)
        assert theorem == Declaration(
            name=Name.simple("foo"),
            type=NAT,
            levels=[],
            kind=Theorem(value=NAT_ZERO),
        )

    def test_inductive(self):
        assert Empty.inductive(type=TYPE) == Declaration(
            name=Empty,
            type=TYPE,
            levels=[],
            kind=Inductive(
                name=Empty,
                all=[Empty],
                constructors=[],
                recursors=[],
                num_nested=0,
                num_params=0,
                num_indices=0,
                is_recursive=False,
                has_large_elim=True,
            ),
        )

    def test_structure(self):
        Point = Name.simple("Point")
        x_nat, y_nat = x.binder(type=NAT), y.binder(type=NAT)
        mk = Point.child("mk").constructor(
            type=forall(x_nat, y_nat)(Point.const()),
        )
        struct = Point.structure(type=TYPE, constructor=mk)
        assert struct == Point.inductive(
            type=TYPE,
            constructors=[mk],
            has_projections=True,
            has_eta=True,
            has_large_elim=True,
        )

    def test_structure_defaults_num_params_from_constructor(self):
        Box = Name.simple("Box")
        a = Name.simple("a").binder(type=TYPE).fvar()
        val = Name.simple("val").binder(type=a).fvar()
        mk = Box.child("mk").constructor(
            type=forall(a, val)(Box.app(a)),
            num_params=1,
        )
        assert mk.kind.num_fields == 1
        struct = Box.structure(type=arrow(TYPE, TYPE), constructor=mk)
        assert struct.kind.num_params == 1
        assert struct == Box.inductive(
            type=arrow(TYPE, TYPE),
            constructors=[mk],
            num_params=1,
            has_projections=True,
            has_eta=True,
            has_large_elim=True,
        )

    def test_structure_explicit_num_params_and_recursors(self):
        Box = Name.simple("Box")
        mk = Box.child("mk").constructor(type=Box.const(), num_params=0)
        rec = Box.child("rec").recursor(type=Box.const())
        struct = Box.structure(
            type=TYPE, constructor=mk, num_params=2, recursors=[rec],
        )
        assert struct.kind.num_params == 2
        assert struct.kind.recursors == [rec]

    def test_constructor(self):
        True_ = Name.simple("True")
        intro = True_.child("intro")
        assert intro.constructor(type=True_.const()) == Declaration(
            name=intro,
            type=True_.const(),
            levels=[],
            kind=Constructor(num_params=0, num_fields=0, induct=True_),
        )

    def test_constructor_auto_num_fields(self):
        Pair = Name.simple("Pair")
        a = Name.simple("a").binder(type=TYPE).fvar()
        b = Name.simple("b").binder(type=TYPE).fvar()
        mk = Pair.child("mk").constructor(
            type=forall(a, b, x.binder(type=a), y.binder(type=b))(Pair.app(a, b)),
            num_params=2,
        )
        assert mk.kind.num_params == 2
        assert mk.kind.num_fields == 2

        # Clamps at 0 if num_params exceeds leading binders
        clamped = Pair.child("empty").constructor(type=Pair.const(), num_params=3)
        assert clamped.kind.num_fields == 0

        # Explicit num_fields override is respected
        explicit = Pair.child("override").constructor(
            type=arrow(NAT, Pair.const()),
            num_params=0,
            num_fields=5,
        )
        assert explicit.kind.num_fields == 5

    def test_recursor(self):
        rec = Empty.child("rec")
        assert rec.recursor(type=Empty.const()) == Declaration(
            name=rec,
            type=Empty.const(),
            levels=[],
            kind=Recursor(
                all=[Empty],
                rules=[],
                num_motives=1,
                num_params=0,
                num_indices=0,
                num_minors=0,
                k=0,
            ),
        )

    def test_opaque(self):
        o = Name.simple("o")
        Nat = Name.simple("Nat")
        zero = Nat.child("zero")
        assert o.opaque(type=Nat.const(), value=zero.const()) == Declaration(
            name=o,
            type=Nat.const(),
            levels=[],
            kind=Opaque(value=zero.const()),
        )

    def test_proj(self):
        Prod = Name.simple("Prod")
        mk = Prod.child("mk")
        expr = mk.app(NAT_ZERO, NAT_ZERO)
        assert Prod.proj(0, expr) == Proj(Prod, 0, expr)

    def test_binder(self):
        Nat = Name.simple("Nat").const()
        assert x.binder(type=Nat) == Binder.default(x, Nat)

    def test_implicit_binder(self):
        Nat = Name.simple("Nat").const()
        assert x.implicit_binder(type=Nat) == Binder.implicit(x, Nat)

    def test_instance_implicit_binder(self):
        NeZero = Name.simple("NeZero").const()
        assert x.instance_binder(type=NeZero) == Binder.instance(x, NeZero)

    def test_strict_implicit_binder(self):
        Nat = Name.simple("Nat").const()
        assert x.strict_implicit_binder(type=Nat) == Binder.strict_implicit(x, Nat)

    def test_hash_is_order_sensitive(self):
        assert Name.of(["foo", "bar"]).hash() != Name.of(["bar", "foo"]).hash()


def test_names():
    assert names("foo", "A.b") == [Name.simple("foo"), Name.of(["A", "b"])]


class TestBinder(object):
    def test_to_implicit(self):
        Nat = Name.simple("Nat").const()
        binder = Binder.default(name=x, type=Nat).to_implicit()
        assert binder == Binder.implicit(name=x, type=Nat)

    def test_default_is_default(self):
        assert Name.simple("x").binder(type=NAT).is_default()

    def test_not_default_is_not_default(self):
        assert not Name.simple("x").implicit_binder(type=NAT).is_default()

    def test_eq_distinguishes_style(self):
        b_def = Binder.default(name=x, type=NAT)
        b_imp = Binder.implicit(name=x, type=NAT)
        b_inst = Binder.instance(name=x, type=NAT)
        b_strict = Binder.strict_implicit(name=x, type=NAT)
        assert b_def == Binder.default(name=x, type=NAT)
        assert b_def != b_imp
        assert b_imp != b_inst
        assert b_inst != b_strict


class TestDeclaration(object):
    def test_const(self):
        decl = Name.simple("foo").axiom(type=NAT)
        assert decl.const() == Const(Name.simple("foo"), [])

    def test_app(self):
        decl = Name.simple("foo").axiom(type=arrow(NAT, NAT, NAT))
        assert decl.app(NAT_ZERO) == App(decl.const(), NAT_ZERO)
        assert decl.app(NAT_ZERO, BVar(0)) == App(App(decl.const(), NAT_ZERO), BVar(0))

    def test_proj(self):
        Prod = Name.simple("Prod")
        mk = Prod.child("mk").constructor(type=arrow(NAT, NAT, Prod.const()))
        struct = Prod.structure(type=TYPE, constructor=mk)
        expr = mk.app(NAT_ZERO, NAT_ZERO)
        assert struct.proj(1, expr) == Proj(Prod, 1, expr)

    def test_const_with_level_params_no_levels(self):
        decl = Name.simple("foo").axiom(type=NAT)
        assert decl.const_with_level_params() == Const(Name.simple("foo"), [])

    def test_const_with_level_params_polymorphic(self):
        u, v = Name.simple("u"), Name.simple("v")
        decl = Name.simple("foo").axiom(type=u.level().sort(), levels=[u, v])
        assert decl.const_with_level_params() == Const(
            Name.simple("foo"),
            [LevelParam(u), LevelParam(v)],
        )


def test_builtin_constants():
    assert LEVEL_ONE == LEVEL_ZERO.succ()
    assert LEVEL_ONE.sort() == TYPE
    assert BOOL == Name.simple("Bool").const()
    assert BOOL_TRUE == Name.of(["Bool", "true"]).const()
    assert BOOL_FALSE == Name.of(["Bool", "false"]).const()
    expected_nat_ops = [
        (NAT_ADD, "add"),
        (NAT_SUB, "sub"),
        (NAT_MUL, "mul"),
        (NAT_POW, "pow"),
        (NAT_GCD, "gcd"),
        (NAT_MOD, "mod"),
        (NAT_DIV, "div"),
        (NAT_BEQ, "beq"),
        (NAT_BLE, "ble"),
        (NAT_LAND, "land"),
        (NAT_LOR, "lor"),
        (NAT_XOR, "xor"),
        (NAT_SHIFT_LEFT, "shiftLeft"),
        (NAT_SHIFT_RIGHT, "shiftRight"),
    ]
    for const, op_name in expected_nat_ops:
        assert const == Name.of(["Nat", op_name]).const()


class TestLevel(object):
    @pytest.mark.parametrize(
        "lhs, rhs, expected",
        [
            (LEVEL_ZERO, LEVEL_ZERO, LEVEL_ZERO),
            (LEVEL_ZERO, LEVEL_ZERO.succ(), LEVEL_ZERO.succ()),
            (
                LEVEL_ZERO.succ(),
                LEVEL_ZERO.succ().succ().succ(),
                LEVEL_ZERO.succ().succ().succ(),
            ),
            (LEVEL_ZERO.succ(), LEVEL_ZERO, LEVEL_ZERO.succ()),
            (
                LEVEL_ZERO.succ().succ(),
                LEVEL_ZERO.succ(),
                LEVEL_ZERO.succ().succ(),
            ),
            (u, u, u),
            (u, v, LevelMax(u, v)),
            (u.succ(), v, LevelMax(u.succ(), v)),
            (u, v.succ(), LevelMax(u, v.succ())),
            (u.succ(), v.succ(), u.max(v).succ()),
            (u.succ(), u, u.succ()),
            (u, u.succ(), u.succ()),
            (u, u.max(v), u.max(v)),
            (v, u.max(v), u.max(v)),
            # `imax u v` is 0 when v is, so it cannot absorb u.
            (u, u.imax(v), LevelMax(u, u.imax(v))),
            (v, u.imax(v), u.imax(v)),
        ],
        ids=[
            "0_0",
            "0_1",
            "1_3",
            "1_0",
            "2_1",
            "u_u",
            "u_v",
            "u+1_v",
            "u_v+1",
            "u+1_v+1",
            "u+1_u",
            "u_u+1",
            "u_maxuv",
            "v_maxuv",
            "u_imaxuv",
            "v_imaxuv",
        ],
    )
    def test_max(self, lhs, rhs, expected):
        assert lhs.max(rhs) == expected

    @pytest.mark.parametrize(
        "lhs, rhs, expected",
        [
            (LEVEL_ZERO, LEVEL_ZERO, LEVEL_ZERO),
            # imax 1 0 = 0
            (LEVEL_ZERO.succ(), LEVEL_ZERO, LEVEL_ZERO),
            # in fact imax u 0 = 0 for any u
            (u, LEVEL_ZERO, LEVEL_ZERO),
            # but imax 0 1 = 1
            (LEVEL_ZERO, LEVEL_ZERO.succ(), LEVEL_ZERO.succ()),
            # in fact imax 0 u = u for any u
            (LEVEL_ZERO, u, u),
            # and in fact imax 1 u = u for any u as well
            (LEVEL_ZERO.succ(), u, u),
            (u, u, u),
            (u, v, LevelIMax(u, v)),
        ],
        ids=[
            "0_0",
            "1_0",
            "u_0",
            "0_1",
            "0_u",
            "1_u",
            "u_u",
            "u_v",
        ],
    )
    def test_imax(self, lhs, rhs, expected):
        assert lhs.imax(rhs) == expected

    def test_imax_distributes_over_max_and_imax(self):
        w = Name.simple("w").level()
        assert u.imax(v.max(w)).eq(u.imax(v).max(u.imax(w)))
        assert u.imax(v.max(w)).normalize() == u.imax(v).max(u.imax(w)).normalize()
        assert u.imax(v.imax(w)).eq(u.imax(w).max(v.imax(w)))
        assert u.imax(v.imax(w)).normalize() == u.imax(w).max(v.imax(w)).normalize()
        assert u.imax(v.max(LEVEL_ZERO.succ())).eq(
            u.max(v).max(LEVEL_ZERO.succ()),
        )
        # Direct `leq` without going through `eq`:
        assert u.imax(v.max(w)).leq(u.imax(v).max(u.imax(w)))
        assert u.imax(v.imax(w)).leq(u.imax(w).max(v.imax(w)))

    @pytest.mark.parametrize(
        "lhs, rhs",
        [
            (LEVEL_ZERO, LEVEL_ZERO.succ()),
            (LEVEL_ZERO.succ(), LEVEL_ZERO.succ().succ()),
            (u, u.succ()),
            (u, u.succ().succ()),
            (LEVEL_ZERO, u),
            (LEVEL_ZERO, u.max(v)),
            (LEVEL_ZERO, u.imax(v)),
            (u.max(v), u.succ().max(v.succ())),
            (u.imax(v), u.succ().imax(v.succ())),
        ],
        ids=[
            "0_1",
            "1_2",
            "u_u+1",
            "u_u+2",
            "0_u",
            "0_max_uv",
            "0_imax_uv",
            "max_uv_u+1v+1",
            "imax_uv_u+1v+1",
        ],
    )
    def test_leq_lt(self, lhs, rhs):
        assert lhs.leq(rhs)
        assert not rhs.leq(lhs)

    @pytest.mark.parametrize(
        "lhs, rhs",
        [
            (LEVEL_ZERO, LEVEL_ZERO),
            (LEVEL_ZERO.succ(), LEVEL_ZERO.succ()),
            (LEVEL_ZERO.succ().succ(), LEVEL_ZERO.succ().succ()),
            (u, u),
            (u.succ(), u.succ()),
            (u.succ().succ(), u.succ().succ()),
            (u.max(v), u.max(v)),
            (u.max(v).succ(), u.max(v).succ()),
            (u.imax(v), u.imax(v)),
            (u.imax(v).succ(), u.imax(v).succ()),
        ],
        ids=[
            "0_0",
            "1_1",
            "2_2",
            "u_u",
            "u+1_u+1",
            "u+2_u+2",
            "max_uv",
            "max_uv+1",
            "imax_uv",
            "imax_uv+1",
        ],
    )
    def test_leq_eq(self, lhs, rhs):
        assert lhs.leq(rhs)
        assert rhs.leq(lhs)
        assert lhs.eq(rhs)
        assert rhs.eq(lhs)

    def test_leq_eq_hash_consed_max_succ(self):
        """(max 1 u) + 1 ≤ (max 1 u) + 1. Hash-consing collapses to identity."""
        u1 = Name.simple("u").level()
        u2 = Name.simple("u").level()
        lhs = LEVEL_ZERO.succ().max(u1).succ()
        rhs = LEVEL_ZERO.succ().max(u2).succ()
        assert lhs is rhs
        assert lhs.leq(rhs)
        assert rhs.leq(lhs)
        assert lhs.eq(rhs)

    def test_leq_eq_hash_consed_param(self):
        """u ≤ u. Hash-consing collapses structurally-equal params to identity."""
        u1 = Name.simple("u").level()
        u2 = Name.simple("u").level()
        assert u1 is u2
        assert u1.leq(u2)
        assert u2.leq(u1)
        assert u1.eq(u2)

    def test_leq_eq_nested_max_dup(self):
        """max (max 1 u) (max 1 u) ≤ max 1 u."""
        u1 = Name.simple("u").level()
        u2 = Name.simple("u").level()
        u3 = Name.simple("u").level()
        inner1 = LEVEL_ZERO.succ().max(u1)
        inner2 = LEVEL_ZERO.succ().max(u2)
        lhs = LevelMax(inner1, inner2)
        rhs = LEVEL_ZERO.succ().max(u3)
        assert lhs.leq(rhs)
        assert rhs.leq(lhs)
        assert lhs.eq(rhs)

    def test_max_gt_zero(self):
        """0 ≤ max(u, v)"""
        assert u.max(v).gt(LEVEL_ZERO, 0)

    def test_max_gt_param(self):
        """u ≤ max(u, v)"""
        u2 = Name.simple("u").level()
        assert u.max(v).gt(u2, 0)

    def test_max_gt_param_positive_balance(self):
        """u + 1 ≤ max(u, v) is unknown"""
        assert not u.max(v).gt(u, 1)

    def test_max_gt_param_negative_balance(self):
        """u - 1 ≤ max(u, v)"""
        assert u.max(v).gt(u, -1)

    def test_param_gt_zero(self):
        """0 ≤ u"""
        assert u.gt(LEVEL_ZERO, 0)

    def test_param_gt_same(self):
        """u ≤ u with distinct objects"""
        u2 = Name.simple("u").level()
        assert u.gt(u2, 0)

    def test_param_gt_different(self):
        """v ≤ u is unknown"""
        assert not u.gt(v, 0)

    def test_param_gt_zero_positive(self):
        """1 ≤ u is unknown"""
        assert not u.gt(LEVEL_ZERO, 1)

    def test_param_gt_zero_negative(self):
        """-1 ≤ u"""
        assert u.gt(LEVEL_ZERO, -1)

    def test_succ(self):
        assert u.succ() == LevelSucc(LevelParam(Name.of(["u"])))

    def test_succ_level_zero(self):
        assert LEVEL_ZERO.succ() == LevelSucc(LEVEL_ZERO)

    def test_sort(self):
        assert LEVEL_ZERO.sort() == Sort(LEVEL_ZERO) == PROP

    def test_subst_tag_and_fast_subst(self):
        from rpython.rtyper.lltypesystem import lltype, rffi

        from rpylean._kernel._ll import _subst_level_fast, _subst_lvl_inline

        def tag(lvl):
            return rffi.cast(lltype.Signed, lvl._subst_tag)

        w = Name.simple("w").level()
        z = Name.simple("z").level()
        assert tag(LEVEL_ZERO) == 0
        assert tag(LEVEL_ONE) == 0
        assert tag(LEVEL_ONE.succ()) == 0
        assert tag(LevelMax(LEVEL_ZERO, LEVEL_ONE)) == 0
        assert tag(LevelIMax(LEVEL_ZERO, LEVEL_ONE)) == 0
        assert tag(u) == 1
        assert tag(u.succ()) == 2
        assert tag(u.succ().succ()) == 3
        assert tag(u.max(v)) == 3
        assert tag(u.imax(v)) == 3
        assert tag(LevelMax(LEVEL_ONE, u)) == 3
        assert tag(LevelIMax(LEVEL_ONE, u)) == 3

        params = [Name.simple("u"), Name.simple("v"), Name.simple("w"), Name.simple("z")]
        clevels = [LEVEL_ONE, LEVEL_ONE.succ(), LEVEL_ZERO, LEVEL_ONE.succ().succ()]
        for np in (1, 2, 3, 4):
            ps = params[:np]
            cs = clevels[:np]
            for lvl in (
                LEVEL_ZERO,
                LEVEL_ONE,
                u,
                v,
                w,
                z,
                u.succ(),
                v.succ(),
                w.succ(),
                z.succ(),
                u.succ().succ(),
                u.max(v),
                u.imax(v),
            ):
                expected = lvl.subst_levels_lists(ps, cs)
                assert _subst_level_fast(lvl, ps, cs) == expected
                assert _subst_lvl_inline(lvl, ps, cs, np) == expected


class TestConst(object):
    def test_child(self):
        name = Name.simple("foo")
        assert name.const().child("bar") == name.child("bar").const()

    def test_app(self):
        bvar = BVar(0)
        id = Name.simple("id").const()
        assert id.app(bvar) == App(id, bvar)

    def test_app_multiarg(self):
        b0, b1, b2 = BVar(0), BVar(1), BVar(2)
        foo = Name.simple("foo").const()
        assert foo.app(b0, b1, b2) == App(App(App(foo, b0), b1), b2)


class TestLitNat(object):
    def test_char(self):
        assert LitNat.char("o") == LitNat.int(111)

    def test_int(self):
        assert LitNat.int(37) == LitNat(rbigint.fromint(37))


class TestLitStr(object):
    def test_has_no_level_param(self):
        lit = LitStr("hi")
        assert not lit.has_level_param()

    def test_incr_free_bvars(self):
        lit = LitStr("hi")
        assert lit.incr_free_bvars(1, 0) is lit


class TestForAll(object):
    def test_single(self):
        nat = x.binder(type=NAT)
        assert forall(nat)(y.const()) == ForAll(binder=nat, body=y.const())

    def test_multiple(self):
        P = Name.simple("P").const()
        x_nat = x.binder(type=NAT)
        y_type = y.binder(type=TYPE)
        assert forall(x_nat, y_type)(P) == ForAll(
            binder=x_nat,
            body=ForAll(binder=y_type, body=P),
        )

    def test_fvars_abstracted_in_types_and_body(self):
        a = Name.simple("a").implicit_binder(type=TYPE).fvar()
        x_fv = x.binder(type=a).fvar()
        y_fv = y.binder(type=a).fvar()
        got = forall(a, x_fv, y_fv)(Name.simple("Eq").app(a, x_fv, y_fv))
        expected = ForAll(
            a.binder,
            ForAll(
                x.binder(type=BVar(0)),
                ForAll(
                    y.binder(type=BVar(1)),
                    Name.simple("Eq").app(BVar(2), BVar(1), BVar(0)),
                ),
            ),
        )
        assert got == expected
        assert forall_fvars([a, x_fv, y_fv], Name.simple("Eq").app(a, x_fv, y_fv)) == expected

    def test_mixed_binder_and_fvar(self):
        # Plain Binder whose .fvar() was created separately must NOT be abstracted.
        a_binder = Name.simple("a").binder(type=TYPE)
        a_fv = a_binder.fvar()
        x_fv = x.binder(type=NAT).fvar()
        f_const = Name.simple("f").const()
        # `a_binder` is plain, so `a_fv` stays free while `x_fv` binds to BVar(0),
        # and an explicit BVar(1) referencing the outer `a_binder` stays BVar(1).
        got = forall(a_binder, x_fv)(f_const.app(a_fv, x_fv, BVar(1)))
        expected = ForAll(
            a_binder,
            ForAll(
                x_fv.binder,
                f_const.app(a_fv, BVar(0), BVar(1)),
            ),
        )
        assert got == expected

    def test_fvar_followed_by_plain_binder_adjusts_depth(self):
        a_fv = Name.simple("a").binder(type=TYPE).fvar()
        plain = x.binder(type=a_fv)
        got = forall(a_fv, plain)(Name.simple("P").app(a_fv, BVar(0)))
        expected = ForAll(
            a_fv.binder,
            ForAll(
                x.binder(type=BVar(0)),
                Name.simple("P").app(BVar(1), BVar(0)),
            ),
        )
        assert got == expected

    def test_empty_fvars_helpers(self):
        body = Name.simple("P").const()
        assert forall_fvars([], body) is body
        assert fun_fvars([], body) is body

    def test_fvars_inside_let_proj_and_nested_binders(self):
        S = Name.simple("S")
        a_fv = Name.simple("a").binder(type=TYPE).fvar()
        x_fv = x.binder(type=a_fv).fvar()
        inner_let = y.let(type=a_fv, value=x_fv, body=S.proj(0, BVar(0)).app(x_fv))
        nested_lam = fun(Name.simple("z").binder(type=a_fv))(
            Name.simple("f").app(a_fv, x_fv, BVar(0)),
        )
        got = forall(a_fv, x_fv)(Name.simple("g").app(inner_let, nested_lam))
        expected = ForAll(
            a_fv.binder,
            ForAll(
                x.binder(type=BVar(0)),
                Name.simple("g").app(
                    y.let(
                        type=BVar(1),
                        value=BVar(0),
                        body=S.proj(0, BVar(0)).app(BVar(1)),
                    ),
                    Lambda(
                        Name.simple("z").binder(type=BVar(1)),
                        Name.simple("f").app(BVar(2), BVar(1), BVar(0)),
                    ),
                ),
            ),
        )
        assert got == expected

    def test_duplicate_fvar_raises(self):
        a_fv = Name.simple("a").binder(type=TYPE).fvar()
        with pytest.raises(ValueError):
            forall(a_fv, a_fv)(a_fv)
        with pytest.raises(ValueError):
            fun(a_fv, a_fv)(a_fv)

    def test_telescope_reuse(self):
        from rpylean.objects import Telescope

        a_fv = Name.simple("a").binder(type=TYPE).fvar()
        x_fv = x.binder(type=a_fv).fvar()
        tele = Telescope(a_fv, x_fv)
        assert tele.forall(a_fv) == forall(a_fv, x_fv)(a_fv)
        assert tele.fun(x_fv) == fun(a_fv, x_fv)(x_fv)


class TestFun(object):
    def test_single(self):
        nat = x.binder(type=NAT)
        assert fun(nat)(y.const()) == Lambda(binder=nat, body=y.const())

    def test_multiple(self):
        P = Name.simple("P").const()
        x_nat = x.binder(type=NAT)
        y_type = y.binder(type=TYPE)
        assert fun(x_nat, y_type)(P) == Lambda(
            binder=x_nat,
            body=Lambda(binder=y_type, body=P),
        )

    def test_fvars_and_fun_fvars(self):
        a = Name.simple("a").implicit_binder(type=TYPE).fvar()
        x_fv = x.binder(type=a).fvar()
        got = fun(a, x_fv)(x_fv)
        expected = Lambda(
            a.binder,
            Lambda(x.binder(type=BVar(0)), BVar(0)),
        )
        assert got == expected
        assert fun_fvars([a, x_fv], x_fv) == expected


class TestArrow(object):
    def test_binary_and_right_associative(self):
        assert _arrow(NAT, PROP) == ForAll(Name.ANONYMOUS.binder(type=NAT), PROP)
        assert arrow(NAT, PROP) == _arrow(NAT, PROP)
        assert arrow(NAT, TYPE, PROP) == _arrow(NAT, _arrow(TYPE, PROP))

    def test_shifts_free_bvars_in_codomain(self):
        # Under one binder `a : Type`, `BVar(0) -> BVar(0)` must shift the codomain to BVar(1).
        expr = arrow(BVar(0), BVar(0))
        assert expr == ForAll(Name.ANONYMOUS.binder(type=BVar(0)), BVar(1))

        # Three-way arrow shifts codomains at each step.
        triple = arrow(BVar(0), BVar(0), BVar(0))
        assert triple == ForAll(
            Name.ANONYMOUS.binder(type=BVar(0)),
            ForAll(Name.ANONYMOUS.binder(type=BVar(1)), BVar(2)),
        )

    def test_composes_with_forall_fvars(self):
        a = Name.simple("a").binder(type=TYPE).fvar()
        got = forall(a)(arrow(a, a))
        expected = ForAll(
            a.binder,
            ForAll(Name.ANONYMOUS.binder(type=BVar(0)), BVar(1)),
        )
        assert got == expected

    def test_preserves_bound_bvars_while_shifting_free(self):
        # Bound BVar(0) inside the codomain's binder stays 0; free BVar(1) shifts to 2.
        got = arrow(BVar(0), forall(x.binder(type=NAT))(Name.simple("f").app(BVar(0), BVar(1))))
        expected = ForAll(
            Name.ANONYMOUS.binder(type=BVar(0)),
            ForAll(
                x.binder(type=NAT),
                Name.simple("f").app(BVar(0), BVar(2)),
            ),
        )
        assert got == expected


class TestLevelOrderSoundness(object):
    """
    The level order against a brute-force oracle: for random levels
    over a few parameters, `leq` and `eq` must never claim more than
    holds for every assignment of the parameters (in a small range;
    a claim that holds there but not beyond would need an explicit
    universe above the range, which the generator keeps small).
    """

    PARAMS = ["u", "v", "w"]

    @staticmethod
    def _eval(level, assignment):
        if isinstance(level, LevelZero):
            return 0
        if isinstance(level, LevelSucc):
            return TestLevelOrderSoundness._eval(level.parent, assignment) + 1
        if isinstance(level, LevelMax):
            return max(
                TestLevelOrderSoundness._eval(level.lhs, assignment),
                TestLevelOrderSoundness._eval(level.rhs, assignment),
            )
        if isinstance(level, LevelIMax):
            rhs = TestLevelOrderSoundness._eval(level.rhs, assignment)
            if rhs == 0:
                return 0
            return max(TestLevelOrderSoundness._eval(level.lhs, assignment), rhs)
        return assignment[level.name.str()]

    def _holds_leq(self, l1, l2):
        import itertools
        for values in itertools.product(range(4), repeat=len(self.PARAMS)):
            assignment = dict(zip(self.PARAMS, values))
            if self._eval(l1, assignment) > self._eval(l2, assignment):
                return False
        return True

    def _random_level(self, rng, depth):
        from rpylean.objects import level_imax, level_max
        kind = rng.randint(0, 4 if depth > 0 else 1)
        if kind == 0:
            return LEVEL_ZERO
        if kind == 1:
            return Name.simple(rng.choice(self.PARAMS)).level()
        if kind == 2:
            return self._random_level(rng, depth - 1).succ()
        if kind == 3:
            return level_max(self._random_level(rng, depth - 1), self._random_level(rng, depth - 1))
        return level_imax(self._random_level(rng, depth - 1), self._random_level(rng, depth - 1))

    def test_never_unsound(self):
        import random
        rng = random.Random(20260902)
        for _ in range(400):
            l1 = self._random_level(rng, 3)
            l2 = self._random_level(rng, 3)
            if l1.leq(l2):
                assert self._holds_leq(l1, l2), (l1, l2)
            if l1.eq(l2):
                assert self._holds_leq(l1, l2) and self._holds_leq(l2, l1), (l1, l2)

    def test_normal_form_keeps_the_value(self):
        """
        Normalizing never changes a level's value under any assignment,
        and a level that claims it is never zero never is.
        """
        import itertools
        import random
        rng = random.Random(20260903)
        for _ in range(400):
            level = self._random_level(rng, 3)
            normal = level.normalize()
            never_zero = level.is_not_zero()
            for values in itertools.product(range(4), repeat=len(self.PARAMS)):
                assignment = dict(zip(self.PARAMS, values))
                value = self._eval(level, assignment)
                assert self._eval(normal, assignment) == value, (level, normal)
                if never_zero:
                    assert value != 0, level

    def test_succ_of_already_normalized_max(self):
        """
        `succ(max u (v + 1))` must still push `+ 1` into both branches
        even when `max u (v + 1)` was already normalized beforehand.
        """
        a = Name.simple("u_norm_test").level()
        b = Name.simple("v_norm_test").level()
        m = a.max(b.succ())
        assert m.normalize() is m
        got = m.succ().normalize()
        expected = a.succ().max(b.succ().succ()).normalize()
        assert got == expected


class TestNameInterning(object):
    def test_num_child_int_matches_rbigint(self):
        from rpython.rlib.rbigint import rbigint
        base = Name.simple("TestNumIntern")
        for n in [0, 1, 42, 100000, (1 << 32) + 7]:
            a = base.num_child_int(n)
            b = base.num_child(rbigint.fromint(n))
            assert a is b
            assert a.small_idx() == n
            assert a.idx_str() == str(n)
            assert a.str() == "TestNumIntern.%d" % n

    def test_num_child_huge_bigint_interned(self):
        from rpython.rlib.rbigint import rbigint
        base = Name.simple("TestBigNumIntern")
        big_str = "1234567890123456789012345678901234567890"
        a = base.num_child(rbigint.fromdecimalstr(big_str))
        b = base.num_child(rbigint.fromdecimalstr(big_str))
        assert a is b
        assert a.idx_str() == big_str
        assert a.str() == "TestBigNumIntern." + big_str

    def test_name_tables_grow_and_preserve_identity(self):
        base = Name.simple("TestGrowIntern")
        str_names = [base.child("k_%d" % i) for i in range(5000)]
        num_names = [base.num_child_int(i) for i in range(5000)]
        for i in range(0, 5000, 17):
            assert base.child("k_%d" % i) is str_names[i]
            assert base.num_child_int(i) is num_names[i]


def test_bvar_bounds():
    from rpylean._objects._exprs import _LOOSE_MASK
    from rpylean.objects import BVar

    assert BVar(0).loose_bvar_range() == 1
    assert BVar(_LOOSE_MASK - 1).loose_bvar_range() == _LOOSE_MASK
    with pytest.raises(ValueError):
        BVar(-1)
    with pytest.raises(ValueError):
        BVar(_LOOSE_MASK)
    with pytest.raises(ValueError):
        BVar(_LOOSE_MASK + 100)


def test_sort_format_level_matches_sort_str():
    for lvl in [LEVEL_ZERO, LEVEL_ONE, LEVEL_ONE.succ(), u, u.succ(), u.succ().succ()]:
        assert Sort.format_level(lvl) == Sort(lvl).str()


def test_drop_checked_value_swaps_to_shared_singleton():
    thm1 = Name.simple("t1").theorem(type=PROP, value=PROP)
    thm2 = Name.simple("t2").theorem(type=PROP, value=PROP)
    thm1.drop_checked_value()
    thm2.drop_checked_value()
    assert thm1.kind is thm2.kind
    assert thm1.kind.get_value() is None

    op1 = Name.simple("o1").opaque(type=NAT, value=NAT_ZERO)
    op2 = Name.simple("o2").opaque(type=NAT, value=NAT_ZERO)
    op1.drop_checked_value()
    op2.drop_checked_value()
    assert op1.kind is op2.kind
    assert op1.kind.get_value() is None

    defn = Name.simple("d").definition(type=NAT, value=NAT_ZERO)
    orig_kind = defn.kind
    defn.drop_checked_value()
    assert defn.kind is orig_kind
    assert defn.kind.get_value() == NAT_ZERO
