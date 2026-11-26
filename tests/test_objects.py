from rpython.rlib.rbigint import rbigint
import pytest

from rpylean.objects import (
    NAT,
    NAT_ZERO,
    PROP,
    TYPE,
    LEVEL_ZERO,
    Binder,
    Name,
    App,
    Axiom,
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
    Opaque,
    Proj,
    Recursor,
    Sort,
    Theorem,
    forall,
    fun,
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
        assert not (n1 != n2)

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
                is_reflexive=False,
            ),
        )

    def test_structure(self):
        Point = Name.simple("Point")
        x_nat, y_nat = x.binder(type=NAT), y.binder(type=NAT)
        mk = Point.child("mk").constructor(
            type=forall(x_nat, y_nat)(Point.const()),
            num_params=0,
            num_fields=2,
        )
        struct = Point.structure(type=TYPE, constructor=mk)
        assert struct == Point.inductive(
            type=TYPE,
            constructors=[mk],
        )

    def test_constructor(self):
        True_ = Name.simple("True")
        intro = True_.child("intro")
        assert intro.constructor(type=True_.const()) == Declaration(
            name=intro,
            type=True_.const(),
            levels=[],
            kind=Constructor(num_params=0, num_fields=0, induct=True_),
        )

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
        assert x.binder(type=Nat) == Binder(
            name=x,
            type=Nat,
            left="(",
            right=")",
        )

    def test_implicit_binder(self):
        Nat = Name.simple("Nat").const()
        assert x.implicit_binder(type=Nat) == Binder(
            name=x,
            type=Nat,
            left="{",
            right="}",
        )

    def test_instance_implicit_binder(self):
        NeZero = Name.simple("NeZero").const()
        assert x.instance_binder(type=NeZero) == Binder(
            name=x,
            type=NeZero,
            left="[",
            right="]",
        )

    def test_strict_implicit_binder(self):
        Nat = Name.simple("Nat").const()
        assert x.strict_implicit_binder(type=Nat) == Binder(
            name=x,
            type=Nat,
            left="⦃",
            right="⦄",
        )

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
    def test_subst_levels(self):
        lit = LitStr("hi")
        assert lit.subst_levels({Name.simple("u"): LEVEL_ZERO}) is lit

    def test_bind_fvar(self):
        lit = LitStr("hi")
        fvar = x.binder(type=NAT).fvar()
        assert lit.bind_fvar(fvar, 0) is lit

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
        from rpylean.objects import level_max, level_imax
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
            assert a.idx_int() == n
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
    from rpylean.objects import BVar, _LOOSE_MASK

    assert BVar(0).loose_bvar_range() == 1
    assert BVar(_LOOSE_MASK - 1).loose_bvar_range() == _LOOSE_MASK
    with pytest.raises(ValueError):
        BVar(-1)
    with pytest.raises(ValueError):
        BVar(_LOOSE_MASK)
    with pytest.raises(ValueError):
        BVar(_LOOSE_MASK + 100)
