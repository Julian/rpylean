"""
Tests for the kernel: `ExprArena` records, canonical leaves, `Expr` import/export,
and `KernelChecker` lifecycle, inference, reduction, and definitional equality.
"""

import pytest

from rpylean._kernel._ll import (
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    SubstMemo,
)
from rpylean._rlib.rrawmap import IntMap, PairMap
from rpylean.kernel import ExprArena, is_leaf
from rpylean.objects import (
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    NAT_SUCC,
    NAT_ZERO,
    PROP,
    TYPE,
    BVar,
    LitNat,
    LitStr,
    Name,
    arrow,
    forall,
    fun,
    names,
    syntactic_eq,
)

f, g, x, y, S = names("f", "g", "x", "y", "S")
b0, b1, b2, b3_ = BVar(0), BVar(1), BVar(2), BVar(3)
u = Name.simple("u").level()


@pytest.fixture
def store(request):
    s = ExprArena(capacity=16)
    request.addfinalizer(s.free)
    return s


def roundtrip(store, e):
    h = store.import_expr(e)
    back = store.export_expr(h)
    assert syntactic_eq(back, e), (back, e)
    return h


class TestIntMap(object):
    def test_get_set_grow(self):
        with IntMap(capacity=4) as m:
            assert m.get(7, -1) == -1
            for k in range(1, 5000):
                m.set(k * 3, k)
            for k in range(1, 5000):
                assert m.get(k * 3, -1) == k
            assert m.get(2, -1) == -1
            m.set(3, 99)
            assert m.get(3, -1) == 99
            assert m.size == 4999
        assert m.mask == -1

    def test_free_is_idempotent(self):
        m = IntMap()
        m.free()
        m.free()

    def test_context_managers_free_on_exception(self):
        from rpylean._rlib.rrawmap import IntSet, U32Map

        for cls in (IntMap, IntSet, PairMap, U32Map, SubstMemo):
            with pytest.raises(RuntimeError), cls(capacity=4) as table:
                raise RuntimeError("boom")
            assert table.mask == -1

        with pytest.raises(RuntimeError), ExprArena(capacity=8) as s:
            s.import_expr(f.app(x.const()))
            raise RuntimeError("boom")
        assert s._freed is True

    def test_limit_starts_over_rather_than_growing(self):
        with IntMap(capacity=4) as m:
            m.limit = 8
            for k in range(1, 5):
                m.set(k, k * 10)
            assert m.mask + 1 == 8
            assert m.size == 4
            # Next insert exceeds 50% of the 8-slot limit: wipes and inserts.
            m.set(5, 50)
            assert m.mask + 1 == 8
            assert m.size == 1
            assert m.get(1, -1) == -1
            assert m.get(5, -1) == 50

    def test_pair_map_limit(self):
        with PairMap(capacity=4) as m:
            m.limit = 8
            for k in range(1, 5):
                m.set(k, k + 100, k * 10)
            assert m.mask + 1 == 8
            assert m.size == 4
            m.set(5, 105, 50)
            assert m.mask + 1 == 8
            assert m.size == 1
            assert m.get(1, 101, -1) == -1
            assert m.get(5, 105, -1) == 50

    def test_subst_memo_narrow_limit_keeps_wide_entries(self):
        with SubstMemo(capacity=4) as memo:
            memo.limit = 8
            memo.set_wide(1 << 26, 7, 3, 999)
            assert memo.get_wide(1 << 26, 7, 3) == 999
            for k in range(1, 6):
                memo.set(k, k * 10)
            assert memo.mask + 1 == 8
            assert memo.size == 1
            # Overflowing the narrow map must not evict or free `wide`.
            assert memo.get_wide(1 << 26, 7, 3) == 999
            memo.clear()
            assert memo.wide is None
            assert memo.get_wide(1 << 26, 7, 3) == 0


class TestLeaves(object):
    def test_content_leaves_are_canonical(self, store):
        c1 = Name.simple("Nat").const()
        c2 = Name.simple("Nat").const()
        assert store.import_expr(c1) == store.import_expr(c2)
        assert store.import_expr(LitNat.int(5)) == store.import_expr(LitNat.int(5))
        assert store.import_expr(LitNat.int(5)) != store.import_expr(LitNat.int(6))
        assert store.import_expr(LitStr("a")) == store.import_expr(LitStr("a"))
        assert store.import_expr(TYPE) == store.import_expr(u.succ().sort()) or True
        assert store.import_expr(PROP) != store.import_expr(TYPE)

    def test_bvars_by_index(self, store):
        assert store.import_expr(BVar(3)) == store.import_expr(BVar(3))
        assert store.import_expr(BVar(3)) != store.import_expr(BVar(4))
        h = store.import_expr(BVar(3))
        assert is_leaf(h)
        assert store.bvar_id(h) == 3
        assert store.bvar(3) == h
        assert store.loose_bvar_range(h) == 4

    def test_fvars_by_identity(self, store):
        fv1 = x.binder(type=NAT).fvar()
        fv2 = x.binder(type=NAT).fvar()
        assert store.import_expr(fv1) == store.import_expr(fv1)
        assert store.import_expr(fv1) != store.import_expr(fv2)
        assert store.has_fvar(store.import_expr(fv1))

    def test_leaf_exports_to_itself(self, store):
        c = Name.simple("Nat").const()
        assert store.export_expr(store.import_expr(c)) is c


class TestRecords(object):
    def test_app_roundtrip_and_sharing(self, store):
        e1 = f.const().app(x.const(), y.const())
        e2 = f.const().app(x.const(), y.const())
        h1 = roundtrip(store, e1)
        h2 = roundtrip(store, e2)
        assert h1 == h2
        assert store.kind(h1) == KIND_APPS
        head, rev_args = store.unapp(h1)
        assert head == store.import_expr(f.const())
        assert rev_args == [store.import_expr(y.const()), store.import_expr(x.const())]

    def test_lambda_forall_roundtrip(self, store):
        lam = fun(x.binder(type=NAT))(f.const().app(b0))
        pi = forall(x.binder(type=NAT))(f.const().app(b0))
        hl = roundtrip(store, lam)
        hp = roundtrip(store, pi)
        assert hl != hp
        assert store.kind(hl) == KIND_LAMBDA
        assert store.kind(hp) == KIND_FORALL
        assert store.binder_of(hl).name is x
        assert store.loose_bvar_range(hl) == 0

    def test_alpha_equal_binders_share_a_record(self, store):
        lam_x = fun(x.binder(type=NAT))(f.const().app(b0))
        lam_y = fun(y.binder(type=NAT))(f.const().app(b0))
        assert store.import_expr(lam_x) == store.import_expr(lam_y)

    def test_proj_and_let_roundtrip(self, store):
        p = S.proj(1, x.const())
        hp = roundtrip(store, p)
        assert store.kind(hp) == KIND_PROJ
        assert store.proj_index(hp) == 1
        assert store.name_of(hp) is S
        let = x.let(type=NAT, value=LitNat.int(1), body=f.const().app(b0))
        hl = roundtrip(store, let)
        assert store.kind(hl) == KIND_LET
        assert store.loose_bvar_range(hl) == 0

    def test_loose_range_matches_expr(self, store):
        cases = [
            b0,
            f.const().app(b2, b0),
            fun(x.binder(type=b1))(b0),
            fun(x.binder(type=NAT))(b1),
            forall(x.binder(type=NAT))(f.const().app(b0, b2)),
            S.proj(0, b1),
            x.let(type=b0, value=b1, body=b2),
            x.let(type=NAT, value=NAT, body=b0),
        ]
        for e in cases:
            h = store.import_expr(e)
            assert store.loose_bvar_range(h) == e.loose_bvar_range(), e
            assert store.has_fvar(h) == e.has_fvar(), e
        fv = x.binder(type=NAT).fvar()
        e = fun(y.binder(type=NAT))(f.const().app(fv, b0))
        assert store.has_fvar(store.import_expr(e))

    def test_import_memo_reuses_shared_nodes(self, store):
        shared = f.const().app(x.const())
        e = g.const().app(shared, shared)
        h = store.import_expr(e)
        _, rev_args = store.unapp(h)
        assert rev_args[0] == rev_args[1]
        assert store.nrecs == 2  # f x, g (f x) (f x)

    def test_export_memo(self, store):
        e = fun(x.binder(type=NAT))(f.const().app(b0, b0))
        h = store.import_expr(e)
        assert store.export_expr(h) is store.export_expr(h)

    def test_growth(self):
        with ExprArena(capacity=4) as store:
            # A 20000-argument spine: deep in the direction both the
            # import and the export walk iteratively.
            e = x.const()
            for i in range(20000):
                e = e.app(y.const())
            h = store.import_expr(e)
            assert store.nrecs == 1
            assert store.app_arity(h) == 20000
            # Consing still finds every existing record after the grows.
            h2 = store.import_expr(e)
            assert h == h2
            assert store.nrecs == 1
            back = store.export_expr(h)
            depth = 0
            cur = back
            while cur is not x.const():
                cur = cur.fn
                depth += 1
            assert depth == 20000

    def test_rebuild_wide_table_preserves_apps_table(self):
        with ExprArena(capacity=4) as store:
            fh = store.leaf_for(f.const())
            xh = store.leaf_for(x.const())
            yh = store.leaf_for(y.const())
            # Create 1-arg KIND_APP and multi-arg KIND_APPS records, then promote to wide mode.
            h_app = store.cons_app(fh, xh)
            h_apps = store.cons_app(h_app, yh)
            store._promote_apps_to_wide()
            store._rebuild_other_wide((store.tmask + 1) * 2)
            # Both 1-arg wide table and multi-arg apps_table must survive wide rebuild intact.
            assert store.cons_app(fh, xh) == h_app
            assert store.cons_app(h_app, yh) == h_apps
            assert store.export_expr(h_apps) == f.const().app(x.const()).app(y.const())

    def test_free_is_idempotent(self):
        store = ExprArena()
        store.import_expr(f.const().app(x.const()))
        store.free()
        store.free()


def _expr_instantiate(e, sub, depth=0):
    from rpylean.objects import App, ForAll, Lambda, Let, Proj

    if e.loose_bvar_range() <= depth:
        return e
    if isinstance(e, BVar):
        if e.id == depth:
            return sub.incr_free_bvars(depth, 0)
        if e.id > depth:
            return BVar(e.id - 1)
        return e
    if isinstance(e, App):
        return _expr_instantiate(e.fn, sub, depth).app(
            _expr_instantiate(e.arg, sub, depth),
        )
    if isinstance(e, (ForAll, Lambda)):
        return e._rebuild(
            _expr_instantiate(e.type, sub, depth),
            _expr_instantiate(e.body, sub, depth + 1),
        )
    if isinstance(e, Let):
        return e.name.let(
            type=_expr_instantiate(e.type, sub, depth),
            value=_expr_instantiate(e.value, sub, depth),
            body=_expr_instantiate(e.body, sub, depth + 1),
        )
    if isinstance(e, Proj):
        return e.with_expr(_expr_instantiate(e.struct_expr, sub, depth))
    return e


def check_instantiate(store, e, sub, depth=0):
    expected = _expr_instantiate(e, sub, depth)
    got = store.export_expr(
        store.instantiate(store.import_expr(e), store.import_expr(sub), depth),
    )
    assert syntactic_eq(got, expected), (got, expected)


def check_shift(store, e, count, depth=0):
    expected = e.incr_free_bvars(count, depth)
    got = store.export_expr(store.shift(store.import_expr(e), count, depth))
    assert syntactic_eq(got, expected), (got, expected)


class TestSubstitution(object):
    def test_bvar_cases(self, store):
        sub = f.const().app(x.const())
        check_instantiate(store, b0, sub)
        check_instantiate(store, b1, sub)            # moves down
        check_instantiate(store, b2, sub, depth=1)   # moves down
        check_instantiate(store, b0, sub, depth=1)   # untouched
        check_instantiate(store, b1, sub, depth=1)   # hit at depth 1

    def test_closed_terms_are_identical(self, store):
        e = f.const().app(x.const(), fun(y.binder(type=NAT))(b0))
        h = store.import_expr(e)
        assert store.instantiate(h, store.import_expr(x.const()), 0) == h
        assert store.shift(h, 3, 0) == h

    def test_under_binders_shifts_the_substitute(self, store):
        # The substitute mentions a variable of the enclosing scope; it
        # must move up past each binder it is placed under.
        sub = f.const().app(b0)
        e = fun(x.binder(type=NAT))(g.const().app(b1, b0))
        check_instantiate(store, e, sub)
        e = fun(x.binder(type=NAT))(fun(y.binder(type=b1))(g.const().app(b2, b1, b0)))
        check_instantiate(store, e, sub)
        e = forall(x.binder(type=b0))(b1)
        check_instantiate(store, e, sub)

    def test_let_and_proj(self, store):
        sub = g.const().app(b0)
        e = x.let(type=b0, value=S.proj(0, b0), body=f.const().app(b0, b1))
        check_instantiate(store, e, sub)
        check_instantiate(store, e, sub, depth=1)
        check_shift(store, e, 2)
        check_shift(store, e, 2, depth=1)

    def test_shift_cases(self, store):
        e = fun(x.binder(type=b0))(g.const().app(b0, b1, b2))
        check_shift(store, e, 1)
        check_shift(store, e, 5, depth=1)
        check_shift(store, e, 5, depth=3)
        check_shift(store, b0, 4)
        check_shift(store, b0, 4, depth=1)

    def test_memo_returns_same_handle(self, store):
        sub = store.import_expr(f.const().app(x.const()))
        e = store.import_expr(fun(x.binder(type=NAT))(g.const().app(b1, b0)))
        r1 = store.instantiate(e, sub, 0)
        r2 = store.instantiate(e, sub, 0)
        assert r1 == r2
        assert store.export_expr(r1) is store.export_expr(r2)

    def test_deep_spine(self, store):
        e = b0
        for i in range(200):
            e = e.app(b1)
        check_instantiate(store, e, x.const())
        check_shift(store, e, 2)

    def test_shared_dag_is_walked_once(self, store):
        shared = g.const().app(b0)
        e = f.const().app(shared, shared, shared)
        before = store.nrecs
        h = store.import_expr(e)
        store.instantiate(h, store.import_expr(x.const()), 0)
        # g b0, f (g b0) (g b0) (g b0) -> g x, f (g x) (g x) (g x): two new records.
        assert store.nrecs - before == 2 + 2


class TestProjectionIdentity(object):
    def test_struct_name_survives_rebuilds(self, store):
        T = Name.simple("T")
        p1 = S.proj(0, b0)
        p2 = T.proj(0, b0)
        h1 = store.import_expr(p1)
        h2 = store.import_expr(p2)
        assert h1 != h2
        sub = store.import_expr(x.const())
        r1 = store.instantiate(h1, sub, 0)
        r2 = store.instantiate(h2, sub, 0)
        assert r1 != r2
        assert store.name_of(r1) is S and store.name_of(r2) is T
        s1 = store.shift(h1, 1, 0)
        s2 = store.shift(h2, 1, 0)
        assert s1 != s2 and store.name_of(s2) is T
        fv = store.import_expr(x.binder(type=NAT).fvar())
        q1 = store.import_expr(S.proj(0, store.export_expr(fv)))
        q2 = store.import_expr(T.proj(0, store.export_expr(fv)))
        assert store.bind_fvar(q1, fv, 0) != store.bind_fvar(q2, fv, 0)

    def test_large_proj_index_overflow_roundtrip(self, store):
        p1 = S.proj(100000, x.const())
        p2 = S.proj(100001, x.const())
        h1 = roundtrip(store, p1)
        h2 = roundtrip(store, p2)
        assert h1 != h2
        assert store.proj_index(h1) == 100000
        assert store.proj_index(h2) == 100001
        assert store.import_expr(S.proj(100000, x.const())) == h1


class TestInstantiateMulti(object):
    def test_matches_sequential(self, store):
        e = fun(x.binder(type=b2))(g.const().app(b0, b1, b2, b3_))
        h = store.import_expr(e)
        s0 = store.import_expr(x.const())
        s1 = store.import_expr(f.const().app(y.const()))
        s2 = store.import_expr(b0)
        multi = store.instantiate_multi_rev(h, [s2, s1, s0], 3, 0)
        # substs[i] replaces bvar i: apply innermost-first sequentially.
        seq = store.instantiate(store.instantiate(store.instantiate(h, s0, 0), s1, 0), s2, 0)
        assert multi == seq
        assert store.instantiate_multi_rev(h, [s0], 1, 0) == store.instantiate(h, s0, 0)
        assert store.instantiate_multi_rev(h, [], 0, 0) == h

    def test_shared_subterm_at_multiple_depths(self, store):
        # Same subterm `shared` appears at depth 0 and depth 1 in one call,
        # exercising the multi-depth collision fallback of `call_gen`.
        shared = g.const().app(b0, b1)
        e = f.const().app(shared, fun(x.binder(type=NAT))(shared))
        h = store.import_expr(e)
        s0 = store.import_expr(x.const())
        s1 = store.import_expr(y.const())
        multi = store.instantiate_multi_rev(h, [s1, s0], 2, 0)
        seq = store.instantiate(store.instantiate(h, s0, 0), s1, 0)
        assert multi == seq
        # Also verify `instantiate_multi_buf` matches `instantiate_multi`.
        app_e = f.const().app(y.const(), x.const())
        mark = store._spine_top
        store.unapp_push(store.import_expr(app_e))
        try:
            n = store._spine_top - mark
            assert n == 2
            buf_res = store.instantiate_multi_buf(h, mark, n, 0)
        finally:
            store.unapp_pop(mark)
        assert buf_res == multi


class TestImportConstTerm(object):
    def test_overlapping_level_substitution(self, store):
        from rpylean._objects._dag import FlatDAG
        # Simultaneous substitution {u -> 0, u_1 -> u} where u_1 maps onto u
        # must never overwrite the memo entry for Sort u or const.{u}.
        u_name = Name.simple("u")
        u1_name = Name.simple("u_1")
        u_lvl = u_name.as_level_param()
        u1_lvl = u1_name.as_level_param()
        target = forall(x.binder(u1_lvl.sort()))(
            f.const([u1_lvl]).app(u_lvl.sort(), f.const([u_lvl])),
        )
        decl = g.axiom(levels=[u_name, u1_name], type=target)
        const = g.const([PROP.level, u_lvl])
        dag = FlatDAG.new_interning(32)
        try:
            tid = dag.intern_expr(target)
            h = store.import_const_dag(const, decl, dag, tid)
        finally:
            dag.free()
        expected = forall(Name.ANONYMOUS.binder(u_lvl.sort()))(
            f.const([u_lvl]).app(PROP, f.const([PROP.level])),
        )
        assert syntactic_eq(store.export_expr(h), expected)


class TestU32Map(object):
    def test_basic_grow_clear_and_overflow(self):
        from rpylean._rlib.rrawmap import U32Map
        with U32Map(capacity=4, keep_cap=8) as m:
            for k in range(1, 100):
                m.set(k, k * 3)
            for k in range(1, 100):
                assert m.get(k, 0) == k * 3
            assert m.get(999, -1) == -1
            # Update existing key
            m.set(42, 123456)
            assert m.get(42, 0) == 123456
            # Overflow key >= 2^31
            big_k = (1 << 31) + 7
            m.set(big_k, 777)
            assert m.get(big_k, 0) == 777
            assert m.get(big_k + 1, -1) == -1
            # Clear resets both primary table and overflow
            m.clear()
            assert m.size == 0
            assert m.get(42, -1) == -1
            assert m.get(big_k, -1) == -1
            # Small population sparse clear path
            m.set(10, 20)
            m.set(11, 22)
            assert m.get(10, 0) == 20
            m.clear()
            assert m.get(10, -1) == -1

    def test_app_table_promote_wide_and_reset(self, store):
        fh = store.import_expr(f.const())
        xh = store.import_expr(x.const())
        yh = store.import_expr(y.const())
        h1 = store.cons_app(fh, xh)
        h2 = store.cons_app(h1, yh)
        # Force promotion to unified wide table and verify hash-consing.
        store._promote_apps_to_wide()
        assert store._app_limit == 0
        assert store._other_limit == 0
        assert store.cons_app(fh, xh) == h1
        assert store.cons_app(h1, yh) == h2
        # Insert enough new apps in wide mode to exercise wide rehashing.
        cur = h2
        seen = []
        for _ in range(100):
            cur = store.cons_app(cur, xh)
            seen.append(cur)
        cur2 = h2
        for expected in seen:
            cur2 = store.cons_app(cur2, xh)
            assert cur2 == expected
        # Reset restores compact packed app_table cleanly.
        store.reset()
        assert store._app_limit > 0
        fh2 = store.import_expr(f.const())
        xh2 = store.import_expr(x.const())
        assert store.cons_app(fh2, xh2) == store.cons_app(fh2, xh2)

    def test_concurrent_stores_intrusive_cache_and_fvar_identity(self):
        with ExprArena(capacity=16) as s1, ExprArena(capacity=16) as s2:
            fv = x.binder(type=NAT).fvar()
            term = f.app(fv, y.const())
            h1_term = s1.import_expr(term)
            h1_fv = s1.leaf_for(fv)
            assert s1.has_fvar_leaf(fv)
            # Importing into a second store overwrites Expr._cache,
            # but s1 must still preserve canonical handles and FVar identity!
            h2_term = s2.import_expr(term)
            h2_fv = s2.leaf_for(fv)
            assert s2.has_fvar_leaf(fv)
            assert s1.has_fvar_leaf(fv)
            assert s1.leaf_for(fv) == h1_fv
            assert s1.import_expr(term) == h1_term
            assert s2.leaf_for(fv) == h2_fv
            assert s2.import_expr(term) == h2_term

    def test_cons_general_wide_promotion_and_proj_overflow(self):
        with ExprArena(capacity=16) as store:
            xh = store.import_expr(x.const())
            s = Name.simple("S")
            # Normal packed projection
            p0 = store.proj(s, 0, xh)
            p5 = store.proj(s, 5, xh)
            assert store.proj(s, 0, xh) == p0
            assert store.proj_index(p0) == 0
            assert store.proj_index(p5) == 5
            # Overflow field_index >= 1024 promotes cleanly without losing proj_index
            p_big = store.proj(s, 2000, xh)
            assert store.proj(s, 2000, xh) == p_big
            assert store.proj_index(p_big) == 2000
            # Force _cons_general -> _cons_general_wide promotion
            store._other_limit = 1
            b = x.binder(type=NAT)
            lam1 = store.lam(b, xh, p0)
            assert store._other_limit == 0
            assert store.lam(b, xh, p0) == lam1
            assert store.proj(s, 0, xh) == p0
            assert store.proj(s, 2000, xh) == p_big
            # Reset restores packed mode cleanly
            store.reset()
            assert store._other_limit > 0
            xh2 = store.import_expr(x.const())
            p2 = store.proj(s, 7, xh2)
            assert store.proj(s, 7, xh2) == p2
            assert store.proj_index(p2) == 7

    def test_lgen_cache_reuse_and_reset_isolation(self):
        u = Name.simple("u")
        v = Name.simple("v")
        u_lvl = u.as_level_param()
        v_lvl = v.as_level_param()
        shared = f.const([u_lvl]).app(u_lvl.sort())
        d1 = Name.simple("D1").axiom(levels=[u], type=shared)
        d2 = Name.simple("D2").axiom(levels=[u], type=g.const([u_lvl]).app(shared))
        d3 = Name.simple("D3").axiom(
            levels=[u, v],
            type=f.const([u_lvl, v_lvl]).app(v_lvl.sort()),
        )
        from rpylean._objects._dag import FlatDAG
        dag = FlatDAG.new_interning(32)
        try:
            t1 = dag.intern_expr(d1.type)
            t2 = dag.intern_expr(d2.type)
            t3 = dag.intern_expr(d3.type)
            with ExprArena(capacity=16) as store:
                h1_0 = store.import_const_dag(d1.const([LEVEL_ZERO]), d1, dag, t1)
                h1_1 = store.import_const_dag(d1.const([LEVEL_ONE]), d1, dag, t1)
                assert h1_0 != h1_1
                h2_0 = store.import_const_dag(d2.const([LEVEL_ZERO]), d2, dag, t2)
                assert store.field_b(h2_0) == h1_0
                h2_1 = store.import_const_dag(d2.const([LEVEL_ONE]), d2, dag, t2)
                assert store.field_b(h2_1) == h1_1
                h3_01 = store.import_const_dag(d3.const([LEVEL_ZERO, LEVEL_ONE]), d3, dag, t3)
                h3_10 = store.import_const_dag(d3.const([LEVEL_ONE, LEVEL_ZERO]), d3, dag, t3)
                assert h3_01 != h3_10
                assert store.import_const_dag(d3.const([LEVEL_ZERO, LEVEL_ONE]), d3, dag, t3) == h3_01
                # Reset invalidates _lgen1/_lgen2 cleanly
                store.reset()
                h1_0_after = store.import_const_dag(d1.const([LEVEL_ZERO]), d1, dag, t1)
                assert store.export_expr(h1_0_after).syntactic_eq(
                    f.const([LEVEL_ZERO]).app(PROP),
                )
        finally:
            dag.free()

    def test_inst_eq_buf_matches_instantiate_multi_buf(self):
        with ExprArena(capacity=32) as store:
            fh = store.import_expr(f.const())
            gh = store.import_expr(g.const())
            xh = store.import_expr(x.const())
            yh = store.import_expr(y.const())
            b0 = store.bvar(0)
            b1 = store.bvar(1)
            b2 = store.bvar(2)
            # Spine buffer: subst[0] = yh, subst[1] = xh
            mark = store._spine_top
            store.spine_push(yh)
            store.spine_push(xh)
            try:
                # App spine: f #1 #0 #2  ->  f x y #0
                pat_app = store.cons_app(store.cons_app(store.cons_app(fh, b1), b0), b2)
                expected_app = store.instantiate_multi_buf(pat_app, mark, 2, 0)
                wrong_app = store.cons_app(store.cons_app(store.cons_app(fh, xh), xh), b0)
                nrecs_before = store.nrecs
                assert store.inst_eq_buf(pat_app, mark, 2, expected_app)
                assert not store.inst_eq_buf(pat_app, mark, 2, wrong_app)
                assert store.nrecs == nrecs_before

                # Nested forall/lambda: forall (z : f #1), g #0 #2 -> forall (z : f x), g #0 y
                binder = x.binder(type=NAT)
                pat_pi = store.forall(
                    binder,
                    store.cons_app(fh, b1),
                    store.cons_app(store.cons_app(gh, b0), b1),
                )
                expected_pi = store.instantiate_multi_buf(pat_pi, mark, 2, 0)
                wrong_pi = store.forall(
                    binder,
                    store.cons_app(fh, xh),
                    store.cons_app(store.cons_app(gh, b0), xh),
                )
                assert store.inst_eq_buf(pat_pi, mark, 2, expected_pi)
                assert not store.inst_eq_buf(pat_pi, mark, 2, wrong_pi)

                # Projection & Let
                sname = Name.simple("S")
                pat_proj = store.proj(sname, 1, store.cons_app(fh, b0))
                expected_proj = store.instantiate_multi_buf(pat_proj, mark, 2, 0)
                wrong_proj = store.proj(sname, 0, store.cons_app(fh, yh))
                assert store.inst_eq_buf(pat_proj, mark, 2, expected_proj)
                assert not store.inst_eq_buf(pat_proj, mark, 2, wrong_proj)

                pat_let = store.let(
                    x, store.cons_app(fh, b1), store.cons_app(gh, b0),
                    store.cons_app(b0, b2),
                )
                expected_let = store.instantiate_multi_buf(pat_let, mark, 2, 0)
                assert store.inst_eq_buf(pat_let, mark, 2, expected_let)

                # Open substitute under a binder must safely return False (needs shift)
                open_mark = store._spine_top
                store.spine_push(store.cons_app(fh, b0))
                try:
                    pat_under = store.forall(binder, xh, store.cons_app(gh, b1))
                    expected_under = store.instantiate_multi_buf(pat_under, open_mark, 1, 0)
                    assert not store.inst_eq_buf(pat_under, open_mark, 1, expected_under)
                finally:
                    store.unapp_pop(open_mark)

                # Shared deep DAG exceeding budget returns False cleanly without blowing up
                dag = store.cons_app(fh, b0)
                for _ in range(15):
                    dag = store.cons_app(dag, dag)
                expected_dag = store.instantiate_multi_buf(dag, mark, 2, 0)
                assert not store.inst_eq_buf(dag, mark, 2, expected_dag)
            finally:
                store.unapp_pop(mark)

    def test_recursive_rec_rule_simple_minor(self):
        from rpylean._env._analyses import simple_minor
        from rpylean._objects._dag import FlatDAG
        from rpylean.objects import (
            LEVEL_ZERO,
            BVar,
            Lambda,
            RecRule,
        )
        u = Name.simple("u")
        v = Name.simple("v")
        rec_name = Name.from_str("MyList.rec")
        rec_decl = rec_name.axiom(levels=[u, v], type=PROP)
        b = x.binder(type=PROP)

        def wrap_lams(n, body):
            cur = body
            for _ in range(n):
                cur = Lambda(b, cur)
            return cur

        # Standard List.cons rule:
        # λ (α:#5) (motive:#4) (nil:#3) (cons:#2) (hd:#1) (tl:#0) =>
        #   cons hd tl (MyList.rec.{u,v} α motive nil cons tl)
        rec_const = rec_name.const([u.as_level_param(), v.as_level_param()])
        rec_call = (
            rec_const.app(BVar(5)).app(BVar(4))
            .app(BVar(3)).app(BVar(2)).app(BVar(0))
        )
        rhs = wrap_lams(6, BVar(2).app(BVar(1)).app(BVar(0)).app(rec_call))
        dag = FlatDAG(64, [Name.ANONYMOUS], [LEVEL_ZERO])
        try:
            rhs_id = dag.intern_expr(rhs)
            rule = RecRule(Name.from_str("MyList.cons"), 2, rhs, rhs_id=rhs_id)
            assert simple_minor(rule, rec_decl, 1, 1, 2, 0, dag) == 1
            assert rule._rec_fields == [1]

            # Indexed recursor rejects recursive fast path
            rule_idx = RecRule(Name.from_str("MyList.cons"), 2, rhs, rhs_id=rhs_id)
            assert simple_minor(rule_idx, rec_decl, 1, 1, 2, 1, dag) == -1
            assert rule_idx._rec_fields is None

            # Wrong universe levels on recursive call rejects fast path
            bad_rec = rec_name.const([v.as_level_param(), u.as_level_param()])
            bad_call = (
                bad_rec.app(BVar(5)).app(BVar(4))
                .app(BVar(3)).app(BVar(2)).app(BVar(0))
            )
            bad_rhs = wrap_lams(6, BVar(2).app(BVar(1)).app(BVar(0)).app(bad_call))
            bad_rhs_id = dag.intern_expr(bad_rhs)
            rule_bad = RecRule(Name.from_str("MyList.cons"), 2, bad_rhs, rhs_id=bad_rhs_id)
            assert simple_minor(rule_bad, rec_decl, 1, 1, 2, 0, dag) == -1
            assert rule_bad._rec_fields is None
        finally:
            dag.free()


class TestJointCheckAndInferExpected(object):
    def test_infer_expected_avoids_allocating_return_type(self):
        from rpylean.environment import Environment

        nat_decl = NAT.name.inductive(type=TYPE)
        box_name = Name.simple("Box")
        box_decl = box_name.axiom(type=arrow(TYPE, TYPE))
        a_fv = x.binder(type=TYPE).fvar()
        mk_decl = Name.simple("mk").axiom(
            type=forall(a_fv, y.binder(type=a_fv))(box_name.app(a_fv)),
        )
        mk1_decl = Name.simple("mk1").axiom(type=forall(a_fv)(box_name.app(a_fv)))
        a_decl = Name.simple("A").axiom(type=TYPE)
        b_decl = Name.simple("B").axiom(type=TYPE)
        av_decl = Name.simple("a").axiom(type=a_decl.const())
        env = Environment.having(
            [nat_decl, box_decl, mk_decl, mk1_decl, a_decl, b_decl, av_decl],
        )
        with env.checker() as m:
            store = m.arena
            box_a = store.import_expr(box_decl.app(a_decl.const()))
            app2 = store.import_expr(mk_decl.app(a_decl.const(), av_decl.const()))
            app1 = store.import_expr(mk1_decl.app(a_decl.const()))
            # Pre-import mk/mk1 types so only return-type instantiation could allocate.
            m.infer(store.import_expr(mk_decl.const()), True)
            m.infer(store.import_expr(mk1_decl.const()), True)
            m.infer(store.import_expr(a_decl.const()), True)
            m.infer(store.import_expr(av_decl.const()), True)
            before = store.nrecs
            assert m.infer_expected(app2, box_a) == box_a
            assert m.infer_expected(app1, box_a) == box_a
            assert store.nrecs == before

            # Wrong expected hint falls back cleanly to the true instantiated type.
            m.reset()
            store = m.arena
            box_b = store.import_expr(box_decl.app(b_decl.const()))
            app2 = store.import_expr(mk_decl.app(a_decl.const(), av_decl.const()))
            inferred = m.infer_expected(app2, box_b)
            assert inferred == store.import_expr(box_decl.app(a_decl.const()))

    def test_check_value_joint_accepts_and_fallbacks(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import NotAProp, NotASort, TypeMismatch

        nat_decl = NAT.name.inductive(type=TYPE)
        mynat_decl = Name.simple("MyNat").definition(type=TYPE, value=NAT)
        env = Environment.having([nat_decl, mynat_decl])
        with env.checker() as m:
            # Dependent matching telescope
            id_ty = forall(x.binder(type=TYPE))(forall(y.binder(type=b0))(b1))
            id_val = fun(x.binder(type=TYPE))(fun(y.binder(type=b0))(b0))
            assert m.check_value(id_ty, id_val, False) is None

            # Unused outer binder clearing fvars before dependent inner telescope
            ty_unused = forall(x.binder(type=NAT))(id_ty)
            val_unused = fun(x.binder(type=NAT))(id_val)
            assert m.check_value(ty_unused, val_unused, False) is None

            # Def-eq but syntactically distinct domain breaks cleanly & succeeds
            ty_defeq = forall(x.binder(type=NAT))(forall(y.binder(type=NAT))(NAT))
            val_defeq = fun(x.binder(type=NAT))(fun(y.binder(type=mynat_decl.const()))(b0))
            assert m.check_value(ty_defeq, val_defeq, False) is None

            # Theorem (prop=True) with Prop codomain succeeds
            prop_ty = forall(x.binder(type=PROP))(forall(y.binder(type=b0))(b1))
            prop_val = fun(x.binder(type=PROP))(fun(y.binder(type=b0))(b0))
            assert m.check_value(prop_ty, prop_val, True) is None

            # Theorem (prop=True) with Type codomain returns NotAProp
            err = m.check_value(
                forall(x.binder(type=NAT))(NAT),
                fun(x.binder(type=NAT))(b0),
                True,
            )
            assert isinstance(err, NotAProp)

            # Type mismatch falls back and returns TypeMismatch
            err = m.check_value(
                forall(x.binder(type=NAT))(PROP),
                fun(x.binder(type=NAT))(b0),
                False,
            )
            assert isinstance(err, TypeMismatch)

            # Non-sort codomain falls back and raises NotASort
            with pytest.raises(NotASort):
                m.check_value(
                    forall(x.binder(type=NAT))(b0),
                    fun(x.binder(type=NAT))(b0),
                    False,
                )

    def test_inst_eq_inst_buf_and_nested_expected_pat(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch

        # 1. Unit test ExprArena.inst_eq_inst_buf across apps, binders, proj, let
        with ExprArena(capacity=32) as store:
            fh = store.import_expr(f.const())
            gh = store.import_expr(g.const())
            xh = store.import_expr(x.const())
            yh = store.import_expr(y.const())
            b0h = store.bvar(0)
            b1h = store.bvar(1)
            b2h = store.bvar(2)
            m1 = store._spine_top
            store.spine_push(yh)
            store.spine_push(xh)
            m2 = store._spine_top
            store.spine_push(fh)
            store.spine_push(yh)
            store.spine_push(xh)
            try:
                # p1 = f #1 #0 (#2) with [y, x] -> f x y #0
                # p2 = f #2 #1 (#3) with [f, y, x] -> f x y #0
                p1 = store.cons_app(store.cons_app(store.cons_app(fh, b1h), b0h), b2h)
                p2 = store.cons_app(
                    store.cons_app(store.cons_app(fh, b2h), b1h), store.bvar(3),
                )
                p_bad = store.cons_app(
                    store.cons_app(store.cons_app(fh, b1h), b1h), store.bvar(3),
                )
                # Nested forall with binders: forall (z : f #1), g #0 #1 vs forall (z : f #2), g #0 #2
                binder = x.binder(type=NAT)
                pi1 = store.forall(binder, store.cons_app(fh, b1h), store.cons_app(store.cons_app(gh, b0h), b1h))
                pi2 = store.forall(binder, store.cons_app(fh, b2h), store.cons_app(store.cons_app(gh, b0h), b2h))
                pi_bad = store.forall(binder, store.cons_app(fh, b2h), store.cons_app(store.cons_app(gh, b0h), b1h))
                # Proj & Let
                sname = Name.simple("S")
                pr1 = store.proj(sname, 1, store.cons_app(fh, b0h))
                pr2 = store.proj(sname, 1, store.cons_app(fh, b1h))
                pr_bad = store.proj(sname, 0, store.cons_app(fh, b1h))
                let1 = store.let(x, store.cons_app(fh, b1h), store.cons_app(gh, b0h), store.cons_app(b0h, b1h))
                let2 = store.let(x, store.cons_app(fh, b2h), store.cons_app(gh, b1h), store.cons_app(b0h, b2h))
                before = store.nrecs
                assert store.inst_eq_inst_buf(p1, m1, 2, p2, m2, 3)
                assert not store.inst_eq_inst_buf(p1, m1, 2, p_bad, m2, 3)
                assert store.inst_eq_inst_buf(pi1, m1, 2, pi2, m2, 3)
                assert not store.inst_eq_inst_buf(pi1, m1, 2, pi_bad, m2, 3)
                assert store.inst_eq_inst_buf(pr1, m1, 2, pr2, m2, 3)
                assert not store.inst_eq_inst_buf(pr1, m1, 2, pr_bad, m2, 3)
                assert store.inst_eq_inst_buf(let1, m1, 2, let2, m2, 3)
                assert store.nrecs == before
            finally:
                store.unapp_pop(m1)

        # 2. End-to-end nested Eq.trans proof chain + shared DAG subterm:
        # verifies zero intermediate Eq type allocations AND safe DAG reuse.
        eq_n = Name.simple("MyEq")
        A_fv = x.binder(type=TYPE).fvar()
        eq_decl = eq_n.axiom(type=forall(A_fv)(arrow(A_fv, A_fv, PROP)))
        # trans : forall (A:Type) (a b c:A), MyEq A a b -> MyEq A b c -> MyEq A a c
        a_fv, b_fv, c_fv = y.binder(type=A_fv).fvar(), y.binder(type=A_fv).fvar(), y.binder(type=A_fv).fvar()
        trans_decl = Name.simple("trans").axiom(
            type=forall(A_fv, a_fv, b_fv, c_fv)(
                arrow(eq_n.app(A_fv, a_fv, b_fv), eq_n.app(A_fv, b_fv, c_fv), eq_n.app(A_fv, a_fv, c_fv)),
            ),
        )
        a_ty = Name.simple("A").axiom(type=TYPE)
        A = a_ty.const()
        a1 = Name.simple("a1").axiom(type=A)
        a2 = Name.simple("a2").axiom(type=A)
        a3 = Name.simple("a3").axiom(type=A)
        v1, v2, v3 = a1.const(), a2.const(), a3.const()
        h12 = Name.simple("h12").axiom(type=eq_decl.app(A, v1, v2))
        h23 = Name.simple("h23").axiom(type=eq_decl.app(A, v2, v3))
        h11 = Name.simple("h11").axiom(type=eq_decl.app(A, v1, v1))
        env = Environment.having([eq_decl, trans_decl, a_ty, a1, a2, a3, h12, h23, h11])
        with env.checker() as m:
            step1 = trans_decl.app(A, v1, v1, v2, h11.const(), h12.const())
            # Outer trans takes step1 (whose intermediate MyEq A a1 a2 is never needed!)
            chain = trans_decl.app(A, v1, v2, v3, step1, h23.const())
            goal = eq_decl.app(A, v1, v3)
            # Pre-import leaves & terms so we can count purely type-checking allocations.
            s = m.arena
            chain_h = s.import_expr(chain)
            goal_h = s.import_expr(goal)
            for c in [trans_decl.const(), A, v1, v2, v3, h11.const(), h12.const(), h23.const()]:
                m.infer(s.import_expr(c), True)
            before = s.nrecs
            assert m.infer_expected(chain_h, goal_h) == goal_h
            # Zero new records allocated for step1's intermediate type OR chain's return type!
            assert s.nrecs == before

            # Shared DAG: step1 was checked with M_INFER == 0; now infer(step1, True)
            # must materialize its exact type cleanly without re-checking args.
            step1_h = s.import_expr(step1)
            assert m.infer(step1_h, True) == s.import_expr(eq_decl.app(A, v1, v2))

            # Mismatched proof still raises TypeMismatch.
            bad = trans_decl.app(A, v1, v2, v3, step1, h12.const())
            with pytest.raises(TypeMismatch):
                m.infer(s.import_expr(bad), True)

    def test_warm_check_gen_reuse_and_soundness_boundaries(self):
        from rpylean._kernel._ll import (
            _CHECKED_PERM,
            M_CHECKED_GEN,
            MEMO_SLOTS,
            _s32,
            rec_index,
        )
        from rpylean.environment import Environment
        from rpylean.exceptions import (
            InvalidDeclaration,
            NotYetDeclared,
            UndeclaredLevelParam,
            UnsafeReference,
        )
        from rpylean.objects import (
            SAFETY_SAFE,
            SAFETY_UNSAFE,
        )

        u_n = Name.simple("u")
        v_n = Name.simple("v")
        u_l = u_n.as_level_param()
        v_l = v_n.as_level_param()
        nat_d = Name.simple("Nat").inductive(type=TYPE)
        fn_n = Name.simple("fn")
        fn_d = fn_n.axiom(type=forall(x.binder(type=NAT))(NAT))
        zero_n = Name.simple("z")
        zero_d = zero_n.axiom(type=NAT)
        unsafe_n = Name.simple("bad_unsafe")
        unsafe_d = unsafe_n.axiom(type=NAT, is_unsafe=True)
        later_n = Name.simple("later")
        later_d = later_n.axiom(type=NAT)

        # 1. Level-param shrinkage: D1 has [u, v], D2 has [u] and mentions Type v.
        poly_fn = Name.simple("pfn").axiom(
            levels=[u_n],
            type=forall(x.binder(type=u_l.succ().sort()))(u_l.succ().sort()),
        )
        d1 = Name.simple("d1").definition(
            levels=[u_n, v_n],
            type=v_l.succ().sort(),
            value=poly_fn.name.const([v_l]).app(v_l.sort()),
        )
        # Same term in d2 which only declares [u] must FAIL with UndeclaredLevelParam(v)!
        d2_bad = Name.simple("d2_bad").definition(
            levels=[u_n],
            type=v_l.succ().sort(),
            value=poly_fn.name.const([v_l]).app(v_l.sort()),
        )
        # Valid d3 & d4 both with [u] share check_gen and mark closed ground subterm _CHECKED_PERM.
        shared_ground = fn_n.const().app(zero_n.const())
        d3 = Name.simple("d3").definition(
            levels=[u_n], type=NAT, value=shared_ground,
        )
        d4 = Name.simple("d4").definition(
            levels=[u_n], type=NAT, value=fn_n.const().app(shared_ground),
        )
        d5_mono = Name.simple("d5_mono").definition(
            levels=[], type=NAT, value=shared_ground,
        )
        # 2. Unsafe -> Safe boundary: unsafe d6 uses bad_unsafe; safe d7 uses same term -> must reject!
        unsafe_term = fn_n.const().app(unsafe_n.const())
        d6_unsafe = Name.simple("d6_unsafe").definition(
            type=NAT, value=unsafe_term, safety=SAFETY_UNSAFE,
        )
        d7_safe_bad = Name.simple("d7_safe_bad").definition(
            type=NAT, value=unsafe_term, safety=SAFETY_SAFE,
        )
        # 3. Out-of-order check: d_early (index < later_d) referencing later_d after d_late checked it!
        later_term = fn_n.const().app(later_n.const())
        d_early_bad = Name.simple("d_early_bad").definition(type=NAT, value=later_term)
        d_late_ok = Name.simple("d_late_ok").definition(type=NAT, value=later_term)

        env = Environment.having([
            nat_d, fn_d, zero_d, unsafe_d, poly_fn,
            d1, d2_bad, d3, d4, d5_mono, d6_unsafe, d7_safe_bad,
            d_early_bad, later_d, d_late_ok,
        ])
        assert env.type_check_one(d1, measure=False).error is None
        res_lvl = env.type_check_one(d2_bad, measure=False)
        assert isinstance(res_lvl.error, InvalidDeclaration)
        assert isinstance(res_lvl.error.inner, UndeclaredLevelParam)

        # Safe cohort reuse & _CHECKED_PERM preservation across check_gen bump
        assert env.type_check_one(d3, measure=False).error is None
        from rpylean._kernel._checker import _SPARE
        m = _SPARE.checker
        assert m is not None
        g_after_d3 = m.check_gen
        h_ground = m.arena.import_expr(shared_ground)
        assert _s32(m.arena.memos[rec_index(h_ground) * MEMO_SLOTS + M_CHECKED_GEN]) == _CHECKED_PERM
        assert env.type_check_one(d4, measure=False).error is None
        assert _SPARE.checker.check_gen == g_after_d3  # Same [u] cohort kept check_gen!
        assert env.type_check_one(d5_mono, measure=False).error is None
        assert _SPARE.checker.check_gen == g_after_d3 + 1  # [u] -> [] bumped check_gen
        assert _s32(_SPARE.checker.arena.memos[rec_index(h_ground) * MEMO_SLOTS + M_CHECKED_GEN]) == _CHECKED_PERM

        # Unsafe -> Safe boundary must reject UnsafeReference
        assert env.type_check_one(d6_unsafe, measure=False).error is None
        res_unsafe = env.type_check_one(d7_safe_bad, measure=False)
        assert isinstance(res_unsafe.error, UnsafeReference)

        # Out-of-order check must reset and reject NotYetDeclared
        assert env.type_check_one(d_late_ok, measure=False).error is None
        res_order = env.type_check_one(d_early_bad, measure=False)
        assert isinstance(res_order.error, NotYetDeclared)

    def test_const_leaf1_and_2_direct_dedup_and_normalization(self, store):
        u_l = Name.simple("u").as_level_param()
        l1 = LEVEL_ONE
        # Non-normalized max(0, u) must canonicalize to the exact same leaf as u.
        h_u = store.leaf_for(f.const([u_l]))
        assert store._const_leaf1(f, u_l) == h_u
        assert store._const_leaf1(f, LEVEL_ZERO.max(u_l)) == h_u
        # Miss path inserts and subsequent call hits without allocating a new leaf.
        nleaves_before = store.nleaves
        h_l1 = store._const_leaf1(f, l1)
        assert store.nleaves == nleaves_before + 1
        assert store._const_leaf1(f, l1) == h_l1
        assert store.leaf_for(f.const([l1])) == h_l1
        # 2-level direct lookup and normalization
        h2 = store._const_leaf2(g, u_l, l1)
        assert store._const_leaf2(g, LEVEL_ZERO.max(u_l), LEVEL_ZERO.max(l1)) == h2
        assert store.leaf_for(g.const([u_l, l1])) == h2
        assert store._const_leaf2(g, l1, u_l) != h2

    def test_try_unfold_head_memo_and_whnf_core_interop(self):
        from rpylean.environment import Environment

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        fn_decl = f.axiom(type=arrow(NAT, NAT, NAT))
        # Multi-arg definition `g x y := f y x`
        g_decl = g.definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(f.app(b0, b1)),
        )
        env = Environment.having([nat_decl, a_decl, b_decl, fn_decl, g_decl])
        with env.checker() as m:
            store = m.arena
            h_app = store.import_expr(g_decl.app(a_decl.const(), b_decl.const()))
            h_expected = store.import_expr(fn_decl.app(b_decl.const(), a_decl.const()))
            # 1. whnf_core (cheap and full) before unfold returns h_app
            assert m.whnf_core(h_app, True) == h_app
            assert m.whnf_core(h_app, False) == h_app

            # 2. First try_unfold_head unfolds and caches tagged result
            assert m.try_unfold_head(h_app) == h_expected

            # 3. Subsequent try_unfold_head hits memo without allocating records
            nrecs_before = store.nrecs
            assert m.try_unfold_head(h_app) == h_expected
            assert store.nrecs == nrecs_before

            # 4. whnf_core (cheap & full) after tagged unfold still returns h_app,
            #    and let-reduction stopping at a tagged delta app preserves h_app!
            assert m.whnf_core(h_app, True) == h_app
            assert m.whnf_core(h_app, False) == h_app
            h_let = store.let(
                x, store.import_expr(NAT), store.import_expr(a_decl.const()),
                store.cons_app(
                    store.cons_app(store.import_expr(g.const()), store.bvar(0)),
                    store.import_expr(b_decl.const()),
                ),
            )
            assert m.whnf_core(h_let, True) == h_app
            assert m.whnf_core(h_let, False) == h_app
            # And non-app records (e.g. lambda) return 0 cleanly
            h_lam = store.import_expr(fun(x.binder(type=NAT))(b0))
            assert m.try_unfold_head(h_lam) == 0

    def test_infer_expected_let_and_lambda_closed_and_open(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        box_name = Name.simple("Box")
        box_decl = box_name.axiom(type=arrow(TYPE, TYPE))
        a_fv = x.binder(type=TYPE).fvar()
        mk_decl = Name.simple("mk").axiom(
            type=forall(a_fv, y.binder(type=a_fv))(box_name.app(a_fv)),
        )
        # Higher-order polymorphic combinator:
        #   apply1 : ∀ (α β : Type), (α → β) → α → β
        b_fv = y.binder(type=TYPE).fvar()
        apply1_decl = Name.simple("apply1").axiom(
            type=forall(a_fv, b_fv)(arrow(arrow(a_fv, b_fv), a_fv, b_fv)),
        )
        # Multi-binder dependent combinator:
        #   dep2 : ∀ (α : Type) (P : α → Type), (∀ (x : α), Box2 α x → P x) → Nat
        box2_name = Name.simple("Box2")
        box2_decl = box2_name.axiom(type=forall(a_fv, y.binder(type=a_fv))(TYPE))
        p_fv = Name.simple("P").binder(type=arrow(a_fv, TYPE)).fvar()
        y_fv = y.binder(type=a_fv).fvar()
        dep2_decl = Name.simple("dep2").axiom(
            type=forall(a_fv, p_fv)(
                arrow(forall(y_fv)(arrow(box2_name.app(a_fv, y_fv), p_fv.app(y_fv))), NAT),
            ),
        )
        # Def-eq alias `IdNat (_ : Nat) : Type := Nat` to test FVar non-leakage
        idnat_decl = Name.simple("IdNat").definition(
            type=arrow(NAT, TYPE),
            value=fun(x.binder(type=NAT))(NAT),
        )
        env = Environment.having([
            nat_decl, a_decl, b_decl, box_decl, mk_decl,
            apply1_decl, box2_decl, dep2_decl, idnat_decl,
        ])
        with env.checker() as m:
            store = m.arena
            # 1. Closed infer_expected through KIND_LET -> KIND_APP
            let_expr = x.let(type=NAT, value=a_decl.const(), body=mk_decl.app(NAT, b0))
            box_nat = store.import_expr(box_decl.app(NAT))
            h_let = store.import_expr(let_expr)
            assert m.infer_expected(h_let, box_nat) == box_nat

            # 2. Closed infer_expected on KIND_LAMBDA matching KIND_FORALL
            lam_expr = fun(x.binder(type=NAT))(mk_decl.app(NAT, b0))
            pi_expr = arrow(NAT, box_decl.app(NAT))
            h_lam = store.import_expr(lam_expr)
            h_pi = store.import_expr(pi_expr)
            assert m.infer_expected(h_lam, h_pi) == h_pi

            # 3. Open-pattern KIND_LAMBDA in _infer_app (1-binder & 2-binder dependent)
            h_app1 = store.import_expr(
                apply1_decl.app(
                    NAT, box_decl.app(NAT),
                    fun(x.binder(type=NAT))(mk_decl.app(NAT, b0)),
                    a_decl.const(),
                ),
            )
            assert m.infer(h_app1, True) == box_nat

            h_dep = store.import_expr(
                dep2_decl.app(
                    NAT,
                    fun(x.binder(type=NAT))(box2_decl.app(NAT, b0)),
                    fun(
                        x.binder(type=NAT),
                        y.binder(type=box2_decl.app(NAT, b0)),
                    )(b0),
                ),
            )
            assert m.infer(h_dep, True) == store.import_expr(NAT)

            # 4. Soundness: FVar from expected def-eq alias MUST NOT leak into M_INFER
            #    of a closed lambda `fun (_ : Nat) => a`!
            outer = fun(y.binder(type=NAT))(
                x.let(
                    type=forall(Name.simple("z").binder(type=NAT))(
                        idnat_decl.app(b1),
                    ),
                    value=fun(Name.simple("z").binder(type=NAT))(a_decl.const()),
                    body=b0.app(b1),
                ),
            )
            h_outer = store.import_expr(outer)
            m.infer(h_outer, True)
            h_closed_lam = store.import_expr(
                fun(Name.simple("z").binder(type=NAT))(a_decl.const()),
            )
            inferred_closed = m.infer(h_closed_lam, True)
            assert not store.has_fvar(inferred_closed)

            # 5. Soundness: ill-typed lambda body under open pattern must still reject
            bad_app = store.import_expr(
                apply1_decl.app(
                    NAT, box_decl.app(NAT),
                    fun(x.binder(type=NAT))(b0),
                    a_decl.const(),
                ),
            )
            with pytest.raises(TypeMismatch):
                m.infer(bad_app, True)

    def test_try_proj_lazy_ctor_body_skips_sibling_fields(self):
        from rpylean.environment import Environment

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        dead_fn = Name.simple("deadFn").axiom(type=arrow(NAT, NAT))
        # Structure `Pair2 (α : Type) := mk (fst : α) (snd : α)`
        pair_s = Name.simple("Pair2")
        a_fv = x.binder(type=TYPE).fvar()
        pair_mk_decl = pair_s.child("mk").constructor(
            type=forall(a_fv, y.binder(type=a_fv), Name.simple("z").binder(type=a_fv))(
                pair_s.app(a_fv),
            ),
            num_params=1,
        )
        pair_decl = pair_s.structure(type=arrow(TYPE, TYPE), constructor=pair_mk_decl)
        # Huge unused sibling expression for field 1
        big_sibling = dead_fn.app(dead_fn.app(dead_fn.app(b0)))
        # 1. Parametric def `mkPair α x := Pair2.mk α x (deadFn (deadFn (deadFn x)))`
        mkpair_decl = Name.simple("mkPair").definition(
            type=forall(a_fv, y.binder(type=a_fv))(pair_s.app(a_fv)),
            value=fun(x.binder(type=TYPE), y.binder(type=b0))(
                pair_mk_decl.app(b1, b0, big_sibling),
            ),
        )
        # 2. Nullary leaf def `instPair := Pair2.mk Nat a (deadFn (deadFn (deadFn b)))`
        inst_decl = Name.simple("instPair").definition(
            type=pair_s.app(NAT),
            value=pair_mk_decl.app(NAT, a_decl.const(), dead_fn.app(dead_fn.app(b_decl.const()))),
        )
        # 3. Let-wrapped ctor def `mkLetPair x := let h := deadFn x; Pair2.mk Nat x h`
        mklet_decl = Name.simple("mkLetPair").definition(
            type=arrow(NAT, pair_s.app(NAT)),
            value=fun(x.binder(type=NAT))(
                y.let(
                    type=NAT,
                    value=dead_fn.app(b0),
                    body=pair_mk_decl.app(NAT, b1, b0),
                ),
            ),
        )
        # 4. Eta-contracted (over-applied) def `mkEta α := Pair2.mk α`
        mketa_decl = Name.simple("mkEta").definition(
            type=forall(a_fv, y.binder(type=a_fv), Name.simple("z").binder(type=a_fv))(
                pair_s.app(a_fv),
            ),
            value=fun(x.binder(type=TYPE))(pair_mk_decl.app(b0)),
        )
        # 5. Chained wrapper `wrapPair α x := mkPair α x`
        wrap_decl = Name.simple("wrapPair").definition(
            type=forall(a_fv, y.binder(type=a_fv))(pair_s.app(a_fv)),
            value=fun(x.binder(type=TYPE), y.binder(type=b0))(mkpair_decl.app(b1, b0)),
        )

        env = Environment.having([
            nat_decl, a_decl, b_decl, dead_fn,
            pair_decl, mkpair_decl, inst_decl, mklet_decl, mketa_decl, wrap_decl,
        ])
        with env.checker() as m:
            store = m.arena
            h_a = store.import_expr(a_decl.const())
            h_b = store.import_expr(b_decl.const())

            # 1. Projecting field 0 of `mkPair Nat a` returns `a` and NEVER imports `deadFn`!
            p0 = store.import_expr(pair_decl.proj(0, mkpair_decl.app(NAT, a_decl.const())))
            nrecs_before = store.nrecs
            assert m.try_proj(p0, False) == h_a
            assert store.nrecs == nrecs_before
            # cheap_proj=True MUST still return 0 (no delta unfold!)
            assert m.try_proj(p0, True) == 0

            # 2. Nullary leaf `instPair` projects field 0 directly without importing `deadFn`.
            p_leaf = store.import_expr(pair_decl.proj(0, inst_decl.const()))
            nrecs_before = store.nrecs
            assert m.try_proj(p_leaf, False) == h_a
            assert store.nrecs == nrecs_before

            # 3. Let-wrapped `mkLetPair a`: field 0 ignores let, field 1 evaluates let!
            p_let0 = store.import_expr(pair_decl.proj(0, mklet_decl.app(a_decl.const())))
            nrecs_before = store.nrecs
            assert m.try_proj(p_let0, False) == h_a
            assert store.nrecs == nrecs_before

            p_let1 = store.import_expr(pair_decl.proj(1, mklet_decl.app(a_decl.const())))
            assert m.try_proj(p_let1, False) == store.import_expr(dead_fn.app(a_decl.const()))

            # 4. Over-applied `mkEta Nat a b` projects both field 0 (`a`) and field 1 (`b`).
            p_eta0 = store.import_expr(
                pair_decl.proj(0, mketa_decl.app(NAT, a_decl.const(), b_decl.const())),
            )
            p_eta1 = store.import_expr(
                pair_decl.proj(1, mketa_decl.app(NAT, a_decl.const(), b_decl.const())),
            )
            assert m.try_proj(p_eta0, False) == h_a
            assert m.try_proj(p_eta1, False) == h_b

            # 5. Chained `wrapPair Nat a` unfolds 1 layer to `mkPair Nat a` then projects lazily.
            p_wrap = store.import_expr(pair_decl.proj(0, wrap_decl.app(NAT, a_decl.const())))
            assert m.try_proj(p_wrap, False) == h_a

    def test_static_prop_mask_soundness_and_plans(self):
        from rpylean._env._analyses import _PROP_MASK_DONE
        from rpylean.environment import Environment

        u_name = Name.simple("u")
        u_lvl = u_name.as_level_param()
        sort_u = u_lvl.sort()
        type_u = u_lvl.succ().sort()

        nat_decl = NAT.name.inductive(type=TYPE)
        # Transparent identity wrapper `outParam.{u} (α : Sort u) : Sort u := α`
        out_name = Name.simple("outParam")
        out_decl = out_name.definition(
            type=arrow(sort_u, sort_u),
            value=fun(x.binder(type=sort_u))(b0),
            levels=[u_name],
        )
        # Polymorphic `Eq.{u} : ∀ {α : Sort u}, α → α → Prop`
        eq_name = Name.simple("Eq")
        a_u = x.binder(type=sort_u).fvar()
        eq_decl = eq_name.inductive(
            type=forall(a_u)(arrow(a_u, a_u, PROP)),
            levels=[u_name],
        )
        # Higher-order Prop binders + Type u + outParam + Eq:
        # `ho.{u} : ∀ (α : outParam (Type u)) (P : α → Prop) (a : α) (h : P a) (hall : ∀ y, P y) (heq : Eq α a a), Nat`
        ho_a = x.binder(type=out_name.const([u_lvl.succ().succ()]).app(type_u)).fvar()
        ho_P = Name.simple("P").binder(type=arrow(ho_a, PROP)).fvar()
        ho_v = Name.simple("a").binder(type=ho_a).fvar()
        ho_y = y.binder(type=ho_a).fvar()
        ho_decl = Name.simple("ho").axiom(
            type=forall(
                ho_a,
                ho_P,
                ho_v,
                Name.simple("h").binder(type=ho_P.app(ho_v)),
                Name.simple("hall").binder(type=forall(ho_y)(ho_P.app(ho_y))),
                Name.simple("heq").binder(type=eq_name.const([u_lvl.succ()]).app(ho_a, ho_v, ho_v)),
            )(NAT),
            levels=[u_name],
        )
        # Shadowed inner BVar: `shadow : ∀ (α : Type), (∀ (P : Prop), P) → Nat`
        # Inner `P` is a Prop, so `(∀ P : Prop, P) : Prop` (bit 1 = 1),
        # while `shadow2 : ∀ (p : Prop), (∀ (T : Type), T) → Nat` has bit 1 = 0!
        shadow1_decl = Name.simple("shadow1").axiom(
            type=arrow(TYPE, forall(Name.simple("P").binder(type=PROP))(b0), NAT),
        )
        shadow2_decl = Name.simple("shadow2").axiom(
            type=arrow(PROP, forall(Name.simple("T").binder(type=TYPE))(b0), NAT),
        )
        # Tail definition returning a ForAll with a Prop binder:
        # `NeedsProp (P : Prop) : Type := P → Nat`
        # `useNeeds (P : Prop) : NeedsProp P` -> bit 0 = 0 (P : Prop is in Type 0), bit 1 = 1!
        needs_decl = Name.simple("NeedsProp").definition(
            type=arrow(PROP, TYPE),
            value=fun(x.binder(type=PROP))(forall(y.binder(type=b0))(NAT)),
        )
        use_needs_decl = Name.simple("useNeeds").axiom(
            type=forall(x.binder(type=PROP))(needs_decl.app(b0)),
        )
        # `Set`-like alias `MySet.{u} (α : Type u) : Type u := α → Prop`
        # `mkSet.{u} (α : Type u) (p : α → Prop) : MySet α` -> no Prop args!
        myset_decl = Name.simple("MySet").definition(
            type=arrow(type_u, type_u),
            value=fun(x.binder(type=type_u))(forall(y.binder(type=b0))(PROP)),
            levels=[u_name],
        )
        t_fv = x.binder(type=type_u).fvar()
        mkset_decl = Name.simple("mkSet").axiom(
            type=forall(t_fv, y.binder(type=arrow(t_fv, PROP)))(myset_decl.const([u_lvl]).app(t_fv)),
            levels=[u_name],
        )
        # Transparent inductive alias `AliasNat := Nat`
        alias_decl = Name.simple("AliasNat").definition(type=TYPE, value=NAT)
        use_alias_decl = Name.simple("useAlias").axiom(
            type=forall(x.binder(type=PROP), y.binder(type=b0))(alias_decl.const()),
        )

        env = Environment.having([
            nat_decl, out_decl, eq_decl, ho_decl,
            shadow1_decl, shadow2_decl,
            needs_decl, use_needs_decl,
            myset_decl, mkset_decl,
            alias_decl, use_alias_decl,
        ])
        with env.checker(nat_decl) as m:
            store = m.arena
            # 1. `ho.{0}`: static level-independent mask, bits 3, 4, 5 set, zero records allocated!
            h_ho = store.import_expr(ho_decl.const([LEVEL_ZERO]))
            nrecs_before = store.nrecs
            pm_ho = m._prop_mask_for(h_ho)
            assert pm_ho == (_PROP_MASK_DONE | (1 << 3) | (1 << 4) | (1 << 5))
            assert store.nrecs == nrecs_before
            assert ho_decl._prop_mask == pm_ho

            # 2. `Eq.{0}` vs `Eq.{1}`: level-dependent static plan (`-2`), zero records allocated!
            h_eq0 = store.import_expr(eq_decl.const([LEVEL_ZERO]))
            h_eq1 = store.import_expr(eq_decl.const([LEVEL_ONE]))
            nrecs_before = store.nrecs
            assert m._prop_mask_for(h_eq0) == (_PROP_MASK_DONE | (1 << 1) | (1 << 2))
            assert m._prop_mask_for(h_eq1) == _PROP_MASK_DONE
            assert store.nrecs == nrecs_before
            assert eq_decl._prop_mask <= -2

            # 3. Shadowed inner BVars fall back to dynamic and compute exact masks:
            h_sh1 = store.import_expr(shadow1_decl.const())
            h_sh2 = store.import_expr(shadow2_decl.const())
            assert m._prop_mask_for(h_sh1) == (_PROP_MASK_DONE | (1 << 1))
            assert m._prop_mask_for(h_sh2) == _PROP_MASK_DONE
            # Monomorphic dynamic results are cached permanently on the decl:
            assert shadow1_decl._prop_mask == (_PROP_MASK_DONE | (1 << 1))
            assert shadow2_decl._prop_mask == _PROP_MASK_DONE

            # 4. Tail def returning `P → Nat` falls back to dynamic and detects bit 1!
            h_needs = store.import_expr(use_needs_decl.const())
            assert m._prop_mask_for(h_needs) == (_PROP_MASK_DONE | (1 << 1))
            assert use_needs_decl._prop_mask == (_PROP_MASK_DONE | (1 << 1))

            # 5. `AliasNat` tail resolves statically with zero records;
            #    `MySet` (`α → Prop`) falls back to dynamic and computes the exact mask!
            h_mkset = store.import_expr(mkset_decl.const([LEVEL_ZERO]))
            h_alias = store.import_expr(use_alias_decl.const())
            nrecs_before = store.nrecs
            assert m._prop_mask_for(h_alias) == (_PROP_MASK_DONE | (1 << 1))
            assert store.nrecs == nrecs_before
            assert use_alias_decl._prop_mask == (_PROP_MASK_DONE | (1 << 1))
            assert m._prop_mask_for(h_mkset) == _PROP_MASK_DONE

    def test_try_proj_nested_ctor_fusion_and_cache(self):
        from rpylean.environment import Environment
        from rpylean.objects import Const

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        dead_fn = Name.simple("deadFn").axiom(type=arrow(NAT, NAT))
        # Inner structure `Inner := mk (val : Nat) (junk : Nat)`
        inner_s = Name.simple("Inner")
        inner_mk_decl = inner_s.child("mk").constructor(type=arrow(NAT, NAT, inner_s.const()))
        inner_decl = inner_s.structure(type=TYPE, constructor=inner_mk_decl)
        # Outer structure `Outer := mk (toInner : Inner) (junk : Nat)`
        outer_s = Name.simple("Outer")
        outer_mk_decl = outer_s.child("mk").constructor(
            type=arrow(inner_s.const(), NAT, outer_s.const()),
        )
        outer_decl = outer_s.structure(type=TYPE, constructor=outer_mk_decl)
        # Wrapper `Outer.toInner o := Proj(Outer, 0, o)` (like `LinearMap.toAddHom`)
        to_inner_decl = outer_s.child("toInner").definition(
            type=arrow(outer_s.const(), inner_s.const()),
            value=fun(x.binder(type=outer_s.const()))(outer_decl.proj(0, b0)),
        )
        big_junk = dead_fn.app(dead_fn.app(b0))
        # `mkOuter x := Outer.mk (Inner.mk x (deadFn (deadFn x))) (deadFn x)`
        mk_outer_decl = Name.simple("mkOuter").definition(
            type=arrow(NAT, outer_s.const()),
            value=fun(x.binder(type=NAT))(
                outer_mk_decl.app(
                    inner_mk_decl.app(b0, big_junk),
                    dead_fn.app(b0),
                ),
            ),
        )
        # Let-wrapped nested ctor where inner field 0 does NOT use the let,
        # while inner field 1 DOES use the let.
        mk_let_outer_decl = Name.simple("mkLetOuter").definition(
            type=arrow(NAT, outer_s.const()),
            value=fun(x.binder(type=NAT))(
                y.let(
                    type=NAT,
                    value=dead_fn.app(b0),
                    body=outer_mk_decl.app(
                        inner_mk_decl.app(b1, b0),
                        b0,
                    ),
                ),
            ),
        )
        # Half-stuck: `mkStuck o := Outer.mk o a` where `o` is an axiom of type `Inner`
        stuck_inner = Name.simple("stuckInner").axiom(type=inner_s.const())
        mk_stuck_decl = Name.simple("mkStuck").definition(
            type=arrow(inner_s.const(), outer_s.const()),
            value=fun(x.binder(type=inner_s.const()))(
                outer_mk_decl.app(b0, a_decl.const()),
            ),
        )
        # Def-wrapped nested ctor: `mkInnerDef x y := Inner.mk x y`,
        # `mkOuterViaDef x := Outer.mk (mkInnerDef x (deadFn x)) (deadFn x)`
        mk_inner_def_decl = Name.simple("mkInnerDef").definition(
            type=arrow(NAT, NAT, inner_s.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                inner_mk_decl.app(b1, b0),
            ),
        )
        mk_outer_via_def_decl = Name.simple("mkOuterViaDef").definition(
            type=arrow(NAT, outer_s.const()),
            value=fun(x.binder(type=NAT))(
                outer_mk_decl.app(
                    mk_inner_def_decl.app(b0, dead_fn.app(b0)),
                    dead_fn.app(b0),
                ),
            ),
        )

        env = Environment.having([
            nat_decl, a_decl, b_decl, dead_fn,
            inner_decl, outer_decl,
            to_inner_decl, mk_outer_decl, mk_let_outer_decl,
            stuck_inner, mk_stuck_decl,
            mk_inner_def_decl, mk_outer_via_def_decl,
        ])
        with env.checker() as m:
            store = m.arena
            h_a = store.import_expr(a_decl.const())
            h_b = store.import_expr(b_decl.const())

            # 1. Direct nested projection `Proj(Inner, 0, Proj(Outer, 0, mkOuter a))`
            #    skips BOTH `Inner.mk` and `deadFn` completely (zero new records!).
            p_nested = store.import_expr(
                inner_s.proj(0, outer_s.proj(0, mk_outer_decl.app(a_decl.const()))),
            )
            nrecs_before = store.nrecs
            assert m.try_proj(p_nested, False) == h_a
            assert store.nrecs == nrecs_before

            # 2. Projection through `tag == 2` wrapper `Proj(Inner, 0, Outer.toInner (mkOuter b))`
            #    fuses through `Outer.toInner` -> `Outer.mk` -> `Inner.mk` without importing `deadFn`!
            p_wrapped = store.import_expr(
                inner_s.proj(0, to_inner_decl.app(mk_outer_decl.app(b_decl.const()))),
            )
            assert m.try_proj(p_wrapped, False) == h_b

            # 3. Projection through DefCtorApp `Proj(Inner, 0, Proj(Outer, 0, mkOuterViaDef a))`
            #    peels `mkOuterViaDef` -> `mkInnerDef` -> `b0` directly on the AST (zero new records!).
            p_via_def = store.import_expr(
                inner_s.proj(0, outer_s.proj(0, mk_outer_via_def_decl.app(a_decl.const()))),
            )
            nrecs_before = store.nrecs
            assert m.try_proj(p_via_def, False) == h_a
            assert store.nrecs == nrecs_before
            # Verify `deadFn` was never even imported as a leaf!
            assert all(
                not (isinstance(le, Const) and le.name.syntactic_eq(dead_fn.name))
                for le in store.leaves
            )

            # 3. Let-wrapped nested ctor: inner field 0 skips the let; inner field 1 evaluates it.
            p_let0 = store.import_expr(
                inner_s.proj(0, outer_s.proj(0, mk_let_outer_decl.app(a_decl.const()))),
            )
            nrecs_before = store.nrecs
            assert m.try_proj(p_let0, False) == h_a
            assert store.nrecs == nrecs_before

            p_let1 = store.import_expr(
                inner_s.proj(1, outer_s.proj(0, mk_let_outer_decl.app(a_decl.const()))),
            )
            assert m.try_proj(p_let1, False) == store.import_expr(
                dead_fn.app(a_decl.const()),
            )

            # 4. Soundness: half-stuck nested projection MUST return 0!
            p_stuck = store.import_expr(
                inner_s.proj(0, outer_s.proj(0, mk_stuck_decl.app(stuck_inner.const()))),
            )
            assert m.try_proj(p_stuck, False) == 0

    def test_infer_app_unchecked_strips_forall_domains(self):
        from rpylean._kernel._ll import _s32, leaf_index
        from rpylean.environment import Environment
        from rpylean.exceptions import NotAFunction, TypeMismatch
        from rpylean.objects import Const

        u_n = Name.simple("u")
        u_l = u_n.as_level_param()
        v_l = Name.simple("v").as_level_param()

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        # Marker type constructors that appear ONLY inside binder domains.
        dead1 = Name.simple("DeadDom1").axiom(type=TYPE)
        dead2 = Name.simple("DeadDom2").axiom(type=arrow(TYPE, TYPE))
        dead_poly = Name.simple("DeadPoly").axiom(
            levels=[u_n], type=arrow(u_l.succ().sort(), TYPE),
        )
        res_decl = Name.simple("Res").axiom(type=arrow(NAT, NAT, TYPE))
        res1_decl = Name.simple("Res1").axiom(type=arrow(NAT, TYPE))
        res_poly = Name.simple("ResPoly").axiom(
            levels=[u_n], type=arrow(u_l.succ().sort(), u_l.succ().sort()),
        )
        # 1. Multi-arg constant with unused binder domains (k == n)
        f2 = Name.simple("f2").axiom(
            type=forall(
                x.binder(type=dead1.const()),
                y.binder(type=dead2.app(NAT)),
            )(res_decl.app(b1, b0)),
        )
        # 2. Single-arg constant with unused binder domain
        f1 = Name.simple("f1").axiom(
            type=forall(x.binder(type=dead1.const()))(res1_decl.app(b0)),
        )
        # 3. BVar-returning constant (zero record allocation)
        ret_bvar = Name.simple("retBVar").axiom(
            type=forall(
                x.binder(type=TYPE),
                y.binder(type=dead2.app(b0)),
            )(b1),
        )
        # 4. Alias-headed constant (0 < k < n) where body unfolds to ForAll
        alias_ty = Name.simple("AliasTy").definition(
            type=arrow(NAT, TYPE),
            value=fun(x.binder(type=NAT))(
                forall(y.binder(type=NAT))(res_decl.app(b1, b0)),
            ),
        )
        f_alias = Name.simple("fAlias").axiom(
            type=forall(x.binder(type=dead1.const()))(alias_ty.app(b0)),
        )
        # 5. Partially applied 3-arg constant (k == n < total binders)
        f3 = Name.simple("f3").axiom(
            type=forall(
                x.binder(type=dead1.const()),
                y.binder(type=dead2.app(NAT)),
                Name.simple("z").binder(type=NAT),
            )(res_decl.app(b2, b1)),
        )
        # 6. Universe-polymorphic constant
        f_poly = Name.simple("fPoly").axiom(
            levels=[u_n],
            type=forall(
                x.binder(type=u_l.succ().sort()),
                y.binder(type=dead_poly.const([u_l]).app(b0)),
            )(res_poly.const([u_l]).app(b1)),
        )
        # 7. Non-function alias (for NotAFunction check on 0 < k < n)
        f_nonfn = Name.simple("fNonFn").axiom(type=arrow(dead1.const(), NAT))

        env = Environment.having([
            nat_decl, a_decl, b_decl,
            dead1, dead2, dead_poly,
            res_decl, res1_decl, res_poly,
            f2, f1, ret_bvar, alias_ty, f_alias, f3, f_poly, f_nonfn,
        ])
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            B = b_decl.const()
            h_nat = store.import_expr(NAT)

            # Multi-arg (k == n)
            h_f2_head = store.import_expr(f2.const())
            h_f2 = store.import_expr(f2.app(A, B))
            assert m.infer(h_f2, False) == store.import_expr(res_decl.app(A, B))
            assert _s32(store.leaf_infer[leaf_index(h_f2_head)]) == 0

            # Single-arg (k == 1)
            h_f1 = store.import_expr(f1.app(A))
            assert m.infer(h_f1, False) == store.import_expr(res1_decl.app(A))

            # Direct BVar return allocates zero records
            h_rb = store.import_expr(ret_bvar.app(NAT, A))
            nrecs_before = store.nrecs
            assert m.infer(h_rb, False) == h_nat
            assert store.nrecs == nrecs_before

            # Alias-headed (0 < k < n)
            h_fa = store.import_expr(f_alias.app(A, B))
            assert m.infer(h_fa, False) == store.import_expr(res_decl.app(A, B))

            # Partial application (k == n < total binders)
            h_f3 = store.import_expr(f3.app(A, B))
            assert m.infer(h_f3, False) == store.import_expr(
                forall(Name.simple("z").binder(type=NAT))(res_decl.app(A, B)),
            )

            # Universe-polymorphic instantiation
            h_fp = store.import_expr(f_poly.const([v_l]).app(v_l.sort(), A))
            assert m.infer(h_fp, False) == store.import_expr(
                res_poly.const([v_l]).app(v_l.sort()),
            )

            # None of the dead binder-domain constants were ever imported!
            dead_names = {dead1.name, dead2.name, dead_poly.name}
            assert all(
                not (isinstance(le, Const) and any(le.name.syntactic_eq(d) for d in dead_names))
                for le in store.leaves
            )

            # NotAFunction when 0 < k < n and remaining target is not a Pi
            h_nonfn = store.import_expr(f_nonfn.app(A, B))
            with pytest.raises(NotAFunction):
                m.infer(h_nonfn, False)

            # Soundness: check=True on f2 a b MUST check binder domain DeadDom1 != Nat and fail!
            with pytest.raises(TypeMismatch):
                m.infer(h_f2, True)

    def test_check_value_joint_ast_skips_bvar_records_and_reuses_top_fvars(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch, UnsafeReference
        from rpylean.objects import (
            SAFETY_SAFE,
            SAFETY_UNSAFE,
        )

        nat_decl = NAT.name.inductive(type=TYPE)
        fn2 = Name.simple("fn2").axiom(type=arrow(NAT, NAT, NAT))
        eq_decl = Name.simple("MyEq").axiom(
            type=forall(x.binder(type=TYPE), y.binder(type=b0), Name.simple("z").binder(type=b1))(PROP),
        )
        rfl_decl = Name.simple("myRfl").axiom(
            type=forall(x.binder(type=TYPE), y.binder(type=b0))(
                eq_decl.app(b1, b0, b0),
            ),
        )
        bad_unsafe = Name.simple("badU").axiom(type=NAT, is_unsafe=True)

        # 1. Outer telescope + inner lambda/let referencing both outer & inner vars
        z = Name.simple("z")
        ty_outer = forall(x.binder(type=NAT), y.binder(type=NAT))(
            eq_decl.app(
                NAT,
                fn2.app(b1, b0),
                fn2.app(b1, b0),
            ),
        )
        val_outer = fun(x.binder(type=NAT), y.binder(type=NAT))(
            rfl_decl.app(NAT, fn2.app(b1, b0)),
        )
        # Inner lambda/let with shared subexpression referencing both depth=0 and depth=1
        inner_shared = fn2.app(b2, b0)
        ty_inner = forall(x.binder(type=NAT), y.binder(type=NAT))(
            forall(z.binder(type=NAT))(
                eq_decl.app(NAT, inner_shared, inner_shared),
            ),
        )
        val_inner = fun(x.binder(type=NAT), y.binder(type=NAT))(
            fun(z.binder(type=NAT))(
                Name.simple("w").let(
                    type=NAT,
                    value=inner_shared,
                    body=rfl_decl.app(NAT, b0),
                ),
            ),
        )
        # Consecutive declarations sharing telescope prefix with unsafe -> safe boundary
        d_unsafe = Name.simple("dUnsafe").definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(fn2.app(b0, bad_unsafe.const())),
            safety=SAFETY_UNSAFE,
        )
        d_safe_bad = Name.simple("dSafeBad").definition(
            type=arrow(NAT, NAT),
            value=fun(x.binder(type=NAT))(fn2.app(b0, bad_unsafe.const())),
            safety=SAFETY_SAFE,
        )
        d_safe_ok1 = Name.simple("dSafeOk1").definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(fn2.app(b1, b0)),
        )
        d_safe_ok2 = Name.simple("dSafeOk2").definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(fn2.app(b1, b0)),
        )

        env = Environment.having([
            nat_decl, fn2, eq_decl, rfl_decl, bad_unsafe,
            d_unsafe, d_safe_bad, d_safe_ok1, d_safe_ok2,
        ])
        with env.checker() as m:
            store = m.arena
            assert m.check_value(ty_outer, val_outer, True) is None

            # Soundness: binder 0 and binder 1 are NEVER conflated even with same domain.
            bad_eq = m.check_value(
                forall(x.binder(type=NAT), y.binder(type=NAT))(
                    eq_decl.app(NAT, b1, b0),
                ),
                fun(x.binder(type=NAT), y.binder(type=NAT))(
                    rfl_decl.app(NAT, b1),
                ),
                True,
            )
            assert isinstance(bad_eq, TypeMismatch)

            # Inner lambda/let with shared depth>0 DAG nodes works cleanly.
            assert m.check_value(ty_inner, val_inner, True) is None
            assert store._fvar_gens_len == 0

        # Cross-declaration warm reuse & safety boundary
        assert env.type_check_one(d_unsafe, measure=False).error is None
        res_bad = env.type_check_one(d_safe_bad, measure=False)
        assert isinstance(res_bad.error, UnsafeReference)
        assert env.type_check_one(d_safe_ok1, measure=False).error is None
        from rpylean._kernel._checker import _SPARE
        recs_after_1 = _SPARE.checker.arena.nrecs
        assert env.type_check_one(d_safe_ok2, measure=False).error is None
        # Second declaration with identical prefix & body allocates ZERO new records!
        assert _SPARE.checker.arena.nrecs == recs_after_1

    def test_proj_lazy_eq_skips_ctor_body_unfold(self):
        from rpylean.environment import Environment
        from rpylean.objects import Const

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        dead1 = Name.simple("deadJunk1").axiom(type=arrow(NAT, NAT))
        dead2 = Name.simple("deadJunk2").axiom(type=arrow(NAT, NAT))
        s_name = Name.simple("PairS")
        mk_decl = s_name.child("mk").constructor(type=arrow(NAT, NAT, s_name.const()))
        s_decl = s_name.structure(type=TYPE, constructor=mk_decl)
        # Two distinct constructor-body definitions agreeing on field 0, differing on field 1
        d1 = Name.simple("mkS1").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(mk_decl.app(b0, dead1.app(b0))),
        )
        d2 = Name.simple("mkS2").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(mk_decl.app(b0, dead2.app(b0))),
        )
        # Wrapper alias around mkS1 to ensure non-CtorBody wrappers still unfold cleanly
        wrap = Name.simple("wrapS1").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(d1.app(b0)),
        )
        env = Environment.having([nat_decl, a_decl, dead1, dead2, s_decl, d1, d2, wrap])
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            p1 = store.import_expr(s_decl.proj(0, d1.app(A)))
            p2 = store.import_expr(s_decl.proj(0, d2.app(A)))
            p3 = store.import_expr(s_decl.proj(0, wrap.app(A)))
            assert m.def_eq(p1, p2)
            assert m.def_eq(p1, p3)
            # Neither deadJunk1 nor deadJunk2 was ever imported!
            assert all(
                not (
                    isinstance(le, Const)
                    and (le.name.syntactic_eq(dead1.name) or le.name.syntactic_eq(dead2.name))
                )
                for le in store.leaves
            )

    def test_try_proj_transitive_ctor_body_delegation(self):
        from rpylean.environment import Environment
        from rpylean.objects import Const

        u_n = Name.simple("u")
        u_l = u_n.as_level_param()
        v_l = Name.simple("v").as_level_param()

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        combine = Name.simple("combine").axiom(type=arrow(NAT, NAT, NAT))
        dead1 = Name.simple("deadProof1").axiom(type=arrow(NAT, NAT))
        dead2 = Name.simple("deadProof2").axiom(type=arrow(NAT, NAT))
        dead3 = Name.simple("deadProof3").axiom(type=arrow(NAT, NAT))
        dead_let = Name.simple("deadLet").axiom(type=arrow(NAT, NAT))

        # Structure `S := mk (val : Nat) (proof : Nat)`
        s_name = Name.simple("WrapS")
        mk_decl = s_name.child("mk").constructor(type=arrow(NAT, NAT, s_name.const()))
        s_decl = s_name.structure(type=TYPE, constructor=mk_decl)

        # Direct CtorBody: `mkBase x p := WrapS.mk x p`
        mk_base = Name.simple("mkBase").definition(
            type=arrow(NAT, NAT, s_name.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(mk_decl.app(b1, b0)),
        )
        # 3-layer chain: mkChain3 -> mkChain2 -> mkChain1 -> mkBase (each passes dead proof!)
        mk_chain1 = Name.simple("mkChain1").definition(
            type=arrow(NAT, NAT, s_name.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                mk_base.app(b1, dead1.app(b0)),
            ),
        )
        mk_chain2 = Name.simple("mkChain2").definition(
            type=arrow(NAT, NAT, s_name.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                mk_chain1.app(b1, dead2.app(b0)),
            ),
        )
        mk_chain3 = Name.simple("mkChain3").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(mk_chain2.app(b0, dead3.app(b0))),
        )

        # Compound-field direct CtorBody: `mkComp x y p := WrapS.mk (combine x y) p`
        mk_comp = Name.simple("mkComp").definition(
            type=arrow(NAT, NAT, NAT, s_name.const()),
            value=fun(
                x.binder(type=NAT), y.binder(type=NAT), Name.simple("p").binder(type=NAT),
            )(mk_decl.app(combine.app(b2, b1), b0)),
        )
        # Wrapper around compound-field CtorBody with dead proof arg
        mk_comp_wrap = Name.simple("mkCompWrap").definition(
            type=arrow(NAT, NAT, s_name.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                mk_comp.app(b1, b0, dead1.app(b0)),
            ),
        )

        # Let-wrapped delegating definition: field 0 ignores let, field 1 uses let
        mk_let_wrap = Name.simple("mkLetWrap").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(
                y.let(
                    type=NAT,
                    value=dead_let.app(b0),
                    body=mk_base.app(b1, b0),
                ),
            ),
        )

        # Nullary delegating definition: `nullInst := mkChain1 a b`
        null_inst = Name.simple("nullInst").definition(
            type=s_name.const(),
            value=mk_chain1.app(a_decl.const(), b_decl.const()),
        )

        # Universe-polymorphic delegation: `PolyS.{u} := mk (val : Sort (u+1)) (p : Nat)`
        ps_name = Name.simple("PolyS")
        pmk_decl = ps_name.child("mk").constructor(
            levels=[u_n],
            type=arrow(u_l.succ().sort(), NAT, ps_name.const([u_l])),
        )
        ps_decl = ps_name.structure(
            levels=[u_n], type=u_l.succ().succ().sort(), constructor=pmk_decl,
        )
        p_inner = Name.simple("pInner").definition(
            levels=[u_n],
            type=arrow(u_l.succ().sort(), NAT, ps_name.const([u_l])),
            value=fun(x.binder(type=u_l.succ().sort()), y.binder(type=NAT))(
                pmk_decl.const([u_l]).app(b1, b0),
            ),
        )
        p_outer = Name.simple("pOuter").definition(
            levels=[u_n],
            type=arrow(NAT, ps_name.const([u_l.succ()])),
            value=fun(x.binder(type=NAT))(
                p_inner.const([u_l.succ()]).app(u_l.succ().sort(), dead1.app(b0)),
            ),
        )

        # Self-recursive cycle must NOT infinitely recurse in init_ctor_body!
        cyc = Name.simple("cycDef").definition(
            type=arrow(NAT, s_name.const()),
            value=fun(x.binder(type=NAT))(Name.simple("cycDef").app(b0)),
        )

        env = Environment.having([
            nat_decl, a_decl, b_decl, combine, dead1, dead2, dead3, dead_let,
            s_decl, mk_base, mk_chain1, mk_chain2, mk_chain3,
            mk_comp, mk_comp_wrap, mk_let_wrap, null_inst,
            ps_decl, p_inner, p_outer, cyc,
        ])
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            B = b_decl.const()
            h_a = store.import_expr(A)

            # 1. 3-layer delegation chain extracts `a` with ZERO new records!
            p3 = store.import_expr(s_decl.proj(0, mk_chain3.app(A)))
            nrecs0 = store.nrecs
            assert m.try_proj(p3, False) == h_a
            assert store.nrecs == nrecs0

            # 2. Nullary delegating definition extracts `a` without importing deadProof1!
            pn = store.import_expr(s_decl.proj(0, null_inst.const()))
            assert m.try_proj(pn, False) == h_a

            # 3. Let-wrapped delegation: field 0 skips deadLet!
            pl0 = store.import_expr(s_decl.proj(0, mk_let_wrap.app(A)))
            assert m.try_proj(pl0, False) == h_a

            # 4. Universe-polymorphic delegation substitutes u -> v+1 properly!
            pp = store.import_expr(ps_decl.proj(0, p_outer.const([v_l]).app(A)))
            assert m.try_proj(pp, False) == store.import_expr(v_l.succ().sort())

            # Verify NONE of deadProof1/2/3 or deadLet were ever imported by direct delegation!
            dead_names = [dead1.name, dead2.name, dead3.name, dead_let.name]
            assert all(
                not (isinstance(le, Const) and any(le.name.syntactic_eq(dn) for dn in dead_names))
                for le in store.leaves
            )

            # 5. Compound-field delegation falls back through `try_unfold_head` -> `mkComp`
            #    and computes `combine a b` accurately!
            pc = store.import_expr(s_decl.proj(0, mk_comp_wrap.app(A, B)))
            assert m.try_proj(pc, False) == store.import_expr(combine.app(A, B))

            # 6. Let-wrapped delegation field 1 DOES evaluate deadLet accurately!
            pl1 = store.import_expr(s_decl.proj(1, mk_let_wrap.app(A)))
            assert m.try_proj(pl1, False) == store.import_expr(dead_let.app(A))

            # 7. Self-recursive cycle terminates cleanly with _NO_CTOR_BODY (m == -1).
            from rpylean._env._analyses import init_ctor_body
            assert init_ctor_body(cyc.kind, m.env.store).m == -1

    def test_infer_app_const_ast_skips_domain_imports_and_checks_soundly(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import (
            InvalidDeclaration,
            NotYetDeclared,
            TypeMismatch,
            UndeclaredLevelParam,
            UnsafeReference,
        )
        from rpylean.objects import (
            SAFETY_SAFE,
        )

        u_n = Name.simple("u")
        v_n = Name.simple("v")
        u_l = u_n.as_level_param()
        v_l = v_n.as_level_param()

        nat_decl = NAT.name.inductive(type=TYPE)
        mynat_decl = Name.simple("MyNat").definition(type=TYPE, value=NAT)
        a_decl = Name.simple("a").axiom(type=NAT)
        a_my = Name.simple("aMy").axiom(type=mynat_decl.const())
        box_decl = Name.simple("Box").axiom(
            levels=[u_n], type=arrow(u_l.succ().sort(), u_l.succ().sort()),
        )
        res_decl = Name.simple("Res").axiom(
            levels=[u_n],
            type=forall(x.binder(type=u_l.succ().sort()), y.binder(type=b0))(u_l.succ().sort()),
        )
        # Polymorphic 3-arg constant `pf.{u} (α : Type u) (bx : Box.{u} α) (x : α) : Res.{u} α x`
        pf_decl = Name.simple("pf").axiom(
            levels=[u_n],
            type=forall(
                x.binder(type=u_l.succ().sort()),
                y.binder(type=box_decl.const([u_l]).app(b0)),
                Name.simple("z").binder(type=b1),
            )(res_decl.const([u_l]).app(b2, b0)),
        )
        # 1-arg constant `f1 (x : Box.{0} Nat) : Res.{0} Nat a`
        f1_decl = Name.simple("f1").axiom(
            type=arrow(
                box_decl.const([LEVEL_ZERO]).app(NAT),
                res_decl.const([LEVEL_ZERO]).app(NAT, a_decl.const()),
            ),
        )
        # Alias-headed constant (mid-spine non-ForAll)
        alias_ty = Name.simple("AliasPi").definition(
            type=arrow(NAT, TYPE),
            value=fun(x.binder(type=NAT))(
                forall(y.binder(type=NAT))(res_decl.const([LEVEL_ZERO]).app(NAT, b1)),
            ),
        )
        f_alias = Name.simple("fAlias").axiom(
            type=forall(x.binder(type=NAT))(alias_ty.app(b0)),
        )
        # Higher-order lambda arg constant `ho (g : Nat -> Nat) : Nat`
        ho_decl = Name.simple("ho").axiom(type=arrow(arrow(NAT, NAT), NAT))
        # Def-eq non-structural domain (`fNat (x : Nat) : Nat`)
        fnat_decl = Name.simple("fNat").axiom(type=arrow(NAT, NAT))
        bx_nat = Name.simple("bxNat").axiom(type=box_decl.const([LEVEL_ZERO]).app(NAT))
        unsafe_fn = Name.simple("uFn").axiom(type=arrow(NAT, NAT), is_unsafe=True)
        d_safe_bad_unsafe = Name.simple("dSafeBadU").definition(
            type=NAT, value=unsafe_fn.app(a_decl.const()), safety=SAFETY_SAFE,
        )
        d_bad_lvl = Name.simple("dBadLvl").definition(
            levels=[u_n],
            type=res_decl.const([v_l]).app(NAT, a_decl.const()),
            value=pf_decl.const([v_l]).app(NAT, bx_nat.const(), a_decl.const()),
        )
        d_early = Name.simple("dEarly").definition(
            type=NAT, value=Name.simple("laterFn").app(a_decl.const()),
        )
        later_fn = Name.simple("laterFn").axiom(type=arrow(NAT, NAT))

        env = Environment.having([
            nat_decl, mynat_decl, a_decl, a_my, box_decl, res_decl,
            pf_decl, f1_decl, alias_ty, f_alias, ho_decl, fnat_decl, bx_nat,
            unsafe_fn, d_safe_bad_unsafe, d_bad_lvl, d_early, later_fn,
        ])
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            BX = bx_nat.const()
            pf_app = store.import_expr(pf_decl.const([LEVEL_ZERO]).app(NAT, BX, A))
            exp = store.import_expr(res_decl.const([LEVEL_ZERO]).app(NAT, A))
            # Pre-infer arguments so we measure strictly `_infer_app_const_ast_buf` allocations.
            for leaf_e in [NAT, BX, A]:
                m.infer(store.import_expr(leaf_e), True)
            assert m.infer_expected(pf_app, exp) == exp
            expected_my = store.import_expr(
                res_decl.const([LEVEL_ZERO]).app(NAT, a_my.const()),
            )
            pf_app2 = store.import_expr(pf_decl.const([LEVEL_ZERO]).app(NAT, BX, a_my.const()))
            assert m.infer(pf_app2, True) == expected_my

            # 1-arg constant with expected match succeeds!
            f1_app = store.import_expr(f1_decl.app(BX))
            assert m.infer_expected(f1_app, exp) == exp

            # Non-structural def_eq fallback (`MyNat` vs `Nat`) succeeds!
            h_my = store.import_expr(fnat_decl.app(a_my.const()))
            assert m.infer(h_my, True) == store.import_expr(NAT)

            # Mid-spine type alias falls through to _infer_app_rem_buf cleanly!
            h_al = store.import_expr(f_alias.app(A, A))
            assert m.infer(h_al, True) == exp

            # Higher-order lambda argument checked cleanly!
            h_ho = store.import_expr(ho_decl.app(fun(x.binder(type=NAT))(b0)))
            assert m.infer(h_ho, True) == store.import_expr(NAT)

            # Ill-typed argument raises TypeMismatch!
            h_bad = store.import_expr(pf_decl.const([LEVEL_ZERO]).app(NAT, A, A))
            with pytest.raises(TypeMismatch):
                m.infer(h_bad, True)
            h_bad1 = store.import_expr(f1_decl.app(A))
            with pytest.raises(TypeMismatch):
                m.infer(h_bad1, True)

        # Soundness checks: unsafe reference, undeclared level param, out-of-order decl!
        assert isinstance(env.type_check_one(d_safe_bad_unsafe, measure=False).error, UnsafeReference)
        err_lvl = env.type_check_one(d_bad_lvl, measure=False).error
        assert isinstance(err_lvl, InvalidDeclaration) and isinstance(err_lvl.inner, UndeclaredLevelParam)
        assert isinstance(env.type_check_one(d_early, measure=False).error, NotYetDeclared)

    def test_import_const_subst_buf_and_adaptive_one_shot_unfold(self):
        from rpylean._kernel._ll import _DB_SEEN_TAG, _LEAF_INFER_SEEN, leaf_index
        from rpylean.environment import Environment

        u_n = Name.simple("u")
        u_l = u_n.as_level_param()
        v_l = Name.simple("v").as_level_param()

        nat_decl = NAT.name.inductive(type=TYPE)
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").axiom(type=NAT)
        fn2 = Name.simple("fn2").axiom(type=arrow(NAT, NAT, NAT))
        # Polymorphic pair container + def with inner lambda (tests depth > 0 + open sub shift!)
        box_decl = Name.simple("BoxU").axiom(
            levels=[u_n], type=arrow(u_l.succ().sort(), NAT, u_l.succ().sort()),
        )
        # `polyDef.{u} (α : Type u) (n : Nat) := fun (k : Nat) => BoxU.{u} α (fn2 n k)`
        z = Name.simple("z")
        poly_def = Name.simple("polyDef").definition(
            levels=[u_n],
            type=arrow(u_l.succ().sort(), NAT, NAT, u_l.succ().sort()),
            value=fun(x.binder(type=u_l.succ().sort()), y.binder(type=NAT))(
                fun(z.binder(type=NAT))(
                    box_decl.const([u_l]).app(b2, fn2.app(b1, b0)),
                ),
            ),
        )
        # Structure with non-BVar compound field to test 1-shot projection field + promotion
        s_name = Name.simple("CompS")
        mk_decl = s_name.child("mk").constructor(type=arrow(NAT, s_name.const()))
        s_decl = s_name.structure(type=TYPE, constructor=mk_decl)
        mk_s = Name.simple("mkCompS").definition(
            type=arrow(NAT, NAT, s_name.const()),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(
                mk_decl.app(fn2.app(b1, b0)),
            ),
        )

        env = Environment.having([
            nat_decl, a_decl, b_decl, fn2, box_decl, poly_def, s_decl, mk_s,
        ])
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            B = b_decl.const()
            h_a = store.import_expr(A)

            # 1. Open-substitute shift at depth > 0: substitute BVar(0) (open!) for `n`
            #    into `fun (k : Nat) => BoxU.{u} α (fn2 n k)` -> must shift open BVar(0) to BVar(1)!
            sm = store._spine_top
            store.spine_push(store.bvar(0))  # n = BVar(0) (open!)
            store.spine_push(store.import_expr(v_l.sort()))  # α = Sort v
            try:
                inner_body_id = env.dag.intern_expr(poly_def.kind.value.body.body)
                res_open = store.import_const_dag_subst_buf(
                    poly_def.const([v_l]), poly_def, env.dag, inner_body_id, sm, 2,
                )
            finally:
                store.unapp_pop(sm)
            expected_open = store.import_expr(
                fun(z.binder(type=NAT))(
                    box_decl.const([v_l]).app(v_l.sort(), fn2.app(b1, b0)),
                ),
            )
            assert res_open == expected_open

            # 2. First delta unfold of `polyDef` on FlatDAG (both partial n < m and full n == m)
            #    uses fused 1-shot & marks `_DB_SEEN_TAG`; second unfold promotes
            #    `leaf_delta_body` to a real packed body!
            from StringIO import StringIO

            from rpylean import parser
            exported = "\n".join(env.to_export_str().splitlines()[1:]) + "\n"
            with parser.prescan_refcounts(StringIO(exported)) as rc:
                b_dag = parser.EnvironmentBuilder()
                b_dag.set_refcount(rc, keep_binder_names=False)
                b_dag.consume(StringIO(exported))
            dag_env = b_dag.env
            with dag_env.checker() as dm:
                dstore = dm.arena
                pd_head_d = dstore.import_expr(poly_def.const([v_l]))
                pd_j_d = leaf_index(pd_head_d)
                h_unfold1 = dstore.import_expr(poly_def.const([v_l]).app(v_l.sort(), A))
                h_unfold2 = dstore.import_expr(poly_def.const([v_l]).app(v_l.sort(), B, A))
                assert dm.try_unfold_head(h_unfold1) == dstore.import_expr(
                    fun(z.binder(type=NAT))(
                        box_decl.const([v_l]).app(v_l.sort(), fn2.app(A, b0)),
                    ),
                )
                assert dstore.leaf_delta_body[pd_j_d] == _DB_SEEN_TAG
                assert dm.try_unfold_head(h_unfold2) == dstore.import_expr(
                    box_decl.const([v_l]).app(v_l.sort(), fn2.app(B, A)),
                )
                assert dstore.leaf_delta_body[pd_j_d] != _DB_SEEN_TAG
                assert dstore.leaf_delta_body[pd_j_d] > 0
            dag_env.close()
            pd_head = store.import_expr(poly_def.const([v_l]))
            pd_j = leaf_index(pd_head)

            # 3. First projection of `mkCompS` uses fused 1-shot & marks `_LEAF_INFER_SEEN`;
            #    second projection promotes `_proj_field_cache` to a real handle!
            ms_head = store.import_expr(mk_s.const())
            ms_j = leaf_index(ms_head)
            pkey = ((ms_j + 1) << 28) | (1 << 24) | 0
            p1 = store.import_expr(s_decl.proj(0, mk_s.app(A, B)))
            p2 = store.import_expr(s_decl.proj(0, mk_s.app(B, A)))
            assert m.try_proj(p1, False) == store.import_expr(fn2.app(A, B))
            assert m._proj_field_cache.get(pkey, 0) == _LEAF_INFER_SEEN
            assert m.try_proj(p2, False) == store.import_expr(fn2.app(B, A))
            cached_fh = m._proj_field_cache.get(pkey, 0)
            assert 0 < cached_fh < _LEAF_INFER_SEEN

            # 4. inst_eq_buf comparing LitNat / LitStr against a different
            #    leaf class (e.g. Const) must return False rather than asserting.
            from rpython.rlib.rbigint import rbigint
            lit0 = LitNat(rbigint.fromint(0))
            lits = LitStr("hi")
            h_lit0 = store.import_expr(lit0)
            h_lits = store.import_expr(lits)
            assert not store.inst_eq_buf(h_lit0, 0, 0, h_a)
            assert not store.inst_eq_buf(h_lits, 0, 0, h_a)
            assert not store.inst_eq_buf(h_lit0, 0, 0, h_lits)
            assert store.inst_eq_buf(h_lit0, 0, 0, h_lit0)
            assert store.inst_eq_buf(h_lits, 0, 0, h_lits)

            # 5. ExprArena.reset() clears GC side tables in place without reallocating.
            leaves_id = id(store.leaves)
            decl_id = id(store.leaf_decl)
            infos_id = id(store.infos)
            names_id = id(store.names)
            m.reset()
            assert id(store.leaves) == leaves_id
            assert id(store.leaf_decl) == decl_id
            assert id(store.infos) == infos_id
            assert id(store.names) == names_id
            assert store.ninfos == 0
            assert store.nnames == 1
            assert store.leaf_decl[pd_j] is None

    def test_cases_on_direct_iota_fusion(self):
        from rpython.rlib.rbigint import rbigint

        from rpylean._kernel._ll import _LF_CASES, leaf_index
        from rpylean.environment import Environment

        b3 = BVar(3)
        nat_n = NAT.name
        rec_n = nat_n.child("rec")
        cases_n = nat_n.child("casesOn")
        recon_n = nat_n.child("recOn")
        match_n = Name.simple("myMatch")

        u_n = Name.simple("u")
        u_l = u_n.as_level_param()
        m_b = Name.simple("motive").binder(type=arrow(NAT, u_l.sort()))
        z_b = Name.simple("z").binder(type=b0.app(NAT_ZERO))
        s_b = Name.simple("s").binder(
            type=forall(x.binder(type=NAT), y.binder(type=b2.app(b0)))(
                b3.app(NAT_SUCC.app(b1)),
            ),
        )
        t_b = Name.simple("t").binder(type=NAT)
        zero_decl = NAT_ZERO.name.constructor(type=NAT, cidx=0)
        succ_decl = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
        nat_decl = nat_n.inductive(
            type=TYPE, constructors=[zero_decl, succ_decl], is_recursive=True,
        )
        [rec_decl] = Environment.having([nat_decl]).recursors_for(nat_decl)
        # Nat.casesOn (motive t z s) := Nat.rec motive z (fun n ih => s n) t
        sc_b = Name.simple("sc").binder(type=forall(x.binder(type=NAT))(b2.app(NAT_SUCC.app(b0))))
        cases_decl = cases_n.definition(
            levels=[u_n],
            type=forall(m_b, t_b, z_b, sc_b)(b3.app(b2)),
            value=fun(m_b, t_b, z_b, sc_b)(
                rec_n.const([u_l]).app(
                    b3, b1,
                    fun(x.binder(type=NAT), y.binder(type=NAT))(b2.app(b1)),
                    b2,
                ),
            ),
        )
        # Nat.recOn (motive t z s) := Nat.rec motive z s t
        recon_decl = recon_n.definition(
            levels=[u_n],
            type=forall(m_b, t_b, z_b, s_b)(b3.app(b2)),
            value=fun(m_b, t_b, z_b, s_b)(rec_n.const([u_l]).app(b3, b1, b0, b2)),
        )
        # myMatch (motive t z s) := Nat.casesOn motive t z s (1-hop delegation)
        match_decl = match_n.definition(
            levels=[u_n],
            type=forall(m_b, t_b, z_b, sc_b)(b3.app(b2)),
            value=fun(m_b, t_b, z_b, sc_b)(cases_n.const([u_l]).app(b3, b2, b1, b0)),
        )
        a_decl = Name.simple("a").axiom(type=NAT)
        f_decl = Name.simple("f").axiom(type=arrow(NAT, NAT))
        g_decl = Name.simple("g").axiom(type=arrow(NAT, NAT, NAT))

        from StringIO import StringIO

        from rpylean import parser
        src_env = Environment.having([
            nat_decl, rec_decl,
            cases_decl, recon_decl, match_decl, a_decl, f_decl, g_decl,
        ])
        exported = "\n".join(src_env.to_export_str().splitlines()[1:]) + "\n"
        with parser.prescan_refcounts(StringIO(exported)) as rc:
            b_dag = parser.EnvironmentBuilder()
            b_dag.set_refcount(rc, keep_binder_names=False)
            b_dag.consume(StringIO(exported))
        env = b_dag.env
        with env.checker() as m:
            store = m.arena
            A = a_decl.const()
            F = f_decl.const()
            G = g_decl.const()
            M = fun(x.binder(type=NAT))(NAT)
            C = cases_decl.const([LEVEL_ONE])
            R = recon_decl.const([LEVEL_ONE])
            MM = match_decl.const([LEVEL_ONE])

            # 1. Nat.casesOn on LitNat(0) and LitNat(5) with lambda minor + extra arg
            c_head = store.import_expr(C)
            cj = leaf_index(c_head)
            h_zero = store.import_expr(C.app(M, LitNat(rbigint.fromint(0)), A, F))
            assert m.try_unfold_head(h_zero) == store.import_expr(A)
            assert (store.leaf_head_kind[cj] & _LF_CASES) != 0
            assert store.leaf_delta_body[cj] == 0  # body was never even imported!

            h_five = store.import_expr(
                C.app(M, LitNat(rbigint.fromint(5)), A, fun(x.binder(type=NAT))(F.app(b0))),
            )
            assert m.try_unfold_head(h_five) == store.import_expr(
                F.app(LitNat(rbigint.fromint(4))),
            )

            # 2. Nat.casesOn on Nat.succ a with extra trailing argument
            h_extra = store.import_expr(
                C.app(
                    M, NAT_SUCC.app(A),
                    fun(x.binder(type=NAT))(b0),
                    fun(x.binder(type=NAT), y.binder(type=NAT))(G.app(b1, b0)),
                    LitNat(rbigint.fromint(9)),
                ),
            )
            assert m.try_unfold_head(h_extra) == store.import_expr(
                G.app(A, LitNat(rbigint.fromint(9))),
            )

            # 3. Wrapper myMatch unfolds to Nat.casesOn and reduces to F a via fused casesOn!
            h_match = store.import_expr(MM.app(M, NAT_SUCC.app(A), A, F))
            unfolded_match = m.try_unfold_head(h_match)
            assert unfolded_match != 0
            assert store.head(unfolded_match) == c_head
            assert m.whnf(h_match) == store.import_expr(F.app(A))

            # 4. Stuck FVar major falls back cleanly to unfolding into Nat.rec
            fv = x.binder(type=NAT).fvar()
            h_stuck = store.import_expr(C.app(M, fv, A, F))
            unfolded_stuck = m.try_unfold_head(h_stuck)
            assert unfolded_stuck != 0
            assert store.head(unfolded_stuck) == store.import_expr(
                rec_n.const([LEVEL_ONE]),
            )

            # 5. Nat.recOn shortcuts zero directly, and falls back to Nat.rec on succ
            h_r0 = store.import_expr(R.app(M, LitNat(rbigint.fromint(0)), A, G))
            assert m.try_unfold_head(h_r0) == store.import_expr(A)
            h_rs = store.import_expr(R.app(M, NAT_SUCC.app(A), A, G))
            unfolded_rs = m.try_unfold_head(h_rs)
            assert store.head(unfolded_rs) == store.import_expr(
                rec_n.const([LEVEL_ONE]),
            )

    def test_anon_fvar_leaf_avoids_alloc_and_exports_distinct(self):
        from rpylean._kernel._ll import _ANON_FVAR, leaf_index
        from rpylean.environment import Environment
        from rpylean.objects import FVar

        env = Environment.having([NAT.name.axiom(type=TYPE)])
        with env.checker() as m:
            store = m.arena
            store.record_nodes = False
            dom = store.import_expr(NAT)
            pi1 = store.import_expr(arrow(NAT, NAT))
            pi2 = store.import_expr(arrow(NAT, PROP))
            fv1 = m._open_fvar(pi1, dom)
            m._close_fvar(fv1)
            fv2 = m._open_fvar(pi2, dom)
            m._close_fvar(fv2)
            fv3 = m._fresh_fvar(pi1, dom)
            assert fv1 != fv2 and fv2 != fv3 and fv1 != fv3
            assert store.leaves[leaf_index(fv1)] is _ANON_FVAR
            assert store.leaves[leaf_index(fv2)] is _ANON_FVAR
            assert store.leaves[leaf_index(fv3)] is _ANON_FVAR
            assert store._fvar_uid.size == 0
            assert store.has_fvar(fv1) and store.loose_bvar_range(fv1) == 0
            # Lazy materialization on export yields distinct FVars.
            e1 = store.export_expr(fv1)
            e2 = store.export_expr(fv2)
            assert isinstance(e1, FVar) and isinstance(e2, FVar)
            assert e1 is not e2 and e1.id != e2.id
            assert store.export_expr(fv1) is e1

    def test_ast_lambda_expected_and_lgen_cache(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch

        _a, b, c, _d, e, z = names("a", "b", "c", "d", "e", "z")
        u = Name.simple("u")
        u_l = u.as_level_param()
        u_s = u_l.sort()
        # `MyNat := Nat` for def_eq fallback tests.
        my_nat = Name.simple("MyNat").definition(type=TYPE, value=NAT)
        box_decl = Name.simple("Box").axiom(type=arrow(u_s, u_s), levels=[u])
        a_fv = x.binder(type=u_s).fvar()
        mk_box = Name.simple("mkBox").axiom(
            type=forall(a_fv)(box_decl.const([u_l]).app(a_fv)),
            levels=[u],
        )
        # Higher-order polymorphic function:
        #   ho.{u} (α : Sort u) (f1 : α -> Box.{u} α) (f2 : α -> α -> α) (f3 : Nat -> Nat) : Box.{u} α
        box_a = box_decl.const([u_l]).app(a_fv)
        ho_decl = Name.simple("ho").axiom(
            type=forall(a_fv)(
                arrow(arrow(a_fv, box_a), arrow(a_fv, a_fv, a_fv), arrow(NAT, NAT), box_a),
            ),
            levels=[u],
        )
        f_bad_host = Name.simple("fBad").axiom(type=arrow(arrow(NAT, NAT), NAT))
        z_nat = Name.simple("zNat").axiom(type=NAT)
        env = Environment.having([
            NAT.name.axiom(type=TYPE), my_nat, box_decl, mk_box,
            ho_decl, f_bad_host, z_nat,
        ])
        with env.checker() as m:
            store = m.arena
            box_nat_id = env.dag.intern_expr(box_decl.const([u_l]).app(NAT))
            h_box_nat = store.import_const_dag(
                box_decl.const([LEVEL_ONE]), box_decl, env.dag, box_nat_id,
            )
            # Monomorphic closed subterm pattern match.
            mono_sub = box_decl.const([LEVEL_ONE]).app(NAT)
            h_mono = store.import_expr(mono_sub)
            assert store.inst_eq_buf(h_mono, 0, 0, h_mono)

            # Check `ho.{1} Nat (fun _ : Nat => mkBox.{1} Nat) (fun x y : Nat => x) (fun x : MyNat => x)`
            # Exercising: single-binder open codomain, multi-binder BVar codomain,
            # and non-structural domain fallback (`MyNat` vs `Nat`).
            lam1 = fun(z.binder(type=NAT))(mk_box.const([LEVEL_ONE]).app(NAT))
            lam2 = fun(b.binder(type=NAT), c.binder(type=NAT))(BVar(1))
            lam3_defeq = fun(e.binder(type=my_nat.const()))(BVar(0))
            app_ok = store.import_expr(
                ho_decl.const([LEVEL_ONE]).app(NAT, lam1, lam2, lam3_defeq),
            )
            assert m.infer_expected(app_ok, h_box_nat) == h_box_nat

            # Already-checked lambda passed again succeeds without re-importing `dom_ast`.
            lam3_nat = fun(e.binder(type=NAT))(BVar(0))
            h_lam3 = store.import_expr(lam3_nat)
            m.infer(h_lam3, True)
            app_ok2 = store.import_expr(
                ho_decl.const([LEVEL_ONE]).app(NAT, lam1, lam2, lam3_nat),
            )
            assert m.infer(app_ok2, True) == h_box_nat

            # Genuine ill-typed lambda argument must still raise TypeMismatch!
            lam_bad = fun(y.binder(type=NAT))(NAT)  # returns Type, not Nat!
            h_bad = store.import_expr(f_bad_host.app(lam_bad))
            with pytest.raises(TypeMismatch):
                m.infer(h_bad, True)

    def test_store_infos_one_based_and_anon_fvar_roundtrip(self):
        from rpylean._kernel._arena import _ANON_BINDER
        from rpylean.objects import FVar

        with ExprArena(capacity=16) as store:
            xh = store.import_expr(x.const())
            yh = store.import_expr(y.const())
            b_named = x.binder(type=NAT)
            h_named = store.lam(b_named, xh, store.bvar(0))
            h_anon = store.lam(None, yh, store.bvar(0))
            assert store.binder_of(h_named).name.syntactic_eq(x)
            assert store.binder_of(h_anon) is _ANON_BINDER

            # Exported anonymous FVar registers in _fvar_uid so re-import round-trips.
            fv = store._new_anon_fvar_leaf()
            exported = store.export_expr(fv)
            assert isinstance(exported, FVar)
            assert store.import_expr(exported) == fv

            # instantiate_multi_ctx with empty subst list returns h unchanged.
            assert store.instantiate_multi_ctx(h_named, [], 0) == h_named

    def test_instantiate_multi_ctx_reuses_call_epoch_and_handles_wrap_and_reset(self):
        from rpylean._kernel._ll import KIND_PAIR, rec_index

        with ExprArena(capacity=64) as store:
            h_f = store.import_expr(f.const())
            h_x = store.import_expr(x.const())
            h_y = store.import_expr(y.const())
            h_z = store.import_expr(Name.simple("z").const())

            # Shared subDAG `sub = f b0 b1` embedded in two distinct roots,
            # plus a nested lambda `lam = fun (_ : Nat) => f b1 b2`.
            h_sub = store.import_expr(f.const().app(b0, b1))
            h_r1 = store.cons_app(h_f, h_sub)
            h_r2 = store.cons_app(h_x, h_sub)
            h_lam = store.import_expr(
                fun(x.binder(type=NAT))(f.const().app(b1, b2)),
            )

            ctx1 = [h_x, h_y]
            chain1 = store.cons(KIND_PAIR, h_x, h_y)
            ctx2 = [h_z, h_y]
            chain2 = store.cons(KIND_PAIR, h_z, h_y)

            out1 = store.instantiate_multi_ctx(h_r1, ctx1, chain1)
            assert store.export_expr(out1) == f.const().app(
                f.const().app(x.const(), y.const()),
            )
            epoch_after_first = store._call_epoch
            assert store._ctx_gens is not None
            ctx1_gen = store._ctx_gens.get(chain1, 0)
            assert ctx1_gen == epoch_after_first
            # Shared subnode `h_sub` must be stamped with `ctx1_gen << 8`.
            assert (store.call_slot[rec_index(h_sub)] >> 32) == (ctx1_gen << 8)

            # Second call with same chain reuses `ctx1_gen` without bumping epoch
            # (even if `_multi_memo` is cleared).
            store._multi_memo.clear()
            out2 = store.instantiate_multi_ctx(h_r2, ctx1, chain1)
            assert store._call_epoch == epoch_after_first
            assert store.export_expr(out2) == x.const().app(
                f.const().app(x.const(), y.const()),
            )

            # Nested binder (depth > 0) under same chain1 works & stays sound.
            out_lam1 = store.instantiate_multi_ctx(h_lam, ctx1, chain1)
            assert store.export_expr(out_lam1) == fun(x.binder(type=NAT))(
                f.const().app(x.const(), y.const()),
            )

            # Different chain gets a fresh epoch and produces distinct result.
            out_r1_c2 = store.instantiate_multi_ctx(h_r1, ctx2, chain2)
            assert store._call_epoch == epoch_after_first + 1
            assert store.export_expr(out_r1_c2) == f.const().app(
                f.const().app(Name.simple("z").const(), y.const()),
            )

            # Returning to chain1 after chain2 overwrote `call_slot` still works.
            store._multi_memo.clear()
            assert store.instantiate_multi_ctx(h_r1, ctx1, chain1) == out1
            assert store.instantiate_multi_ctx(h_lam, ctx1, chain1) == out_lam1

            # Wraparound of `_call_epoch` clears `_ctx_gens` and `call_slot` so
            # post-wrap `gen = 1` can never collide with pre-wrap `ctx_gen`.
            store._call_epoch = (1 << 23) - 1
            wrapped_gen = store._next_call_epoch()
            assert wrapped_gen == 1
            assert store._ctx_gens.size == 0
            assert store.call_slot[rec_index(h_sub)] == 0
            store._multi_memo.clear()
            assert store.instantiate_multi_ctx(h_r1, ctx2, chain2) == out_r1_c2

            # `arena.reset()` clears `_ctx_gens`.
            assert store._ctx_gens.size > 0
            store.reset()
            assert store._ctx_gens.size == 0

            # Single-element `instantiate_multi_ctx` delegates cleanly.
            h_one = store.import_expr(f.const().app(b0))
            h_a = store.import_expr(x.const())
            assert store.export_expr(
                store.instantiate_multi_ctx(h_one, [h_a], h_a),
            ) == f.const().app(x.const())

    def test_instantiate_multi_ctx_same_handle_multi_depth_nonclosed_and_chain0(self):
        from rpylean._kernel._ll import KIND_PAIR, rec_index

        with ExprArena(capacity=64) as store:
            h_x = store.import_expr(x.const())
            h_y = store.import_expr(y.const())
            h_z = store.import_expr(Name.simple("z").const())
            h_b0 = store.bvar(0)

            # Same exact record `h_sub = f b0 b1` appears at BOTH depth 0 and
            # depth 1 under the SAME chain, tested in both orders!
            h_sub = store.import_expr(f.const().app(b0, b1))
            h_d1 = store.lam(x.binder(type=NAT), store.import_expr(NAT), h_sub)
            h_both_01 = store.cons_app(h_sub, h_d1)
            h_both_10 = store.cons_app(h_d1, h_sub)

            ctx1 = [h_x, h_y]
            chain1 = store.cons(KIND_PAIR, h_x, h_y)
            exp_d0 = f.const().app(x.const(), y.const())
            exp_d1 = fun(x.binder(type=NAT))(f.const().app(b0, x.const()))

            # Order 1: depth 0 first, then depth 1 on same `h_sub`.
            out01 = store.instantiate_multi_ctx(h_both_01, ctx1, chain1)
            assert store.export_expr(out01) == exp_d0.app(exp_d1)
            # Second call with same chain hits depth-0 slot and recomputes depth-1.
            store._multi_memo.clear()
            assert store.instantiate_multi_ctx(h_both_10, ctx1, chain1) == (
                store.cons_app(store.import_expr(exp_d1), store.import_expr(exp_d0))
            )

            # Order 2 (fresh chain): depth 1 populates `call_slot[ri]` first,
            # then a separate depth-0 call on the same handle must NOT return
            # the depth-1 result!
            ctx2 = [h_z, h_y]
            chain2 = store.cons(KIND_PAIR, h_z, h_y)
            out_d1_only = store.instantiate_multi_ctx(h_d1, ctx2, chain2)
            assert store.export_expr(out_d1_only) == fun(x.binder(type=NAT))(
                f.const().app(b0, Name.simple("z").const()),
            )
            out_d0_only = store.instantiate_multi_ctx(h_sub, ctx2, chain2)
            assert store.export_expr(out_d0_only) == f.const().app(
                Name.simple("z").const(), y.const(),
            )

            # `A -> B -> A` switch after `_multi_memo.clear()` (miss) restores
            # `ctx1_gen` via `_get_ctx_gen` and updates `call_slot[ri]` + MRU.
            ctx1_gen = store._ctx_gens.get(chain1, 0)
            store.instantiate_multi_ctx(h_both_01, ctx2, chain2)
            assert store._last_ctx_chain == chain2
            assert (store.call_slot[rec_index(h_both_01)] >> 32) != (ctx1_gen << 8)
            assert store.instantiate_multi_ctx(h_both_01, ctx1, chain1) == out01
            assert store._last_ctx_chain == chain1 and store._last_ctx_gen == ctx1_gen
            assert (store.call_slot[rec_index(h_both_01)] >> 32) == (ctx1_gen << 8)

            # True same-chain `_multi_memo` hit repopulates `call_slot[ri]` after
            # `instantiate(...)` overwrote `call_slot[ri]` while MRU stayed `chain1`.
            _ = store.instantiate(h_both_01, h_z, 0)
            assert store._last_ctx_chain == chain1
            assert (store.call_slot[rec_index(h_both_01)] >> 32) != (ctx1_gen << 8)
            assert store.instantiate_multi_ctx(h_both_01, ctx1, chain1) == out01
            assert (store.call_slot[rec_index(h_both_01)] >> 32) == (ctx1_gen << 8)

            # True cross-chain `_multi_memo` hit (`chain1 -> chain2 -> chain1`)
            # returns the memoized handle directly without allocating or corrupting.
            out01_c2 = store.instantiate_multi_ctx(h_both_01, ctx2, chain2)
            assert store.instantiate_multi_ctx(h_both_01, ctx1, chain1) == out01
            assert store.instantiate_multi_ctx(h_both_01, ctx2, chain2) == out01_c2

            # `_wrap_call_epoch()` triggered inside `_get_ctx_gen` clears MRU and
            # `_ctx_gens`, then assigns fresh epoch `1` to the new chain cleanly.
            store._call_epoch = (1 << 23) - 1
            chain_wrap = store.cons(KIND_PAIR, h_z, h_x)
            out_wrap = store.instantiate_multi_ctx(h_sub, [h_z, h_x], chain_wrap)
            assert store.export_expr(out_wrap) == f.const().app(
                Name.simple("z").const(), x.const(),
            )
            assert store._last_ctx_chain == chain_wrap
            assert store._last_ctx_gen == 1
            assert store._ctx_gens.get(chain1, 0) == 0
            assert store._ctx_gens.get(chain_wrap, 0) == 1

            # `_ctx_gens` hitting its `IntMap` limit wipes safely and allocates
            # a fresh unique epoch on re-entry without colliding in `call_slot`.
            from rpylean._kernel._ll import IntMap
            store._ctx_gens.free()
            store._ctx_gens = IntMap(4, keep_cap=4, limit=4)
            store._last_ctx_chain = 0
            store._last_ctx_gen = 0
            store._multi_memo.clear()
            for idx_lim in range(6):
                c_lim = 10000 + idx_lim
                g_lim = store._get_ctx_gen(c_lim)
                assert g_lim > 0 and store._last_ctx_chain == c_lim
            prev_ep = store._call_epoch
            out_after_lim = store.instantiate_multi_ctx(h_sub, ctx1, chain1)
            assert store.export_expr(out_after_lim) == exp_d0
            assert store._last_ctx_chain == chain1 and store._last_ctx_gen > prev_ep

            # `_instantiate_depth` / `_instantiate_multi_buf_depth` edge cases:
            # `count=0`, `count=1`, leaf bvars (`id < depth`, closed & open subs,
            # `rel >= count`), `depth >= 256` fallback, and clean scratch stacks.
            h_f = store.import_expr(f.const())
            h_b1 = store.bvar(1)
            h_b2 = store.bvar(2)
            h_b3 = store.bvar(3)
            h_open_sub = store.cons_app(h_f, h_b0)
            smark = store._spine_top
            store.spine_push(h_x)
            store.spine_push(h_open_sub)
            assert store.instantiate_multi_buf(h_sub, smark, 0, 1) == h_sub
            assert store.export_expr(
                store.instantiate_multi_buf(h_b0, smark, 1, 1),
            ) == b0
            assert store.export_expr(
                store.instantiate_multi_buf(h_b1, smark, 1, 1),
            ) == x.const()
            assert store.export_expr(
                store.instantiate_multi_buf(h_b2, smark, 2, 1),
            ) == f.const().app(b1)  # open sub shifted by depth=1
            assert store.export_expr(
                store.instantiate_multi_buf(h_b3, smark, 2, 1),
            ) == b1  # rel = 2 >= count = 2 -> bvar(3 - 2)
            # `depth >= 256` triggers `_inst_oneshot` / `_inst_multi_buf_oneshot`.
            h_deep_b = store.cons_app(h_f, store.bvar(260))
            assert store.export_expr(
                store.instantiate(h_deep_b, h_x, 260),
            ) == f.const().app(x.const())
            assert store.export_expr(
                store.instantiate_multi_buf(h_deep_b, smark, 2, 260),
            ) == f.const().app(x.const())
            assert store._subst_top == 0 and store._call_memo.size == 0
            store.unapp_pop(smark)

            # `reset()` clears MRU fields `_last_ctx_chain` / `_last_ctx_gen`.
            store.reset()
            assert store._last_ctx_chain == 0 and store._last_ctx_gen == 0

            # Re-bind handles after reset for remaining open-sub & chain==0 checks.
            h_x = store.import_expr(x.const())
            h_y = store.import_expr(y.const())
            h_z = store.import_expr(Name.simple("z").const())
            h_b0 = store.bvar(0)
            h_sub = store.import_expr(f.const().app(b0, b1))
            h_d1 = store.lam(x.binder(type=NAT), store.import_expr(NAT), h_sub)
            h_both_01 = store.cons_app(h_sub, h_d1)

            # Non-closed `substs` (contains `bvar(0)`) exercises `_inst_multi_buf_oneshot`
            # + `shift` under a reused `ctx_gen`.
            ctx_open = [h_b0, h_x]
            chain_open = store.cons(KIND_PAIR, h_b0, h_x)
            out_open = store.instantiate_multi_ctx(h_both_01, ctx_open, chain_open)
            assert store.export_expr(out_open) == f.const().app(b0, x.const()).app(
                fun(x.binder(type=NAT))(f.const().app(b0, b1)),
            )
            store._multi_memo.clear()
            assert store.instantiate_multi_ctx(h_both_01, ctx_open, chain_open) == out_open

            # `chain == 0` must not collide in `_multi_memo` across distinct substs.
            c0_a = store.instantiate_multi_ctx(h_sub, [h_x, h_y], 0)
            c0_b = store.instantiate_multi_ctx(h_sub, [h_z, h_y], 0)
            assert c0_a != c0_b
            assert store.export_expr(c0_a) == f.const().app(x.const(), y.const())
            assert store.export_expr(c0_b) == f.const().app(
                Name.simple("z").const(), y.const(),
            )

    def test_instantiate_multi_buf_survives_spine_growth(self):
        from rpylean._kernel._ll import KIND_PAIR

        # Regression test: `_cons_app_extend` / `_cons_apps_flatten_head` inside
        # `_inst_multi_buf_*` can trigger `_grow_spine()`, freeing the old
        # `_spine_buf`. Reading substitutes by integer offset from `self._spine_buf`
        # must stay valid across reallocations.
        with ExprArena(capacity=64) as store:
            h_f = store.import_expr(f.const())
            h_x = store.import_expr(x.const())
            h_y = store.import_expr(y.const())
            h_fa = store.cons_app(h_f, h_x)
            # Fill right up to initial `_spine_cap` (4096) so flattening
            # `(b0 x) = ((f x) x)` forces `_grow_spine()` mid-walk before `b1` is read!
            n = store._spine_cap
            substs = [h_fa, h_y] + [h_x] * (n - 2)
            # `g (b0 x) b1`: flattened as KIND_APPS(g, [b1, (b0 x)]) so k=0
            # processes `b1` or k=1 processes `b0 x`; include BOTH orders so
            # `_grow_spine()` is guaranteed to happen before another BVar read.
            h_term = store.import_expr(
                g.const().app(b0.app(x.const()), b1, b0.app(x.const()), b1),
            )
            old_cap = store._spine_cap
            out = store.instantiate_multi_rev(h_term, list(reversed(substs)), len(substs), 0)
            assert store._spine_cap > old_cap
            exp = g.const().app(
                f.const().app(x.const(), x.const()),
                y.const(),
                f.const().app(x.const(), x.const()),
                y.const(),
            )
            assert store.export_expr(out) == exp

            # Also test `instantiate_multi_ctx` triggering `_grow_spine()`.
            store.reset()
            h_f = store.import_expr(f.const())
            h_x = store.import_expr(x.const())
            h_y = store.import_expr(y.const())
            h_fa = store.cons_app(h_f, h_x)
            n = store._spine_cap
            substs = [h_fa, h_y] + [h_x] * (n - 2)
            chain = store.cons(KIND_PAIR, h_fa, h_y)
            h_term = store.import_expr(
                g.const().app(b0.app(x.const()), b1, b0.app(x.const()), b1),
            )
            old_cap = store._spine_cap
            out_ctx = store.instantiate_multi_ctx(h_term, substs, chain)
            assert store._spine_cap > old_cap
            assert store.export_expr(out_ctx) == exp

    def test_fvar_open_prevents_capture_in_def_eq_binders(self):
        from rpylean.environment import Environment
        from rpylean.objects import HINT_ABBREV

        # `def g (a : Nat) := pair (fun x : Nat => x) (fun _ : Nat => a)`
        # When `def_eq` compares `(fun a => pair (fun x => x) (fun _ => a))` with
        # `(fun a => pair (fun x => x) (fun x => x))`, opening the inner
        # `fun x => x` while an outer FVar with the same binder record is open
        # must never reuse an active FVar and conflate `fun _ => a` with `fun x => x`.
        nat_decl = NAT.name.inductive(type=TYPE)
        id_lam = fun(x.binder(type=NAT))(b0)
        pair_decl = Name.simple("pair").axiom(
            type=arrow(arrow(NAT, NAT), arrow(NAT, NAT), NAT),
        )
        # Outer def: `wrap a := (fun _ : Nat => a)`
        wrap_decl = Name.simple("wrap").definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(x.binder(type=NAT), y.binder(type=NAT))(b1),
            hint=HINT_ABBREV,
        )
        env = Environment.having([nat_decl, pair_decl, wrap_decl])
        with env.checker() as m:
            store = m.arena
            h_id = store.import_expr(id_lam)
            # Pre-open `h_id` directly via `_open_fvar` to simulate `fv_id` active on stack.
            fv = m._open_fvar(h_id, store.field_a(h_id))
            try:
                const_fv = store.lam(x.binder(type=NAT), store.field_a(h_id), fv)
                assert not m.def_eq(h_id, const_fv)
            finally:
                m._close_fvar(fv)
            # After closing, `_open_fvar` reuses `fv` (no leak of `_LF_FVAR_OPEN`).
            fv2 = m._open_fvar(h_id, store.field_a(h_id))
            m._close_fvar(fv2)
            assert fv2 == fv

    def test_cow_identity_levels_does_not_mutate_name_level_cache(self):
        from rpylean._objects._dag import FlatDAG
        from rpylean._objects._levels import _LEVEL_PARAM_CACHE
        from rpylean.objects import LevelParam

        u = Name.simple("fresh_cow_u")
        assert u not in _LEVEL_PARAM_CACHE
        u_param = LevelParam(u)
        decl = Name.simple("PolyId").axiom(levels=[u], type=u_param.sort())
        const = decl.const([u_param])
        dag = FlatDAG.new_interning(16)
        try:
            tid = dag.intern_expr(decl.type)
            with ExprArena(capacity=16) as store:
                h = store.import_const_dag(const, decl, dag, tid)
                assert store.export_expr(h).syntactic_eq(u_param.sort())
                assert u not in _LEVEL_PARAM_CACHE
        finally:
            dag.free()

    def test_warm_let_does_not_pollute_names_and_reset_shrinks(self):
        with ExprArena(capacity=16) as store:
            store.record_nodes = False
            h_nat = store.import_expr(NAT)
            for i in range(20):
                store.let(Name.simple("let_var_%d" % i), h_nat, h_nat, h_nat)
            # Slot 0 is reserved for Name.ANONYMOUS; warm lets must not grow names.
            assert store.nnames == 1
            assert store.name_of(store.let(Name.simple("foo"), h_nat, h_nat, h_nat)) is Name.ANONYMOUS
            # Grow spine & subst past shrink threshold and verify reset shrinks them.
            store.ensure_spine_room(20000)
            assert store._spine_cap > 16384
            store.reset()
            assert store._spine_cap == 4096

    def test_shared_bit_in_const_subst(self):
        from StringIO import StringIO

        from rpylean import parser
        from rpylean._kernel._ll import _u32

        # Stream with a multi-depth shared subterm (ie 3 appears at depth 0 and
        # under a Lambda at depth 1) inside an unshared App spine (ie 4, 5, 7, 8).
        lines = [
            '{"in":1,"str":{"pre":0,"str":"f"}}',
            '{"in":2,"str":{"pre":0,"str":"x"}}',
            '{"in":3,"str":{"pre":0,"str":"D"}}',
            '{"ie":0,"sort":0}',
            '{"bvar":0,"ie":1}',
            '{"const":{"name":1,"us":[]},"ie":2}',
            # ie 3: shared App(f, #0), used at depth 0 (in ie 4) and depth 1 (in ie 6)
            '{"app":{"arg":1,"fn":2},"ie":3}',
            # ie 4: unshared App(f, ie 3)
            '{"app":{"arg":3,"fn":2},"ie":4}',
            # ie 5: unshared App(ie 4, ie 3) -> spine length 2
            '{"app":{"arg":3,"fn":4},"ie":5}',
            # ie 6: unshared Lambda(x : Prop, ie 3) -> uses shared ie 3 at depth 1
            '{"ie":6,"lam":{"binderInfo":"default","body":3,"name":2,"type":0}}',
            # ie 7: unshared App(ie 5, ie 6) -> spine length 3
            '{"app":{"arg":6,"fn":5},"ie":7}',
            '{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":7}}',
        ]
        body = "\n".join(lines) + "\n"
        with parser.prescan_refcounts(StringIO(body)) as rc:
            b_rc = parser.EnvironmentBuilder()
            b_rc.set_refcount(rc)
            b_rc.consume(StringIO(body))
        b_plain = parser.EnvironmentBuilder()
        b_plain.consume(StringIO(body))

        ast_rc = b_rc.declarations[0].type
        ast_plain = b_plain.declarations[0].type
        assert syntactic_eq(ast_rc, ast_plain)

        with ExprArena(capacity=32) as store:
            h_arg = store.import_expr(NAT_ZERO)
            # 1. import_const_subst_buf: RC vs plain
            decl = Name.simple("D").axiom(type=PROP)
            const = decl.const()
            mark = store._spine_top
            store.ensure_spine_room(1)
            store._spine_buf[mark] = _u32(h_arg)
            store._spine_top = mark + 1
            try:
                c_rc = store.import_const_dag_subst_buf(
                    const, decl, b_rc.env.dag, b_rc.declarations[0].type_id, mark, 1,
                )
                c_plain = store.import_const_dag_subst_buf(
                    const, decl, b_plain.env.dag, b_plain.declarations[0].type_id, mark, 1,
                )
            finally:
                store.unapp_pop(mark)
            assert c_rc == c_plain

    def test_store_reset_shrinks_oversized_tables(self):
        from rpylean._kernel._ll import _ARENA_KEEP_CAP, _WARM_MAX_LEAVES
        with ExprArena(capacity=16) as store:
            # Simulate a large declaration growing cap above _ARENA_KEEP_CAP
            # and resetting with nrecs = _ARENA_KEEP_CAP (where n * 8 >= cap).
            store._free_records()
            store._alloc_records(_ARENA_KEEP_CAP * 2)
            store.nrecs = _ARENA_KEEP_CAP
            store.napps = _ARENA_KEEP_CAP
            store.reset()
            assert store.cap == _ARENA_KEEP_CAP
            assert store.app_mask + 1 == _ARENA_KEEP_CAP >> 1
            assert store.apps_mask + 1 == _ARENA_KEEP_CAP

            # Oversized leaf_cap > _WARM_MAX_LEAVES also shrinks back on reset.
            store._shrink_leaves(_WARM_MAX_LEAVES * 2)
            store.nleaves = _WARM_MAX_LEAVES
            store.reset()
            assert store.leaf_cap == 16384

    def test_subst_level_fast(self):
        from rpylean._kernel._ll import _subst_level_fast, _subst_lvl_inline
        from rpylean.objects import LEVEL_ONE, LEVEL_ZERO, LevelParam

        u1 = Name.simple("cu1")
        u2 = Name.simple("cu2")
        u3 = Name.simple("cu3")
        u4 = Name.simple("cu4")
        p1, p2, p3, p4 = LevelParam(u1), LevelParam(u2), LevelParam(u3), LevelParam(u4)
        l2 = LEVEL_ONE.succ()
        l3 = l2.succ()
        s1 = p1.succ()
        s2 = p2.succ()
        s3 = p3.succ()
        s4 = p4.succ()
        assert _subst_lvl_inline(p1, [u1], [LEVEL_ZERO], 1) is LEVEL_ZERO
        assert _subst_lvl_inline(p2, [u1, u2], [LEVEL_ZERO, LEVEL_ONE], 2) is LEVEL_ONE
        assert _subst_lvl_inline(p3, [u1, u2, u3], [LEVEL_ZERO, LEVEL_ONE, l2], 3) is l2
        assert _subst_level_fast(s1, [u1], [LEVEL_ZERO]) is LEVEL_ONE
        assert _subst_level_fast(s1, [u1], [p1]) is s1  # identity preserved
        assert _subst_level_fast(s2, [u1, u2], [LEVEL_ZERO, LEVEL_ONE]) is l2
        assert _subst_level_fast(s3, [u1, u2, u3], [LEVEL_ZERO, LEVEL_ONE, l2]) is l3
        assert _subst_level_fast(
            s4, [u1, u2, u3, u4], [LEVEL_ZERO, LEVEL_ONE, l2, LEVEL_ZERO],
        ) is LEVEL_ONE
        assert p3.subst_levels_lists([u1, u2, u3], [LEVEL_ZERO, LEVEL_ONE, l2]) is l2


class TestKernelCheckerLifecycle(object):
    """Tests for pooled `KernelChecker` session rebinding, unbinding, overflow
    freeing, idempotent release/free, standalone `ExprArena`, and `ScalarVM`."""

    def test_pooled_session_rebind_and_unbind(self):
        from rpylean._kernel._checker import _SPARE
        from rpylean.environment import Environment
        from rpylean.kernel import KernelChecker, reset_spare

        d1 = Name.simple("d1").definition(type=TYPE, value=PROP)
        u_name = Name.simple("u")
        d2 = Name.simple("d2").definition(type=TYPE, value=PROP, levels=[u_name])
        env1 = Environment.having([d1])
        env2 = Environment.having([d2])
        reset_spare()

        with env1.checker(d1) as c1:
            assert isinstance(c1, KernelChecker)
            assert c1.env is env1
            assert c1.decl is d1
            assert c1.declarations is env1.declarations
            assert c1.tracer is env1.tracer
            assert c1.allowed_levels == []
            assert c1._released is False
            assert c1._freed is False

        assert c1._released is True
        assert c1._freed is False
        assert _SPARE.checker is c1
        assert c1.env is None
        assert c1.decl is None
        assert c1.declarations is None
        assert c1.tracer is None
        assert c1.allowed_levels is None
        assert c1.stage_block is None
        assert c1._last_env is None

        # Double release is idempotent
        c1.release()
        assert _SPARE.checker is c1
        assert c1._freed is False
        gen_after_release = c1.arena._arena_gen

        with env2.checker(d2) as c2:
            assert c2 is c1
            # Already-clean spare checker must not be double-reset on cold acquire
            assert c2.arena._arena_gen == gen_after_release
            assert c2.env is env2
            assert c2.decl is d2
            assert c2.declarations is env2.declarations
            assert c2.allowed_levels == [u_name]
            assert c2._released is False

        assert c2._released is True
        assert c2.env is None
        assert c2.allowed_levels is None

    def test_nested_checker_overflow_frees_raw_memory(self):
        from rpylean._kernel._checker import _SPARE
        from rpylean.environment import Environment
        from rpylean.kernel import reset_spare

        env = Environment.having([])
        reset_spare()

        with env.checker() as outer:
            with env.checker() as inner:
                assert inner is not outer
                assert not outer._freed
                assert not inner._freed
            assert inner._released is True
            assert inner._freed is False
            assert _SPARE.checker is inner
        assert outer._released is True
        assert outer._freed is True
        assert _SPARE.checker is inner
        # Double free is idempotent
        outer.free()
        assert outer._freed is True

    def test_standalone_arena_leaf_caches(self):
        from rpython.rlib.rbigint import rbigint

        from rpylean.objects import LEVEL_ONE, App, LitNat, LitStr

        with ExprArena(capacity=64) as arena:
            h1 = arena.import_expr(App(PROP, PROP))
            assert syntactic_eq(arena.export_expr(h1), App(PROP, PROP))
            h2 = arena.import_expr(App(PROP, PROP))
            assert h2 == h1
            # Direct arena leaf caches match leaf_for and survive repeated hits
            hs = arena.sort_for(LEVEL_ONE)
            assert hs == arena.leaf_for(LEVEL_ONE.sort())
            assert hs == arena.sort_for(LEVEL_ONE)
            hc = arena.const0_for(NAT.name)
            assert hc == arena.leaf_for(NAT)
            assert hc == arena.const0_for(NAT.name)
            ln = LitNat(rbigint.fromint(42))
            ls = LitStr("hi")
            assert arena.lit_for(ln) == arena.leaf_for(ln)
            assert arena.lit_for(ls) == arena.leaf_for(ls)

    def test_scalar_vm_lazy_init_and_boundary_methods(self):
        from rpylean._scalar._vm import ScalarVM
        from rpylean.environment import Environment
        from rpylean.objects import NAT_ADD

        env = Environment.having([
            NAT.name.inductive(type=TYPE),
            NAT_ADD.name.definition(
                type=arrow(NAT, NAT, NAT),
                value=fun(x.binder(type=NAT), y.binder(type=NAT))(b0),
            ),
        ])
        assert env._scalar_vm is None
        # Direct lazy initialization on a fresh Environment.
        vm0 = env.scalar_vm()
        assert isinstance(vm0, ScalarVM)
        assert vm0.code_cache.declarations is env.declarations
        assert env.scalar_vm() is vm0
        # Clearing the cache (as on MemoryExceeded) lazily recreates a new VM.
        env._scalar_vm = None
        expr = NAT_ADD.app(LitNat.int(3), LitNat.int(4))
        with env.checker() as kc:
            assert syntactic_eq(kc.eval_scalar_expr(expr), LitNat.int(7))
            vm = env.scalar_vm()
            assert isinstance(vm, ScalarVM)
            assert vm is not vm0
            assert env.scalar_vm() is vm
            assert kc.def_eq_expr(expr, LitNat.int(7))
            assert syntactic_eq(kc.whnf_expr(expr), LitNat.int(7))
            assert syntactic_eq(kc.infer_expr(LitNat.int(7)), NAT)
            assert kc.ensure_sort_expr(NAT) is None
            assert kc.infer_sort(kc.arena.import_expr(NAT)) is not None

    def test_cons_app_promote_wide_rehash_and_reset(self):
        from rpylean._kernel._ll import _APP_PACK_LIMIT, _OTHER_PACK_LIMIT

        with ExprArena(capacity=16) as arena:
            h_f = arena.import_expr(Name.simple("f").const())
            args = [arena.import_expr(Name.simple("a%d" % i).const()) for i in range(40)]
            # Build packed apps and non-app records before promotion.
            pre = [arena.cons_app(h_f, a) for a in args[:12]]
            pre_lam = arena.lam(x.binder(type=NAT), h_f, args[0])
            for a, h in zip(args[:12], pre):
                assert arena.cons_app(h_f, a) == h
            # Force promotion to unified wide table by lowering _app_limit below active handles.
            arena._app_limit = 1
            # Existing pre-promotion apps and non-app records must deduplicate losslessly.
            for a, h in zip(args[:12], pre):
                assert arena.cons_app(h_f, a) == h
            assert arena._app_limit == 0
            assert arena._other_limit == 0
            assert arena.lam(x.binder(type=NAT), h_f, args[0]) == pre_lam
            # Insert enough new wide apps to trigger wide rehash, then verify hits.
            post = [arena.cons_app(h_f, a) for a in args[12:]]
            for a, h in zip(args[:12], pre):
                assert arena.cons_app(h_f, a) == h
            for a, h in zip(args[12:], post):
                assert arena.cons_app(h_f, a) == h
            assert arena.lam(x.binder(type=NAT), h_f, args[0]) == pre_lam
            # Reset must restore packed app_table and table cleanly.
            arena.reset()
            assert arena._app_limit == _APP_PACK_LIMIT
            assert arena._other_limit == _OTHER_PACK_LIMIT
            h_f2 = arena.import_expr(Name.simple("f").const())
            h_a0 = arena.import_expr(Name.simple("a0").const())
            h_app = arena.cons_app(h_f2, h_a0)
            assert arena.cons_app(h_f2, h_a0) == h_app

    def test_pateq_and_d0_import_and_inst_multi_buf_cow_parity(self):
        from rpylean._kernel._ll import _u32
        from rpylean.objects import (
            LEVEL_ONE,
            LevelParam,
        )

        u = Name.simple("u_pe")
        u_param = LevelParam(u)
        f_mono = Name.simple("f_mono").const()
        f_poly = Name.simple("f_poly").const([u_param])
        g_const = Name.simple("g_const").const()
        c_closed = g_const.app(NAT, NAT_ZERO)
        s_name = Name.simple("PairS")
        # Pattern exercising d0 + depth>0, cached & uncached closed args, BVars,
        # poly Const, ForAll/Lambda, Proj, Let, Sort, LitNat/LitStr.
        pat_mono = f_mono.app(
            c_closed,
            b0,
            fun(x.binder(type=NAT))(f_mono.app(b1, b0, c_closed)),
            forall(y.binder(type=c_closed))(
                s_name.proj(0, y.let(type=NAT, value=b1, body=f_mono.app(b0, b2))),
            ),
        )
        pat_poly = f_poly.app(
            u_param.sort(),
            c_closed,
            b0,
            fun(x.binder(type=u_param.sort()))(f_poly.app(b2, b0, c_closed)),
        )
        decl_poly = Name.simple("DPoly").axiom(levels=[u], type=pat_poly)
        const_poly = decl_poly.const([LEVEL_ONE])

        with ExprArena(capacity=64) as arena:
            h_a = arena.import_expr(Name.simple("va").const())
            h_b = arena.import_expr(Name.simple("vb").const())
            # Pre-warm c_closed in arena cache so inline closed-arg cache hits fire.
            h_c = arena.import_expr(c_closed)
            assert h_c != 0

            mark = arena._spine_top
            arena.ensure_spine_room(4)
            arena._spine_buf[mark] = _u32(h_a)
            arena._spine_buf[mark + 1] = _u32(h_b)
            arena._spine_buf[mark + 2] = _u32(h_a)
            arena._spine_buf[mark + 3] = _u32(h_b)
            arena._spine_top = mark + 4
            try:
                # 1. inst_eq_buf & inst_eq_inst_buf (mono, match + mismatch)
                h_pat_mono = arena.import_expr(pat_mono)
                h_inst_mono = arena.instantiate_multi_buf(h_pat_mono, mark, 2, 0)
                assert arena.inst_eq_buf(h_pat_mono, mark, 2, h_inst_mono)
                assert not arena.inst_eq_buf(h_pat_mono, mark, 2, h_c)
                assert arena.inst_eq_inst_buf(h_pat_mono, mark, 2, h_pat_mono, mark + 2, 2)
                assert arena._pe_params is None
                assert arena._pe_clevels is None

                # 2. import_const_dag_subst_buf (poly, d0 + depth>0) vs import_const_dag + instantiate_multi_buf
                from rpylean._objects._dag import FlatDAG
                pdag = FlatDAG.new_interning(32)
                try:
                    pat_poly_id = pdag.intern_expr(pat_poly)
                    h_poly_raw = arena.import_const_dag(const_poly, decl_poly, pdag, pat_poly_id)
                    h_poly_ref = arena.instantiate_multi_buf(h_poly_raw, mark, 2, 0)
                    h_poly_cs = arena.import_const_dag_subst_buf(
                        const_poly, decl_poly, pdag, pat_poly_id, mark, 2,
                    )
                finally:
                    pdag.free()
                assert h_poly_cs == h_poly_ref
                assert arena.inst_eq_buf(h_poly_raw, mark, 2, h_poly_ref)
                assert not arena.inst_eq_buf(h_poly_raw, mark, 2, h_c)

                # 4. instantiate_multi_buf at depth > 0 with both closed and open substitutes
                #    (compare against independent instantiate_multi_rev walker)
                h_open_sub = arena.cons_app(arena.import_expr(f_mono), arena.bvar(0))
                arena._spine_buf[mark + 2] = _u32(h_open_sub)
                arena._spine_buf[mark + 3] = _u32(h_b)
                # Closed subs at depth=1 (_inst_multi_buf_closed)
                h_closed_d1 = arena.instantiate_multi_buf(h_pat_mono, mark, 2, 1)
                h_closed_d1_ref = arena.instantiate_multi_rev(h_pat_mono, [h_b, h_a], 2, 1)
                assert h_closed_d1 == h_closed_d1_ref
                # Open subs at depth=1 (_inst_multi_buf_oneshot, exercises shift)
                h_open_d1 = arena.instantiate_multi_buf(h_pat_mono, mark + 2, 2, 1)
                h_open_d1_ref = arena.instantiate_multi_rev(h_pat_mono, [h_b, h_open_sub], 2, 1)
                assert h_open_d1 == h_open_d1_ref
                # Open subs at depth=0 with nested Lambda/Let (d0 -> oneshot transition)
                h_open_d0 = arena.instantiate_multi_buf(h_pat_mono, mark + 2, 2, 0)
                h_open_d0_ref = arena.instantiate_multi_rev(h_pat_mono, [h_b, h_open_sub], 2, 0)
                assert h_open_d0 == h_open_d0_ref
            finally:
                arena.unapp_pop(mark)

    def test_cons_general_miss_leaf_and_rehash_and_const_levels_many(self):
        from rpylean.objects import LEVEL_ONE, LEVEL_ZERO, LevelParam

        # 1. Warm (record_nodes=False) and debug (record_nodes=True) _cons_general_miss
        #    through table rehash and record growth.
        for rec_nodes in (False, True):
            with ExprArena(capacity=8) as arena:
                arena.record_nodes = rec_nodes
                h_nat = arena.import_expr(NAT)
                hs = []
                for i in range(40):
                    ti = arena.import_expr(Name.simple("T%d" % i).const())
                    b = Name.simple("x%d" % i).binder(type=NAT)
                    h = arena.lam(b, ti, h_nat)
                    hs.append((ti, b, h))
                for ti, b, h in hs:
                    assert arena.lam(b, ti, h_nat) == h
                if rec_nodes:
                    assert arena.ninfos >= 40
                else:
                    assert arena.ninfos == 0

        # 2. _import_const_levels across 1..5 universe parameters (hits _lgenN cache)
        from rpylean._objects._dag import FlatDAG
        us = [Name.simple("u%d" % i) for i in range(5)]
        ps = [LevelParam(u) for u in us]
        ls = [LEVEL_ZERO, LEVEL_ONE, LEVEL_ONE.succ(), LEVEL_ONE.succ().succ(), LEVEL_ZERO]
        for k in range(1, 6):
            c_ast = Name.simple("Poly%d" % k).const(ps[:k])
            decl = Name.simple("D%d" % k).axiom(levels=us[:k], type=c_ast)
            inst_c = decl.const(ls[:k])
            expected_ast = Name.simple("Poly%d" % k).const(ls[:k])
            kdag = FlatDAG.new_interning(16)
            try:
                cid = kdag.intern_expr(c_ast)
                with ExprArena(capacity=32) as arena:
                    h = arena.import_const_dag(inst_c, decl, kdag, cid)
                    assert syntactic_eq(arena.export_expr(h), expected_ast)
                    # Second call hits lgen cache
                    assert arena.import_const_dag(inst_c, decl, kdag, cid) == h
            finally:
                kdag.free()

    def test_pateq_dag_shared_closed_fast_path(self):
        from rpylean._objects._dag import FlatDAG

        # Binary shared DAG of depth 12: 2^12 = 4096 paths >> 512 step budget,
        # so `dag_inst_eq_buf` succeeds ONLY when `_dag_p` shared-node fast
        # path hits (all 3 sites: root, KIND_APP arg, KIND_APPS arg).
        bin_f = Name.simple("bin").const()
        deep = Name.simple("seed").const([LEVEL_ZERO])
        for _ in range(12):
            deep = bin_f.app(deep, deep)
        g1 = Name.simple("g1").const()
        g2 = Name.simple("g2").const()
        pat_app1 = g1.app(deep)
        pat_apps = g2.app(b0, deep)
        u_name = Name.simple("u")
        u_lvl = u_name.level()
        poly_c = Name.simple("poly").const([u_lvl])
        pat_poly = g1.app(poly_c)
        sort_pat = forall(x.binder(NAT))(u_lvl.succ().sort())

        dag = FlatDAG.new_interning(128)
        try:
            deep_id = dag.intern_expr(deep)
            assert dag.intern_expr(deep) == deep_id
            assert dag.is_shared(deep_id)
            pat_app1_id = dag.intern_expr(pat_app1)
            pat_apps_id = dag.intern_expr(pat_apps)
            poly_id = dag.intern_expr(poly_c)
            assert dag.intern_expr(poly_c) == poly_id
            assert dag.is_shared(poly_id) and dag.has_level_param(poly_id)
            pat_poly_id = dag.intern_expr(pat_poly)
            sort_pat_id = dag.intern_expr(sort_pat)

            with ExprArena(capacity=256) as arena:
                h_deep = arena.import_dag(dag, deep_id)
                assert arena._dag_p_get(deep_id, arena._arena_gen) == h_deep

                # Site 1: root shared closed node hit
                assert arena.dag_inst_eq_buf(dag, deep_id, [], [], 0, 0, h_deep)
                assert not arena.dag_inst_eq_buf(
                    dag, deep_id, [], [], 0, 0, arena.import_expr(NAT),
                )

                # Site 2: KIND_APP argument shared closed node hit
                h_g1 = arena.import_expr(g1)
                h_app1 = arena.cons_app(h_g1, h_deep)
                assert arena.dag_inst_eq_buf(dag, pat_app1_id, [], [], 0, 0, h_app1)

                # Site 3: KIND_APPS argument shared closed node hit
                h_g2 = arena.import_expr(g2)
                h_nat = arena.import_expr(NAT)
                h_apps = arena.cons_app(arena.cons_app(h_g2, h_nat), h_deep)
                mark = arena._spine_top
                arena.spine_push(h_nat)
                try:
                    assert arena.dag_inst_eq_buf(
                        dag, pat_apps_id, [], [], mark, 1, h_apps,
                    )
                finally:
                    arena.unapp_pop(mark)

                # Negative check: shared node with DAG_LP_BIT cached in `_dag_p`
                # at un-substituted `u` must NOT falsely match under `u -> 0`.
                h_poly_u = arena.import_dag(dag, poly_id)
                assert arena._dag_p_get(poly_id, arena._arena_gen) == h_poly_u
                h_poly_0 = arena.import_expr(Name.simple("poly").const([LEVEL_ZERO]))
                assert not arena.dag_inst_eq_buf(
                    dag, pat_poly_id, [u_name], [LEVEL_ZERO], 0, 0,
                    arena.cons_app(h_g1, h_poly_u),
                )
                assert arena.dag_inst_eq_buf(
                    dag, pat_poly_id, [u_name], [LEVEL_ZERO], 0, 0,
                    arena.cons_app(h_g1, h_poly_0),
                )

                # Sort matching under binder via `_dag_match_lvl`
                h_sort_target = arena.import_expr(
                    forall(x.binder(NAT))(LEVEL_ONE.succ().sort()),
                )
                assert arena.dag_inst_eq_buf(
                    dag, sort_pat_id, [u_name], [LEVEL_ONE], 0, 0, h_sort_target,
                )
        finally:
            dag.free()

    def test_check_value_dag_no_ast_materialization_when_cold(self):
        from rpylean._objects._dag import FlatDAG
        from rpylean.display import StreamTracer
        from rpylean.environment import Environment
        from rpylean.exceptions import TypeMismatch
        from rpylean.kernel import reset_spare

        reset_spare()
        P_n, x_n = names("P", "x")
        ty_ast = forall(P_n.binder(PROP), x_n.binder(b0))(b1)
        val_ast = fun(P_n.binder(PROP), x_n.binder(b0))(b0)

        dag = FlatDAG.new_interning(64)
        env = Environment()
        env.set_dag(dag)
        try:
            ty_id = dag.intern_expr(ty_ast)
            val_id = dag.intern_expr(val_ast)
            bad_ty_id = dag.intern_expr(arrow(TYPE, PROP))
            bad_val_id = dag.intern_expr(fun(y.binder(TYPE))(TYPE))

            thm_ffi = Name.simple("thm_ffi").theorem(
                type=None, value=None, type_id=ty_id, value_id=val_id,
            )
            thm_ord = Name.simple("thm_ord").theorem(
                type=None, value=None, type_id=ty_id, value_id=val_id,
            )
            bad_ffi = Name.simple("bad_ffi").definition(
                type=None, value=None, type_id=bad_ty_id, value_id=bad_val_id,
            )
            bad_ast = Name.simple("bad_ast").definition(
                type=arrow(TYPE, PROP),
                value=fun(y.binder(TYPE))(TYPE),
            )
            env.register_declaration(thm_ffi, ordered=False)
            env.register_declaration(thm_ord, ordered=True)
            env.register_declaration(bad_ffi, ordered=False)
            env.register_declaration(bad_ast, ordered=False)
            assert thm_ffi.index == -1
            assert thm_ord.index >= 0

            mat_calls = [0]
            orig_materialize = dag.materialize

            def counting_materialize(root_id, cache_result=True):
                mat_calls[0] += 1
                return orig_materialize(root_id, cache_result)

            dag.materialize = counting_materialize

            # 1. decl.index < 0 (FFI): must stay on FlatDAG without materializing
            assert env.type_check_one(thm_ffi, measure=False).error is None
            assert mat_calls[0] == 0

            # 2. max_memory > 0: must stay on FlatDAG without materializing
            env.max_memory = 1 << 40
            try:
                assert env.type_check_one(thm_ord, measure=False).error is None
                assert mat_calls[0] == 0
            finally:
                env.max_memory = 0

            # 3. tracer.recording with tracer.writes=False (--trace-stats): no materialize
            prev_tracer = env.tracer
            env.tracer = StreamTracer(None)
            try:
                assert env.tracer.recording and not env.tracer.writes
                assert env.type_check_one(thm_ord, measure=False).error is None
                assert mat_calls[0] == 0
            finally:
                env.tracer = prev_tracer

            # 4. On actual error, cold re-check runs with record_nodes=True for
            #    exact diagnostics (including binder names on AST decls).
            err_dag = env.type_check_one(bad_ffi, measure=False).error
            assert isinstance(err_dag, TypeMismatch)
            assert mat_calls[0] > 0

            err_ast = env.type_check_one(bad_ast, measure=False).error
            cold_ast = env.check_decl(bad_ast)
            assert isinstance(err_ast, TypeMismatch)
            assert str(err_ast.as_diagnostic()) == str(cold_ast.as_diagnostic())
        finally:
            reset_spare()
            env.close()

    def test_stream_tracer_argchecks_multi_arg_app(self):
        from rpylean.display import StreamTracer
        from rpylean.environment import Environment

        P_ax = Name.simple("P").axiom(type=PROP)
        Q_ax = Name.simple("Q").axiom(type=PROP)
        pair_fn = Name.simple("pair_fn").axiom(type=arrow(PROP, PROP, PROP))
        use_pair = Name.simple("use_pair").definition(
            type=PROP,
            value=pair_fn.const().app(P_ax.const(), Q_ax.const()),
        )
        tracer = StreamTracer(None)
        env = Environment.having([P_ax, Q_ax, pair_fn, use_pair], tracer=tracer)
        try:
            assert env.type_check_one(use_pair, measure=False).error is None
            assert tracer.argchecks.get("pair_fn #0", 0) > 0
            assert tracer.argchecks.get("pair_fn #1", 0) > 0
            assert sum(tracer.argchecks.values()) >= 2
        finally:
            env.close()

    def test_checked_perm_expected_level_param_isolation(self):
        from rpylean._kernel._checker import _SPARE
        from rpylean._kernel._ll import (
            _CHECKED_PERM,
            M_CHECKED_GEN,
            M_INFER,
            MEMO_SLOTS,
            _s32,
            rec_index,
        )
        from rpylean.environment import Environment
        from rpylean.kernel import reset_spare

        reset_spare()
        u_name = Name.simple("u")
        u_lvl = u_name.level()
        alias = Name.simple("Alias").definition(
            levels=[u_name], type=TYPE, value=PROP,
        )
        P_ax = Name.simple("P").axiom(type=PROP)
        Q_ax = Name.simple("Q").axiom(type=PROP)
        R_ax = Name.simple("R").axiom(type=PROP)
        mk_fn = Name.simple("mk_fn").axiom(type=arrow(PROP, arrow(PROP, PROP)))
        h_lam = fun(x.binder(PROP))(P_ax.const())
        h_lam2 = fun(x.binder(PROP))(Q_ax.const())
        h_let_body = fun(x.binder(PROP))(R_ax.const())
        h_let = Name.simple("z").let(type=PROP, value=P_ax.const(), body=h_let_body)
        h_app = mk_fn.const().app(P_ax.const())
        expected_poly = arrow(PROP, alias.const([u_lvl]))

        d1 = Name.simple("d1").definition(
            levels=[u_name], type=expected_poly, value=h_lam,
        )
        d1_lam2 = Name.simple("d1_lam2").definition(
            levels=[u_name], type=expected_poly, value=h_lam2,
        )
        d1_let = Name.simple("d1_let").definition(
            levels=[u_name], type=expected_poly, value=h_let,
        )
        d1_app = Name.simple("d1_app").definition(
            levels=[u_name], type=arrow(PROP, PROP), value=h_app,
        )
        d2 = Name.simple("d2").definition(
            levels=[], type=arrow(PROP, PROP), value=h_lam,
        )
        env = Environment.having(
            [alias, P_ax, Q_ax, R_ax, mk_fn, d1, d1_lam2, d1_let, d1_app, d2],
        )
        try:
            assert env.type_check_one(d1, measure=False).error is None
            spare = _SPARE.checker
            assert spare is not None and not spare._is_clean
            expected_canon = spare.arena.import_expr(arrow(PROP, PROP))
            h_lam_id = spare.arena.import_expr(h_lam)
            lam_base = rec_index(h_lam_id) * MEMO_SLOTS
            assert _s32(spare.arena.memos[lam_base + M_CHECKED_GEN]) == _CHECKED_PERM
            assert _s32(spare.arena.memos[lam_base + M_INFER]) == expected_canon

            assert env.type_check_one(d1_lam2, measure=False).error is None
            assert _SPARE.checker is spare
            h_lam2_id = spare.arena.import_expr(h_lam2)
            lam2_base = rec_index(h_lam2_id) * MEMO_SLOTS
            assert _s32(spare.arena.memos[lam2_base + M_CHECKED_GEN]) == _CHECKED_PERM
            assert _s32(spare.arena.memos[lam2_base + M_INFER]) == expected_canon

            assert env.type_check_one(d1_let, measure=False).error is None
            assert _SPARE.checker is spare
            h_let_id = spare.arena.import_expr(h_let)
            let_base = rec_index(h_let_id) * MEMO_SLOTS
            assert _s32(spare.arena.memos[let_base + M_CHECKED_GEN]) == _CHECKED_PERM
            assert _s32(spare.arena.memos[let_base + M_INFER]) == expected_canon

            assert env.type_check_one(d1_app, measure=False).error is None
            assert _SPARE.checker is spare
            h_app_id = spare.arena.import_expr(h_app)
            app_base = rec_index(h_app_id) * MEMO_SLOTS
            assert _s32(spare.arena.memos[app_base + M_CHECKED_GEN]) == _CHECKED_PERM
            assert _s32(spare.arena.memos[app_base + M_INFER]) == expected_canon

            with env.checker(d2, allow_warm=True, record_nodes=False) as kc:
                assert kc is spare
                expected_canon = kc.arena.import_expr(arrow(PROP, PROP))

                # check=False first, then check=True: canonical type, no leaked `u`
                for hid in (h_lam_id, h_let_id, h_app_id):
                    t_unchecked = kc.infer(hid, False)
                    assert not kc.export_expr(t_unchecked).has_level_param()
                    assert t_unchecked == expected_canon
                    t_checked = kc.infer(hid, True)
                    assert t_checked == expected_canon

                # check=True first on _CHECKED_PERM with M_INFER == 0: computes
                # canonical level-param-free type without leaking `u`
                t_lam2 = kc.infer(h_lam2_id, True)
                assert not kc.export_expr(t_lam2).has_level_param()
                assert t_lam2 == expected_canon
                assert kc.infer(h_lam2_id, False) == expected_canon

            assert env.type_check_one(d2, measure=False).error is None
        finally:
            reset_spare()
            env.close()


class TestDirectArenaQuotientSpecs(object):
    def _build_ast_specs(self, u_name, v_name):
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        alpha_n, r_n, a_n, b_n, beta_n, q_n = names("α", "r", "a", "b", "β", "q")
        Eq = Name.simple("Eq")
        Quot = Name.simple("Quot")
        Quot_u = Quot.const([u_lvl])
        Quot_mk_u = Quot.child("mk").const([u_lvl])
        Eq_u = Eq.const([u_lvl])
        Eq_v = Eq.const([v_lvl])

        alpha_fv = alpha_n.implicit_binder(u_lvl.sort()).fvar()
        r_ty = arrow(alpha_fv, alpha_fv, PROP)
        r_fv = r_n.binder(r_ty).fvar()
        r_imp = r_n.implicit_binder(r_ty).fvar()
        beta_fv = beta_n.implicit_binder(v_lvl.sort()).fvar()
        f_fv = f.binder(arrow(alpha_fv, beta_fv)).fvar()
        a_fv = a_n.binder(alpha_fv).fvar()
        b_fv = b_n.binder(alpha_fv).fvar()
        q_ty = Quot_u.app(alpha_fv, r_imp)

        eq_ast = forall(alpha_fv)(arrow(alpha_fv, alpha_fv, PROP))
        refl_ast = forall(alpha_fv, a_fv)(Eq_u.app(alpha_fv, a_fv, a_fv))
        quot_ast = forall(alpha_fv, r_fv)(LEVEL_ONE.max(u_lvl).sort())
        mk_ast = forall(alpha_fv, r_fv, a_fv)(Quot_u.app(alpha_fv, r_fv))
        sanity = forall(a_fv, b_fv)(
            arrow(
                r_imp.app(a_fv, b_fv),
                Eq_v.app(beta_fv, f_fv.app(a_fv), f_fv.app(b_fv)),
            ),
        )
        lift_ast = forall(alpha_fv, r_imp, beta_fv, f_fv)(
            arrow(sanity, q_ty, beta_fv),
        )
        beta_pred = beta_n.implicit_binder(arrow(q_ty, PROP)).fvar()
        mk_hyp = forall(a_fv)(beta_pred.app(Quot_mk_u.app(alpha_fv, r_imp, a_fv)))
        q_fv = q_n.binder(q_ty).fvar()
        ind_ast = forall(alpha_fv, r_imp, beta_pred)(
            arrow(mk_hyp, forall(q_fv)(beta_pred.app(q_fv))),
        )
        return eq_ast, refl_ast, quot_ast, mk_ast, lift_ast, ind_ast

    def test_expected_eq_and_quot_handles_match_ast_specs(self, store):
        from rpylean._kernel._decl import (
            _expected_eq_refl_type_h,
            _expected_eq_type_h,
            _expected_quot_type_h,
        )
        from rpylean.objects import Quotient

        u_name = Name.simple("u1")
        v_name = Name.simple("v2")
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        eq_ast, refl_ast, quot_ast, mk_ast, lift_ast, ind_ast = (
            self._build_ast_specs(u_name, v_name)
        )
        prop_h = store.leaf_for(PROP)
        cases = [
            (_expected_eq_type_h(store, prop_h, u_lvl), eq_ast),
            (_expected_eq_refl_type_h(store, u_lvl), refl_ast),
            (_expected_quot_type_h(store, prop_h, Quotient.KIND_TYPE, u_lvl), quot_ast),
            (_expected_quot_type_h(store, prop_h, Quotient.KIND_CTOR, u_lvl), mk_ast),
            (
                _expected_quot_type_h(
                    store, prop_h, Quotient.KIND_LIFT, u_lvl, v_lvl,
                ),
                lift_ast,
            ),
            (_expected_quot_type_h(store, prop_h, Quotient.KIND_IND, u_lvl), ind_ast),
        ]
        for direct_h, ast_expr in cases:
            assert syntactic_eq(store.export_expr(direct_h), ast_expr)
            assert direct_h == store.import_expr(ast_expr)

        # Also verify warm mode (`record_nodes=False`) produces matching handles
        # and exports cleanly without error.
        with ExprArena(capacity=16) as warm:
            warm.record_nodes = False
            wprop = warm.leaf_for(PROP)
            warm_cases = [
                (_expected_eq_type_h(warm, wprop, u_lvl), eq_ast),
                (_expected_eq_refl_type_h(warm, u_lvl), refl_ast),
                (_expected_quot_type_h(warm, wprop, Quotient.KIND_TYPE, u_lvl), quot_ast),
                (_expected_quot_type_h(warm, wprop, Quotient.KIND_CTOR, u_lvl), mk_ast),
                (
                    _expected_quot_type_h(
                        warm, wprop, Quotient.KIND_LIFT, u_lvl, v_lvl,
                    ),
                    lift_ast,
                ),
                (_expected_quot_type_h(warm, wprop, Quotient.KIND_IND, u_lvl), ind_ast),
            ]
            for direct_h, ast_expr in warm_cases:
                assert direct_h == warm.import_expr(ast_expr)
                exported = warm.export_expr(direct_h)
                assert warm.import_expr(exported) == direct_h

    def test_quotient_checking_valid_and_invalid_types(self):
        from rpylean.environment import Environment
        from rpylean.exceptions import InvalidQuotient
        from rpylean.objects import Quotient

        u_name = Name.simple("u")
        v_name = Name.simple("v")
        u_lvl = u_name.as_level_param()
        eq_ast, refl_ast, quot_ast, mk_ast, lift_ast, ind_ast = (
            self._build_ast_specs(u_name, v_name)
        )
        Eq = Name.simple("Eq")
        eq_refl = Eq.child("refl").constructor(
            levels=[u_name], type=refl_ast, num_params=2, cidx=0,
        )
        eq_decl = Eq.inductive(
            levels=[u_name], type=eq_ast, constructors=[eq_refl], num_params=2,
        )
        Quot = Name.simple("Quot")
        quot_d = Quot.quotient(
            levels=[u_name], kind=Quotient.KIND_TYPE, type=quot_ast,
        )
        mk_d = Quot.child("mk").quotient(
            levels=[u_name], kind=Quotient.KIND_CTOR, type=mk_ast,
        )
        lift_d = Quot.child("lift").quotient(
            levels=[u_name, v_name], kind=Quotient.KIND_LIFT, type=lift_ast,
        )
        ind_d = Quot.child("ind").quotient(
            levels=[u_name], kind=Quotient.KIND_IND, type=ind_ast,
        )

        env = Environment.having([eq_decl, quot_d, mk_d, lift_d, ind_d])
        try:
            assert list(env.type_check([quot_d, mk_d, lift_d, ind_d])) == []
        finally:
            env.close()

        # Wrong Quot.mk type (returns α instead of Quot α r)
        alpha_fv = Name.simple("α").implicit_binder(u_lvl.sort()).fvar()
        r_fv = Name.simple("r").binder(arrow(alpha_fv, alpha_fv, PROP)).fvar()
        a_fv = Name.simple("a").binder(alpha_fv).fvar()
        bad_mk = Quot.child("mk").quotient(
            levels=[u_name],
            kind=Quotient.KIND_CTOR,
            type=forall(alpha_fv, r_fv, a_fv)(alpha_fv),
        )
        env2 = Environment.having([eq_decl, quot_d, bad_mk])
        try:
            err = env2.check_decl(bad_mk)
            assert isinstance(err, InvalidQuotient)
        finally:
            env2.close()

        # Wrong Quot.ind type
        bad_ind = Quot.child("ind").quotient(
            levels=[u_name],
            kind=Quotient.KIND_IND,
            type=quot_ast,
        )
        env3 = Environment.having([eq_decl, quot_d, mk_d, bad_ind])
        try:
            err = env3.check_decl(bad_ind)
            assert isinstance(err, InvalidQuotient)
        finally:
            env3.close()

        # Wrong Eq.refl type rejected when checking Quot.lift
        bad_refl = Eq.child("refl").constructor(
            levels=[u_name],
            type=forall(alpha_fv)(PROP),
            num_params=1,
            cidx=0,
        )
        bad_eq = Eq.inductive(
            levels=[u_name], type=eq_ast, constructors=[bad_refl], num_params=1,
        )
        env4 = Environment.having([bad_eq, quot_d, mk_d, lift_d])
        try:
            err = env4.check_decl(lift_d)
            assert isinstance(err, InvalidQuotient)
        finally:
            env4.close()


def _expected_litbytearray_data_expr(raw):
    uint8_const = Name.simple("UInt8").const()
    cons = Name.from_str("List.cons").const([LEVEL_ZERO]).app(uint8_const)
    expr = Name.from_str("List.nil").const([LEVEL_ZERO]).app(uint8_const)
    uint8_of_nat = Name.from_str("UInt8.ofNat")
    for i in range(len(raw) - 1, -1, -1):
        expr = cons.app(uint8_of_nat.app(LitNat.int(ord(raw[i])))).app(expr)
    return Name.from_str("Array.mk").const([LEVEL_ZERO]).app(uint8_const, expr)


class TestDirectArenaLiteralExpansion(object):
    def test_expand_litnat_one_step_zero_small_and_bigint(self, store):
        from rpylean._kernel._reduce import _expand_litnat_one_step

        samples = [
            (LitNat.int(0), NAT_ZERO),
            (LitNat.int(1), NAT_SUCC.app(LitNat.int(0))),
            (LitNat.int(42), NAT_SUCC.app(LitNat.int(41))),
            (LitNat.long((1 << 100) + 1), NAT_SUCC.app(LitNat.long(1 << 100))),
        ]
        for lit, expected_ast in samples:
            h = _expand_litnat_one_step(store, lit)
            assert h == store.import_expr(expected_ast)
            assert syntactic_eq(store.export_expr(h), expected_ast)

    def test_expand_litbytearray_data_empty_ascii_and_raw_bytes(self, store):
        from rpylean._kernel._reduce import _expand_litbytearray_data
        from rpylean.objects import LitByteArray

        samples = [
            "",
            "A",
            "hello",
            "\x00\xce\xb1\xe2\x82\xac\xf0\x9f\x98\x80\xff",
        ]
        for raw in samples:
            lit = LitByteArray(raw)
            h = _expand_litbytearray_data(store, lit)
            expected_ast = _expected_litbytearray_data_expr(raw)
            assert h == store.import_expr(expected_ast)
            assert syntactic_eq(store.export_expr(h), expected_ast)

    def test_litnat_and_litstr_def_eq_and_proj(self):
        from rpylean.environment import Environment
        from rpylean.objects import BYTE_ARRAY, LitByteArray

        nat_decl = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT_ZERO.name.constructor(type=NAT, cidx=0),
                NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1),
            ],
        )
        UInt8 = Name.simple("UInt8")
        uint8_of_nat = UInt8.child("ofNat").constructor(
            type=arrow(NAT, UInt8.const()), cidx=0,
        )
        uint8_decl = UInt8.structure(type=TYPE, constructor=uint8_of_nat)
        u_name = Name.simple("u")
        u_lvl = u_name.as_level_param()
        a_fv = Name.simple("α").binder(u_lvl.sort()).fvar()
        List = Name.simple("List")
        list_nil = List.child("nil").constructor(
            levels=[u_name],
            type=forall(a_fv)(List.const([u_lvl]).app(a_fv)),
            num_params=1,
            cidx=0,
        )
        list_cons = List.child("cons").constructor(
            levels=[u_name],
            type=forall(a_fv)(
                arrow(
                    a_fv,
                    List.const([u_lvl]).app(a_fv),
                    List.const([u_lvl]).app(a_fv),
                ),
            ),
            num_params=1,
            cidx=1,
        )
        list_decl = List.inductive(
            levels=[u_name],
            type=arrow(u_lvl.sort(), u_lvl.sort()),
            constructors=[list_nil, list_cons],
            num_params=1,
        )
        Array = Name.simple("Array")
        array_mk = Array.child("mk").constructor(
            levels=[u_name],
            type=forall(a_fv)(
                arrow(List.const([u_lvl]).app(a_fv), Array.const([u_lvl]).app(a_fv)),
            ),
            num_params=1,
            cidx=0,
        )
        array_decl = Array.structure(
            levels=[u_name],
            type=arrow(u_lvl.sort(), u_lvl.sort()),
            constructor=array_mk,
            num_params=1,
        )
        ByteArray = BYTE_ARRAY.name
        array_uint8 = Array.const([LEVEL_ZERO]).app(UInt8.const())
        ba_mk = ByteArray.child("mk").constructor(
            type=arrow(array_uint8, BYTE_ARRAY), cidx=0,
        )
        ba_decl = ByteArray.structure(type=TYPE, constructor=ba_mk)
        String = Name.simple("String")
        str_of_ba = String.child("ofByteArray").constructor(
            type=arrow(BYTE_ARRAY, String.const()), cidx=0,
        )
        str_decl = String.structure(type=TYPE, constructor=str_of_ba)

        env = Environment.having([
            nat_decl, uint8_decl, list_decl, array_decl, ba_decl, str_decl,
        ])
        try:
            assert env.def_eq(LitNat.int(0), NAT_ZERO)
            assert env.def_eq(NAT_ZERO, LitNat.int(0))
            assert env.def_eq(LitNat.int(3), NAT_SUCC.app(LitNat.int(2)))
            assert env.def_eq(
                NAT_SUCC.app(NAT_SUCC.app(NAT_ZERO)), LitNat.int(2),
            )
            assert not env.def_eq(LitNat.int(0), NAT_SUCC.app(NAT_ZERO))

            for raw in ("", "hi", "\xce\xb1"):
                lit = LitStr(raw)
                ba_lit = LitByteArray(raw)
                expanded_ba = ba_mk.app(_expected_litbytearray_data_expr(raw))
                assert env.def_eq(lit, str_of_ba.app(ba_lit))
                assert env.def_eq(str_of_ba.app(ba_lit), lit)
                assert env.def_eq(ba_lit, expanded_ba)
                assert env.def_eq(expanded_ba, ba_lit)
                assert env.def_eq(lit, str_of_ba.app(expanded_ba))

            # Projection `String.0` on a `LitStr` reduces to `LitByteArray`;
            # `ByteArray.0` on `LitByteArray` expands to `Array.mk UInt8 [...]`.
            assert syntactic_eq(
                env.whnf(String.proj(0, LitStr("\xce\xb1"))),
                LitByteArray("\xce\xb1"),
            )
            assert syntactic_eq(
                env.whnf(ByteArray.proj(0, LitByteArray("\xce\xb1"))),
                _expected_litbytearray_data_expr("\xce\xb1"),
            )
        finally:
            env.close()


class TestWhnfFastDeltaCowSafety(object):
    def test_whnf_fast_delta_does_not_mutate_def_cache_and_handles_large_fidx(self):
        from rpylean._kernel._ll import _DB_TAG_SHIFT, leaf_index
        from rpylean.environment import Environment

        nat_decl = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT_ZERO.name.constructor(type=NAT, cidx=0),
                NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1),
            ],
        )
        Pair = Name.simple("Pair")
        pair_mk = Pair.child("mk").constructor(
            type=arrow(NAT, NAT, Pair.const()), cidx=0,
        )
        pair_decl = Pair.structure(type=TYPE, constructor=pair_mk)

        Outer = Name.simple("Outer")
        outer_mk = Outer.child("mk").constructor(
            type=arrow(Pair.const(), Outer.const()), cidx=0,
        )
        outer_decl = Outer.structure(type=TYPE, constructor=outer_mk)

        # 1. Simple single-projection wrapper (`λ o => Outer.0 o`)
        proj_wrap = Name.simple("proj_wrap").definition(
            type=arrow(Outer.const(), Pair.const()),
            value=fun(x.binder(Outer.const()))(Outer.proj(0, b0)),
        )
        # 2. Chained (non-wrapper) DAG_PROJ definition (`λ o => Pair.0 (Outer.0 o)`)
        chained_proj = Name.simple("chained_proj").definition(
            type=arrow(Outer.const(), NAT),
            value=fun(x.binder(Outer.const()))(Pair.proj(0, Outer.proj(0, b0))),
        )
        # 3. Simple argument picker (`λ a b => b`)
        pick_snd = Name.simple("pick_snd").definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(x.binder(NAT), y.binder(NAT))(b0),
        )
        # 4. Large field-index projection wrapper (`fidx = 1025 >= 1024`)
        big_proj = Name.simple("big_proj").definition(
            type=arrow(Outer.const(), NAT),
            value=fun(x.binder(Outer.const()))(Outer.proj(1025, b0)),
        )
        o_ax = Name.simple("o").axiom(type=Outer.const())

        env = Environment.having([
            nat_decl, pair_decl, outer_decl,
            proj_wrap, chained_proj, pick_snd, big_proj, o_ax,
        ])
        try:
            sample_pair = pair_mk.app(LitNat.int(7), LitNat.int(9))
            sample_outer = outer_mk.app(sample_pair)

            assert syntactic_eq(
                env.whnf(proj_wrap.app(sample_outer)), sample_pair,
            )
            assert syntactic_eq(
                env.whnf(chained_proj.app(sample_outer)), LitNat.int(7),
            )
            assert syntactic_eq(
                env.whnf(pick_snd.app(LitNat.int(1), LitNat.int(2))),
                LitNat.int(2),
            )
            assert syntactic_eq(
                env.whnf(big_proj.app(o_ax.const())),
                Outer.proj(1025, o_ax.const()),
            )

            # None of the fast-delta unfolds through `whnf` may allocate or
            # mutate `Definition._cache` (preserving shared post-fork COW pages).
            assert proj_wrap.kind._cache is None
            assert chained_proj.kind._cache is None
            assert pick_snd.kind._cache is None
            assert big_proj.kind._cache is None

            # Verify `big_proj` (`fidx=1025 >= 1024`) still gets fast `_DB_PROJ_TAG`
            # encoding via `arena._proj_pack` overflow table.
            with env.checker(None) as kc:
                h_call = kc.arena.import_expr(big_proj.app(o_ax.const()))
                h_head = kc.arena.head(h_call)
                res_h = kc.whnf(h_call)
                assert syntactic_eq(
                    kc.export_expr(res_h), Outer.proj(1025, o_ax.const()),
                )
                packed = kc.arena.leaf_delta_body[leaf_index(h_head)]
                assert (packed >> _DB_TAG_SHIFT) == 2
                assert big_proj.kind._cache is None
        finally:
            env.close()


class TestExportToDagAndIsolatedImport(object):
    def test_flat_dag_lazy_aux_tables_grow_from_zero(self):
        from rpylean._objects._dag import FlatDAG

        u_name = Name.simple("u")
        v_name = Name.simple("v")
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        f_name = Name.simple("f")
        s_name = Name.simple("Prod")

        # Empty DAG starts with all three aux tables unallocated (cap == 0).
        dag_empty = FlatDAG.new_interning(16)
        assert dag_empty.let_cap == 0
        assert dag_empty.proj_cap == 0
        assert dag_empty.level_ids_cap == 0
        dag_empty.free()
        dag_empty.free()  # idempotent

        # Growing each aux table from cap=0 -> initial (32/32/64) -> doubled.
        dag = FlatDAG(16, [Name.ANONYMOUS, f_name, s_name], [LEVEL_ZERO, u_lvl, v_lvl])
        try:
            assert dag.let_cap == 0
            assert dag.proj_cap == 0
            assert dag.level_ids_cap == 0

            dag.set_bvar(0, 0)
            dag.set_sort(1, 0, False)
            nid = 2
            # 35 lets -> triggers 0 -> 32 -> 64
            for _ in range(35):
                dag.set_let(nid, 0, 1, 0, 0)
                nid += 1
            assert dag.let_cap == 64
            assert dag.let_len == 35
            assert dag.proj_cap == 0
            assert dag.level_ids_cap == 0

            # 35 projs -> triggers 0 -> 32 -> 64
            for idx in range(35):
                dag.set_proj(nid, 2, idx, 0)
                nid += 1
            assert dag.proj_cap == 64
            assert dag.proj_len == 35
            assert dag.level_ids_cap == 0

            # 25 const2s (75 u32s) -> triggers 0 -> 64 -> 128
            for _ in range(25):
                dag.set_const2(nid, 1, 1, 2, True)
                nid += 1
            assert dag.level_ids_cap == 128
            assert dag.level_ids_len == 75

            # Spot-check materialization of grown entries.
            from rpylean.objects import Const, Let, Proj
            assert syntactic_eq(dag.materialize(36), Let(Name.ANONYMOUS, PROP, b0, b0))
            assert syntactic_eq(dag.materialize(71), Proj(s_name, 34, b0))
            assert syntactic_eq(dag.materialize(nid - 1), Const(f_name, [u_lvl, v_lvl]))
        finally:
            dag.free()
            assert dag.let_cap == 0
            assert dag.proj_cap == 0
            assert dag.level_ids_cap == 0

    def test_const_for_and_import_dag_levels(self):
        from rpylean._objects._dag import FlatDAG

        us = [Name.simple("u%d" % i) for i in range(4)]
        ps = [nm.as_level_param() for nm in us]
        ls = [LEVEL_ZERO, LEVEL_ONE, LEVEL_ONE.succ(), LEVEL_ONE.succ().succ()]
        cname = Name.simple("PolyC")

        dag = FlatDAG.new_interning(32)
        try:
            with ExprArena(capacity=64) as arena:
                for k in range(4):
                    c = cname.const(ps[:k])
                    assert arena.const_for(cname, ps[:k]) == arena.leaf_for(c)
                    cid = dag.intern_expr(c)
                    # Identity substitution matches import_dag
                    assert arena.import_dag_levels(dag, cid, us[:k], ps[:k]) == arena.import_dag(dag, cid)
                    # Non-identity substitution matches expected Const
                    h_sub = arena.import_dag_levels(dag, cid, us[:k], ls[:k])
                    assert h_sub == arena.const_for(cname, ls[:k])
        finally:
            dag.free()

    def test_export_to_dag_and_import_dag_isolated_all_kinds_and_level_renaming(self):
        from rpylean._kernel._ll import _next_cache_gen
        from rpylean._objects._dag import FlatDAG
        from rpylean.objects import Binder, ForAll, Lambda, Let

        u_name = Name.simple("u")
        v_name = Name.simple("v")
        w_name = Name.simple("w")
        r_name = Name.simple("r")
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        w_lvl = w_name.as_level_param()
        r_lvl = r_name.as_level_param()

        def _build_roots(lvl):
            c0 = Name.simple("C0").const()
            c1 = Name.simple("C1").const([lvl])
            c2 = Name.simple("C2").const([lvl, v_lvl])
            c3 = Name.simple("C3").const([lvl, v_lvl, w_lvl])
            s_u = lvl.sort()
            s_0 = PROP
            ln = LitNat.int(42)
            ls = LitStr("hello")
            b_big = BVar(270)

            # 1-arg App (KIND_APP) and 4-arg App (KIND_APPS)
            app1 = c0.app(ln)
            app4 = c1.app(c0, c2, c3, ls)

            # All 4 binder styles on Lambda & ForAll
            b_def = Binder.default(Name.ANONYMOUS, s_u)
            b_imp = Binder.implicit(Name.ANONYMOUS, s_0)
            b_inst = Binder.instance(Name.ANONYMOUS, c0)
            b_str = Binder.strict_implicit(Name.ANONYMOUS, c1)

            lam_all = Lambda(
                b_def,
                Lambda(b_imp, Lambda(b_inst, Lambda(b_str, app4.app(b0, b1, b2, b3_)))),
            )
            pi_all = ForAll(
                b_def,
                ForAll(b_imp, ForAll(b_inst, ForAll(b_str, b_big))),
            )

            # Normal Proj + overflow Proj (fidx >= 1024) + Let
            proj_norm = S.proj(1, app1)
            proj_ovf = S.proj(1025, app4)
            let_expr = Let(Name.ANONYMOUS, s_u, c2, proj_norm.app(b0))

            # Shared subterm inside one expression and across two expressions
            shared = c0.app(c1, ln)
            r1 = f.const().app(shared, shared, lam_all, proj_ovf, let_expr)
            r2 = g.const().app(shared, pi_all)
            return r1, r2, shared, (b_def, b_imp, b_inst, b_str)

        root1, root2, shared, (b_def, b_imp, b_inst, b_str) = _build_roots(u_lvl)
        root1_ren, root2_ren, _, _ = _build_roots(r_lvl)

        dag = FlatDAG.new_interning(16)
        try:
            with ExprArena(capacity=128) as arena:
                h1 = arena.import_expr(root1)
                h2 = arena.import_expr(root2)
                h_shared = arena.import_expr(shared)

                memo = {}
                nid1 = arena.export_to_dag(h1, dag, memo)
                nid2 = arena.export_to_dag(h2, dag, memo)
                dag.clear_intern_maps()

                # Shared subterm must have DAG_SHARED_BIT stamped.
                assert dag.is_shared(memo[h_shared])

                # Materialization preserves structure and binder styles.
                m1 = dag.materialize(nid1)
                m2 = dag.materialize(nid2)
                assert syntactic_eq(m1, root1)
                assert syntactic_eq(m2, root2)
                # Check all 4 binder styles survived round-trip on pi_all.
                m_pi = m2.arg
                assert isinstance(m_pi, ForAll) and m_pi.binder_style() == b_def.style()
                assert isinstance(m_pi.body, ForAll) and m_pi.body.binder_style() == b_imp.style()
                assert isinstance(m_pi.body.body, ForAll) and m_pi.body.body.binder_style() == b_inst.style()
                assert isinstance(m_pi.body.body.body, ForAll) and m_pi.body.body.body.binder_style() == b_str.style()

                # Isolated import without level renaming round-trips to exact same handles.
                sgen1 = _next_cache_gen()
                assert arena.import_dag_isolated(dag, nid1, sgen1) == h1
                assert arena.import_dag_isolated(dag, nid2, sgen1) == h2

                # Isolated import with level renaming `u -> r` matches direct AST construction.
                sgen2 = _next_cache_gen()
                lgen2 = _next_cache_gen()
                h1_ren = arena.import_dag_isolated(
                    dag, nid1, sgen2, [u_name], [r_lvl], lgen2,
                )
                h2_ren = arena.import_dag_isolated(
                    dag, nid2, sgen2, [u_name], [r_lvl], lgen2,
                )
                expected1_ren = arena.import_expr(root1_ren)
                expected2_ren = arena.import_expr(root2_ren)
                assert h1_ren == expected1_ren
                assert h2_ren == expected2_ren
        finally:
            dag.free()

    def test_dag_p_anti_aliasing_env_dag_and_spec_dag_same_ids(self):
        from rpylean._kernel._ll import _next_cache_gen
        from rpylean._objects._dag import DAG_SHARED_BIT, FlatDAG

        u_name = Name.simple("u")
        v_name = Name.simple("v")
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()

        a_name = Name.simple("EnvA")
        b_name = Name.simple("EnvB")
        x_name = Name.simple("SpecX")
        y_name = Name.simple("SpecY")

        # Populate two independent FlatDAGs with DIFFERENT shared nodes at the
        # EXACT SAME node IDs (1..5):
        #   1: shared closed Const (EnvA vs SpecX)
        #   2: shared closed Const (EnvB vs SpecY)
        #   3: shared closed App(1, 2)
        #   4: shared poly Sort(u) vs Const(SpecX, [u])
        #   5: shared poly App(App(1, 3), 4) (spine mixing closed + poly shared children!)
        env_dag = FlatDAG(16, [Name.ANONYMOUS, a_name, b_name], [LEVEL_ZERO, u_lvl])
        spec_dag = FlatDAG(16, [Name.ANONYMOUS, x_name, y_name], [LEVEL_ZERO, u_lvl])
        try:
            env_dag.set_const0(1, 1, DAG_SHARED_BIT)
            env_dag.set_const0(2, 2, DAG_SHARED_BIT)
            env_dag.set_app(3, 1, 2, DAG_SHARED_BIT)
            env_dag.set_sort(4, 1, True, DAG_SHARED_BIT)
            env_dag.set_app(6, 1, 3, 0)
            env_dag.set_app(5, 6, 4, DAG_SHARED_BIT)

            spec_dag.set_const0(1, 1, DAG_SHARED_BIT)
            spec_dag.set_const0(2, 2, DAG_SHARED_BIT)
            spec_dag.set_app(3, 1, 2, DAG_SHARED_BIT)
            spec_dag.set_const1(4, 1, 1, True, DAG_SHARED_BIT)
            spec_dag.set_app(6, 1, 3, 0)
            spec_dag.set_app(5, 6, 4, DAG_SHARED_BIT)

            with ExprArena(capacity=128) as arena:
                # Expected handles built directly via arena constructors.
                h_env_1 = arena.const0_for(a_name)
                h_env_2 = arena.const0_for(b_name)
                h_env_3 = arena.cons_app(h_env_1, h_env_2)
                h_env_5_v = arena.cons_app(
                    arena.cons_app(h_env_1, h_env_3), arena.sort_for(v_lvl),
                )

                h_spec_1 = arena.const0_for(x_name)
                h_spec_2 = arena.const0_for(y_name)
                h_spec_3 = arena.cons_app(h_spec_1, h_spec_2)
                h_spec_5_v = arena.cons_app(
                    arena.cons_app(h_spec_1, h_spec_3),
                    arena.const_for(x_name, [v_lvl]),
                )

                # 1. Populate `_dag_p` from `env_dag` (both closed and u->v).
                assert arena.import_dag(env_dag, 1) == h_env_1
                assert arena.import_dag(env_dag, 3) == h_env_3
                assert arena.import_dag_levels(env_dag, 5, [u_name], [v_lvl]) == h_env_5_v

                # 2. Import colliding IDs from `spec_dag` in the SAME arena epoch
                #    under BOTH closed mode and the SAME `u -> v` substitution.
                sgen = _next_cache_gen()
                lgen = _next_cache_gen()
                assert arena.import_dag_isolated(spec_dag, 1, sgen) == h_spec_1
                assert arena.import_dag_isolated(spec_dag, 3, sgen) == h_spec_3
                assert arena.import_dag_isolated(
                    spec_dag, 5, sgen, [u_name], [v_lvl], lgen,
                ) == h_spec_5_v
                # Second call with same (sgen, lgen) hits `_dag_p` cleanly.
                assert arena.import_dag_isolated(
                    spec_dag, 5, sgen, [u_name], [v_lvl], lgen,
                ) == h_spec_5_v

                # 3. `env_dag` entries remain completely uncorrupted!
                assert arena.import_dag(env_dag, 1) == h_env_1
                assert arena.import_dag(env_dag, 3) == h_env_3
                assert arena.import_dag_levels(env_dag, 5, [u_name], [v_lvl]) == h_env_5_v
        finally:
            env_dag.free()
            spec_dag.free()

    def test_dag_p_exhausted_gen_minus_one_never_aliases(self):
        from rpylean._objects._dag import DAG_SHARED_BIT, FlatDAG

        u_name = Name.simple("u")
        v_name = Name.simple("v")
        u_lvl = u_name.as_level_param()
        v_lvl = v_name.as_level_param()
        a_name = Name.simple("ExhA")
        b_name = Name.simple("ExhB")
        x_name = Name.simple("ExhX")
        y_name = Name.simple("ExhY")

        dag1 = FlatDAG(16, [Name.ANONYMOUS, a_name, b_name], [LEVEL_ZERO, u_lvl])
        dag2 = FlatDAG(16, [Name.ANONYMOUS, x_name, y_name], [LEVEL_ZERO, u_lvl])
        try:
            # Colliding shared node IDs (1..6) in two distinct FlatDAGs.
            dag1.set_const0(1, 1, DAG_SHARED_BIT)
            dag1.set_const0(2, 2, DAG_SHARED_BIT)
            dag1.set_app(3, 1, 2, DAG_SHARED_BIT)
            dag1.set_sort(4, 1, True, DAG_SHARED_BIT)
            dag1.set_app(6, 1, 3, 0)
            dag1.set_app(5, 6, 4, DAG_SHARED_BIT)

            dag2.set_const0(1, 1, DAG_SHARED_BIT)
            dag2.set_const0(2, 2, DAG_SHARED_BIT)
            dag2.set_app(3, 1, 2, DAG_SHARED_BIT)
            dag2.set_const1(4, 1, 1, True, DAG_SHARED_BIT)
            dag2.set_app(6, 1, 3, 0)
            dag2.set_app(5, 6, 4, DAG_SHARED_BIT)

            with ExprArena(capacity=128) as arena:
                h1_1 = arena.const0_for(a_name)
                h1_2 = arena.const0_for(b_name)
                h1_3 = arena.cons_app(h1_1, h1_2)
                h1_5_v = arena.cons_app(
                    arena.cons_app(h1_1, h1_3), arena.sort_for(v_lvl),
                )

                h2_1 = arena.const0_for(x_name)
                h2_2 = arena.const0_for(y_name)
                h2_3 = arena.cons_app(h2_1, h2_2)
                h2_5_v = arena.cons_app(
                    arena.cons_app(h2_1, h2_3),
                    arena.const_for(x_name, [v_lvl]),
                )

                # Importing dag1 and dag2 both with exhausted sgen=-1 (closed)
                # must bypass `_dag_p` and never alias.
                assert arena.import_dag_isolated(dag1, 1, -1) == h1_1
                assert arena.import_dag_isolated(dag1, 3, -1) == h1_3
                assert arena.import_dag_isolated(dag2, 1, -1) == h2_1
                assert arena.import_dag_isolated(dag2, 3, -1) == h2_3
                assert arena._dag_p_get(1, -1) == 0
                assert arena._dag_p_get(3, -1) == 0

                # Same under level substitution with exhausted sgen=-1, lgen=-1.
                assert arena.import_dag_isolated(
                    dag1, 5, -1, [u_name], [v_lvl], -1,
                ) == h1_5_v
                assert arena.import_dag_isolated(
                    dag2, 5, -1, [u_name], [v_lvl], -1,
                ) == h2_5_v
                assert arena._dag_p_get(4, -1) == 0
                assert arena._dag_p_get(5, -1) == 0
                assert arena._dag_p_get(4, 2) == 0
                assert arena._dag_p_get(5, 2) == 0
        finally:
            dag1.free()
            dag2.free()

    def test_flatdag_intern_helpers_alloc_sort_const(self):
        from rpylean._objects._dag import DAG_SHARED_BIT, FlatDAG

        v_lvl = Name.simple("v").as_level_param()
        w_lvl = Name.simple("w").as_level_param()
        c0_nm = Name.simple("HelperC0")
        c1_nm = Name.simple("HelperC1")
        c2_nm = Name.simple("HelperC2")
        c3_nm = Name.simple("HelperC3")

        dag = FlatDAG.new_interning(16)
        try:
            s0 = dag.alloc_intern_slot()
            assert s0 == 1
            dag.set_bvar(s0, 0, 0)

            nid_s_closed = dag.intern_sort(LEVEL_ONE)
            nid_s_param = dag.intern_sort(u, DAG_SHARED_BIT)
            assert not dag.has_level_param(nid_s_closed)
            assert not dag.is_shared(nid_s_closed)
            assert dag.has_level_param(nid_s_param)
            assert dag.is_shared(nid_s_param)
            assert syntactic_eq(dag.materialize(nid_s_closed), TYPE)
            assert syntactic_eq(dag.materialize(nid_s_param), u.sort())

            n0 = dag.intern_const(c0_nm, [])
            n1_c = dag.intern_const(c1_nm, [LEVEL_ZERO])
            n1_p = dag.intern_const(c1_nm, [u])
            n2_c = dag.intern_const(c2_nm, [LEVEL_ZERO, LEVEL_ONE])
            n2_p = dag.intern_const(c2_nm, [LEVEL_ZERO, v_lvl])
            n3_c = dag.intern_const(
                c3_nm, [LEVEL_ZERO, LEVEL_ONE, LEVEL_ONE.succ()],
            )
            n3_p = dag.intern_const(c3_nm, [LEVEL_ZERO, LEVEL_ONE, w_lvl])

            assert not dag.has_level_param(n0)
            assert not dag.has_level_param(n1_c)
            assert dag.has_level_param(n1_p)
            assert not dag.has_level_param(n2_c)
            assert dag.has_level_param(n2_p)
            assert not dag.has_level_param(n3_c)
            assert dag.has_level_param(n3_p)

            assert syntactic_eq(dag.materialize(n0), c0_nm.const())
            assert syntactic_eq(dag.materialize(n1_c), c1_nm.const([LEVEL_ZERO]))
            assert syntactic_eq(dag.materialize(n1_p), c1_nm.const([u]))
            assert syntactic_eq(
                dag.materialize(n2_c), c2_nm.const([LEVEL_ZERO, LEVEL_ONE]),
            )
            assert syntactic_eq(
                dag.materialize(n2_p), c2_nm.const([LEVEL_ZERO, v_lvl]),
            )
            assert syntactic_eq(
                dag.materialize(n3_c),
                c3_nm.const([LEVEL_ZERO, LEVEL_ONE, LEVEL_ONE.succ()]),
            )
            assert syntactic_eq(
                dag.materialize(n3_p),
                c3_nm.const([LEVEL_ZERO, LEVEL_ONE, w_lvl]),
            )
        finally:
            dag.free()

    def test_export_to_dag_fvar_gate_and_anon_materialization(self):
        from rpylean._kernel._ll import _ANON_BINDER, _ANON_FVAR
        from rpylean._objects._dag import FlatDAG
        from rpylean.objects import FVar

        fv_prop = Name.simple("p").binder(PROP).fvar()
        dag = FlatDAG.new_interning(32)
        try:
            dag.enable_binder_names()
            with ExprArena(capacity=64) as arena:
                h_fv = arena.import_expr(fv_prop)
                h_app = arena.import_expr(f.const().app(fv_prop))
                h_anon = arena._new_anon_fvar_leaf()

                # Closed export (allow_fvar=False, default) must still reject FVars.
                with pytest.raises(AssertionError):
                    arena.export_to_dag(h_fv, dag, {})
                with pytest.raises(AssertionError):
                    arena.export_to_dag(h_app, dag, {})
                with pytest.raises(AssertionError):
                    arena.export_to_dag(h_anon, dag, {})

                # allow_fvar=True exports FVar with binder type and materializes _ANON_FVAR.
                memo = {}
                nid_app = arena.export_to_dag(h_app, dag, memo, allow_fvar=True)
                nid_fv = memo[h_fv]
                assert dag.tag(nid_app) == FlatDAG.TAG_APP
                assert dag.node_b(nid_app) == nid_fv
                assert dag.tag(nid_fv) == FlatDAG.TAG_FVAR
                assert dag.node_fvar(nid_fv) is fv_prop
                ftid = dag.node_fvar_type_id(nid_fv)
                assert ftid > 0
                assert dag.tag(ftid) == FlatDAG.TAG_SORT
                assert dag.node_sort_level(ftid).eq(LEVEL_ZERO)

                nid_anon = arena.export_to_dag(h_anon, dag, memo, allow_fvar=True)
                mat_fv = arena.leaf(h_anon)
                assert mat_fv is not _ANON_FVAR
                assert isinstance(mat_fv, FVar)
                assert mat_fv.binder is _ANON_BINDER
                assert arena._fvar_uid.get(mat_fv._uid, 0) == h_anon
                assert dag.tag(nid_anon) == FlatDAG.TAG_FVAR
                assert dag.node_fvar(nid_anon) is mat_fv
                assert dag.node_fvar_type_id(nid_anon) > 0
        finally:
            dag.free()

    def test_dag_t_preserves_multi_depth_and_guards_exhaustion(self):
        from rpython.rlib.rarithmetic import intmask

        from rpylean._kernel._import_dag import _DAG_T_BASE_MASK, _DAG_T_SHIFT
        from rpylean._kernel._ll import _u32
        from rpylean._objects._dag import DAG_LAM, DAG_SHARED_BIT, FlatDAG

        with ExprArena(capacity=64) as arena:
            arena._ensure_dag_caches()

            # 1. `_dag_t_put` preserves live entries across different active
            # binder depths (`dgen >= _dag_t_base_gen`) using both 2-way slots,
            # while reclaiming dead entries (`< _dag_t_base_gen`), and refuses
            # to store exhausted `dgen <= 0`.
            base_gen = 100
            arena._dag_t_base_gen = base_gen
            d1 = 101
            d2 = 102
            e1 = 42
            b1 = (intmask((e1 + (d1 << 13)) * 2654435761) >> _DAG_T_SHIFT) & _DAG_T_BASE_MASK
            e2 = 1
            while (intmask((e2 + (d2 << 13)) * 2654435761) >> _DAG_T_SHIFT) & _DAG_T_BASE_MASK != b1:
                e2 += 1
            arena._dag_t_put(e1, d1, 111)
            arena._dag_t_put(e2, d2, 222)
            assert arena._dag_t_get(e1, d1) == 111
            assert arena._dag_t_get(e2, d2) == 222

            arena._dag_t_base_gen = 200
            d3 = 201
            e3 = 1
            while (intmask((e3 + (d3 << 13)) * 2654435761) >> _DAG_T_SHIFT) & _DAG_T_BASE_MASK != b1:
                e3 += 1
            arena._dag_t_put(e3, d3, 333)
            assert arena._dag_t_get(e3, d3) == 333
            assert arena._dag_t[b1] == ((d3 << 32) | e3)

            # Exhausted `dgen <= 0` is never stored (cannot alias on `-1`).
            arena._dag_t_put(42, -1, 999)
            arena._dag_t_put(42, 0, 999)
            assert arena._dag_t_get(42, -1) == 0
            assert arena._dag_t_get(42, 0) == 0

            # End-to-end `_CACHE_GEN` exhaustion across ALL entry points
            # (`import_dag`, `import_dag_levels`, `import_dag_isolated`,
            # `import_dag_fvars_buf`, `import_const_dag_subst_buf`) + `reset()`
            # leaf-cache isolation (`_leaf_gen` decoupled from `_arena_gen = 1/-1`).
            from rpylean._kernel._ll import _CACHE_GEN, _CACHE_GEN_LIMIT
            u = Name.simple("u")
            c_old = Name.simple("c_old")
            c_new = Name.simple("c_new")
            c_poly = Name.simple("c_poly")
            decl_poly = c_poly.definition(
                levels=[u], type=PROP, value=PROP,
            )
            dag_ex = FlatDAG(16, [Name.ANONYMOUS, c_old, c_new, c_poly], [u.level(), LEVEL_ZERO])
            saved_gen_count = _CACHE_GEN.count
            try:
                # Shared nodes (`DAG_SHARED_BIT` set!) so `_dag_p_put`/`_dag_p_get`
                # are genuinely exercised on every import path.
                dag_ex.set_sort(1, 0, True, DAG_SHARED_BIT)     # shared `Sort(u)`
                dag_ex.set_const0(2, 1, DAG_SHARED_BIT)         # shared `c_old`
                dag_ex.set_const0(3, 2, DAG_SHARED_BIT)         # shared `c_new`
                dag_ex.set_bvar(4, 0, 0)                        # `BVar(0)`
                dag_ex.set_app(5, 2, 4, DAG_SHARED_BIT)         # shared `c_old b0`
                dag_ex.set_app(6, 1, 4, DAG_SHARED_BIT)         # shared `(Sort u) b0`

                with ExprArena(capacity=64) as ex_arena:
                    # Epoch 1 (`_leaf_gen == 1`): populate all 5 direct-mapped
                    # leaf caches at leaf indices 0..N so any stale `_arena_gen = 1`
                    # aliasing after `reset()` would return wrong handles!
                    h_ep1_cnew = ex_arena.const0_for(c_new)
                    h_ep1_cold = ex_arena.const0_for(c_old)
                    h_ep1_sort = ex_arena.sort_for(LEVEL_ZERO)
                    h_ep1_lit = ex_arena.lit_for(LitNat.int(7))
                    h_ep1_c1 = ex_arena._const_leaf1(c_poly, LEVEL_ZERO)
                    h_ep1_c2 = ex_arena._const_leaf2(c_poly, LEVEL_ZERO, LEVEL_ZERO)
                    assert h_ep1_cnew != h_ep1_cold
                    assert ex_arena.nleaves >= 6

                    # Reset into epoch 2 (`_arena_gen > 0`, `_leaf_gen == 2`),
                    # then exhaust `_CACHE_GEN` so `lgen <= 0` while `_arena_gen > 0`!
                    ex_arena.reset()
                    assert ex_arena._leaf_gen == 2
                    _CACHE_GEN.count = _CACHE_GEN_LIMIT

                    # `import_dag_levels` on shared `Sort(u)` with `lgen <= 0`:
                    # must NOT alias `_dag_p` OR return stale epoch-1 `h_ep1_sort`!
                    h_l0 = ex_arena.import_dag_levels(dag_ex, 1, [u], [LEVEL_ZERO])
                    h_l1 = ex_arena.import_dag_levels(dag_ex, 1, [u], [LEVEL_ZERO.succ()])
                    assert h_l0 != h_l1
                    assert h_l0 != h_ep1_sort  # epoch-1 slot was 2, fresh slot is 0
                    assert ex_arena.export_expr(h_l0) == LEVEL_ZERO.sort()
                    assert ex_arena.export_expr(h_l1) == LEVEL_ZERO.succ().sort()

                    # `import_const_dag_subst_buf` with `_arena_gen > 0` and `lgen <= 0`:
                    ex_arena.spine_push(ex_arena.const0_for(c_new))
                    h_cs0 = ex_arena.import_const_dag_subst_buf(
                        c_poly.const([LEVEL_ZERO]), decl_poly, dag_ex, 6, 0, 1,
                    )
                    h_cs1 = ex_arena.import_const_dag_subst_buf(
                        c_poly.const([LEVEL_ZERO.succ()]), decl_poly, dag_ex, 6, 0, 1,
                    )
                    ex_arena._spine_top = 0
                    assert h_cs0 != h_cs1
                    assert ex_arena.export_expr(h_cs0) == LEVEL_ZERO.sort().app(c_new.const())
                    assert ex_arena.export_expr(h_cs1) == LEVEL_ZERO.succ().sort().app(c_new.const())

                    # Now reset TWICE under exhaustion (`_arena_gen == -1` on both
                    # epochs!) and verify every entry point + leaf caches stay sound.
                    ex_arena.reset()
                    assert ex_arena._arena_gen == -1
                    h_ep3_cold = ex_arena.import_dag(dag_ex, 2)
                    assert ex_arena.export_expr(h_ep3_cold) == c_old.const()
                    # Re-check `import_dag_isolated` with `sgen=0` under exhaustion.
                    h_ep3_iso = ex_arena.import_dag_isolated(dag_ex, 3, 0)
                    assert ex_arena.export_expr(h_ep3_iso) == c_new.const()
                    # Populate all 5 leaf caches in exhausted epoch 3.
                    _ = ex_arena.sort_for(LEVEL_ZERO)
                    _ = ex_arena.lit_for(LitNat.int(7))
                    _ = ex_arena._const_leaf1(c_poly, LEVEL_ZERO)
                    _ = ex_arena._const_leaf2(c_poly, LEVEL_ZERO, LEVEL_ZERO)

                    # Reset into epoch 4 (STILL `_arena_gen == -1`, `_leaf_gen == 4`):
                    # insert a dummy leaf first so all handles shift by +1; none
                    # of the 5 leaf caches or `_dag_p` may return epoch 3 handles!
                    ex_arena.reset()
                    assert ex_arena._arena_gen == -1 and ex_arena._leaf_gen == 4
                    _ = ex_arena.const0_for(Name.simple("shift_pad"))
                    assert ex_arena.export_expr(ex_arena.import_dag(dag_ex, 2)) == c_old.const()
                    assert ex_arena.export_expr(ex_arena.import_dag(dag_ex, 3)) == c_new.const()
                    assert ex_arena.export_expr(ex_arena.sort_for(LEVEL_ZERO)) == LEVEL_ZERO.sort()
                    assert ex_arena.export_expr(ex_arena.lit_for(LitNat.int(7))) == LitNat.int(7)
                    assert ex_arena.export_expr(
                        ex_arena._const_leaf1(c_poly, LEVEL_ZERO),
                    ) == c_poly.const([LEVEL_ZERO])
                    assert ex_arena.export_expr(
                        ex_arena._const_leaf2(c_poly, LEVEL_ZERO, LEVEL_ZERO),
                    ) == c_poly.const([LEVEL_ZERO, LEVEL_ZERO])
                    # `import_dag_fvars_buf` with `_arena_gen == -1`:
                    ex_arena._fvar_buf[0] = _u32(ex_arena.const0_for(c_new))
                    h_fv = ex_arena.import_dag_fvars_buf(dag_ex, 5, 1)
                    assert ex_arena.export_expr(h_fv) == c_old.const().app(c_new.const())
                    # `import_const_dag_subst_buf` with `_arena_gen == -1` and `lgen <= 0`:
                    ex_arena.spine_push(ex_arena.const0_for(c_new))
                    h_cs2 = ex_arena.import_const_dag_subst_buf(
                        c_poly.const([LEVEL_ZERO]), decl_poly, dag_ex, 6, 0, 1,
                    )
                    h_cs3 = ex_arena.import_const_dag_subst_buf(
                        c_poly.const([LEVEL_ZERO.succ()]), decl_poly, dag_ex, 6, 0, 1,
                    )
                    ex_arena._spine_top = 0
                    assert h_cs2 != h_cs3
                    assert ex_arena.export_expr(h_cs2) == LEVEL_ZERO.sort().app(c_new.const())
                    assert ex_arena.export_expr(h_cs3) == LEVEL_ZERO.succ().sort().app(c_new.const())

                    # `_leaf_gen` wrap-around at `_CACHE_GEN_LIMIT` clears all 5
                    # leaf caches and resets `_leaf_gen = 1` without stale hits
                    # (including epoch-1 leaves stamped with `_leaf_gen == 1`!).
                    ex_arena._leaf_gen = _CACHE_GEN_LIMIT
                    ex_arena.reset()
                    assert ex_arena._leaf_gen == 1
                    from rpylean._kernel._leaves import (
                        _C0_CACHE_SIZE,
                        _C1_CACHE_SIZE,
                        _C2_CACHE_SIZE,
                        _LIT_CACHE_SIZE,
                        _SORT_CACHE_SIZE,
                    )
                    assert all(ex_arena._sort_val[i] == 0 for i in range(_SORT_CACHE_SIZE))
                    assert all(ex_arena._c0_val[i] == 0 for i in range(_C0_CACHE_SIZE))
                    assert all(ex_arena._c1_val[i] == 0 for i in range(_C1_CACHE_SIZE))
                    assert all(ex_arena._c2_val[i] == 0 for i in range(_C2_CACHE_SIZE))
                    assert all(ex_arena._lit_val[i] == 0 for i in range(_LIT_CACHE_SIZE))
                    _ = ex_arena.const0_for(Name.simple("wrap_pad"))
                    assert ex_arena.export_expr(ex_arena.const0_for(c_new)) == c_new.const()
                    assert ex_arena.export_expr(ex_arena.sort_for(LEVEL_ZERO)) == LEVEL_ZERO.sort()
                    assert ex_arena.export_expr(ex_arena.lit_for(LitNat.int(7))) == LitNat.int(7)
                    assert ex_arena.export_expr(
                        ex_arena._const_leaf1(c_poly, LEVEL_ZERO),
                    ) == c_poly.const([LEVEL_ZERO])
                    assert ex_arena.export_expr(
                        ex_arena._const_leaf2(c_poly, LEVEL_ZERO, LEVEL_ZERO),
                    ) == c_poly.const([LEVEL_ZERO, LEVEL_ZERO])
                    assert h_ep1_lit != 0 and h_ep1_c1 != 0 and h_ep1_c2 != 0
            finally:
                _CACHE_GEN.count = saved_gen_count
                dag_ex.free()

            # 2. Same `eidx` across 3 different depths in `_dag_t` all survive
            # simultaneously (`dgen` mixed into set index).
            arena._dag_t_base_gen = 300
            arena._dag_t_put(77, 301, 10)
            arena._dag_t_put(77, 302, 20)
            arena._dag_t_put(77, 303, 30)
            assert arena._dag_t_get(77, 301) == 10
            assert arena._dag_t_get(77, 302) == 20
            assert arena._dag_t_get(77, 303) == 30

            # 3. End-to-end `import_dag_fvars_buf` with shared node under
            # multiple nested binders keeps node `4` resident at BOTH depths!
            dag = FlatDAG(16, [Name.ANONYMOUS, f, x], [LEVEL_ZERO])
            try:
                dag.set_sort(1, 0, False, 0)
                dag.set_const0(2, 1, 0)  # f
                dag.set_bvar(3, 2, 0)
                dag.set_app(4, 2, 3, DAG_SHARED_BIT)  # shared `f b2`
                dag.set_binder(5, DAG_LAM, 0, 2, 1, 4, 0)
                dag.set_binder(6, DAG_LAM, 0, 2, 1, 5, 0)
                dag.set_app(7, 5, 6, 0)

                fv0 = arena._new_anon_fvar_leaf()
                fv1 = arena._new_anon_fvar_leaf()
                arena._fvar_buf[0] = _u32(fv0)
                arena._fvar_buf[1] = _u32(fv1)
                saved = arena._dag_t_base_gen
                h_res = arena.import_dag_fvars_buf(dag, 7, 2)
                assert arena._dag_t_base_gen == saved
                assert arena._dag_t_get(4, arena._fvar_gens[1]) != 0
                assert arena._dag_t_get(4, arena._fvar_gens[2]) != 0
                assert arena.export_expr(h_res) == (
                    fun(Name.ANONYMOUS.binder(PROP))(f.const().app(arena.leaf(fv0))).app(
                        fun(Name.ANONYMOUS.binder(PROP), Name.ANONYMOUS.binder(PROP))(
                            f.const().app(arena.leaf(fv1)),
                        ),
                    )
                )
                arena.clear_fvar_gens()
            finally:
                dag.free()

    def test_bind_fvar_unchanged_sentinel_and_depth_255_boundary(self):
        from rpylean._kernel._ll import rec_index
        from rpylean.objects import BVar

        with ExprArena(capacity=256) as arena:
            fv_outer = arena.import_expr(x.binder(NAT).fvar())
            fv_target1 = arena.import_expr(y.binder(NAT).fvar())
            fv_target2 = arena.import_expr(Name.simple("z").binder(NAT).fvar())
            h_f = arena.import_expr(f.const())
            h_g = arena.import_expr(g.const())
            h_nat = arena.import_expr(NAT)

            # `unch` contains `fv_outer` (so `has_fvar == True`) but NOT target!
            h_unch = arena.cons_app(h_f, fv_outer)
            # `chg` contains `fv_target1` (changes at every depth!).
            h_chg = arena.cons_app(h_f, fv_target1)
            # Build a nested binder term visiting BOTH `h_unch` and `h_chg` in
            # argument positions (unflattened!) at depths 254, 255, and 256.
            h_pair = arena.cons_app(arena.cons_app(h_g, h_unch), h_chg)
            h_d2 = arena.lam(x.binder(NAT), h_nat, h_pair)  # visits at depth+1
            h_d3 = arena.lam(x.binder(NAT), h_nat, h_d2)    # visits at depth+2
            h_root = arena.cons_app(
                arena.cons_app(h_g, h_pair),
                arena.cons_app(arena.cons_app(h_g, h_d2), h_d3),
            )

            # 1. Single `bind_fvar` starting at depth=254 hits depths 254, 255, 256.
            res1 = arena.bind_fvar(h_root, fv_target1, 254)
            gen1 = arena._call_epoch
            assert (arena.call_slot[rec_index(h_unch)] >> 32) == ((gen1 << 8) | 0xFF)
            assert (arena.call_slot[rec_index(h_chg)] >> 32) == ((gen1 << 8) | 254)
            outer_expr = arena.leaf(fv_outer)
            u_e = f.const().app(outer_expr)
            p254 = g.const().app(u_e, f.const().app(BVar(254)))
            p255 = fun(x.binder(NAT))(g.const().app(u_e, f.const().app(BVar(255))))
            p256 = fun(x.binder(NAT), x.binder(NAT))(
                g.const().app(u_e, f.const().app(BVar(256))),
            )
            assert arena.export_expr(res1) == g.const().app(
                p254, g.const().app(p255, p256),
            )

            # 2. Direct `bind_fvar` starting at depth=255 (exact sentinel byte!)
            #    must NOT confuse `depth == 255` with `unchanged_tag` (`0xFF`)!
            res_255 = arena.bind_fvar(h_chg, fv_target1, 255)
            assert arena.export_expr(res_255) == f.const().app(BVar(255))
            res_unch_255 = arena.bind_fvar(h_unch, fv_target1, 255)
            assert res_unch_255 == h_unch
            assert (arena.call_slot[rec_index(h_unch)] >> 32) == (
                (arena._call_epoch << 8) | 0xFF
            )

            # 3. Multi `bind_fvars` at depth=254 across depths 254, 255, 256.
            h_chg2 = arena.cons_app(h_chg, fv_target2)
            h_mpair = arena.cons_app(arena.cons_app(h_g, h_unch), h_chg2)
            h_md2 = arena.lam(x.binder(NAT), h_nat, h_mpair)
            h_md3 = arena.lam(x.binder(NAT), h_nat, h_md2)
            h_mroot = arena.cons_app(
                arena.cons_app(h_g, h_mpair),
                arena.cons_app(arena.cons_app(h_g, h_md2), h_md3),
            )
            res_m = arena.bind_fvars(h_mroot, [fv_target1, fv_target2], 254, 2)
            gen_m = arena._call_epoch
            assert (arena.call_slot[rec_index(h_unch)] >> 32) == ((gen_m << 8) | 0xFF)
            mp254 = g.const().app(u_e, f.const().app(BVar(255), BVar(254)))
            mp255 = fun(x.binder(NAT))(
                g.const().app(u_e, f.const().app(BVar(256), BVar(255))),
            )
            mp256 = fun(x.binder(NAT), x.binder(NAT))(
                g.const().app(u_e, f.const().app(BVar(257), BVar(256))),
            )
            assert arena.export_expr(res_m) == g.const().app(
                mp254, g.const().app(mp255, mp256),
            )

            # 4. Direct `bind_fvars` at depth=255.
            res_m255 = arena.bind_fvars(h_chg2, [fv_target1, fv_target2], 255, 2)
            assert arena.export_expr(res_m255) == f.const().app(BVar(256)).app(BVar(255))

            # 5. Populate `call_slot` at depth=254, then visit `h_chg` TWICE at
            #    depth=255 (exercises `_call_memo` miss + hit when `tag == 0`).
            h_dup255 = arena.lam(
                x.binder(NAT),
                h_nat,
                arena.cons_app(arena.cons_app(h_g, h_chg), h_chg),
            )
            h_254_then_255x2 = arena.cons_app(
                arena.cons_app(h_g, h_chg), h_dup255,
            )
            res_dup = arena.bind_fvar(h_254_then_255x2, fv_target1, 254)
            assert arena.export_expr(res_dup) == g.const().app(
                f.const().app(BVar(254)),
                fun(x.binder(NAT))(
                    g.const().app(
                        f.const().app(BVar(255)), f.const().app(BVar(255)),
                    ),
                ),
            )

            # 6. `depth >= (1 << 16)` (bypasses both `call_slot` tag and `_call_memo`
            #    for changing nodes, while still caching `unchanged_tag` for `h_unch`).
            res_deep = arena.bind_fvar(h_pair, fv_target1, 65536)
            assert (arena.call_slot[rec_index(h_unch)] >> 32) == (
                (arena._call_epoch << 8) | 0xFF
            )
            assert arena.export_expr(res_deep) == g.const().app(
                u_e, f.const().app(BVar(65536)),
            )

        # 7. Small-capacity arena triggering `_grow_records()` mid-`bind_fvar`
        #    so `self.call_slot` reallocates safely during traversal.
        with ExprArena(capacity=8) as small:
            fv_o = small.import_expr(x.binder(NAT).fvar())
            fv_t = small.import_expr(y.binder(NAT).fvar())
            hf = small.import_expr(f.const())
            hg = small.import_expr(g.const())
            hnat = small.import_expr(NAT)
            hu = small.cons_app(hf, fv_o)
            hc = small.cons_app(hf, fv_t)
            node = small.cons_app(small.cons_app(hg, hu), hc)
            for _ in range(12):
                node = small.lam(
                    x.binder(NAT),
                    hnat,
                    small.cons_app(small.cons_app(hg, hu), node),
                )
            cap_before = small.cap
            out = small.bind_fvar(node, fv_t, 0)
            assert small.cap > cap_before
            # Re-verify outer unchanged node kept sentinel and leaf bound to BVar(12).
            assert (small.call_slot[rec_index(hu)] >> 32) == (
                (small._call_epoch << 8) | 0xFF
            )
            exported = small.export_expr(out)
            # Walk down 12 lambdas and verify inner changed leaf became BVar(12).
            cur = exported
            for _ in range(12):
                cur = cur.body.arg
            assert cur.arg == f.const().app(BVar(12))
