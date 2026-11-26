"""
Tests for the call-by-need evaluator (`rpylean._eval`).
"""

import pytest

from rpylean.environment import Environment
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
    NAT_SUCC,
    NAT_XOR,
    NAT_ZERO,
    TYPE,
    Name,
    BVar,
    LitNat,
    LitStr,
    arrow,
    forall,
    fun,
    names,
    syntactic_eq,
)


def _bool_nat_env(extra=None):
    """Minimal environment with Bool, Nat, Nat.rec, and native Nat ops."""
    x, y = names("x", "y")
    bool_false = BOOL_FALSE.name.constructor(type=BOOL, cidx=0)
    bool_true = BOOL_TRUE.name.constructor(type=BOOL, cidx=1)
    bool_ind = BOOL.name.inductive(
        type=TYPE,
        constructors=[bool_false, bool_true],
    )

    nat_zero = NAT_ZERO.name.constructor(type=NAT, cidx=0)
    nat_succ = NAT_SUCC.name.constructor(type=arrow(NAT, NAT), cidx=1)
    nat_ind = NAT.name.inductive(
        type=TYPE,
        constructors=[nat_zero, nat_succ],
        is_recursive=True,
    )

    bin_nat_ty = arrow(NAT, NAT, NAT)
    bin_bool_ty = arrow(NAT, NAT, BOOL)
    dummy_val = fun(x.binder(NAT), y.binder(NAT))(BVar(0))
    dummy_bool_val = fun(x.binder(NAT), y.binder(NAT))(BOOL_TRUE)

    decls = [bool_ind, nat_ind]
    for op in [
        NAT_ADD, NAT_SUB, NAT_MUL, NAT_POW, NAT_GCD, NAT_MOD, NAT_DIV,
        NAT_LAND, NAT_LOR, NAT_XOR, NAT_SHIFT_LEFT, NAT_SHIFT_RIGHT,
    ]:
        decls.append(op.name.definition(type=bin_nat_ty, value=dummy_val))
    for op in [NAT_BEQ, NAT_BLE]:
        decls.append(op.name.definition(type=bin_bool_ty, value=dummy_bool_val))
    if extra:
        decls.extend(extra)

    env = Environment.having(decls)
    env.add_recursors(nat_ind)
    return env


def test_small_and_big_nat_ops():
    env = _bool_nat_env()

    assert syntactic_eq(env.eval_scalar(NAT_ADD.app(LitNat.int(20), LitNat.int(22))), LitNat.int(42))
    assert syntactic_eq(env.eval_scalar(NAT_MUL.app(LitNat.int(6), LitNat.int(7))), LitNat.int(42))
    assert syntactic_eq(env.eval_scalar(NAT_SUB.app(LitNat.int(3), LitNat.int(10))), LitNat.int(0))
    assert syntactic_eq(env.eval_scalar(NAT_GCD.app(LitNat.int(48), LitNat.int(18))), LitNat.int(6))
    assert syntactic_eq(env.eval_scalar(NAT_BEQ.app(LitNat.int(7), LitNat.int(7))), BOOL_TRUE)
    assert syntactic_eq(env.eval_scalar(NAT_BEQ.app(LitNat.int(7), LitNat.int(8))), BOOL_FALSE)
    assert syntactic_eq(env.eval_scalar(NAT_BLE.app(LitNat.int(7), LitNat.int(8))), BOOL_TRUE)
    # BigNat overflow path: 2^100
    big = env.eval_scalar(NAT_POW.app(LitNat.int(2), LitNat.int(100)))
    assert syntactic_eq(big, LitNat.long(1 << 100))
    # Nat.succ chain unwrapping inside Nat.add
    e = NAT_ADD.app(NAT_SUCC.app(NAT_SUCC.app(LitNat.int(5))), NAT_SUCC.app(NAT_ZERO))
    assert syntactic_eq(env.eval_scalar(e), LitNat.int(8))


def test_nat_rec_sum():
    """Sum 1..50 via Nat.rec."""
    n, ih = names("n", "ih")
    u1 = Name.simple("u").as_level_param()
    nat_rec = NAT.name.child("rec").const([u1])
    # Nat.rec (fun _ => Nat) 0 (fun n ih => Nat.add (Nat.add n 1) ih) 50
    expr = nat_rec.app(
        fun(n.binder(NAT))(NAT),
        LitNat.int(0),
        fun(n.binder(NAT), ih.binder(NAT))(
            NAT_ADD.app(NAT_ADD.app(BVar(1), LitNat.int(1)), BVar(0)),
        ),
        LitNat.int(50),
    )
    env = _bool_nat_env()
    assert syntactic_eq(env.eval_scalar(expr), LitNat.int(1275))


def test_call_by_need_let_and_beta():
    """Shared let & deep beta ladder evaluate without exponential work."""
    x = Name.simple("x")
    env = _bool_nat_env()
    # let x := 10 + 11 in x + x  == 42
    e = x.let(
        type=NAT,
        value=NAT_ADD.app(LitNat.int(10), LitNat.int(11)),
        body=NAT_ADD.app(BVar(0), BVar(0)),
    )
    assert syntactic_eq(env.eval_scalar(e), LitNat.int(42))

    # Beta ladder of depth 200
    body = LitNat.int(0)
    for i in range(200):
        body = NAT_ADD.app(BVar(i), body)
    term = body
    for _ in range(200):
        term = fun(x.binder(NAT))(term).app(LitNat.int(1))
    assert syntactic_eq(env.eval_scalar(term), LitNat.int(200))


def test_bails_cleanly_on_stuck_axiom():
    a = Name.simple("a")
    env = _bool_nat_env(extra=[a.axiom(type=NAT)])
    assert env.eval_scalar(NAT_ADD.app(a.const(), LitNat.int(1))) is None


def test_first_class_and_partial_native_nat_ops():
    """Passing Nat.add/Nat.pow as first-class values or partially applying them
    must still hit native Nat arithmetic, never unfolding the Lean body."""
    f = Name.simple("f")
    env = _bool_nat_env()
    bin_ty = arrow(NAT, NAT, NAT)

    # First-class via lambda: (fun f => f 2 32) Nat.pow == 4294967296
    e1 = fun(f.binder(bin_ty))(BVar(0).app(LitNat.int(2), LitNat.int(32))).app(NAT_POW)
    assert syntactic_eq(env.eval_scalar(e1), LitNat.long(1 << 32))

    # First-class via let (forced with args=None into KUpdate):
    e2 = f.let(
        type=bin_ty,
        value=NAT_POW,
        body=BVar(0).app(LitNat.int(2), LitNat.int(40)),
    )
    assert syntactic_eq(env.eval_scalar(e2), LitNat.long(1 << 40))

    # Partially applied: (fun g => g 22) (Nat.add 20) == 42
    unary_ty = arrow(NAT, NAT)
    e3 = fun(f.binder(unary_ty))(BVar(0).app(LitNat.int(22))).app(
        NAT_ADD.app(LitNat.int(20)),
    )
    assert syntactic_eq(env.eval_scalar(e3), LitNat.int(42))

    # Small pow edge cases: 0^0 = 1, 0^5 = 0, 1^999 = 1, 3^5 = 243
    assert syntactic_eq(env.eval_scalar(NAT_POW.app(LitNat.int(0), LitNat.int(0))), LitNat.int(1))
    assert syntactic_eq(env.eval_scalar(NAT_POW.app(LitNat.int(0), LitNat.int(5))), LitNat.int(0))
    assert syntactic_eq(env.eval_scalar(NAT_POW.app(LitNat.int(1), LitNat.int(999))), LitNat.int(1))
    assert syntactic_eq(env.eval_scalar(NAT_POW.app(LitNat.int(3), LitNat.int(5))), LitNat.int(243))


def test_nat_shift_huge_counts_in_eval():
    env = _bool_nat_env()
    huge = LitNat.long(1 << 64)

    assert syntactic_eq(env.eval_scalar(NAT_SHIFT_RIGHT.app(LitNat.int(42), huge)), LitNat.int(0))
    assert syntactic_eq(env.eval_scalar(NAT_SHIFT_LEFT.app(LitNat.int(0), huge)), LitNat.int(0))
    assert env.eval_scalar(NAT_SHIFT_LEFT.app(LitNat.int(1), huge)) is None


def test_litstr_lazy_expansion():
    """String literals expand lazily through `String.ofList` on projection."""
    u = Name.simple("u")
    u_lvl = u.as_level_param()
    alpha, a, h, t, cs = names("α", "a", "h", "t", "cs")
    List = Name.simple("List")
    alpha_fv = alpha.binder(u_lvl.sort()).fvar()
    list_u = List.const([u_lvl])
    list_nil = List.child("nil").constructor(
        levels=[u],
        type=forall(alpha_fv)(list_u.app(alpha_fv)),
        num_params=1, cidx=0,
    )
    list_cons = List.child("cons").constructor(
        levels=[u],
        type=forall(
            alpha_fv,
            h.binder(alpha_fv),
            t.binder(list_u.app(alpha_fv)),
        )(list_u.app(alpha_fv)),
        num_params=1, cidx=1,
    )
    list_ind = List.inductive(
        levels=[u], type=arrow(u_lvl.sort(), u_lvl.sort()),
        constructors=[list_nil, list_cons],
        num_params=1, is_recursive=True,
    )

    Char = Name.simple("Char")
    char_mk = Char.child("mk").constructor(type=arrow(NAT, Char.const()))
    char_ind = Char.structure(type=TYPE, constructor=char_mk)
    char_of_nat = Char.child("ofNat").definition(
        type=arrow(NAT, Char.const()),
        value=fun(a.binder(NAT))(char_mk.app(BVar(0))),
    )

    String = Name.simple("String")
    list_char = List.const([LEVEL_ZERO]).app(Char.const())
    str_mk = String.child("mk").constructor(type=arrow(list_char, String.const()))
    str_ind = String.structure(type=TYPE, constructor=str_mk)
    str_of_list = String.child("ofList").definition(
        type=arrow(list_char, String.const()),
        value=fun(cs.binder(list_char))(str_mk.app(BVar(0))),
    )

    env = _bool_nat_env(extra=[
        list_ind, char_ind, char_of_nat, str_ind, str_of_list,
    ])
    # ("AB".0) -> List.cons (Char.mk 65) (List.cons (Char.mk 66) List.nil)
    # Project head char (field 0 of List.cons) then field 0 of Char.mk -> 65 ('A').
    lit = LitStr("AB")
    data = String.proj(0, lit)
    first_char = List.proj(0, data)
    first_code = Char.proj(0, first_char)
    assert syntactic_eq(env.eval_scalar(first_code), LitNat.int(ord("A")))
    # Second char via tail projection -> 66 ('B') (reuses cached expansion).
    second_char = List.proj(0, List.proj(1, data))
    assert syntactic_eq(env.eval_scalar(Char.proj(0, second_char)), LitNat.int(ord("B")))

    # Non-ASCII UTF-8 string ("é€😀"): 2-, 3-, and 4-byte codepoints decode to
    # scalar values [0xE9, 0x20AC, 0x1F600] rather than raw UTF-8 bytes.
    utf8_lit = LitStr("\xc3\xa9\xe2\x82\xac\xf0\x9f\x98\x80")
    utf8_data = String.proj(0, utf8_lit)
    c0 = Char.proj(0, List.proj(0, utf8_data))
    tail1 = List.proj(1, utf8_data)
    c1 = Char.proj(0, List.proj(0, tail1))
    tail2 = List.proj(1, tail1)
    c2 = Char.proj(0, List.proj(0, tail2))
    assert syntactic_eq(env.eval_scalar(c0), LitNat.int(0xE9))
    assert syntactic_eq(env.eval_scalar(c1), LitNat.int(0x20AC))
    assert syntactic_eq(env.eval_scalar(c2), LitNat.int(0x1F600))


def test_direct_lam_def_and_rec_binding_paths():
    """Multi-arg CDef/CLam/CRec direct binding matches full, partial, and
    over-applied calls, and closed scalar def_eq memoizes M_WHNF."""
    x, y, z, n, ih = names("x", "y", "z", "n", "ih")
    tri = Name.simple("tri").definition(
        type=arrow(NAT, NAT, NAT, NAT),
        value=fun(x.binder(NAT), y.binder(NAT), z.binder(NAT))(
            NAT_ADD.app(NAT_MUL.app(BVar(2), BVar(1)), BVar(0)),
        ),
    )
    # Over-applied def returning a lambda: (apply2 x y) z = x + y + z
    apply2 = Name.simple("apply2").definition(
        type=arrow(NAT, NAT, NAT, NAT),
        value=fun(x.binder(NAT), y.binder(NAT))(
            fun(z.binder(NAT))(NAT_ADD.app(NAT_ADD.app(BVar(2), BVar(1)), BVar(0))),
        ),
    )
    env = _bool_nat_env(extra=[tri, apply2])
    # Full CDef direct binding: tri 6 7 3 == 45
    assert syntactic_eq(
        env.eval_scalar(tri.app(LitNat.int(6), LitNat.int(7), LitNat.int(3))),
        LitNat.int(45),
    )
    # Over-applied CDef -> inner CLam: apply2 10 20 12 == 42
    assert syntactic_eq(
        env.eval_scalar(apply2.app(LitNat.int(10), LitNat.int(20), LitNat.int(12))),
        LitNat.int(42),
    )
    # Multi-arg CLam beta: (fun x y z => x * y + z) 5 8 2 == 42
    lam3 = fun(x.binder(NAT), y.binder(NAT), z.binder(NAT))(
        NAT_ADD.app(NAT_MUL.app(BVar(2), BVar(1)), BVar(0)),
    )
    assert syntactic_eq(
        env.eval_scalar(lam3.app(LitNat.int(5), LitNat.int(8), LitNat.int(2))),
        LitNat.int(42),
    )
    # Direct CRec with trailing extra argument:
    # (Nat.rec (fun _ => Nat -> Nat) (fun k => k) (fun n ih k => ih (k + 1)) 10) 32 == 42
    u1 = Name.simple("u").as_level_param()
    nat_rec = NAT.name.child("rec").const([u1])
    rec_extra = nat_rec.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(x.binder(NAT))(BVar(0)),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), x.binder(NAT))(
            BVar(1).app(NAT_ADD.app(BVar(0), LitNat.int(1))),
        ),
        LitNat.int(10),
        LitNat.int(32),
    )
    assert syntactic_eq(env.eval_scalar(rec_extra), LitNat.int(42))

    # def_eq caches M_WHNF for closed compound scalar comparisons
    with env.checker() as tc:
        from rpylean.machine import M_WHNF

        h = tc.machine.store.import_term(
            tri.app(LitNat.int(6), LitNat.int(7), LitNat.int(3)),
        )
        h45 = tc.machine.store.import_term(LitNat.int(45))
        assert tc.machine.def_eq(h, h45)
        assert tc.machine.store.memo(h, M_WHNF) == h45


def test_unused_binders_bvar_closure_and_canon_bit():
    """Unused lambda/let/Nat.casesOn binders skip argument/IH thunks, CBVar
    closures bind directly, and `_CANON_BIT` preserves level normalization."""
    from rpylean.machine import _canonical_const, _canonical_sort
    from rpylean.objects import Let, LevelMax, _CANON_BIT

    a, b, f, n, ih, x = names("a", "b", "f", "n", "ih", "x")
    # Function with unused first & third parameters and higher-order CBVar call:
    #   ho (a : Type) (f : Nat -> Nat -> Nat) (unused : Nat) (x : Nat) :=
    #     let dead := Nat.add 1 2; f x x
    bin_ty = arrow(NAT, NAT, NAT)
    ho = Name.simple("ho").definition(
        type=arrow(TYPE, bin_ty, NAT, NAT, NAT),
        value=fun(
            a.binder(TYPE),
            f.binder(bin_ty),
            b.binder(NAT),
            x.binder(NAT),
        )(
            Let(
                ih, NAT, NAT_ADD.app(LitNat.int(1), LitNat.int(2)),
                BVar(3).app(BVar(1), BVar(1)),
            ),
        ),
    )
    # Non-recursive Nat.rec (Nat.casesOn pattern): `ih` is unused!
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
    pred_or_99 = nat_rec.app(
        fun(n.binder(NAT))(NAT),
        LitNat.int(99),
        fun(n.binder(NAT), ih.binder(NAT))(BVar(1)),
        LitNat.int(43),
    )
    env = _bool_nat_env(extra=[ho])
    # Verify ho passes an opaque/stuck expression in unused positions without forcing it
    res = env.eval_scalar(
        ho.app(
            NAT,
            fun(x.binder(NAT), b.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0))),
            NAT,
            LitNat.int(21),
        ),
    )
    assert syntactic_eq(res, LitNat.int(42))
    assert syntactic_eq(env.eval_scalar(pred_or_99), LitNat.int(42))

    # `_CANON_BIT` fast path vs non-normal `LevelMax` normalization
    c_norm = Name.simple("Poly").const([LEVEL_ONE])
    assert (c_norm._packed & _CANON_BIT) != 0
    assert _canonical_const(c_norm) is c_norm
    max_raw = LevelMax(LEVEL_ZERO, LEVEL_ONE)
    c_raw = Name.simple("Poly").const([max_raw])
    assert (c_raw._packed & _CANON_BIT) == 0
    c_can = _canonical_const(c_raw)
    assert syntactic_eq(c_can, c_norm)
    assert (c_can._packed & _CANON_BIT) != 0
    s_raw = max_raw.sort()
    assert (s_raw._packed & _CANON_BIT) == 0
    s_can = _canonical_sort(s_raw)
    assert syntactic_eq(s_can, TYPE)
    assert (s_can._packed & _CANON_BIT) != 0


def test_eval_shl_overflow_proj_validation_and_succ_peeling():
    from rpylean._eval import CodeCache, _EvalBail, eval_whnf, lookup_env
    from rpython.rlib.rarithmetic import LONG_BIT
    from rpython.rlib.rbigint import rbigint

    env = _bool_nat_env()
    # Boundary shifts near signed word limit must match exact bigint arithmetic.
    for a_int, b_int in [
        (1, LONG_BIT - 3),
        (1, LONG_BIT - 2),
        (1, LONG_BIT - 1),
        (1, LONG_BIT),
        ((1 << (LONG_BIT - 4)), 3),
        ((1 << (LONG_BIT - 4)), 4),
    ]:
        expected = LitNat(rbigint.fromint(a_int).lshift(b_int))
        got = env.eval_scalar(NAT_SHIFT_LEFT.app(LitNat.int(a_int), LitNat.int(b_int)))
        assert syntactic_eq(got, expected), (a_int, b_int, got, expected)

    # Peeling Nat.succ chains in eval_closed_scalar
    assert syntactic_eq(env.eval_scalar(NAT_SUCC.app(NAT_SUCC.app(NAT_ZERO))), LitNat.int(2))
    assert syntactic_eq(
        env.eval_scalar(NAT_SUCC.app(NAT_ADD.app(LitNat.int(10), LitNat.int(31)))),
        LitNat.int(42),
    )

    # lookup_env with None or out-of-range index bails cleanly
    with pytest.raises(_EvalBail):
        lookup_env(None, 0)

    # KProj rejects wrong structure name and negative field index
    s1 = Name.simple("S1")
    s2 = Name.simple("S2")
    s1_mk = s1.child("mk").constructor(type=arrow(NAT, s1.const()))
    s1_ind = s1.structure(type=TYPE, constructor=s1_mk)
    s2_mk = s2.child("mk").constructor(type=arrow(NAT, s2.const()))
    s2_ind = s2.structure(type=TYPE, constructor=s2_mk)
    env2 = _bool_nat_env(extra=[s1_ind, s2_ind])
    cache = CodeCache(env2.declarations)
    with env2.checker() as tc:
        # Correct struct projection succeeds
        ok_code = cache.compile_expr(s1.proj(0, s1_mk.app(LitNat.int(7))), None)
        assert eval_whnf(ok_code, cache, tc).n == 7
        # Mismatched struct name bails cleanly
        bad_struct = cache.compile_expr(s2.proj(0, s1_mk.app(LitNat.int(7))), None)
        with pytest.raises(_EvalBail):
            eval_whnf(bad_struct, cache, tc)
        # Negative field_index bails at compile time
        with pytest.raises(_EvalBail):
            cache.compile_expr(s1.proj(-1, s1_mk.app(LitNat.int(7))), None)
