"""
Tests for the JIT scalar VM (`rpylean._scalar`).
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
    """String literals project to `VLitByteArray` and expand lazily through
    `ByteArray.data` -> `Array.mk UInt8 [UInt8.ofNat ...]`."""
    from rpylean.objects import BYTE_ARRAY, LitByteArray

    u = Name.simple("u")
    u_lvl = u.as_level_param()
    alpha, a, h, t = names("α", "a", "h", "t")
    List = Name.simple("List")
    type_u = u_lvl.succ().sort()
    alpha_fv = alpha.binder(type_u).fvar()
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
        levels=[u], type=arrow(type_u, type_u),
        constructors=[list_nil, list_cons],
        num_params=1, is_recursive=True,
    )

    Array = Name.simple("Array")
    array_u = Array.const([u_lvl])
    array_mk = Array.child("mk").constructor(
        levels=[u],
        type=forall(alpha_fv)(arrow(list_u.app(alpha_fv), array_u.app(alpha_fv))),
        num_params=1, cidx=0,
    )
    array_ind = Array.structure(
        levels=[u], type=arrow(type_u, type_u), constructor=array_mk, num_params=1,
    )

    UInt8 = Name.simple("UInt8")
    uint8_mk = UInt8.child("mk").constructor(type=arrow(NAT, UInt8.const()))
    uint8_ind = UInt8.structure(type=TYPE, constructor=uint8_mk)
    uint8_of_nat = UInt8.child("ofNat").definition(
        type=arrow(NAT, UInt8.const()),
        value=fun(a.binder(NAT))(uint8_mk.app(BVar(0))),
    )

    ByteArray = BYTE_ARRAY.name
    array_uint8 = Array.const([LEVEL_ZERO]).app(UInt8.const())
    ba_mk = ByteArray.child("mk").constructor(type=arrow(array_uint8, BYTE_ARRAY))
    ba_ind = ByteArray.structure(type=TYPE, constructor=ba_mk)

    String = Name.simple("String")
    str_of_ba = String.child("ofByteArray").constructor(
        type=arrow(BYTE_ARRAY, String.const()),
    )
    str_ind = String.structure(type=TYPE, constructor=str_of_ba)

    env = _bool_nat_env(extra=[
        list_ind, array_ind, uint8_ind, uint8_of_nat, ba_ind, str_ind,
    ])
    # ("AB".0) -> b"AB"; (b"AB".0.0) -> [UInt8.mk 65, UInt8.mk 66]
    lit = LitStr("AB")
    data = Array.proj(0, ByteArray.proj(0, String.proj(0, lit)))
    first_byte = UInt8.proj(0, List.proj(0, data))
    assert syntactic_eq(env.eval_scalar(first_byte), LitNat.int(ord("A")))
    # Second byte via tail projection -> 66 ('B') (reuses cached expansion).
    second_byte = UInt8.proj(0, List.proj(0, List.proj(1, data)))
    assert syntactic_eq(env.eval_scalar(second_byte), LitNat.int(ord("B")))

    # Direct LitByteArray projection and UTF-8 raw bytes ("\xc3\xa9" = "é").
    ba_data = Array.proj(0, ByteArray.proj(0, LitByteArray("\xc3\xa9")))
    b0 = UInt8.proj(0, List.proj(0, ba_data))
    b1 = UInt8.proj(0, List.proj(0, List.proj(1, ba_data)))
    assert syntactic_eq(env.eval_scalar(b0), LitNat.int(0xC3))
    assert syntactic_eq(env.eval_scalar(b1), LitNat.int(0xA9))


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
    with env.checker() as kc:
        from rpylean._kernel._ll import M_WHNF

        h = kc.arena.import_expr(
            tri.app(LitNat.int(6), LitNat.int(7), LitNat.int(3)),
        )
        h45 = kc.arena.import_expr(LitNat.int(45))
        assert kc.def_eq(h, h45)
        assert kc.arena.memo(h, M_WHNF) == h45


def test_unused_binders_bvar_closure_and_canon_bit():
    """Unused lambda/let/Nat.casesOn binders skip argument/IH thunks, CBVar
    closures bind directly, and `_CANON_BIT` preserves level normalization."""
    from rpylean._objects._exprs import (
        _CANON_BIT,
        _canonical_const,
        _canonical_sort,
    )
    from rpylean.objects import (
        Let,
        LevelMax,
    )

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
    from rpython.rlib.rarithmetic import LONG_BIT
    from rpython.rlib.rbigint import rbigint

    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import _EvalBail, lookup_env
    from rpylean._scalar._vm import eval_whnf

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
    cache = CodeCache(env2.store)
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


def test_prop_field_erasure():
    """Prop fields on non-Prop constructors are erased to `_V_ATOM` while
    Prop-inductive constructors keep their fields intact."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import (
        _V_ATOM,
        CLam,
        VCtor1,
        VCtor2,
        _EvalBail,
    )
    from rpylean._scalar._vm import eval_whnf
    from rpylean.objects import PROP

    p, n, h = names("p", "n", "h")
    # Non-Prop inductive with a Prop field: BoxProp (p : Prop) : Type
    #   BoxProp.mk (p : Prop) (val : Nat) (h : p) : BoxProp p
    p_fv = p.binder(type=PROP).fvar()
    box_name = Name.simple("BoxProp")
    box_mk = box_name.child("mk").constructor(
        type=forall(p_fv, n.binder(type=NAT), h.binder(type=p_fv))(box_name.app(p_fv)),
        num_params=1,
    )
    box_ind = box_name.structure(type=arrow(PROP, TYPE), constructor=box_mk, num_params=1)

    # Prop inductive with a Prop field: MyAcc (p : Prop) : Prop
    #   MyAcc.intro (p : Prop) (h : p) : MyAcc p
    acc_name = Name.simple("MyAcc")
    acc_intro = acc_name.child("intro").constructor(
        type=forall(p_fv, h.binder(type=p_fv))(acc_name.app(p_fv)),
        num_params=1,
    )
    acc_ind = acc_name.inductive(type=arrow(PROP, PROP), constructors=[acc_intro], num_params=1)

    # Non-Prop constructor whose ONLY field is Prop (like Decidable.isTrue)
    dec_name = Name.simple("MyDec")
    dec_true = dec_name.child("isTrue").constructor(
        type=forall(p_fv, h.binder(type=p_fv))(dec_name.app(p_fv)),
        cidx=0,
        num_params=1,
    )
    dec_ind = dec_name.inductive(type=arrow(PROP, TYPE), constructors=[dec_true], num_params=1)

    P_ax = Name.simple("P").axiom(type=PROP)
    hp_ax = Name.simple("hp").axiom(type=P_ax.const())

    env = _bool_nat_env(extra=[box_ind, acc_ind, dec_ind, P_ax, hp_ax])
    cache = CodeCache(env.store)
    box_cnode = cache.const_node(box_mk.const())
    acc_cnode = cache.const_node(acc_intro.const())
    dec_cnode = cache.const_node(dec_true.const())

    assert box_cnode.prop_field_mask == 2  # field 0 (Nat) kept, field 1 (Prop) erased
    assert acc_cnode.prop_field_mask == 0  # Prop inductive never erased
    assert dec_cnode.prop_field_mask == 1  # sole Prop field erased

    with env.checker() as tc:
        # Constructing BoxProp.mk P 42 hp puts _V_ATOM in field 1 and projects field 0 cleanly
        mk_expr = box_mk.app(P_ax.const(), LitNat.int(42), hp_ax.const())
        v = eval_whnf(cache.compile_expr(mk_expr, None), cache, tc)
        assert isinstance(v, VCtor2)
        assert v.f0.n == 42
        assert v.f1 is _V_ATOM

        # Decidable-like constructor with open proof argument still folds to constant CVal
        lam_dec = fun(h.binder(type=P_ax.const()))(dec_true.app(P_ax.const(), BVar(0)))
        lam_code = cache.compile_expr(lam_dec, None)
        assert isinstance(lam_code, CLam)
        assert not lam_code.uses_arg
        v_dec = eval_whnf(cache.compile_expr(lam_dec.app(hp_ax.const()), None), cache, tc)
        assert isinstance(v_dec, VCtor1)
        assert v_dec.f0 is _V_ATOM

        # Projecting the erased Prop field returns _V_ATOM; attempting to apply it bails cleanly
        proj_h = box_name.proj(1, mk_expr)
        assert eval_whnf(cache.compile_expr(proj_h, None), cache, tc) is _V_ATOM
        with pytest.raises(_EvalBail):
            eval_whnf(cache.compile_expr(proj_h.app(LitNat.int(0)), None), cache, tc)


def test_let_floating_full_laziness():
    """Non-trivial `let` bindings independent of inner lambda parameters float
    outside `CLam` so partial applications share their evaluated thunk."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import CLam, CLet, VClosure
    from rpylean._scalar._vm import eval_whnf
    from rpylean.objects import Let

    s, i, j, a, b, f_n = names("s", "i", "j", "a", "b", "f")
    # f (s i j : Nat) :=
    #   let a := s + 1
    #   let b := a * 2
    #   let c := i + j
    #   (b + c) + s
    f_def = f_n.definition(
        type=arrow(NAT, NAT, NAT, NAT),
        value=fun(s.binder(NAT), i.binder(NAT), j.binder(NAT))(
            Let(
                a, NAT, NAT_ADD.app(BVar(2), LitNat.int(1)),
                Let(
                    b, NAT, NAT_MUL.app(BVar(0), LitNat.int(2)),
                    Let(
                        Name.simple("c"), NAT, NAT_ADD.app(BVar(3), BVar(2)),
                        NAT_ADD.app(NAT_ADD.app(BVar(1), BVar(0)), BVar(5)),
                    ),
                ),
            ),
        ),
    )
    env = _bool_nat_env(extra=[f_def])
    cache = CodeCache(env.store)
    f_node = cache.const_node(f_def.const())
    body = cache.ensure_def_body(f_node)

    # Expect: λ s. let a := s + 1 in let b := a * 2 in λ i. λ j. let c := i + j in ...
    assert isinstance(body, CLam)
    assert isinstance(body.body, CLet)
    assert isinstance(body.body.body, CLet)
    assert isinstance(body.body.body.body, CLam)
    assert isinstance(body.body.body.body.body, CLam)

    # Partial application `let g := f 10 in g 1 2 + g 3 4`:
    # a = 11, b = 22, s = 10 -> g 1 2 = 22 + 3 + 10 = 35, g 3 4 = 22 + 7 + 10 = 39 -> 74
    g_n = Name.simple("g")
    partial_expr = Let(
        g_n, arrow(NAT, NAT, NAT), f_def.app(LitNat.int(10)),
        NAT_ADD.app(
            BVar(0).app(LitNat.int(1), LitNat.int(2)),
            BVar(0).app(LitNat.int(3), LitNat.int(4)),
        ),
    )
    assert syntactic_eq(env.eval_scalar(partial_expr), LitNat.int(74))
    # Direct saturated call also matches
    assert syntactic_eq(
        env.eval_scalar(f_def.app(LitNat.int(10), LitNat.int(1), LitNat.int(2))),
        LitNat.int(35),
    )

    # Verify the partial application's closure caches the floated thunks directly
    with env.checker() as tc:
        pcode = cache.compile_expr(f_def.app(LitNat.int(10)), None)
        clos = eval_whnf(pcode, cache, tc)
        assert isinstance(clos, VClosure)
        # env has [b_thunk, a_thunk, 10]
        b_th = clos.env.slot
        a_th = clos.env.prev.slot
        assert b_th.val is None and a_th.val is None
        # Force once via applying (1, 2)
        from rpylean._scalar._nodes import CApp, CVal
        app1 = CApp(CVal(clos), [cache.compile_expr(LitNat.int(1), None), cache.compile_expr(LitNat.int(2), None)])
        assert eval_whnf(app1, cache, tc).n == 35
        # Both floated thunks are now memoized on the shared closure!
        assert a_th.val.n == 11
        assert b_th.val.n == 22


def test_prop_mask_store_isolation_and_none_fallback():
    """Sequential reuse of a level-polymorphic declaration across Environments
    resets stale plan indices, and CodeCache(prop_masks=None) never crashes."""
    from rpylean._env._lookup import DeclStore
    from rpylean._scalar._code import CodeCache
    from rpylean.objects import LEVEL_ZERO, Sort

    u = Name.simple("u")
    u_lvl = u.level()
    alpha, x = names("alpha", "x")
    alpha_fv = alpha.binder(type=Sort(u_lvl)).fvar()
    poly_name = Name.simple("PolyBox")
    poly_mk = poly_name.child("mk").constructor(
        type=forall(alpha_fv, x.binder(type=alpha_fv))(poly_name.const([u_lvl]).app(alpha_fv)),
        levels=[u],
        num_params=1,
    )
    poly_ind = poly_name.structure(
        type=forall(alpha_fv)(Sort(u_lvl.succ())),
        constructor=poly_mk,
        levels=[u],
        num_params=1,
    )

    # First environment populates a level-dependent plan on `poly_mk` (dm <= -2).
    env1 = _bool_nat_env(extra=[poly_ind])
    c1 = CodeCache(env1.store)
    assert c1.const_node(poly_mk.const([LEVEL_ZERO])).prop_field_mask == 1
    assert poly_mk._prop_mask <= -2

    # CodeCache without prop_masks must not crash when seeing dm <= -2.
    c_no_store = CodeCache(DeclStore(env1.declarations, env1.dag, None))
    assert c_no_store.const_node(poly_mk.const([LEVEL_ZERO])).prop_field_mask == 0

    # Second environment resets stale plan index on registration and computes cleanly.
    env2 = _bool_nat_env(extra=[poly_ind])
    assert poly_mk._prop_mask == 0
    c2 = CodeCache(env2.store)
    assert c2.const_node(poly_mk.const([LEVEL_ZERO])).prop_field_mask == 1


def test_scalar_vm_check_limits_invoked_directly():
    """`_check_limits` calls `checker.check_limits()` directly (not double-masked
    through `tick_wall_time()`), so wall-time caps fire every 16,384 VM steps."""
    from rpylean._scalar._vm import _check_limits, eval_whnf
    from rpylean.exceptions import WallTimeExceeded

    n, ih, acc = names("n", "ih", "acc")
    env = _bool_nat_env()
    env.max_wall_time = 1e-9

    # 1. Direct single invocation of `_check_limits` fires immediately (would
    #    have been swallowed by `_WALL_TIME_SAMPLE_MASK = 1023` previously).
    with env.checker() as tc:
        tc.start_time -= 1.0
        with pytest.raises(WallTimeExceeded):
            _check_limits(tc)

    # 2. A 20,000-step Nat.rec loop (> 16,384, << 16.7M) triggers WallTimeExceeded.
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
    loop_expr = nat_rec.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(acc.binder(NAT))(BVar(0)),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), acc.binder(NAT))(
            BVar(1).app(NAT_ADD.app(BVar(0), LitNat.int(1))),
        ),
        LitNat.int(20000),
        LitNat.int(0),
    )
    cache = env.scalar_vm().code_cache
    code = cache.compile_expr(loop_expr, None)
    with env.checker() as tc:
        tc.start_time -= 1.0
        with pytest.raises(WallTimeExceeded):
            eval_whnf(code, cache, tc)


def test_scalar_vm_partial_definitions_bail_cleanly():
    """`SAFETY_PARTIAL` (including cyclic mutual definitions) compile to
    `_C_OPAQUE` and bail cleanly instead of looping inside `ScalarVM`."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import _C_OPAQUE
    from rpylean.objects import SAFETY_PARTIAL

    ping_n, pong_n, pval_n, x = names("ping", "pong", "pval", "x")
    ping = ping_n.definition(
        type=NAT, value=pong_n.const(),
        safety=SAFETY_PARTIAL, all=[ping_n, pong_n],
    )
    pong = pong_n.definition(
        type=NAT, value=ping_n.const(),
        safety=SAFETY_PARTIAL, all=[ping_n, pong_n],
    )
    pval = pval_n.definition(
        type=NAT, value=LitNat.int(42),
        safety=SAFETY_PARTIAL,
    )
    env = _bool_nat_env(extra=[ping, pong, pval])
    cache = CodeCache(env.store)
    assert cache.const_node(ping.const()) is _C_OPAQUE
    assert cache.const_node(pong.const()) is _C_OPAQUE
    assert cache.const_node(pval.const()) is _C_OPAQUE

    # Forcing any SAFETY_PARTIAL def (simple or cyclic mutual) bails cleanly.
    assert env.eval_scalar(pval.const()) is None
    assert env.eval_scalar(ping.const()) is None
    assert env.eval_scalar(NAT_ADD.app(ping.const(), LitNat.int(1))) is None

    # Unused partial argument in a call-by-need lambda is not forced.
    unused = fun(x.binder(NAT))(LitNat.int(42)).app(ping.const())
    assert syntactic_eq(env.eval_scalar(unused), LitNat.int(42))


def test_compile_dag_and_compile_expr_id_parity():
    """`compile_dag` and `compile_expr_id` produce matching `CodeNode` graphs
    and identical evaluation results across `App`, `CCtor` (with `Prop`
    erasure), `Lambda` (with let-floating), `Let`, `Proj`, closed subterms,
    literals, and error bails."""
    from rpylean._objects._dag import FlatDAG
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import (
        _C_ATOM,
        _V_ATOM,
        CApp,
        CBVar,
        CFullCtor,
        CLam,
        CLet,
        CProj,
        CThunk,
        CVal,
        Thunk,
        VBigNat,
        VClosedAtom,
        VCtor0,
        VCtor1,
        VCtor2,
        VLitStr,
        VSmallNat,
        _EvalBail,
    )
    from rpylean._scalar._vm import eval_whnf
    from rpylean.objects import PROP, Let

    p, n, h, x, y, a = names("p", "n", "h", "x", "y", "a")
    p_fv = p.binder(type=PROP).fvar()

    # Non-Prop structure with a Nat field and a Prop field.
    box_name = Name.simple("BoxProp")
    box_mk = box_name.child("mk").constructor(
        type=forall(p_fv, n.binder(type=NAT), h.binder(type=p_fv))(
            box_name.app(p_fv),
        ),
        num_params=1,
    )
    box_ind = box_name.structure(
        type=arrow(PROP, TYPE), constructor=box_mk, num_params=1,
    )

    # Non-Prop constructor whose only field is Prop (Decidable.isTrue pattern).
    dec_name = Name.simple("MyDec")
    dec_true = dec_name.child("isTrue").constructor(
        type=forall(p_fv, h.binder(type=p_fv))(dec_name.app(p_fv)),
        cidx=0,
        num_params=1,
    )
    dec_ind = dec_name.inductive(
        type=arrow(PROP, TYPE), constructors=[dec_true], num_params=1,
    )

    # Multi-argument user definition.
    tri = Name.simple("tri").definition(
        type=arrow(NAT, NAT, NAT, NAT),
        value=fun(x.binder(NAT), y.binder(NAT), n.binder(NAT))(
            NAT_ADD.app(NAT_MUL.app(BVar(2), BVar(1)), BVar(0)),
        ),
    )

    P_ax = Name.simple("P").axiom(type=PROP)
    hp_ax = Name.simple("hp").axiom(type=P_ax.const())

    env = _bool_nat_env(extra=[box_ind, dec_ind, tri, P_ax, hp_ax])
    cache = CodeCache(env.store)

    def _assert_val_eq(va, vb):
        assert type(va) is type(vb)
        if isinstance(va, VSmallNat):
            assert va.n == vb.n
        elif isinstance(va, VBigNat):
            assert va.big.eq(vb.big)
        elif isinstance(va, VLitStr):
            assert va.lit.val == vb.lit.val
        elif isinstance(va, VCtor0):
            assert va.ctor_node is vb.ctor_node
        elif isinstance(va, VCtor1):
            assert va.ctor_node is vb.ctor_node
            _assert_slot_eq(va.f0, vb.f0)
        elif isinstance(va, VCtor2):
            assert va.ctor_node is vb.ctor_node
            _assert_slot_eq(va.f0, vb.f0)
            _assert_slot_eq(va.f1, vb.f1)
        elif isinstance(va, VClosedAtom):
            assert isinstance(vb, VClosedAtom)
        else:
            assert va is vb

    def _assert_slot_eq(sa, sb):
        assert type(sa) is type(sb)
        if isinstance(sa, Thunk):
            assert sa.env is None and sb.env is None
            _assert_code_eq(sa.code, sb.code)
        else:
            _assert_val_eq(sa, sb)

    def _assert_code_eq(ca, cb):
        assert type(ca) is type(cb)
        assert ca.tag == cb.tag
        assert ca._bvar_mask == cb._bvar_mask
        if isinstance(ca, CThunk):
            _assert_code_eq(ca.thunk.code, cb.thunk.code)
        elif isinstance(ca, CApp):
            _assert_code_eq(ca.fn, cb.fn)
            assert len(ca.args) == len(cb.args)
            for aa, ab in zip(ca.args, cb.args):
                _assert_code_eq(aa, ab)
        elif isinstance(ca, CLam):
            assert ca.uses_arg == cb.uses_arg
            assert ca.memo_eligible == cb.memo_eligible
            assert ca.memo_fin == cb.memo_fin
            assert (ca.closed_val is None) == (cb.closed_val is None)
            _assert_code_eq(ca.body, cb.body)
        elif isinstance(ca, CLet):
            assert ca.uses_val == cb.uses_val
            _assert_code_eq(ca.val_code, cb.val_code)
            _assert_code_eq(ca.body, cb.body)
        elif isinstance(ca, CProj):
            assert ca.struct_id == cb.struct_id
            assert ca.field_idx == cb.field_idx
            _assert_code_eq(ca.struct_code, cb.struct_code)
        elif isinstance(ca, CFullCtor):
            assert ca.ctor_node is cb.ctor_node
            assert len(ca.field_codes) == len(cb.field_codes)
            for fa, fb in zip(ca.field_codes, cb.field_codes):
                _assert_code_eq(fa, fb)
        elif isinstance(ca, CBVar):
            assert ca.idx == cb.idx
        elif isinstance(ca, CVal):
            _assert_val_eq(ca.val, cb.val)
        else:
            assert ca is cb

    def _compile_both(kc, expr):
        dag = FlatDAG.new_interning(64)
        try:
            nid = dag.intern_expr(expr)
            assert nid >= 0
            dag_code = cache.compile_dag(dag, nid, None)
        finally:
            dag.free()
        eid_code = cache.compile_expr_id(kc.arena, kc.arena.import_expr(expr))
        return dag_code, eid_code

    nested_closed_app = NAT_ADD.app(
        NAT_ADD.app(LitNat.int(10), LitNat.int(5)),
        NAT_ADD.app(LitNat.int(20), LitNat.int(7)),
    )
    shared_sub = NAT_ADD.app(LitNat.int(10), LitNat.int(11))
    shared_diamond = NAT_ADD.app(shared_sub, shared_sub)
    tri_app = tri.app(LitNat.int(6), LitNat.int(7), LitNat.int(3))
    box_closed_lit = box_mk.app(P_ax.const(), LitNat.int(42), hp_ax.const())
    box_closed_app = box_mk.app(
        P_ax.const(), NAT_ADD.app(LitNat.int(10), LitNat.int(32)), hp_ax.const(),
    )
    lam_dec_erased = fun(h.binder(type=P_ax.const()))(
        dec_true.app(P_ax.const(), BVar(0)),
    )
    lam_box_open = fun(x.binder(NAT))(
        box_mk.app(P_ax.const(), BVar(0), hp_ax.const()),
    )
    lam_let_float = fun(x.binder(NAT), y.binder(NAT))(
        Let(
            a, NAT, NAT_ADD.app(BVar(1), LitNat.int(1)),
            NAT_ADD.app(BVar(0), BVar(1)),
        ),
    )
    lam_fin_box = fun(x.binder(box_name.const().app(P_ax.const())))(
        box_name.proj(0, BVar(0)),
    )
    lam_sort_arg = fun(x.binder(TYPE))(BVar(0))
    lam_forall_arg = fun(x.binder(arrow(NAT, NAT)))(BVar(0).app(LitNat.int(0)))
    lam_poly_arg = fun(a.binder(TYPE), x.binder(BVar(0)))(BVar(0))
    let_closed_val = Let(
        x, NAT, NAT_ADD.app(LitNat.int(10), LitNat.int(11)),
        NAT_ADD.app(BVar(0), BVar(0)),
    )
    proj_val = box_name.proj(0, box_closed_app)
    proj_prop = box_name.proj(1, box_closed_lit)
    succ_folded = NAT_SUCC.app(NAT_SUCC.app(LitNat.int(5)))

    # (expr, dag_wraps_root_in_thunk, expected_eval_nat_or_None)
    cases = [
        (nested_closed_app, True, 42),
        (shared_diamond, True, 42),
        (tri_app, True, 45),
        (box_closed_lit, False, None),
        (box_closed_app, False, None),
        (lam_dec_erased, False, None),
        (lam_box_open, False, None),
        (lam_let_float, False, None),
        (lam_fin_box, False, None),
        (lam_sort_arg, False, None),
        (lam_forall_arg, False, None),
        (lam_poly_arg, False, None),
        (lam_let_float.app(LitNat.int(10), LitNat.int(31)), True, 42),
        (let_closed_val, True, 42),
        (proj_val, True, 42),
        (proj_prop, True, None),
        (succ_folded, False, 7),
        (BOOL_TRUE, False, None),
        (BOOL_FALSE, False, None),
        (NAT_ZERO, False, 0),
        (LitNat.long(1 << 80), False, None),
        (LitStr("hi"), False, None),
        (TYPE, False, None),
        (arrow(NAT, NAT), False, None),
    ]

    with env.checker() as tc:
        for expr, dag_root_thunk, expected_nat in cases:
            dag_code, eid_code = _compile_both(tc, expr)
            if dag_root_thunk:
                assert isinstance(dag_code, CThunk)
                assert not isinstance(eid_code, CThunk)
                _assert_code_eq(dag_code.thunk.code, eid_code)
            else:
                _assert_code_eq(dag_code, eid_code)

            # Closed subterms inside CApp / CLet are CThunk-wrapped on both paths.
            if expr is nested_closed_app:
                assert isinstance(eid_code, CApp)
                assert isinstance(eid_code.args[0], CThunk)
                assert isinstance(eid_code.args[1], CThunk)
            elif expr is shared_diamond:
                assert isinstance(eid_code, CApp)
                assert isinstance(eid_code.args[0], CThunk)
                assert eid_code.args[0] is eid_code.args[1]
                assert dag_code.thunk.code.args[0] is dag_code.thunk.code.args[1]
            elif expr is let_closed_val:
                assert isinstance(eid_code, CLet)
                assert isinstance(eid_code.val_code, CThunk)
            elif expr is lam_dec_erased:
                assert isinstance(eid_code, CLam) and not eid_code.uses_arg
                assert isinstance(eid_code.body, CVal)
                assert isinstance(eid_code.body.val, VCtor1)
                assert eid_code.body.val.f0 is _V_ATOM
            elif expr is lam_box_open:
                assert isinstance(eid_code, CLam) and eid_code.uses_arg
                assert isinstance(eid_code.body, CFullCtor)
                assert eid_code.body.field_codes[1] is _C_ATOM
            elif expr is lam_let_float:
                assert isinstance(eid_code, CLam)
                assert isinstance(eid_code.body, CLet)
                assert isinstance(eid_code.body.body, CLam)
            elif expr is lam_fin_box:
                assert isinstance(eid_code, CLam) and eid_code.memo_eligible is True
            elif expr is lam_sort_arg or expr is lam_forall_arg:
                assert isinstance(eid_code, CLam) and eid_code.memo_eligible is False
            elif expr is lam_poly_arg:
                assert isinstance(eid_code, CLam) and eid_code.memo_eligible is False
                assert isinstance(eid_code.body, CLam) and eid_code.body.memo_eligible is True

            # Evaluate non-lambda expressions through both compiled CodeNodes.
            if not isinstance(eid_code, CLam):
                v_dag = eval_whnf(dag_code, cache, tc)
                v_eid = eval_whnf(eid_code, cache, tc)
                _assert_val_eq(v_dag, v_eid)
                if expected_nat is not None:
                    assert isinstance(v_dag, VSmallNat)
                    assert v_dag.n == expected_nat
                if expr is proj_prop:
                    assert v_dag is _V_ATOM

        # Negative projection index raises `_EvalBail` identically on both paths.
        bad_proj = box_name.proj(-1, box_closed_lit)
        with pytest.raises(_EvalBail):
            cache.compile_expr(bad_proj, None)
        with pytest.raises(_EvalBail):
            cache.compile_expr_id(tc.arena, tc.arena.import_expr(bad_proj))


def test_compile_dag_level_substitution_poly_consts():
    """`compile_dag` substitutes universe parameters across 0-, 1-, and 2-level
    constants without mutating shared `FlatDAG` level tables."""
    from rpylean._objects._dag import FlatDAG
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._vm import eval_whnf

    u, v = names("u", "v")
    u_l, v_l = u.level(), v.level()
    c1 = Name.simple("Poly1").definition(
        type=NAT, value=LitNat.int(19), levels=[u],
    )
    c2 = Name.simple("Poly2").definition(
        type=NAT, value=LitNat.int(23), levels=[u, v],
    )
    env = _bool_nat_env(extra=[c1, c2])
    cache = CodeCache(env.store)

    body_expr = NAT_ADD.app(
        c1.const([u_l]),
        c2.const([u_l, v_l]),
    )
    dag = FlatDAG.new_interning(32)
    try:
        nid = dag.intern_expr(body_expr)
        assert nid > 0
        code = cache.compile_dag(dag, nid, [u, v], [LEVEL_ZERO, LEVEL_ONE])
        with env.checker() as tc:
            val = eval_whnf(code, cache, tc)
            assert val.n == 42
    finally:
        dag.free()


def test_num_name_structure_proj_and_recursor():
    """`NumName` structures, inductives, and constructors intern consistently
    in `CodeCache` for both `CProj` and `CRec` / `CCtor` matching."""
    from rpython.rlib.rbigint import rbigint

    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import _EvalBail
    from rpylean._scalar._vm import eval_whnf

    a, b, c, s = names("a", "b", "c", "s")

    # Structure with NumName inductive (`S.1`) and NumName constructor (`S.1.0`).
    s_name = Name.simple("S").num_child_int(1)
    s_mk = s_name.num_child_int(0).constructor(
        type=arrow(NAT, NAT, s_name.const()), cidx=0,
    )
    s_ind = s_name.structure(type=TYPE, constructor=s_mk)

    # Multi-constructor NumName inductive (`E.2`) covering VCtor0/1/2/N rules.
    e_name = Name.simple("E").num_child_int(2)
    e_c0 = e_name.num_child_int(0).constructor(type=e_name.const(), cidx=0)
    e_c1 = e_name.num_child_int(1).constructor(type=arrow(NAT, e_name.const()), cidx=1)
    e_c2 = e_name.num_child_int(2).constructor(
        type=arrow(NAT, NAT, e_name.const()), cidx=2,
    )
    e_c3 = e_name.num_child_int(3).constructor(
        type=arrow(NAT, NAT, NAT, e_name.const()), cidx=3,
    )
    e_ind = e_name.inductive(type=TYPE, constructors=[e_c0, e_c1, e_c2, e_c3])

    # Big NumName (> machine word) structure and constructor.
    big_idx = rbigint.fromint(1).lshift(80)
    big_name = Name.simple("BigS").num_child(big_idx)
    big_mk = big_name.num_child(big_idx).constructor(
        type=arrow(NAT, big_name.const()), cidx=0,
    )
    big_ind = big_name.structure(type=TYPE, constructor=big_mk)

    env = _bool_nat_env(extra=[s_ind, e_ind, big_ind])
    env.add_recursors(s_ind)
    env.add_recursors(e_ind)
    env.add_recursors(big_ind)

    # CProj on `S.1` with freshly constructed equal `NumName`s.
    s_val = s_mk.app(LitNat.int(17), LitNat.int(25))
    assert syntactic_eq(
        env.eval_scalar(Name.from_str("S.1").proj(0, s_val)),
        LitNat.int(17),
    )
    assert syntactic_eq(
        env.eval_scalar(Name.simple("S").num_child(rbigint.fromint(1)).proj(1, s_val)),
        LitNat.int(25),
    )

    # Wrong NumName structure index bails cleanly on CProj.
    cache = CodeCache(env.store)
    with env.checker() as tc:
        bad_proj = cache.compile_expr(
            Name.simple("S").num_child_int(99).proj(0, s_val), None,
        )
        with pytest.raises(_EvalBail):
            eval_whnf(bad_proj, cache, tc)

    # CRec + CCtor on `S.1`.
    s_rec = Name.from_str("S.1").child("rec").const([LEVEL_ONE])
    rec_s = s_rec.app(
        fun(s.binder(s_name.const()))(NAT),
        fun(a.binder(NAT), b.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0))),
        s_val,
    )
    assert syntactic_eq(env.eval_scalar(rec_s), LitNat.int(42))

    # CRec + CCtor across 0-, 1-, 2-, and 3-field NumName constructors.
    e_rec = Name.from_str("E.2").child("rec").const([LEVEL_ONE])
    e_motive = fun(s.binder(e_name.const()))(NAT)
    e_m0 = LitNat.int(7)
    e_m1 = fun(a.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1)))
    e_m2 = fun(a.binder(NAT), b.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0)))
    e_m3 = fun(a.binder(NAT), b.binder(NAT), c.binder(NAT))(
        NAT_ADD.app(NAT_ADD.app(BVar(2), BVar(1)), BVar(0)),
    )
    assert syntactic_eq(
        env.eval_scalar(e_rec.app(e_motive, e_m0, e_m1, e_m2, e_m3, e_c0.const())),
        LitNat.int(7),
    )
    assert syntactic_eq(
        env.eval_scalar(
            e_rec.app(e_motive, e_m0, e_m1, e_m2, e_m3, e_c1.app(LitNat.int(41))),
        ),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(
            e_rec.app(
                e_motive, e_m0, e_m1, e_m2, e_m3,
                e_c2.app(LitNat.int(20), LitNat.int(22)),
            ),
        ),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(
            e_rec.app(
                e_motive, e_m0, e_m1, e_m2, e_m3,
                e_c3.app(LitNat.int(10), LitNat.int(12), LitNat.int(20)),
            ),
        ),
        LitNat.int(42),
    )

    # Big NumName CProj and CRec.
    big_val = big_mk.app(LitNat.int(42))
    big_fresh = Name.simple("BigS").num_child(rbigint.fromint(1).lshift(80))
    assert syntactic_eq(env.eval_scalar(big_fresh.proj(0, big_val)), LitNat.int(42))
    big_rec = big_fresh.child("rec").const([LEVEL_ONE])
    assert syntactic_eq(
        env.eval_scalar(
            big_rec.app(
                fun(s.binder(big_name.const()))(NAT),
                fun(a.binder(NAT))(BVar(0)),
                big_val,
            ),
        ),
        LitNat.int(42),
    )

    # Identical intern IDs in the VM's CodeCache for equal NumNames.
    vm_cache = env.scalar_vm().code_cache
    assert (
        vm_cache._intern_id(vm_cache._induct_ids, Name.from_str("S.1"))
        == vm_cache._intern_id(vm_cache._induct_ids, s_name)
    )
    assert (
        vm_cache._intern_id(vm_cache._ctor_ids, Name.from_str("S.1.0"))
        == vm_cache._intern_id(vm_cache._ctor_ids, s_mk.name)
    )


def test_bind_rec_rule_nfields_validation_and_partial_lam():
    """`_bind_rec_rule` validates `nfields` across `VCtor0`/`1`/`2`/`N` on
    both the full-prefix and partial-prefix (`i < keep`) branches."""
    from rpylean._scalar._nodes import (
        CTOR_NORMAL,
        ArgNode,
        CBVar,
        CCtor,
        CLam,
        VCtor,
        VCtor0,
        VCtor1,
        VCtor2,
        VCtorN,
        VSmallNat,
        _EvalBail,
    )
    from rpylean._scalar._vm import _bind_rec_rule

    c0 = CCtor(0, 0, 0, 0, 0, CTOR_NORMAL)
    c1 = CCtor(1, 1, 0, 0, 1, CTOR_NORMAL)
    c2 = CCtor(2, 2, 0, 0, 2, CTOR_NORMAL)
    c3 = CCtor(3, 3, 0, 0, 3, CTOR_NORMAL)
    v0 = VCtor0(c0)
    v1 = VCtor1(c1, VSmallNat(10))
    v2 = VCtor2(c2, VSmallNat(10), VSmallNat(20))
    v3 = VCtorN(c3, [VSmallNat(10), VSmallNat(20), VSmallNat(30)])
    vbare = VCtor(c0)
    p0, p1 = VSmallNat(1), VSmallNat(2)
    prefix = [p0, p1]
    trail_val = VSmallNat(99)
    trailing = ArgNode(trail_val, None)

    rhs_full = CLam(CLam(CBVar(0)))
    rhs_short = CLam(CBVar(0))

    for rhs in [rhs_full, rhs_short]:
        for val, bad_nfields in [
            (v0, 1),
            (v1, 0),
            (v1, 2),
            (v2, 1),
            (v2, 3),
            (v3, 2),
            (v3, 4),
            (vbare, 0),
        ]:
            with pytest.raises(_EvalBail):
                _bind_rec_rule(rhs, prefix, 2, val, bad_nfields, trailing)

    def _arg_list(node):
        out = []
        while node is not None:
            out.append(node.slot)
            node = node.tail
        return out

    for val, nf, expected_fields in [
        (v0, 0, []),
        (v1, 1, [v1.f0]),
        (v2, 2, [v2.f0, v2.f1]),
        (v3, 3, v3.fields),
    ]:
        code, env, args = _bind_rec_rule(rhs_short, prefix, 2, val, nf, trailing)
        assert code is rhs_short.body
        assert env.slot is p0
        assert _arg_list(args) == [p1] + expected_fields + [trail_val]


def test_quot_lift_and_nat_succ_peeling_bails():
    """`Quot.lift` reduces through `TAG_QUOT_LIFT` and `_peel_nat_succ` peels
    runtime `Nat.succ` chains while bailing cleanly on non-`Nat.succ` 1-field
    constructors."""
    from rpylean.objects import Quotient

    u, v, x = names("u", "v", "x")
    Quot = Name.simple("Quot")
    quot_mk = Quot.child("mk").quotient(
        levels=[u], kind=Quotient.KIND_CTOR, type=TYPE,
    )
    quot_lift = Quot.child("lift").quotient(
        levels=[u, v], kind=Quotient.KIND_LIFT, type=TYPE,
    )
    box = Name.simple("Box")
    box_mk = box.child("mk").constructor(type=arrow(NAT, box.const()), cidx=0)
    box_ind = box.structure(type=TYPE, constructor=box_mk)

    env = _bool_nat_env(extra=[quot_mk, quot_lift, box_ind])

    # Quot.lift reduction (exact 6 args and with trailing extra arg).
    q_mk_0 = quot_mk.const([LEVEL_ZERO])
    q_lift_00 = quot_lift.const([LEVEL_ZERO, LEVEL_ZERO])
    f_inc = fun(x.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1)))
    q_val = q_mk_0.app(NAT, TYPE, LitNat.int(41))
    assert syntactic_eq(
        env.eval_scalar(q_lift_00.app(NAT, TYPE, NAT, f_inc, TYPE, q_val)),
        LitNat.int(42),
    )
    f_add = fun(x.binder(NAT), u.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0)))
    assert syntactic_eq(
        env.eval_scalar(
            q_lift_00.app(
                NAT, TYPE, arrow(NAT, NAT), f_add, TYPE, q_val, LitNat.int(1),
            ),
        ),
        LitNat.int(42),
    )
    # Under-applied Quot.lift (< 6 args) bails cleanly.
    assert env.eval_scalar(q_lift_00.app(NAT, TYPE, NAT, f_inc, TYPE)) is None

    # Runtime Nat.succ peeling in KNatOp1, KNatOp2, KNatSucc, and Nat.rec.
    succ_rt = NAT_SUCC.app(NAT_ADD.app(LitNat.int(1), LitNat.int(2)))
    assert syntactic_eq(
        env.eval_scalar(NAT_ADD.app(succ_rt, LitNat.int(38))),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(NAT_ADD.app(LitNat.int(37), NAT_SUCC.app(succ_rt))),
        LitNat.int(42),
    )
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
    assert syntactic_eq(
        env.eval_scalar(
            nat_rec.app(
                fun(x.binder(NAT))(NAT),
                LitNat.int(0),
                fun(x.binder(NAT), u.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
                succ_rt,
            ),
        ),
        LitNat.int(4),
    )

    # Non-Nat.succ 1-field constructor bails in KNatOp1/KNatOp2/KNatSucc/Nat.rec.
    box_val = box_mk.app(LitNat.int(5))
    assert env.eval_scalar(NAT_ADD.app(box_val, LitNat.int(1))) is None
    assert env.eval_scalar(NAT_ADD.app(LitNat.int(1), box_val)) is None
    assert env.eval_scalar(NAT_ADD.app(NAT_SUCC.app(box_val), LitNat.int(1))) is None
    assert (
        env.eval_scalar(
            nat_rec.app(
                fun(x.binder(NAT))(NAT),
                LitNat.int(0),
                fun(x.binder(NAT), u.binder(NAT))(BVar(0)),
                box_val,
            ),
        )
        is None
    )


def _eq_env(extra=None):
    """Environment with Bool, Nat, standard `Eq`/`Eq.refl`/`Eq.rec`/`Eq.ndrec`/`Eq.ndrecOn`."""
    from rpylean.objects import PROP, RecRule

    u, v = names("u", "v")
    u_l, v_l = u.level(), v.level()
    alpha, a, b, h, motive, m = names("α", "a", "b", "h", "motive", "m")
    alpha_fv = alpha.binder(u_l.sort()).fvar()
    a_fv = a.binder(alpha_fv).fvar()
    b_fv = b.binder(alpha_fv).fvar()
    Eq = Name.simple("Eq")
    eq_u = Eq.const([u_l])
    eq_refl = Eq.child("refl").constructor(
        levels=[u],
        type=forall(alpha_fv, a_fv)(eq_u.app(alpha_fv, a_fv, a_fv)),
        cidx=0,
        num_params=2,
    )
    eq_ind = Eq.inductive(
        levels=[u],
        type=forall(alpha_fv, a_fv, b_fv)(PROP),
        constructors=[eq_refl],
        num_params=2,
        num_indices=1,
        is_k=True,
    )
    motive_ty = forall(b_fv, h.binder(eq_u.app(alpha_fv, a_fv, b_fv)))(v_l.sort())
    motive_fv = motive.binder(motive_ty).fvar()
    refl_val = eq_refl.const([u_l]).app(alpha_fv, a_fv)
    m_fv = m.binder(motive_fv.app(a_fv, refl_val)).fvar()
    h_fv = h.binder(eq_u.app(alpha_fv, a_fv, b_fv)).fvar()
    eq_rec = Eq.child("rec").recursor(
        levels=[v, u],
        type=forall(alpha_fv, a_fv, motive_fv, m_fv, b_fv, h_fv)(
            motive_fv.app(b_fv, h_fv),
        ),
        all=[Eq],
        num_params=2,
        num_motives=1,
        num_minors=1,
        num_indices=1,
        rules=[
            RecRule(
                ctor_name=eq_refl.name,
                num_fields=0,
                rhs=fun(alpha_fv, a_fv, motive_fv, m_fv)(m_fv),
            ),
        ],
        k=True,
    )
    nd_motive_fv = motive.binder(arrow(alpha_fv, v_l.sort())).fvar()
    nd_m_fv = m.binder(nd_motive_fv.app(a_fv)).fvar()
    eq_ndrec = Eq.child("ndrec").definition(
        levels=[v, u],
        type=forall(alpha_fv, a_fv, nd_motive_fv, nd_m_fv, b_fv, h_fv)(
            nd_motive_fv.app(b_fv),
        ),
        value=fun(alpha_fv, a_fv, nd_motive_fv, nd_m_fv, b_fv, h_fv)(
            eq_rec.const([v_l, u_l]).app(
                alpha_fv,
                a_fv,
                fun(b.binder(alpha_fv), h.binder(eq_u.app(alpha_fv, a_fv, BVar(0))))(
                    nd_motive_fv.app(BVar(1)),
                ),
                nd_m_fv,
                b_fv,
                h_fv,
            ),
        ),
    )
    eq_ndrec_on = Eq.child("ndrecOn").definition(
        levels=[v, u],
        type=forall(alpha_fv, a_fv, nd_motive_fv, b_fv, h_fv, nd_m_fv)(
            nd_motive_fv.app(b_fv),
        ),
        value=fun(alpha_fv, a_fv, nd_motive_fv, b_fv, h_fv, nd_m_fv)(
            eq_ndrec.const([v_l, u_l]).app(
                alpha_fv, a_fv, nd_motive_fv, nd_m_fv, b_fv, h_fv,
            ),
        ),
    )
    decls = [eq_ind, eq_rec, eq_ndrec, eq_ndrec_on]
    if extra:
        decls.extend(extra)
    return _bool_nat_env(extra=decls), Eq, eq_refl, eq_rec, eq_ndrec, eq_ndrec_on


def test_eq_rec_klike_soundness_and_edge_cases():
    """K-like `Eq.rec` in `ScalarVM` reduces on concrete equal indices (Nat,
    BigNat, `Nat.succ`, Prop-erased structures, `VInduct`, `VClosedAtom`) while
    refusing unequal indices, functions, open `ForAll`s, and forged `Eq.rec`."""
    from rpylean._scalar._code import CodeCache
    from rpylean.objects import PROP, Let, RecRule

    x, y, p, h, n = names("x", "y", "p", "h", "n")
    u = Name.simple("u")
    u_l = u.level()
    eq0 = Name.simple("Eq").const([LEVEL_ONE])
    eq_type = Name.simple("Eq").const([LEVEL_ONE.succ()])
    eq_rec_11 = Name.simple("Eq").child("rec").const([LEVEL_ONE, LEVEL_ONE])
    eq_rec_12 = Name.simple("Eq").child("rec").const([LEVEL_ONE, LEVEL_ONE.succ()])
    eq_refl_1 = Name.simple("Eq").child("refl").const([LEVEL_ONE])

    # Non-Prop structure with a Nat field and a Prop field (Fin.mk pattern).
    P_ax = Name.simple("P").axiom(type=PROP)
    hp1 = Name.simple("hp1").axiom(type=P_ax.const())
    hp2 = Name.simple("hp2").axiom(type=P_ax.const())
    fin_name = Name.simple("MyFin")
    fin_mk = fin_name.child("mk").constructor(
        type=forall(n.binder(NAT), x.binder(NAT), h.binder(P_ax.const()))(
            fin_name.const().app(BVar(2)),
        ),
        num_params=1,
        cidx=0,
    )
    fin_ind = fin_name.structure(
        type=arrow(NAT, TYPE), constructor=fin_mk, num_params=1,
    )
    zmod2 = Name.simple("MyZMod2").definition(
        type=TYPE, value=fin_name.const().app(LitNat.int(2)),
    )

    # Adversarial TypeBox holding a Type field (NOT a Prop field!).
    tbox_name = Name.simple("TypeBox")
    tbox_mk = tbox_name.child("mk").constructor(
        type=arrow(TYPE, tbox_name.const()), cidx=0,
    )
    tbox_ind = tbox_name.structure(
        type=LEVEL_ONE.succ().sort(), constructor=tbox_mk,
    )
    wrap_open = Name.simple("wrapOpen").definition(
        type=arrow(TYPE, tbox_name.const()),
        value=fun(x.binder(TYPE))(tbox_mk.app(arrow(BVar(0), BVar(0)))),
    )

    # Axiomatic equality proofs (opaque in ScalarVM).
    ax_0_0 = Name.simple("ax_0_0").axiom(type=eq0.app(NAT, LitNat.int(0), LitNat.int(0)))
    ax_0_1 = Name.simple("ax_0_1").axiom(type=eq0.app(NAT, LitNat.int(0), LitNat.int(1)))
    ax_succ = Name.simple("ax_succ").axiom(
        type=eq0.app(NAT, NAT_SUCC.app(LitNat.int(0)), LitNat.int(1)),
    )
    big70 = LitNat.long(1 << 70)
    ax_big = Name.simple("ax_big").axiom(type=eq0.app(NAT, big70, big70))
    # 2^62 computed via small-int addition (`VSmallNat`) vs literal (`VBigNat`).
    half62 = LitNat.long(1 << 61)
    big62 = LitNat.long(1 << 62)
    ax_mixed62 = Name.simple("ax_mixed62").axiom(
        type=eq0.app(NAT, NAT_ADD.app(half62, half62), big62),
    )
    fin_0a = fin_mk.app(LitNat.int(2), LitNat.int(0), hp1.const())
    fin_0b = fin_mk.app(LitNat.int(2), NAT_ADD.app(LitNat.int(0), LitNat.int(0)), hp2.const())
    fin_1 = fin_mk.app(LitNat.int(2), LitNat.int(1), hp2.const())
    ax_fin_eq = Name.simple("ax_fin_eq").axiom(
        type=eq0.app(fin_name.const().app(LitNat.int(2)), fin_0a, fin_0b),
    )
    ax_fin_neq = Name.simple("ax_fin_neq").axiom(
        type=eq0.app(fin_name.const().app(LitNat.int(2)), fin_0a, fin_1),
    )
    id_fn = fun(x.binder(NAT))(BVar(0))
    ax_fn = Name.simple("ax_fn").axiom(type=eq0.app(arrow(NAT, NAT), id_fn, id_fn))
    ax_wrap_bad = Name.simple("ax_wrap_bad").axiom(
        type=eq_type.app(tbox_name.const(), wrap_open.app(NAT), wrap_open.app(BOOL)),
    )
    ax_ty_bad = Name.simple("ax_ty_bad").axiom(
        type=eq_type.app(TYPE, arrow(NAT, NAT), arrow(BOOL, BOOL)),
    )
    ax_nat_nat = Name.simple("ax_nat_nat").axiom(type=eq_type.app(TYPE, NAT, NAT))
    ax_nat_bool = Name.simple("ax_nat_bool").axiom(type=eq_type.app(TYPE, NAT, BOOL))
    ax_zmod_fin = Name.simple("ax_zmod_fin").axiom(
        type=eq_type.app(TYPE, zmod2.const(), fin_name.const().app(LitNat.int(2))),
    )
    ax_fin2_fin3 = Name.simple("ax_fin2_fin3").axiom(
        type=eq_type.app(
            TYPE,
            fin_name.const().app(LitNat.int(2)),
            fin_name.const().app(LitNat.int(3)),
        ),
    )
    ax_closed_ty = Name.simple("ax_closed_ty").axiom(
        type=eq_type.app(TYPE, arrow(NAT, NAT), arrow(NAT, NAT)),
    )

    env, _, _, _, _, _ = _eq_env(extra=[
        P_ax, hp1, hp2, fin_ind, zmod2, tbox_ind, wrap_open,
        ax_0_0, ax_0_1, ax_succ, ax_big, ax_mixed62,
        ax_fin_eq, ax_fin_neq, ax_fn, ax_wrap_bad, ax_ty_bad,
        ax_nat_nat, ax_nat_bool, ax_zmod_fin, ax_fin2_fin3, ax_closed_ty,
    ])

    cache = env.scalar_vm().code_cache
    assert cache.const_node(eq_rec_11).is_eq_rec is True

    m_nat = fun(x.binder(NAT), h.binder(PROP))(NAT)
    m_type = fun(x.binder(TYPE), h.binder(PROP))(NAT)
    m_fin = fun(x.binder(fin_name.const().app(LitNat.int(2))), h.binder(PROP))(NAT)
    m_fn = fun(x.binder(arrow(NAT, NAT)), h.binder(PROP))(NAT)
    m_tbox = fun(x.binder(tbox_name.const()), h.binder(PROP))(NAT)

    # 1. Equal concrete Nats reduce; unequal Nats (`ax : 0 = 1`) MUST bail!
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(NAT, LitNat.int(0), m_nat, LitNat.int(42), LitNat.int(0), ax_0_0.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(NAT, LitNat.int(0), m_nat, LitNat.int(42), LitNat.int(1), ax_0_1.const()),
    ) is None

    # 2. `Nat.succ 0 = 1`, BigNat `2^70 = 2^70`, and mixed VSmallNat/VBigNat `2^62`.
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(NAT, NAT_SUCC.app(LitNat.int(0)), m_nat, LitNat.int(42), LitNat.int(1), ax_succ.const())),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(NAT, big70, m_nat, LitNat.int(42), big70, ax_big.const())),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(NAT, NAT_ADD.app(half62, half62), m_nat, LitNat.int(42), big62, ax_mixed62.const())),
        LitNat.int(42),
    )

    # 3. Prop-erased structure (`MyFin`): equal values reduce, unequal bail.
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(fin_name.const().app(LitNat.int(2)), fin_0a, m_fin, LitNat.int(42), fin_0b, ax_fin_eq.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(fin_name.const().app(LitNat.int(2)), fin_0a, m_fin, LitNat.int(42), fin_1, ax_fin_neq.const()),
    ) is None

    # 4. Functions (`VClosure`): opaque proof MUST bail; direct or thunked `Eq.refl` reduces!
    assert env.eval_scalar(
        eq_rec_11.app(arrow(NAT, NAT), id_fn, m_fn, LitNat.int(42), id_fn, ax_fn.const()),
    ) is None
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(arrow(NAT, NAT), id_fn, m_fn, LitNat.int(42), id_fn, eq_refl_1.app(arrow(NAT, NAT), id_fn))),
        LitNat.int(42),
    )
    thunked_refl = Let(
        h, eq0.app(arrow(NAT, NAT), id_fn, id_fn),
        eq_refl_1.app(arrow(NAT, NAT), id_fn),
        eq_rec_11.app(arrow(NAT, NAT), id_fn, m_fn, LitNat.int(42), id_fn, BVar(0)),
    )
    assert syntactic_eq(env.eval_scalar(thunked_refl), LitNat.int(42))

    # 5. Adversarial open `ForAll` inside `TypeBox` and distinct closed `ForAll`s MUST bail!
    assert env.eval_scalar(
        eq_rec_12.app(tbox_name.const(), wrap_open.app(NAT), m_tbox, LitNat.int(42), wrap_open.app(BOOL), ax_wrap_bad.const()),
    ) is None
    assert env.eval_scalar(
        eq_rec_12.app(TYPE, arrow(NAT, NAT), m_type, LitNat.int(42), arrow(BOOL, BOOL), ax_ty_bad.const()),
    ) is None
    # Same closed `ForAll` passed through a `let` (`VClosedAtom` identity) reduces!
    same_closed_ty = Let(
        x, TYPE, arrow(NAT, NAT),
        eq_rec_12.app(TYPE, BVar(0), m_type, LitNat.int(42), BVar(0), ax_closed_ty.const()),
    )
    assert syntactic_eq(env.eval_scalar(same_closed_ty), LitNat.int(42))

    # 6. `VInduct0` & `VInductN`: equal inductives/args reduce, unequal MUST bail!
    assert syntactic_eq(
        env.eval_scalar(eq_rec_12.app(TYPE, NAT, m_type, LitNat.int(42), NAT, ax_nat_nat.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_12.app(TYPE, NAT, m_type, LitNat.int(42), BOOL, ax_nat_bool.const()),
    ) is None
    assert syntactic_eq(
        env.eval_scalar(eq_rec_12.app(TYPE, zmod2.const(), m_type, LitNat.int(42), fin_name.const().app(LitNat.int(2)), ax_zmod_fin.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_12.app(TYPE, fin_name.const().app(LitNat.int(2)), m_type, LitNat.int(42), fin_name.const().app(LitNat.int(3)), ax_fin2_fin3.const()),
    ) is None

    # 7. Forged `Eq` whose `Eq.refl` has wrong type (`Eq α a 0`) MUST NOT set `is_eq_rec`!
    v = Name.simple("v")
    alpha_fv = x.binder(u_l.sort()).fvar()
    a_fv = y.binder(alpha_fv).fvar()
    b_fv = p.binder(NAT).fvar()
    Eq_n = Name.simple("Eq")
    bad_refl = Eq_n.child("refl").constructor(
        levels=[u],
        type=forall(alpha_fv, a_fv)(Eq_n.const([u_l]).app(alpha_fv, a_fv, LitNat.int(0))),
        cidx=0,
        num_params=2,
    )
    bad_ind = Eq_n.inductive(
        levels=[u],
        type=forall(alpha_fv, a_fv, b_fv)(PROP),
        constructors=[bad_refl],
        num_params=2,
        num_indices=1,
    )
    bad_rec = Eq_n.child("rec").recursor(
        levels=[v, u],
        type=TYPE,
        all=[Eq_n],
        num_params=2,
        num_motives=1,
        num_minors=1,
        num_indices=1,
        rules=[
            RecRule(
                ctor_name=bad_refl.name,
                num_fields=0,
                rhs=fun(x.binder(TYPE), y.binder(NAT), p.binder(TYPE), h.binder(NAT))(BVar(0)),
            ),
        ],
        k=True,
    )
    env_bad = _bool_nat_env(extra=[bad_ind, bad_rec])
    bad_cache = CodeCache(env_bad.store)
    assert bad_cache.const_node(bad_rec.const([LEVEL_ONE, LEVEL_ONE])).is_eq_rec is False


def test_quot_rec_and_partial_recursor_application():
    """Standard Lean 4 `Quot.rec` lowers to `_C_QUOT_LIFT` (handling `VClosure`
    elements), tampered `Quot.rec` stays a normal `CDef`, and partially applied
    `CRec`/`CQuotLift` values reduce when later saturated."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import _C_QUOT_LIFT, CDef
    from rpylean.objects import PROP, Quotient

    u, v = names("u", "v")
    u_l, v_l = u.level(), v.level()
    alpha, beta, r, motive, f, h, q, a, x, n, ih = names(
        "α", "β", "r", "motive", "f", "h", "q", "a", "x", "n", "ih",
    )
    Quot = Name.simple("Quot")
    quot_type = Quot.quotient(levels=[u], kind=Quotient.KIND_TYPE, type=TYPE)
    quot_mk = Quot.child("mk").quotient(levels=[u], kind=Quotient.KIND_CTOR, type=TYPE)
    quot_lift = Quot.child("lift").quotient(levels=[u, v], kind=Quotient.KIND_LIFT, type=TYPE)
    quot_indep_coh = Quot.child("indepCoherent").axiom(levels=[u, v], type=PROP)
    quot_lift_pr1 = Quot.child("liftIndepPr1").axiom(levels=[u, v], type=PROP)

    # PSigma with fst/snd projections.
    PSigma = Name.simple("PSigma")
    alpha_fv = alpha.binder(u_l.sort()).fvar()
    beta_fv = beta.binder(arrow(alpha_fv, v_l.sort())).fvar()
    psigma_u = PSigma.const([u_l, v_l])
    psigma_mk = PSigma.child("mk").constructor(
        levels=[u, v],
        type=forall(alpha_fv, beta_fv, a.binder(alpha_fv), x.binder(beta_fv.app(BVar(0))))(
            psigma_u.app(alpha_fv, beta_fv),
        ),
        cidx=0,
        num_params=2,
    )
    psigma_ind = PSigma.structure(
        levels=[u, v],
        type=forall(alpha_fv, beta_fv)(u_l.max(v_l).max(LEVEL_ONE).sort()),
        constructor=psigma_mk,
        num_params=2,
    )
    psigma_fst = PSigma.child("fst").definition(
        levels=[u, v],
        type=forall(alpha_fv, beta_fv, x.binder(psigma_u.app(alpha_fv, beta_fv)))(alpha_fv),
        value=fun(alpha_fv, beta_fv, x.binder(psigma_u.app(alpha_fv, beta_fv)))(
            PSigma.proj(0, BVar(0)),
        ),
    )
    psigma_snd = PSigma.child("snd").definition(
        levels=[u, v],
        type=forall(alpha_fv, beta_fv, x.binder(psigma_u.app(alpha_fv, beta_fv)))(
            beta_fv.app(PSigma.proj(0, BVar(0))),
        ),
        value=fun(alpha_fv, beta_fv, x.binder(psigma_u.app(alpha_fv, beta_fv)))(
            PSigma.proj(1, BVar(0)),
        ),
    )

    # Quot.indep and standard Lean 4 Quot.rec.
    quot_indep = Quot.child("indep").definition(
        levels=[u, v],
        type=TYPE,
        value=fun(
            alpha.binder(TYPE), r.binder(PROP), motive.binder(TYPE),
            f.binder(TYPE), a.binder(TYPE),
        )(
            psigma_mk.const([u_l, v_l]).app(
                quot_type.const([u_l]).app(BVar(4), BVar(3)),
                BVar(2),
                quot_mk.const([u_l]).app(BVar(4), BVar(3), BVar(0)),
                BVar(1).app(BVar(0)),
            ),
        ),
    )
    lift_expr = quot_lift.const([u_l, u_l.max(v_l).max(LEVEL_ONE)]).app(
        BVar(5),
        BVar(4),
        psigma_u.app(quot_type.const([u_l]).app(BVar(5), BVar(4)), BVar(3)),
        quot_indep.const([u_l, v_l]).app(BVar(5), BVar(4), BVar(3), BVar(2)),
        quot_indep_coh.const([u_l, v_l]).app(BVar(5), BVar(4), BVar(3), BVar(2), BVar(1)),
        BVar(0),
    )
    _, _, _, _, _, eq_ndrec_on = _eq_env()
    quot_rec = Quot.child("rec").definition(
        levels=[u, v],
        type=TYPE,
        value=fun(
            alpha.binder(TYPE), r.binder(PROP), motive.binder(TYPE),
            f.binder(TYPE), h.binder(PROP), q.binder(TYPE),
        )(
            eq_ndrec_on.const([v_l, u_l]).app(
                quot_type.const([u_l]).app(BVar(5), BVar(4)),
                psigma_fst.const([u_l, v_l]).app(
                    quot_type.const([u_l]).app(BVar(5), BVar(4)), BVar(3), lift_expr,
                ),
                BVar(3),
                BVar(0),
                quot_lift_pr1.const([u_l, v_l]).app(
                    BVar(5), BVar(4), BVar(3), BVar(2), BVar(1), BVar(0),
                ),
                psigma_snd.const([u_l, v_l]).app(
                    quot_type.const([u_l]).app(BVar(5), BVar(4)), BVar(3), lift_expr,
                ),
            ),
        ),
    )
    env, _, _, _, _, _ = _eq_env(extra=[
        quot_type, quot_mk, quot_lift, quot_indep_coh, quot_lift_pr1,
        psigma_ind, psigma_fst, psigma_snd, quot_indep, quot_rec,
    ])
    cache = env.scalar_vm().code_cache
    assert cache.const_node(quot_rec.const([LEVEL_ONE, LEVEL_ONE])) is _C_QUOT_LIFT

    # 1. `Quot.rec` reduces on a `Quot.mk` wrapping a `VClosure` (`fun x => x + 1`).
    q_rec_11 = quot_rec.const([LEVEL_ONE, LEVEL_ONE])
    q_mk_1 = quot_mk.const([LEVEL_ONE])
    fn_val = fun(x.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1)))
    apply_41 = fun(f.binder(arrow(NAT, NAT)))(BVar(0).app(LitNat.int(41)))
    assert syntactic_eq(
        env.eval_scalar(
            q_rec_11.app(
                arrow(NAT, NAT), PROP, fun(x.binder(TYPE))(NAT),
                apply_41, PROP, q_mk_1.app(arrow(NAT, NAT), PROP, fn_val),
            ),
        ),
        LitNat.int(42),
    )

    # 2. Partially applied `Nat.rec` passed as first-class `f` to `Quot.rec` (`VPartialApp`)!
    nat_rec_1 = NAT.name.child("rec").const([LEVEL_ONE])
    partial_nat_sum = nat_rec_1.app(
        fun(n.binder(NAT))(NAT),
        LitNat.int(0),
        fun(n.binder(NAT), ih.binder(NAT))(
            NAT_ADD.app(NAT_ADD.app(BVar(1), LitNat.int(1)), BVar(0)),
        ),
    )
    assert env.eval_scalar(partial_nat_sum) is None  # under-applied at top-level
    assert syntactic_eq(
        env.eval_scalar(
            q_rec_11.app(
                NAT, PROP, fun(x.binder(TYPE))(NAT),
                partial_nat_sum, PROP, q_mk_1.app(NAT, PROP, LitNat.int(10)),
            ),
        ),
        LitNat.int(55),
    )

    # 3. Partially applied `Quot.lift` passed as first-class function (`VPartialApp`).
    q_lift_11 = quot_lift.const([LEVEL_ONE, LEVEL_ONE])
    partial_lift = q_lift_11.app(
        NAT, PROP, NAT,
        fun(x.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
        PROP,
    )
    assert syntactic_eq(
        env.eval_scalar(
            fun(f.binder(TYPE))(BVar(0).app(q_mk_1.app(NAT, PROP, LitNat.int(41)))).app(
                partial_lift,
            ),
        ),
        LitNat.int(42),
    )

    # 4. Tampered `Quot.rec` (ignores `f`, returns 99) MUST NOT lower to `_C_QUOT_LIFT`!
    bad_quot_rec = Quot.child("rec").definition(
        levels=[u, v],
        type=TYPE,
        value=fun(
            alpha.binder(TYPE), r.binder(PROP), motive.binder(TYPE),
            f.binder(TYPE), h.binder(PROP), q.binder(TYPE),
        )(LitNat.int(99)),
    )
    env_tampered, _, _, _, _, _ = _eq_env(extra=[
        quot_type, quot_mk, quot_lift, quot_indep_coh, quot_lift_pr1,
        psigma_ind, psigma_fst, psigma_snd, quot_indep, bad_quot_rec,
    ])
    tcache = CodeCache(env_tampered.store)
    node = tcache.const_node(bad_quot_rec.const([LEVEL_ONE, LEVEL_ONE]))
    assert isinstance(node, CDef)
    assert syntactic_eq(
        env_tampered.eval_scalar(
            bad_quot_rec.const([LEVEL_ONE, LEVEL_ONE]).app(
                NAT, PROP, TYPE, fn_val, PROP, q_mk_1.app(NAT, PROP, LitNat.int(41)),
            ),
        ),
        LitNat.int(99),
    )

    # 5. `Quot.rec.{u, 0}` (Prop motive: `PSigma.mk` field 1 erased) stays `CDef`.
    assert isinstance(cache.const_node(quot_rec.const([LEVEL_ONE, LEVEL_ZERO])), CDef)

    # 6. `VPartialApp` chained twice, bare 0-arg, let-reused twice, and over-applied!
    from rpylean.objects import Let

    # Chained twice: (fun g => g succ 5) ((fun h => h 0) (Nat.rec motive)) == 15
    rec_step = fun(n.binder(NAT), ih.binder(NAT))(
        NAT_ADD.app(NAT_ADD.app(BVar(1), LitNat.int(1)), BVar(0)),
    )
    chained = fun(f.binder(TYPE))(BVar(0).app(rec_step, LitNat.int(5))).app(
        fun(h.binder(TYPE))(BVar(0).app(LitNat.int(0))).app(
            nat_rec_1.app(fun(n.binder(NAT))(NAT)),
        ),
    )
    assert syntactic_eq(env.eval_scalar(chained), LitNat.int(15))

    # Bare 0-arg Nat.rec passed through lambda.
    bare_rec = fun(f.binder(TYPE))(
        BVar(0).app(fun(n.binder(NAT))(NAT), LitNat.int(0), rec_step, LitNat.int(4)),
    ).app(nat_rec_1)
    assert syntactic_eq(env.eval_scalar(bare_rec), LitNat.int(10))

    # Reusing a let-bound VPartialApp twice without mutating `collected`.
    reused_partial = Let(
        f, arrow(NAT, NAT), partial_nat_sum,
        NAT_ADD.app(BVar(0).app(LitNat.int(4)), BVar(0).app(LitNat.int(5))),
    )
    assert syntactic_eq(env.eval_scalar(reused_partial), LitNat.int(25))

    # Over-applied VPartialApp (returns `Nat -> Nat` and applies trailing arg).
    partial_over = nat_rec_1.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(x.binder(NAT))(BVar(0)),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), x.binder(NAT))(
            BVar(1).app(NAT_ADD.app(BVar(0), LitNat.int(1))),
        ),
    )
    over_applied = fun(f.binder(TYPE))(BVar(0).app(LitNat.int(10), LitNat.int(32))).app(
        partial_over,
    )
    assert syntactic_eq(env.eval_scalar(over_applied), LitNat.int(42))


def test_eq_rec_deep_budget_checker_and_edge_branches():
    """Verify `_EQ_REC_DEEP_BUDGET` bounds exponential shared DAGs, end-to-end
    `KernelChecker` soundness on K-like `Eq.rec`, `TAG_REC` partial/trailing
    `Eq.rec`, all constructor arities/masks, universe-distinct `VInduct0`, and
    defense-in-depth forged `Eq.rec` rejection."""
    from rpylean._scalar._code import CodeCache
    from rpylean.exceptions import TypeMismatch
    from rpylean.objects import (
        PROP,
        STRING,
        Let,
        RecRule,
    )

    x, y, z, h, f = names("x", "y", "z", "h", "f")
    u, v = names("u", "v")
    u_l = u.level()
    eq0 = Name.simple("Eq").const([LEVEL_ONE])
    eq_rec_11 = Name.simple("Eq").child("rec").const([LEVEL_ONE, LEVEL_ONE])
    eq_rec_12 = Name.simple("Eq").child("rec").const([LEVEL_ONE, LEVEL_ONE.succ()])
    eq_refl_1 = Name.simple("Eq").child("refl").const([LEVEL_ONE])

    P_ax = Name.simple("P").axiom(type=PROP)
    hp1 = Name.simple("hp1").axiom(type=P_ax.const())
    hp2 = Name.simple("hp2").axiom(type=P_ax.const())
    str_ind = STRING.name.inductive(type=TYPE)

    # Box1 (VCtor1, pmask=0), Dec1 (VCtor1, pmask=1)
    box1_n = Name.simple("Box1")
    box1_mk = box1_n.child("mk").constructor(type=arrow(NAT, box1_n.const()), cidx=0)
    box1_ind = box1_n.structure(type=TYPE, constructor=box1_mk)

    # Recursive BoxRec for depth >= 16 VCtor1 fallthrough to `_eq_rec_deep_eq`!
    brec_n = Name.simple("BoxRec")
    brec_z = brec_n.child("z").constructor(type=brec_n.const(), cidx=0)
    brec_s = brec_n.child("s").constructor(type=arrow(brec_n.const(), brec_n.const()), cidx=1)
    brec_ind = brec_n.inductive(
        type=TYPE, constructors=[brec_z, brec_s], is_recursive=True,
    )

    dec1_n = Name.simple("Dec1")
    dec1_mk = dec1_n.child("mk").constructor(type=arrow(P_ax.const(), dec1_n.const()), cidx=0)
    dec1_ind = dec1_n.structure(type=TYPE, constructor=dec1_mk)

    # Pair (VCtor2, pmask=0, recursive for depth-40 DAG!), PropLeft (pmask=1), BothProp (pmask=3)
    pair_n = Name.simple("Node")
    pair_leaf = pair_n.child("leaf").constructor(type=arrow(NAT, pair_n.const()), cidx=0)
    pair_mk = pair_n.child("mk").constructor(
        type=arrow(pair_n.const(), pair_n.const(), pair_n.const()), cidx=1,
    )
    pair_ind = pair_n.inductive(
        type=TYPE, constructors=[pair_leaf, pair_mk], is_recursive=True,
    )

    pl_n = Name.simple("PropLeft")
    pl_mk = pl_n.child("mk").constructor(type=arrow(P_ax.const(), NAT, pl_n.const()), cidx=0)
    pl_ind = pl_n.structure(type=TYPE, constructor=pl_mk)

    bp_n = Name.simple("BothProp")
    bp_mk = bp_n.child("mk").constructor(
        type=arrow(P_ax.const(), P_ax.const(), bp_n.const()), cidx=0,
    )
    bp_ind = bp_n.structure(type=TYPE, constructor=bp_mk)

    # Tri (VCtorN with 3 fields: Nat, Prop, Nat -> pmask=2)
    tri_n = Name.simple("Tri")
    tri_mk = tri_n.child("mk").constructor(
        type=arrow(NAT, P_ax.const(), NAT, tri_n.const()), cidx=0,
    )
    tri_ind = tri_n.structure(type=TYPE, constructor=tri_mk)

    # PolyInd.{u} for distinct-level VInduct0 check + Prod2 for chained VInductN
    poly_n = Name.simple("PolyInd")
    poly_ind = poly_n.inductive(levels=[u], type=u_l.succ().sort())
    prod2_n = Name.simple("Prod2")
    prod2_ind = prod2_n.inductive(type=arrow(TYPE, TYPE, TYPE))

    ax_0_0 = Name.simple("ax00").axiom(type=eq0.app(NAT, LitNat.int(0), LitNat.int(0)))
    ax_0_1 = Name.simple("ax01").axiom(type=eq0.app(NAT, LitNat.int(0), LitNat.int(1)))
    ax_any = Name.simple("axAny").axiom(type=PROP)

    env, _, _, _, _, _ = _eq_env(extra=[
        P_ax, hp1, hp2, str_ind, box1_ind, brec_ind, dec1_ind,
        pair_ind, pl_ind, bp_ind, tri_ind, poly_ind, prod2_ind,
        ax_0_0, ax_0_1, ax_any,
    ])
    m_any = fun(x.binder(TYPE), h.binder(PROP))(NAT)

    # 1. Exponential depth-40 shared DAG MUST terminate rapidly and bail (budget=4096)!
    dag_body = eq_rec_11.app(
        pair_n.const(), BVar(0), m_any, LitNat.int(42), BVar(0), ax_any.const(),
    )
    for _ in range(40):
        dag_body = Let(x, pair_n.const(), pair_mk.app(BVar(0), BVar(0)), dag_body)
    dag_expr = Let(x, pair_n.const(), pair_leaf.app(LitNat.int(1)), dag_body)
    assert env.eval_scalar(dag_expr) is None

    # 2. End-to-end `KernelChecker.check_declaration`: valid K-like proof passes,
    #    invalid `ax : 0 = 1` proof fails with `TypeMismatch`!
    m_nat_dep = fun(
        x.binder(NAT),
        h.binder(eq0.app(NAT, LitNat.int(0), BVar(0))),
    )(NAT)
    good_lhs = eq_rec_11.app(
        NAT, LitNat.int(0), m_nat_dep, LitNat.int(42), LitNat.int(0), ax_0_0.const(),
    )
    bad_lhs = eq_rec_11.app(
        NAT, LitNat.int(0), m_nat_dep, LitNat.int(42), LitNat.int(1), ax_0_1.const(),
    )
    good_thm = Name.simple("good_k_thm").theorem(
        type=eq0.app(NAT, good_lhs, LitNat.int(42)),
        value=eq_refl_1.app(NAT, LitNat.int(42)),
    )
    bad_thm = Name.simple("bad_k_thm").theorem(
        type=eq0.app(NAT, bad_lhs, LitNat.int(42)),
        value=eq_refl_1.app(NAT, LitNat.int(42)),
    )
    with env.checker() as kc:
        assert kc.check_declaration(good_thm) is None
        err = kc.check_declaration(bad_thm)
        assert isinstance(err, TypeMismatch)

    # 3. `Eq.rec` via `TAG_REC` partial application (`VPartialApp`) + trailing extra args!
    m_fn = fun(x.binder(NAT), h.binder(PROP))(arrow(NAT, NAT))
    inc_fn = fun(x.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1)))
    # Trailing extra arg via TAG_APP (7 args):
    assert syntactic_eq(
        env.eval_scalar(
            eq_rec_11.app(
                NAT, LitNat.int(0), m_fn, inc_fn, LitNat.int(0), ax_0_0.const(), LitNat.int(41),
            ),
        ),
        LitNat.int(42),
    )
    # Partial `Eq.rec` (4 args) saturated via TAG_REC with 2 args + 1 trailing arg!
    partial_eq = eq_rec_11.app(NAT, LitNat.int(0), m_fn, inc_fn)
    via_tag_rec = fun(f.binder(TYPE))(
        BVar(0).app(LitNat.int(0), ax_0_0.const(), LitNat.int(41)),
    ).app(partial_eq)
    assert syntactic_eq(env.eval_scalar(via_tag_rec), LitNat.int(42))
    # Partial `Eq.rec` saturated with direct `Eq.refl` + trailing arg!
    via_tag_rec_refl = fun(f.binder(TYPE))(
        BVar(0).app(LitNat.int(0), eq_refl_1.app(NAT, LitNat.int(0)), LitNat.int(41)),
    ).app(partial_eq)
    assert syntactic_eq(env.eval_scalar(via_tag_rec_refl), LitNat.int(42))
    # Partial `Eq.rec` with unequal indices MUST bail!
    via_tag_rec_bad = fun(f.binder(TYPE))(
        BVar(0).app(LitNat.int(1), ax_0_1.const(), LitNat.int(41)),
    ).app(partial_eq)
    assert env.eval_scalar(via_tag_rec_bad) is None

    # 4. All KEqRecB & `_eq_rec_deep_eq` branches:
    # VCtor0 (Bool.true == Bool.true, Bool.true != Bool.false)
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(BOOL, BOOL_TRUE, m_any, LitNat.int(42), BOOL_TRUE, ax_any.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(BOOL, BOOL_TRUE, m_any, LitNat.int(42), BOOL_FALSE, ax_any.const()),
    ) is None
    # VCtor1 pmask=1 (Dec1) & pmask=0 (Box1) + depth-18 nested BoxRec!
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(dec1_n.const(), dec1_mk.app(hp1.const()), m_any, LitNat.int(42), dec1_mk.app(hp2.const()), ax_any.const())),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(box1_n.const(), box1_mk.app(LitNat.int(7)), m_any, LitNat.int(42), box1_mk.app(NAT_ADD.app(LitNat.int(3), LitNat.int(4))), ax_any.const())),
        LitNat.int(42),
    )
    d18a = brec_z.const()
    d18b = brec_z.const()
    for _ in range(18):
        d18a = brec_s.app(d18a)
        d18b = brec_s.app(d18b)
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(brec_n.const(), d18a, m_any, LitNat.int(42), d18b, ax_any.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(brec_n.const(), d18a, m_any, LitNat.int(42), brec_s.app(d18b), ax_any.const()),
    ) is None
    # VCtor2 pmask=0 (Node), pmask=1 (PropLeft), pmask=3 (BothProp)
    p1 = pair_mk.app(pair_leaf.app(LitNat.int(1)), pair_leaf.app(LitNat.int(2)))
    p2 = pair_mk.app(pair_leaf.app(LitNat.int(1)), pair_leaf.app(LitNat.int(3)))
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(pair_n.const(), p1, m_any, LitNat.int(42), p1, ax_any.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(pair_n.const(), p1, m_any, LitNat.int(42), p2, ax_any.const()),
    ) is None
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(pl_n.const(), pl_mk.app(hp1.const(), LitNat.int(9)), m_any, LitNat.int(42), pl_mk.app(hp2.const(), NAT_ADD.app(LitNat.int(4), LitNat.int(5))), ax_any.const())),
        LitNat.int(42),
    )
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(bp_n.const(), bp_mk.app(hp1.const(), hp2.const()), m_any, LitNat.int(42), bp_mk.app(hp2.const(), hp1.const()), ax_any.const())),
        LitNat.int(42),
    )
    # VCtorN (3 fields, middle field Prop)
    t1 = tri_mk.app(LitNat.int(1), hp1.const(), LitNat.int(2))
    t2 = tri_mk.app(LitNat.int(1), hp2.const(), NAT_ADD.app(LitNat.int(1), LitNat.int(1)))
    t3 = tri_mk.app(LitNat.int(1), hp2.const(), LitNat.int(3))
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(tri_n.const(), t1, m_any, LitNat.int(42), t2, ax_any.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(tri_n.const(), t1, m_any, LitNat.int(42), t3, ax_any.const()),
    ) is None
    # VLitStr equal & unequal; VBigNat LHS vs VSmallNat RHS
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(STRING, LitStr("abc"), m_any, LitNat.int(42), LitStr("abc"), ax_any.const())),
        LitNat.int(42),
    )
    assert env.eval_scalar(
        eq_rec_11.app(STRING, LitStr("abc"), m_any, LitNat.int(42), LitStr("abd"), ax_any.const()),
    ) is None
    half62 = LitNat.long(1 << 61)
    big62 = LitNat.long(1 << 62)
    assert syntactic_eq(
        env.eval_scalar(eq_rec_11.app(NAT, big62, m_any, LitNat.int(42), NAT_ADD.app(half62, half62), ax_any.const())),
        LitNat.int(42),
    )
    # Chained VInductN partial application (`(Prod2 Nat) Bool` == `Prod2 Nat Bool`)
    chained_ind = fun(f.binder(TYPE))(BVar(0).app(BOOL)).app(prod2_n.const().app(NAT))
    assert syntactic_eq(
        env.eval_scalar(eq_rec_12.app(TYPE, chained_ind, m_any, LitNat.int(42), prod2_n.const().app(NAT, BOOL), ax_any.const())),
        LitNat.int(42),
    )
    # Distinct universe levels on `VInduct0` (`PolyInd.{0}` vs `PolyInd.{1}`) MUST bail!
    assert env.eval_scalar(
        eq_rec_12.app(TYPE, poly_n.const([LEVEL_ZERO]), m_any, LitNat.int(42), poly_n.const([LEVEL_ONE]), ax_any.const()),
    ) is None

    # 5. Defense-in-depth forged `Eq.rec` rejections (k=False, bad RHS, 2-ctor Eq,
    #    SAFETY_PARTIAL Eq.refl, wrong Eq.refl binder domain).
    Eq_n = Name.simple("Eq")
    a_fv = x.binder(u_l.sort()).fvar()
    b_fv = y.binder(a_fv).fvar()
    c_fv = z.binder(a_fv).fvar()
    good_refl = Eq_n.child("refl").constructor(
        levels=[u],
        type=forall(a_fv, b_fv)(Eq_n.const([u_l]).app(a_fv, b_fv, b_fv)),
        cidx=0, num_params=2,
    )
    good_ind = Eq_n.inductive(
        levels=[u], type=forall(a_fv, b_fv, c_fv)(PROP),
        constructors=[good_refl], num_params=2, num_indices=1,
    )
    good_rhs = fun(x.binder(TYPE), y.binder(NAT), z.binder(TYPE), h.binder(NAT))(BVar(0))

    # 5a: k=False
    rec_nok = Eq_n.child("rec").recursor(
        levels=[v, u], type=TYPE, all=[Eq_n],
        num_params=2, num_motives=1, num_minors=1, num_indices=1,
        rules=[RecRule(ctor_name=good_refl.name, num_fields=0, rhs=good_rhs)],
        k=False,
    )
    assert CodeCache(_bool_nat_env(extra=[good_ind, rec_nok]).store).const_node(
        rec_nok.const([LEVEL_ONE, LEVEL_ONE]),
    ).is_eq_rec is False

    # 5b: bad RHS (`BVar(1)` instead of `BVar(0)`)
    rec_badrhs = Eq_n.child("rec").recursor(
        levels=[v, u], type=TYPE, all=[Eq_n],
        num_params=2, num_motives=1, num_minors=1, num_indices=1,
        rules=[RecRule(
            ctor_name=good_refl.name, num_fields=0,
            rhs=fun(x.binder(TYPE), y.binder(NAT), z.binder(TYPE), h.binder(NAT))(BVar(1)),
        )],
        k=True,
    )
    assert CodeCache(_bool_nat_env(extra=[good_ind, rec_badrhs]).store).const_node(
        rec_badrhs.const([LEVEL_ONE, LEVEL_ONE]),
    ).is_eq_rec is False

    # 5c: 2-constructor Eq
    extra_ctor = Eq_n.child("other").constructor(
        levels=[u],
        type=forall(a_fv, b_fv)(Eq_n.const([u_l]).app(a_fv, b_fv, b_fv)),
        cidx=1, num_params=2,
    )
    two_ctor_ind = Eq_n.inductive(
        levels=[u], type=forall(a_fv, b_fv, c_fv)(PROP),
        constructors=[good_refl, extra_ctor], num_params=2, num_indices=1,
    )
    rec_good = Eq_n.child("rec").recursor(
        levels=[v, u], type=TYPE, all=[Eq_n],
        num_params=2, num_motives=1, num_minors=1, num_indices=1,
        rules=[RecRule(ctor_name=good_refl.name, num_fields=0, rhs=good_rhs)],
        k=True,
    )
    assert CodeCache(_bool_nat_env(extra=[two_ctor_ind, rec_good]).store).const_node(
        rec_good.const([LEVEL_ONE, LEVEL_ONE]),
    ).is_eq_rec is False

    # 5d: wrong Eq.refl binder domain (`Nat` instead of `Sort u`)
    bad_dom_refl = Eq_n.child("refl").constructor(
        levels=[u],
        type=forall(x.binder(NAT), y.binder(BVar(0)))(
            Eq_n.const([u_l]).app(BVar(1), BVar(0), BVar(0)),
        ),
        cidx=0, num_params=2,
    )
    bad_dom_ind = Eq_n.inductive(
        levels=[u], type=forall(a_fv, b_fv, c_fv)(PROP),
        constructors=[bad_dom_refl], num_params=2, num_indices=1,
    )
    assert CodeCache(_bool_nat_env(extra=[bad_dom_ind, rec_good]).store).const_node(
        rec_good.const([LEVEL_ONE, LEVEL_ONE]),
    ).is_eq_rec is False

    # 5e: unsafe Eq.refl
    unsafe_refl = Eq_n.child("refl").constructor(
        levels=[u],
        type=forall(a_fv, b_fv)(Eq_n.const([u_l]).app(a_fv, b_fv, b_fv)),
        cidx=0, num_params=2, is_unsafe=True,
    )
    unsafe_ind = Eq_n.inductive(
        levels=[u], type=forall(a_fv, b_fv, c_fv)(PROP),
        constructors=[unsafe_refl], num_params=2, num_indices=1,
    )
    assert CodeCache(_bool_nat_env(extra=[unsafe_ind, rec_good]).store).const_node(
        rec_good.const([LEVEL_ONE, LEVEL_ONE]),
    ).is_eq_rec is False


def test_fin_closure_memoization_and_thunk_env_clearing():
    """`Fin`-indexed `VFinClosure` calls statically skip non-`Fin` concrete
    lambdas (`CLam.memo_eligible`/`memo_fin`), keep plain `VClosure`s 2-field
    with zero memo ops on non-`Fin` JIT traces, promote polymorphic `Fin`
    lambdas on first `Fin` call, memoize reused closures on `0..15` (including
    `Fin.foldl`-style `CFullCtor`/`Thunk(CFullCtor)` and `TAG_DEF`), preserve
    TCO on 1-shot closures and `rec_edge` on `List (Fin n)` hits, isolate
    distinct `ctor_node`s, handle bail/boundary cases cleanly, and `KUpdate`
    clears `thunk.env` only after forcing succeeds."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import (
        _VCLOSURE_NOMEMO,
        _VCLOSURE_SEEN,
        _VCLOSURE_SEEN2,
        CApp,
        CLam,
        CThunk,
        CVal,
        Thunk,
        VClosure,
        VClosureMemo,
        VFinClosure,
        _EvalBail,
    )
    from rpylean._scalar._vm import eval_whnf
    from rpylean.objects import PROP, Let

    a, b, n, x, y, z, h, f, g, ih, ty, hd, tl = names(
        "a", "b", "n", "x", "y", "z", "h", "f", "g", "ih", "ty", "hd", "tl",
    )
    P_ax = Name.simple("P").axiom(type=PROP)
    hp = Name.simple("hp").axiom(type=P_ax.const())
    opaque_nat = Name.simple("opaqueNat").axiom(type=NAT)

    fin_a = Name.simple("FinA")
    fin_a_mk = fin_a.child("mk").constructor(
        type=forall(n.binder(NAT), x.binder(NAT), h.binder(P_ax.const()))(
            fin_a.const().app(BVar(2)),
        ),
        num_params=1, cidx=0,
    )
    fin_a_ind = fin_a.structure(type=arrow(NAT, TYPE), constructor=fin_a_mk, num_params=1)

    fin_b = Name.simple("FinB")
    fin_b_mk = fin_b.child("mk").constructor(
        type=forall(n.binder(NAT), x.binder(NAT), h.binder(P_ax.const()))(
            fin_b.const().app(BVar(2)),
        ),
        num_params=1, cidx=0,
    )
    fin_b_ind = fin_b.structure(type=arrow(NAT, TYPE), constructor=fin_b_mk, num_params=1)

    # Type alias `FinAlias := FinA 2` (must be conservatively `memo_eligible = True`).
    fin_alias = Name.simple("FinAlias").definition(
        type=TYPE, value=fin_a.const().app(LitNat.int(2)),
    )

    # Top-level `def twoFin : FinA 4` (exercises `TAG_DEF` with distinct key 2).
    two_fin_def = Name.simple("twoFin").definition(
        type=fin_a.const().app(LitNat.int(4)),
        value=fin_a_mk.app(LitNat.int(4), LitNat.int(2), hp.const()),
    )

    # `Prop`-valued 2-field inductive (`MyExists`) — must classify `memo_eligible = False`.
    ex_n = Name.simple("MyExists")
    ex_intro = ex_n.child("intro").constructor(
        type=forall(x.binder(NAT), h.binder(P_ax.const()))(ex_n.const()),
        cidx=0,
    )
    ex_ind = ex_n.inductive(type=PROP, constructors=[ex_intro])

    # Non-Fin VCtor2 constructors covering prop_field_mask in {0, 1, 3}.
    pair_n = Name.simple("Pair2")
    pair_mk = pair_n.child("mk").constructor(
        type=forall(a.binder(TYPE), b.binder(TYPE), x.binder(BVar(1)), y.binder(BVar(1)))(
            pair_n.const().app(BVar(3), BVar(2)),
        ),
        num_params=2, cidx=0,
    )
    pair_ind = pair_n.structure(
        type=arrow(TYPE, TYPE, TYPE), constructor=pair_mk, num_params=2,
    )

    rev_n = Name.simple("RevFin")
    rev_mk = rev_n.child("mk").constructor(
        type=forall(h.binder(P_ax.const()), x.binder(NAT))(rev_n.const()),
        cidx=0,
    )
    rev_ind = rev_n.structure(type=TYPE, constructor=rev_mk)

    bothp_n = Name.simple("BothProp")
    bothp_mk = bothp_n.child("mk").constructor(
        type=forall(h.binder(P_ax.const()), x.binder(P_ax.const()))(bothp_n.const()),
        cidx=0,
    )
    bothp_ind = bothp_n.structure(type=TYPE, constructor=bothp_mk)

    box_n = Name.simple("BoxT")
    box_mk = box_n.child("mk").constructor(type=arrow(NAT, box_n.const()), cidx=0)
    box_ind = box_n.structure(type=TYPE, constructor=box_mk)

    # `List` for `List (FinA 2)` `rec_edge` regression test.
    list_n = Name.simple("MyList")
    list_nil = list_n.child("nil").constructor(
        type=forall(a.binder(TYPE))(list_n.const().app(BVar(0))),
        num_params=1, cidx=0,
    )
    list_cons = list_n.child("cons").constructor(
        type=forall(a.binder(TYPE), hd.binder(BVar(0)), tl.binder(list_n.const().app(BVar(1))))(
            list_n.const().app(BVar(2)),
        ),
        num_params=1, cidx=1,
    )
    list_ind = list_n.inductive(
        type=arrow(TYPE, TYPE), constructors=[list_nil, list_cons],
        num_params=1, is_recursive=True,
    )
    # Level-dependent `PSigma`-like inductive (`dm <= -2` -> `FIN_POLY`):
    # `PSig.{u} (A : Sort u) : Type u` with `mk (x : Nat) (y : A) : PSig.{u} A`.
    u_lvl = Name.simple("u")
    psig_n = Name.simple("PSigLike")
    psig_mk = psig_n.child("mk").constructor(
        levels=[u_lvl],
        type=forall(
            a.binder(u_lvl.level().sort()),
            x.binder(NAT),
            h.binder(BVar(1)),
        )(psig_n.const([u_lvl.level()]).app(BVar(2))),
        num_params=1, cidx=0,
    )
    psig_ind = psig_n.inductive(
        levels=[u_lvl],
        type=arrow(u_lvl.level().sort(), u_lvl.level().succ().sort()),
        constructors=[psig_mk],
        num_params=1,
    )
    # 2-constructor inductive where ctor 0 is level-dependent (`FIN_POLY`) and
    # ctor 1 is `FIN_DIRECT` (`prop_field_mask == 2`) -> upgrades to `FIN_DIRECT`.
    mix_n = Name.simple("MixFin")
    mix_poly = mix_n.child("poly").constructor(
        levels=[u_lvl],
        type=forall(
            a.binder(u_lvl.level().sort()),
            x.binder(NAT),
            h.binder(BVar(1)),
        )(mix_n.const([u_lvl.level()]).app(BVar(2))),
        num_params=1, cidx=0,
    )
    mix_fin = mix_n.child("fin").constructor(
        levels=[u_lvl],
        type=forall(
            a.binder(u_lvl.level().sort()),
            x.binder(NAT),
            h.binder(P_ax.const()),
        )(mix_n.const([u_lvl.level()]).app(BVar(2))),
        num_params=1, cidx=1,
    )
    mix_ind = mix_n.inductive(
        levels=[u_lvl],
        type=arrow(u_lvl.level().sort(), u_lvl.level().succ().sort()),
        constructors=[mix_poly, mix_fin],
        num_params=1,
    )

    env = _bool_nat_env(
        extra=[
            P_ax, hp, opaque_nat, fin_a_ind, fin_b_ind, fin_alias, two_fin_def,
            ex_ind, pair_ind, rev_ind, bothp_ind, box_ind, list_ind,
            psig_ind, mix_ind,
        ],
    )
    env.add_recursors(fin_a_ind)
    env.add_recursors(fin_b_ind)
    env.add_recursors(list_ind)

    fin2 = fin_a.const().app(LitNat.int(2))
    i0 = fin_a_mk.app(LitNat.int(2), LitNat.int(0), hp.const())
    i1 = fin_a_mk.app(LitNat.int(2), LitNat.int(1), hp.const())
    b0 = fin_b_mk.app(LitNat.int(2), LitNat.int(0), hp.const())
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])

    # 1. Exponential depth-25 `FinA 2 -> Nat` chain via `Nat.rec` (`RecNatThunk`
    #    forces closures through the inner `VClosure` apply path):
    #    f_0 i = i.val + 1;  f_{k+1} i = (f_k 0 + f_k 1) + i.val  =>  f_25 0 = 2^26 - 1.
    chain_fn = nat_rec.app(
        fun(n.binder(NAT))(arrow(fin2, NAT)),
        fun(x.binder(fin2))(NAT_ADD.app(fin_a.proj(0, BVar(0)), LitNat.int(1))),
        fun(n.binder(NAT), ih.binder(arrow(fin2, NAT)), x.binder(fin2))(
            NAT_ADD.app(
                NAT_ADD.app(BVar(1).app(i0), BVar(1).app(i1)),
                fin_a.proj(0, BVar(0)),
            ),
        ),
        LitNat.int(25),
    )
    assert syntactic_eq(env.eval_scalar(chain_fn.app(i0)), LitNat.int((1 << 26) - 1))

    # 2. Direct `TAG_APP` (`fn_tag == TAG_BVAR`) state transitions, static
    #    `CLam.memo_eligible` filtering, and every `_peek_fin_code` / `_fin_memo_key`
    #    argument shape (`CVal`, `CBVar`, true `CThunk`, `TAG_DEF`, `CFullCtor`,
    #    unforced `Thunk(CFullCtor)`, open `CApp` non-peekable).
    def _wrap_open_fin_fn(body_with_f_at_0, domain=fin2):
        # `a = 10` is captured by `f`, so `f` is a genuine open `VClosure`.
        return Let(
            a, NAT, LitNat.int(10),
            Let(
                f, arrow(domain, NAT),
                fun(x.binder(domain))(NAT_ADD.app(fin_a.proj(0, BVar(0)), BVar(1))),
                body_with_f_at_0,
            ),
        )

    cache = CodeCache(env.store)
    with env.checker() as tc:
        # 2a. Static `CLam.memo_eligible` classification.
        assert cache.compile_expr(fun(x.binder(NAT))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(BOOL))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(TYPE))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(arrow(NAT, NAT)))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(list_n.const().app(NAT)))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(pair_n.const().app(NAT, NAT)))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(rev_n.const()))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(bothp_n.const()))(BVar(0)), None).memo_eligible is False
        assert cache.compile_expr(fun(x.binder(ex_n.const()))(BVar(0)), None).memo_eligible is False
        fin2_lam = cache.compile_expr(fun(x.binder(fin2))(BVar(0)), None)
        assert fin2_lam.memo_eligible is True and fin2_lam.memo_fin is True
        alias_lam = cache.compile_expr(fun(x.binder(fin_alias.const()))(BVar(0)), None)
        assert alias_lam.memo_eligible is True and alias_lam.memo_fin is False
        psig_lam = cache.compile_expr(
            fun(x.binder(psig_n.const([LEVEL_ZERO]).app(P_ax.const())))(BVar(0)), None,
        )
        assert psig_lam.memo_eligible is True and psig_lam.memo_fin is False
        mix_lam = cache.compile_expr(
            fun(x.binder(mix_n.const([LEVEL_ZERO]).app(P_ax.const())))(BVar(0)), None,
        )
        assert mix_lam.memo_eligible is True and mix_lam.memo_fin is True
        # Undeclared type name is conservatively FIN_POLY and NOT cached in `_type_fin_memo`.
        ghost = Name.simple("GhostType")
        ghost_lam = cache.compile_expr(fun(x.binder(ghost.const()))(BVar(0)), None)
        assert ghost_lam.memo_eligible is True and ghost_lam.memo_fin is False
        assert ghost not in cache._type_fin_memo
        # `_rewrite_bvars` (full-laziness hoisting) preserves `memo_eligible` & `memo_fin`.
        hoist_lam = cache.compile_expr(
            fun(b.binder(NAT), n.binder(NAT))(
                Let(
                    a, NAT, NAT_ADD.app(BVar(1), LitNat.int(2)),
                    fun(x.binder(fin2))(
                        NAT_ADD.app(NAT_ADD.app(fin_a.proj(0, BVar(0)), BVar(1)), BVar(2)),
                    ),
                ),
            ),
            None,
        )
        # `Let a := b + 2` floated above `fun n => ...`, rewriting inner `fun x : FinA 2 => ...`!
        assert isinstance(hoist_lam.body.body, CLam)
        assert isinstance(hoist_lam.body.body.body, CLam)
        assert hoist_lam.body.body.body.memo_eligible is True
        assert hoist_lam.body.body.body.memo_fin is True
        poly_id_code = cache.compile_expr(fun(ty.binder(TYPE), x.binder(BVar(0)))(BVar(0)), None)
        assert poly_id_code.memo_eligible is False  # `ty : Type`
        assert poly_id_code.body.memo_eligible is True and poly_id_code.body.memo_fin is False

        # 2b. 1 call vs 2 calls: `None -> _VCLOSURE_SEEN -> VClosureMemo`.
        e_1call = _wrap_open_fin_fn(
            pair_mk.app(arrow(fin2, NAT), NAT, BVar(0), BVar(0).app(i0)),
        )
        v_1call = eval_whnf(cache.compile_expr(e_1call, None), cache, tc)
        clos1 = v_1call.f0
        assert isinstance(clos1, VClosure) and clos1.env is not None
        assert clos1.lam_node.memo_eligible is True
        assert clos1.memo is None
        assert eval_whnf(CThunk(v_1call.f1), cache, tc).n == 10
        assert clos1.memo is _VCLOSURE_SEEN

        e_2call = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i0), BVar(0).app(i1)),
            ),
        )
        v_2call = eval_whnf(cache.compile_expr(e_2call, None), cache, tc)
        clos2 = v_2call.f0
        assert eval_whnf(CThunk(v_2call.f1), cache, tc).n == 21
        assert isinstance(clos2, VClosure) and isinstance(clos2.memo, VClosureMemo)
        assert clos2.memo.vals[0] is None
        assert clos2.memo.vals[1].n == 11

        # 2c. Exercise ALL `_peek_fin_code` / `_fin_memo_key` shapes genuinely:
        #     - `CVal` (`i0`, key 0)
        #     - `CBVar` -> direct `VCtor2` (`y = i0`, key 0)
        #     - direct `TAG_THUNK` (`true_cthunk_i1`, key 1, unforced then forced!)
        #     - `TAG_DEF` (`twoFin` def, distinct key 2 -> populates `vals[2]`)
        #     - `CFullCtor` (`FinA.mk 4 n hp`, distinct key 3 -> miss & hit on `vals[3]`)
        #     - open `CApp` (`id_fin y`, genuinely hits `_peek_eval_slot`'s `return None`)
        id_fin = fun(z.binder(fin2))(BVar(0))
        true_cthunk_i1 = id_fin.app(i1)
        assert isinstance(cache.compile_expr(true_cthunk_i1, None), CThunk)
        e_shapes = _wrap_open_fin_fn(
            Let(
                y, fin2, i0,  # BVar(1) = y (`VCtor2`, key 0)
                Let(
                    n, NAT, LitNat.int(3),  # BVar(0) = n (`VSmallNat(3)`)
                    pair_mk.app(
                        arrow(fin2, NAT), NAT, BVar(2),
                        NAT_ADD.app(
                            NAT_ADD.app(
                                # key 0 (`CVal`, `CBVar`) + key 1 (direct `TAG_THUNK` x2)
                                NAT_ADD.app(BVar(2).app(i0), BVar(2).app(BVar(1))),
                                NAT_ADD.app(BVar(2).app(true_cthunk_i1), BVar(2).app(true_cthunk_i1)),
                            ),
                            NAT_ADD.app(
                                # key 2 (`TAG_DEF` x2: miss then hit)
                                NAT_ADD.app(
                                    BVar(2).app(two_fin_def.const()),
                                    BVar(2).app(two_fin_def.const()),
                                ),
                                # key 3 (`CFullCtor` x2: miss then hit) + open `CApp`
                                NAT_ADD.app(
                                    NAT_ADD.app(
                                        BVar(2).app(fin_a_mk.app(LitNat.int(4), BVar(0), hp.const())),
                                        BVar(2).app(fin_a_mk.app(LitNat.int(4), BVar(0), hp.const())),
                                    ),
                                    BVar(2).app(id_fin.app(BVar(1))),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        v_shapes = eval_whnf(cache.compile_expr(e_shapes, None), cache, tc)
        clos_s = v_shapes.f0
        # 10+10 + 11+11 + 12+12 + 13+13 + 10 = 102
        assert eval_whnf(CThunk(v_shapes.f1), cache, tc).n == 102
        assert isinstance(clos_s.memo, VClosureMemo)
        assert clos_s.memo.vals[0].n == 10
        assert clos_s.memo.vals[1].n == 11
        assert clos_s.memo.vals[2].n == 12
        assert clos_s.memo.vals[3].n == 13

        # 2d. Multi-arg `len(cargs) > 1` WITH a genuine non-None outer `args` spine
        #     (`Let(h, ..., g i0 5).app(6)` pushes `[6]` onto `args` BEFORE entering
        #     `TAG_APP(TAG_BVAR)`!) for BOTH cache miss and cache hit, plus direct
        #     pointer-identity check that cache hit returns the exact cached closure!
        e_multi = Let(
            a, NAT, LitNat.int(10),
            Let(
                g, arrow(fin2, NAT, NAT, NAT),
                fun(x.binder(fin2), y.binder(NAT), z.binder(NAT))(
                    NAT_ADD.app(
                        NAT_ADD.app(fin_a.proj(0, BVar(2)), BVar(1)),
                        NAT_ADD.app(BVar(0), BVar(3)),
                    ),
                ),
                pair_mk.app(
                    arrow(fin2, NAT, NAT, NAT), NAT, BVar(0),
                    NAT_ADD.app(
                        NAT_ADD.app(
                            # Call 1 (None -> _VCLOSURE_SEEN): 0+1+2+10 = 13
                            BVar(0).app(i0, LitNat.int(1), LitNat.int(2)),
                            # Call 2 (MISS with live outer `args = [4]`): 0+3+4+10 = 17
                            Let(h, NAT, LitNat.int(0), BVar(1).app(i0, LitNat.int(3))).app(LitNat.int(4)),
                        ),
                        # Call 3 (HIT with live outer `args = [6]`): 0+5+6+10 = 21
                        Let(h, NAT, LitNat.int(0), BVar(1).app(i0, LitNat.int(5))).app(LitNat.int(6)),
                    ),
                ),
            ),
        )
        v_multi = eval_whnf(cache.compile_expr(e_multi, None), cache, tc)
        clos_m = v_multi.f0
        assert eval_whnf(CThunk(v_multi.f1), cache, tc).n == 51
        assert isinstance(clos_m.memo, VClosureMemo)
        cached_row0 = clos_m.memo.vals[0]
        assert isinstance(cached_row0, VClosure)
        # Re-calling `clos_m` on `i0` returns the EXACT cached `VClosure` object!
        i0_val = eval_whnf(cache.compile_expr(i0, None), cache, tc)
        i1_val = eval_whnf(cache.compile_expr(i1, None), cache, tc)
        assert eval_whnf(CApp(CVal(clos_m), [CVal(i0_val)]), cache, tc) is cached_row0

        # 2e. `Fin.foldl`-style unforced `Thunk(CFullCtor)` through the **inner
        #     `VClosure` apply path**: wrap `f` inside a thunk (`id_fn (fun x => ...)`)
        #     and dispatch through a `Nat`-taking helper `h` (`memo_eligible = False`)
        #     so calls 1 (SEEN), 2 (probe -> VClosureMemo), and 3 (HIT!) all run
        #     through inner `VClosure` apply on `Thunk(CFullCtor)`.
        id_fn_ty = arrow(fin2, NAT)
        id_fn = fun(z.binder(id_fn_ty))(BVar(0))
        e_fold_ctor = Let(
            a, NAT, LitNat.int(10),
            Let(
                f, id_fn_ty,
                id_fn.app(fun(x.binder(fin2))(NAT_ADD.app(fin_a.proj(0, BVar(0)), BVar(1)))),
                Let(
                    h, arrow(NAT, NAT),
                    fun(n.binder(NAT))(
                        BVar(1).app(fin_a_mk.app(LitNat.int(2), BVar(0), hp.const())),
                    ),
                    pair_mk.app(
                        id_fn_ty, NAT, BVar(1),
                        NAT_ADD.app(
                            NAT_ADD.app(
                                BVar(0).app(LitNat.int(1)),
                                BVar(0).app(LitNat.int(1)),
                            ),
                            BVar(0).app(LitNat.int(1)),
                        ),
                    ),
                ),
            ),
        )
        v_fold_ctor = eval_whnf(cache.compile_expr(e_fold_ctor, None), cache, tc)
        assert eval_whnf(CThunk(v_fold_ctor.f1), cache, tc).n == 33
        clos_fc = eval_whnf(CThunk(v_fold_ctor.f0), cache, tc)
        assert isinstance(clos_fc, VClosure) and isinstance(clos_fc.memo, VClosureMemo)
        assert clos_fc.memo.vals[1].n == 11

        # 3. TCO preservation on 1-shot `Fin`-passing tail recursion (depth 500):
        #    every intermediate closure is called once -> stays `_VCLOSURE_SEEN`,
        #    never allocates `VClosureMemo`.
        tco_step_lam = fun(n.binder(NAT), ih.binder(arrow(fin2, NAT)), x.binder(fin2))(
            BVar(1).app(BVar(0)),
        )
        tco_fn = nat_rec.app(
            fun(n.binder(NAT))(arrow(fin2, NAT)),
            fun(x.binder(fin2))(NAT_ADD.app(fin_a.proj(0, BVar(0)), LitNat.int(1))),
            tco_step_lam,
            LitNat.int(500),
        )
        tco_code = cache.compile_expr(tco_fn.app(i0), None)
        assert eval_whnf(tco_code, cache, tc).n == 1
        tco_app = tco_code.thunk.code if isinstance(tco_code, CThunk) else tco_code
        step_inner_lam = tco_app.args[2].body.body
        assert isinstance(step_inner_lam, CLam) and step_inner_lam.memo_eligible is True

        # 4. Polymorphic runtime promotion (`memo_fin: False -> True`) AND
        #    genuine open-closure `ctor_node` isolation (`FinA.mk 0 _` vs
        #    `FinB.mk 0 _`): `mk = fun (a : Nat) (x : ty) => Pair2.mk TYPE Nat x a`.
        #    Warming `mk 1 i0` flips the inner polymorphic `CLam`'s `memo_fin = True`,
        #    so the second closure `f = mk 10` allocates a `VFinClosure`. Then call
        #    `f` 2x on `FinA` (allocating `VClosureMemo` locked to `FinA.mk`), 2x on
        #    `FinB` (projecting as `FinB` — would bail if `FinA` hit), then 1x on
        #    `FinA`, and test inner `VFinClosure` apply too!
        poly_pair_ty = pair_n.const().app(TYPE, NAT)
        e_distinct = Let(
            ty, TYPE, TYPE,
            Let(
                g, arrow(NAT, BVar(0), poly_pair_ty),
                fun(a.binder(NAT), x.binder(BVar(1)))(
                    pair_mk.app(TYPE, NAT, BVar(0), BVar(1)),
                ),
                Let(
                    n, NAT,
                    Let(
                        h, arrow(TYPE, poly_pair_ty), BVar(0).app(LitNat.int(1)),
                        pair_n.proj(1, BVar(0).app(i0)),
                    ),
                    Let(
                        f, arrow(TYPE, poly_pair_ty), BVar(1).app(LitNat.int(10)),
                        pair_mk.app(
                            arrow(TYPE, poly_pair_ty), NAT, BVar(0),
                            NAT_ADD.app(
                                BVar(1),  # forces warmup call `mk 1 i0` BEFORE `f = mk 10`!
                                NAT_ADD.app(
                                    NAT_ADD.app(
                                        fin_a.proj(0, pair_n.proj(0, BVar(0).app(i0))),
                                        fin_a.proj(0, pair_n.proj(0, BVar(0).app(i0))),
                                    ),
                                    NAT_ADD.app(
                                        NAT_ADD.app(
                                            fin_b.proj(0, pair_n.proj(0, BVar(0).app(b0))),
                                            pair_n.proj(1, BVar(0).app(b0)),
                                        ),
                                        pair_n.proj(1, BVar(0).app(i0)),
                                    ),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
        )
        v_distinct = eval_whnf(cache.compile_expr(e_distinct, None), cache, tc)
        assert eval_whnf(CThunk(v_distinct.f1), cache, tc).n == 21
        clos_d = eval_whnf(CThunk(v_distinct.f0), cache, tc)
        assert isinstance(clos_d, VFinClosure)
        assert clos_d.lam_node.memo_fin is True
        assert isinstance(clos_d.memo, VClosureMemo)
        fin_a_cnode = cache.const_node(fin_a_mk.const())
        assert clos_d.memo.ctor_node is fin_a_cnode
        assert clos_d.memo.vals[0] is not None
        # Also test inner `VFinClosure` apply path (`CApp(CVal(clos_d), [CVal(b0)])`).
        b0_val = eval_whnf(cache.compile_expr(b0, None), cache, tc)
        inner_b = eval_whnf(CApp(CVal(clos_d), [CVal(b0_val)]), cache, tc)
        assert inner_b.f0.ctor_node is cache.const_node(fin_b_mk.const())
        assert clos_d.memo.ctor_node is fin_a_cnode

        # 4b. Positive `_maybe_enable_fin_memo_code` promotion via `TAG_APP`
        #     (`fn_tag == TAG_BVAR` where `f` is already a bound `VClosure`).
        e_promo_tagapp = Let(
            ty, TYPE, TYPE,
            Let(
                g, arrow(NAT, NAT),
                fun(a.binder(NAT))(
                    Let(
                        f, arrow(BVar(1), poly_pair_ty),
                        fun(x.binder(BVar(1)))(pair_mk.app(TYPE, NAT, BVar(0), BVar(1))),
                        pair_n.proj(1, BVar(0).app(i0)),
                    ),
                ),
                BVar(0).app(LitNat.int(1)),
            ),
        )
        promo_code = cache.compile_expr(e_promo_tagapp, None)
        promo_root = promo_code.thunk.code if isinstance(promo_code, CThunk) else promo_code
        promo_inner_lam = promo_root.body.val_code.body.val_code
        assert isinstance(promo_inner_lam, CLam)
        assert promo_inner_lam.memo_eligible is True and promo_inner_lam.memo_fin is False
        assert eval_whnf(promo_code, cache, tc).n == 1
        assert promo_inner_lam.memo_fin is True

        # 5. Genuine open-closure boundary `k = 15` (memoized) vs `k = 16`
        #    (retires partial `VClosureMemo` to `_VCLOSURE_NOMEMO` so large `Fin`
        #    domains like `Fin 36` never split JIT traces on `k < 16`).
        i15 = fin_a_mk.app(LitNat.int(30), LitNat.int(15), hp.const())
        i16 = fin_a_mk.app(LitNat.int(30), LitNat.int(16), hp.const())
        e_bound = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i15), BVar(0).app(i15)),
            ),
        )
        v_bound = eval_whnf(cache.compile_expr(e_bound, None), cache, tc)
        clos_b = v_bound.f0
        assert eval_whnf(CThunk(v_bound.f1), cache, tc).n == 50
        assert isinstance(clos_b.memo, VClosureMemo)
        assert clos_b.memo.vals[15].n == 25
        # Seeing `k = 16` retires `clos_b.memo` to `_VCLOSURE_NOMEMO` while
        # returning the exact result for both `k = 16` and subsequent `k = 15`.
        i15_val = eval_whnf(cache.compile_expr(i15, None), cache, tc)
        i16_val = eval_whnf(cache.compile_expr(i16, None), cache, tc)
        assert eval_whnf(CApp(CVal(clos_b), [CVal(i16_val)]), cache, tc).n == 26
        assert clos_b.memo is _VCLOSURE_NOMEMO
        assert eval_whnf(CApp(CVal(clos_b), [CVal(i15_val)]), cache, tc).n == 25

        # Also test `k == -2` retirement via `TAG_APP` (`fn_tag == TAG_BVAR`)
        # with bound `i16`, dynamic `CFullCtor(FinA.mk, [_, BVar(16), _])`,
        # unforced `Thunk(CFullCtor)` with `f0 = 16`, and `VBigNat`!
        e_retire_tagapp = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(
                    NAT_ADD.app(BVar(0).app(i15), BVar(0).app(i15)),
                    BVar(0).app(i16),
                ),
            ),
        )
        v_rt = eval_whnf(cache.compile_expr(e_retire_tagapp, None), cache, tc)
        assert eval_whnf(CThunk(v_rt.f1), cache, tc).n == 76
        assert v_rt.f0.memo is _VCLOSURE_NOMEMO

        e_retire_cfull = _wrap_open_fin_fn(
            Let(
                n, NAT, LitNat.int(16),
                pair_mk.app(
                    arrow(fin2, NAT), NAT, BVar(1),
                    NAT_ADD.app(
                        NAT_ADD.app(BVar(1).app(i15), BVar(1).app(i15)),
                        BVar(1).app(fin_a_mk.app(LitNat.int(30), BVar(0), hp.const())),
                    ),
                ),
            ),
        )
        v_rcf = eval_whnf(cache.compile_expr(e_retire_cfull, None), cache, tc)
        assert eval_whnf(CThunk(v_rcf.f1), cache, tc).n == 76
        assert v_rcf.f0.memo is _VCLOSURE_NOMEMO

        # Unforced `Thunk(CFullCtor)` with `f0 = 16` retires a live `VClosureMemo`.
        e_retire_th = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i15), BVar(0).app(i15)),
            ),
        )
        v_rth = eval_whnf(cache.compile_expr(e_retire_th, None), cache, tc)
        assert eval_whnf(CThunk(v_rth.f1), cache, tc).n == 50
        clos_rth = v_rth.f0
        assert isinstance(clos_rth.memo, VClosureMemo)
        th_cfull16 = eval_whnf(
            cache.compile_expr(
                Let(
                    n, NAT, LitNat.int(16),
                    box_mk.app(fin_a_mk.app(LitNat.int(30), BVar(0), hp.const())),
                ),
                None,
            ),
            cache, tc,
        ).f0
        assert isinstance(th_cfull16, Thunk) and th_cfull16.val is None
        assert eval_whnf(CApp(CVal(clos_rth), [CThunk(th_cfull16)]), cache, tc).n == 26
        assert clos_rth.memo is _VCLOSURE_NOMEMO

        # `VBigNat` (`1 << 80`) also retires an already-active `VClosureMemo`.
        v_rbig = eval_whnf(cache.compile_expr(e_retire_th, None), cache, tc)
        assert eval_whnf(CThunk(v_rbig.f1), cache, tc).n == 50
        assert isinstance(v_rbig.f0.memo, VClosureMemo)
        i_big_val = eval_whnf(
            cache.compile_expr(
                fin_a_mk.app(LitNat.long(1 << 80), LitNat.long(1 << 80), hp.const()),
                None,
            ),
            cache, tc,
        )
        assert eval_whnf(CApp(CVal(v_rbig.f0), [CVal(i_big_val)]), cache, tc).big.eq(
            LitNat.long((1 << 80) + 10).val,
        )
        assert v_rbig.f0.memo is _VCLOSURE_NOMEMO

        e_only16 = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i16), BVar(0).app(i16)),
            ),
        )
        v_only16 = eval_whnf(cache.compile_expr(e_only16, None), cache, tc)
        assert eval_whnf(CThunk(v_only16.f1), cache, tc).n == 52
        assert v_only16.f0.memo is _VCLOSURE_NOMEMO

        # 6. Negative, `_VCLOSURE_SEEN2`/`_VCLOSURE_NOMEMO`, & bail edge cases:
        # 6a. Closed `CLam.closed_val` (`env is None`) stays a plain `VClosure`.
        e_closed = Let(
            f, arrow(fin2, NAT),
            fun(x.binder(fin2))(NAT_ADD.app(fin_a.proj(0, BVar(0)), LitNat.int(1))),
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i0), BVar(0).app(i0)),
            ),
        )
        v_closed = eval_whnf(cache.compile_expr(e_closed, None), cache, tc)
        assert eval_whnf(CThunk(v_closed.f1), cache, tc).n == 2
        assert v_closed.f0.env is None and not isinstance(v_closed.f0, VFinClosure)

        # 6b. Open `VClosure` with `uses_arg == False` stays a plain `VClosure`.
        e_unused = Let(
            a, NAT, LitNat.int(7),
            Let(
                f, arrow(fin2, NAT),
                fun(x.binder(fin2))(BVar(1)),
                pair_mk.app(
                    arrow(fin2, NAT), NAT, BVar(0),
                    NAT_ADD.app(BVar(0).app(i0), BVar(0).app(i0)),
                ),
            ),
        )
        v_unused = eval_whnf(cache.compile_expr(e_unused, None), cache, tc)
        assert eval_whnf(CThunk(v_unused.f1), cache, tc).n == 14
        assert v_unused.f0.lam_node.memo_eligible is False
        assert not isinstance(v_unused.f0, VFinClosure)

        # 6c. `VBigNat` field 0 (`1 << 80`) transitions to `_VCLOSURE_NOMEMO`.
        big_val = LitNat.long(1 << 80)
        i_big = fin_a_mk.app(big_val, big_val, hp.const())
        e_big = _wrap_open_fin_fn(
            pair_mk.app(
                arrow(fin2, NAT), NAT, BVar(0),
                NAT_ADD.app(BVar(0).app(i_big), BVar(0).app(i_big)),
            ),
        )
        v_big = eval_whnf(cache.compile_expr(e_big, None), cache, tc)
        assert eval_whnf(CThunk(v_big.f1), cache, tc).big.eq(
            (LitNat.long((1 << 81) + 20)).val,
        )
        assert v_big.f0.memo is _VCLOSURE_NOMEMO

        # 6d. Polymorphic (`x : ty`, `memo_eligible = True`, `memo_fin = False`)
        #     closure called on non-`pmask == 2` `VCtor2` (`pmask == 0`, `1`, `3`)
        #     never promotes `memo_fin` and stays a plain 2-field `VClosure`!
        p0_val = pair_mk.app(NAT, NAT, LitNat.int(0), LitNat.int(1))
        r1_val = rev_mk.app(hp.const(), LitNat.int(0))
        bp3_val = bothp_mk.app(hp.const(), hp.const())
        assert cache.const_node(pair_mk.const()).prop_field_mask == 0
        assert cache.const_node(rev_mk.const()).prop_field_mask == 1
        assert cache.const_node(bothp_mk.const()).prop_field_mask == 3
        for ctor_arg in (p0_val, r1_val, bp3_val):
            e_pm = Let(
                a, NAT, LitNat.int(5),
                Let(
                    ty, TYPE, TYPE,
                    Let(
                        f, arrow(BVar(0), pair_n.const().app(BVar(0), NAT)),
                        fun(x.binder(BVar(0)))(pair_mk.app(TYPE, NAT, BVar(0), BVar(2))),
                        pair_mk.app(
                            arrow(TYPE, pair_n.const().app(TYPE, NAT)), NAT, BVar(0),
                            NAT_ADD.app(
                                pair_n.proj(1, BVar(0).app(ctor_arg)),
                                pair_n.proj(1, BVar(0).app(ctor_arg)),
                            ),
                        ),
                    ),
                ),
            )
            v_pm = eval_whnf(cache.compile_expr(e_pm, None), cache, tc)
            assert eval_whnf(CThunk(v_pm.f1), cache, tc).n == 10
            assert v_pm.f0.lam_node.memo_eligible is True
            assert v_pm.f0.lam_node.memo_fin is False
            assert not isinstance(v_pm.f0, VFinClosure)

        # 6e. Unforced retry state transitions on `VFinClosure`:
        #     - Generic unforced thunk: `None -> _VCLOSURE_SEEN -> _VCLOSURE_SEEN2 -> _VCLOSURE_NOMEMO`.
        #     - Lazy `Fin` (`VCtor2` with unforced `f0` thunk, e.g. `Fin.succ`/`Fin.add`)
        #       transitions `_VCLOSURE_SEEN -> _VCLOSURE_SEEN2`, then recovers to
        #       `VClosureMemo` on Call 3 once passed a forced `Fin`!
        #     - Same recovery via `TAG_APP` when Call 2 passes `CFullCtor(Fin.mk, [CApp(...), _])`!
        e_unforced_retry = Let(
            a, NAT, LitNat.int(5),
            fun(x.binder(fin2))(pair_mk.app(TYPE, NAT, BVar(0), BVar(1))),
        )
        clos_u = eval_whnf(cache.compile_expr(e_unforced_retry, None), cache, tc)
        assert isinstance(clos_u, VFinClosure) and clos_u.memo is None
        th_c = cache.compile_expr(NAT_ADD.app(LitNat.int(1), LitNat.int(2)), None)
        assert isinstance(th_c, CThunk)
        for expected_state in (_VCLOSURE_SEEN, _VCLOSURE_SEEN2, _VCLOSURE_NOMEMO):
            fresh_th = CThunk(Thunk(th_c.thunk.code, None))
            res_u = eval_whnf(CApp(CVal(clos_u), [fresh_th]), cache, tc)
            assert res_u.f1.n == 5
            assert clos_u.memo is expected_state

        # Lazy `VCtor2(FinA.mk, Thunk(0+1), _V_ATOM)` -> `_VCLOSURE_SEEN2`, then
        # recovers to `VClosureMemo` on Call 3 with `i0_val`!
        clos_recov = eval_whnf(cache.compile_expr(e_unforced_retry, None), cache, tc)
        lazy_fin_expr = fin_a_mk.app(
            LitNat.int(2), NAT_ADD.app(LitNat.int(0), LitNat.int(1)), hp.const(),
        )
        lazy_fin_val = eval_whnf(cache.compile_expr(lazy_fin_expr, None), cache, tc)
        assert isinstance(lazy_fin_val.f0, Thunk) and lazy_fin_val.f0.val is None
        assert eval_whnf(CApp(CVal(clos_recov), [CVal(i0_val)]), cache, tc).f1.n == 5
        assert clos_recov.memo is _VCLOSURE_SEEN
        assert eval_whnf(CApp(CVal(clos_recov), [CVal(lazy_fin_val)]), cache, tc).f1.n == 5
        assert clos_recov.memo is _VCLOSURE_SEEN2
        assert eval_whnf(CApp(CVal(clos_recov), [CVal(i0_val)]), cache, tc).f1.n == 5
        assert isinstance(clos_recov.memo, VClosureMemo)

        # `TAG_APP` with `CFullCtor(FinA.mk, [CApp(...), _])` on Call 2 -> `_VCLOSURE_SEEN2`,
        # then recovers to `VClosureMemo` on Call 3 with `i0`!
        e_tagapp_recov = _wrap_open_fin_fn(
            Let(
                n, NAT, LitNat.int(0),
                pair_mk.app(
                    arrow(fin2, NAT), NAT, BVar(1),
                    NAT_ADD.app(
                        NAT_ADD.app(
                            BVar(1).app(i0),
                            BVar(1).app(
                                fin_a_mk.app(
                                    LitNat.int(2),
                                    NAT_ADD.app(BVar(0), LitNat.int(1)),
                                    hp.const(),
                                ),
                            ),
                        ),
                        BVar(1).app(i0),
                    ),
                ),
            ),
        )
        v_tr = eval_whnf(cache.compile_expr(e_tagapp_recov, None), cache, tc)
        assert eval_whnf(CThunk(v_tr.f1), cache, tc).n == 31
        assert isinstance(v_tr.f0.memo, VClosureMemo)
        assert v_tr.f0.memo.vals[0].n == 10

        # 6f. `_EvalBail` inside a memoized body leaves `memo.vals[k]` as `None`.
        e_bail_setup = Let(
            a, NAT, LitNat.int(1),
            fun(x.binder(fin2))(
                nat_rec.app(
                    fun(n.binder(NAT))(NAT),
                    BVar(1),  # x.val == 0 -> returns 1
                    fun(n.binder(NAT), ih.binder(NAT))(opaque_nat.const()),
                    fin_a.proj(0, BVar(0)),
                ),
            ),
        )
        clos_bail = eval_whnf(cache.compile_expr(e_bail_setup, None), cache, tc)
        assert isinstance(clos_bail, VClosure) and clos_bail.env is not None
        assert eval_whnf(CApp(CVal(clos_bail), [CVal(i0_val)]), cache, tc).n == 1
        assert eval_whnf(CApp(CVal(clos_bail), [CVal(i0_val)]), cache, tc).n == 1
        assert isinstance(clos_bail.memo, VClosureMemo)
        assert clos_bail.memo.vals[0].n == 1
        assert clos_bail.memo.vals[1] is None
        with pytest.raises(_EvalBail):
            eval_whnf(CApp(CVal(clos_bail), [CVal(i1_val)]), cache, tc)
        assert clos_bail.memo.vals[1] is None

        # 7. `KUpdate` clears `thunk.env = None` on success, preserves `env` on bail.
        mk_th = fun(n.binder(NAT))(
            box_mk.app(NAT_ADD.app(BVar(0), LitNat.int(22))),
        ).app(LitNat.int(20))
        v_box = eval_whnf(cache.compile_expr(mk_th, None), cache, tc)
        th = v_box.f0
        assert isinstance(th, Thunk) and th.val is None and th.env is not None
        assert eval_whnf(CThunk(th), cache, tc).n == 42
        assert th.val is not None and th.env is None

        mk_bail_th = fun(n.binder(NAT))(
            box_mk.app(NAT_ADD.app(opaque_nat.const(), BVar(0))),
        ).app(LitNat.int(20))
        v_bail_box = eval_whnf(cache.compile_expr(mk_bail_th, None), cache, tc)
        th_bail = v_bail_box.f0
        assert isinstance(th_bail, Thunk) and th_bail.val is None and th_bail.env is not None
        with pytest.raises(_EvalBail):
            eval_whnf(CThunk(th_bail), cache, tc)
        assert th_bail.val is None and th_bail.env is not None

        # 8. `List.rec` over `List (FinA 2)` (length 3050) with an open reused
        #    `cons_case` closure preserves `rec_edge = True` on cache hits so
        #    `steps` crosses `_JIT_MIN_CALL_STEPS = 3000` and promotes `jit_hot`!
        list_fin2 = list_n.const().app(fin2)
        mk_list_3050 = nat_rec.app(
            fun(n.binder(NAT))(list_fin2),
            list_nil.app(fin2),
            fun(n.binder(NAT), ih.binder(list_fin2))(list_cons.app(fin2, i1, BVar(0))),
            LitNat.int(3050),
        )
        list_rec = list_n.child("rec").const([LEVEL_ONE])
        sum_list_expr = Let(
            a, NAT, LitNat.int(1),  # forces `cons_case` to be an open `VClosure`
            list_rec.app(
                fin2,
                fun(x.binder(list_fin2))(NAT),
                LitNat.int(0),
                fun(hd.binder(fin2), tl.binder(list_fin2), ih.binder(NAT))(
                    NAT_ADD.app(NAT_ADD.app(fin_a.proj(0, BVar(2)), BVar(3)), BVar(0)),
                ),
                mk_list_3050,
            ),
        )
        sum_list_code = cache.compile_expr(sum_list_expr, None)
        assert eval_whnf(sum_list_code, cache, tc).n == 6100
        # Verify the inner `fun tl ih => ...` body became `jit_hot`!
        let_node = sum_list_code.thunk.code if isinstance(sum_list_code, CThunk) else sum_list_code
        cons_lam = let_node.body.args[3]
        assert isinstance(cons_lam, CLam) and cons_lam.memo_eligible is True
        assert cons_lam.body.body.jit_hot is True

        # 9. Curried 2D `FinA 2 -> FinA 2 -> Nat` (matrix power chain of depth 18):
        #    M_0 i j = i.val + j.val + 1;
        #    M_{k+1} i j = M_k i 0 + M_k i 1 + M_k 0 j + M_k 1 j  =>  exponential without 2D memo!
        mat_ty = arrow(fin2, fin2, NAT)
        mat_chain = nat_rec.app(
            fun(n.binder(NAT))(mat_ty),
            fun(x.binder(fin2), y.binder(fin2))(
                NAT_ADD.app(NAT_ADD.app(fin_a.proj(0, BVar(1)), fin_a.proj(0, BVar(0))), LitNat.int(1)),
            ),
            fun(n.binder(NAT), ih.binder(mat_ty), x.binder(fin2), y.binder(fin2))(
                NAT_ADD.app(
                    NAT_ADD.app(BVar(2).app(BVar(1), i0), BVar(2).app(BVar(1), i1)),
                    NAT_ADD.app(BVar(2).app(i0, BVar(0)), BVar(2).app(i1, BVar(0))),
                ),
            ),
            LitNat.int(18),
        )
        # Reference recurrence in Python:
        m = [[1, 2], [2, 3]]
        for _ in range(18):
            m = [[m[i][0] + m[i][1] + m[0][j] + m[1][j] for j in range(2)] for i in range(2)]
        assert eval_whnf(cache.compile_expr(mat_chain.app(i0, i1), None), cache, tc).n == m[0][1]


def test_nested_recursor_rollback_under_quot_rec_bail():
    """If compiling an outer recursor `R1` references a custom `Quot.rec` whose
    body triggers a nested recursor `R2` that raises `_EvalBail`, `Quot.rec`
    swallowing `_EvalBail` must NOT leave a half-built `CRec` for `R2` in
    `CodeCache._consts`."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import CDef, CRec, _EvalBail
    from rpylean.objects import RecRule

    u, v = names("u", "v")
    # Failing recursor `R2`: its rule RHS has a negative projection index,
    # causing `compile_dag` to raise `_EvalBail` mid-compilation.
    r2_n = Name.simple("FailRecInd")
    r2_mk = r2_n.child("mk").constructor(type=r2_n.const(), cidx=0)
    r2_ind = r2_n.inductive(type=TYPE, constructors=[r2_mk])
    bad_rhs = r2_n.proj(-1, r2_mk.const())
    r2_rec = r2_n.child("rec").recursor(
        type=TYPE, all=[r2_n],
        num_params=0, num_motives=1, num_minors=1, num_indices=0,
        rules=[RecRule(ctor_name=r2_mk.name, num_fields=0, rhs=bad_rhs)],
    )

    # Custom 2-level `Quot.rec` whose value references `R2.rec`, so
    # `visit_definition` catches `_EvalBail` when probing `_is_standard_quot_rec_body`.
    quot_rec = Name.simple("Quot").child("rec").definition(
        levels=[u, v], type=TYPE, value=r2_rec.const(),
    )

    # Outer recursor `R1` whose rule RHS references `Quot.rec.{0, 0}`.
    r1_n = Name.simple("OuterRecInd")
    r1_mk = r1_n.child("mk").constructor(type=r1_n.const(), cidx=0)
    r1_ind = r1_n.inductive(type=TYPE, constructors=[r1_mk])
    r1_rec = r1_n.child("rec").recursor(
        type=TYPE, all=[r1_n],
        num_params=0, num_motives=1, num_minors=1, num_indices=0,
        rules=[RecRule(
            ctor_name=r1_mk.name, num_fields=0,
            rhs=quot_rec.const([LEVEL_ZERO, LEVEL_ZERO]),
        )],
    )

    env = _bool_nat_env(extra=[r2_ind, r2_rec, quot_rec, r1_ind, r1_rec])
    cache = CodeCache(env.store)

    r1_node = cache.const_node(r1_rec.const())
    assert isinstance(r1_node, CRec)
    assert isinstance(r1_node.rules_rhs[0], CDef)
    # Critical invariant: `R2.rec` must NOT be poisoned in `cache._consts`!
    assert r2_rec.const() not in cache._consts
    assert cache._rec_compiling_depth == 0
    assert cache._rec_inserted == []
    # Re-requesting `R2.rec` must still raise `_EvalBail` cleanly (not return a half-built CRec).
    with pytest.raises(_EvalBail):
        cache.const_node(r2_rec.const())
    assert r2_rec.const() not in cache._consts


def test_canonical_rec_plan_and_rec_thunk():
    """Canonical recursors (`List.rec`, `Option.rec`, multi-recursive `Tree.rec`)
    extract `CRecPlan`s, skip `RecThunk` when `ih` is unused (`casesOn`), handle
    non-`VClosure` minors, and fall back cleanly on non-canonical reflexive rules."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import CLam, CRec, CRecPlan
    from rpylean._scalar._vm import eval_whnf

    u = Name.simple("u")
    u_lvl = u.as_level_param()
    type_u = u_lvl.succ().sort()
    alpha, a, x, l, r, ihl, ihr, hd, tl, ih, n = names(
        "α", "a", "x", "l", "r", "ihl", "ihr", "hd", "tl", "ih", "n",
    )
    alpha_fv = alpha.binder(type_u).fvar()

    # List.{nil, cons}
    list_n = Name.simple("MyList")
    list_u = list_n.const([u_lvl])
    list_nil = list_n.child("nil").constructor(
        levels=[u], type=forall(alpha_fv)(list_u.app(alpha_fv)),
        num_params=1, cidx=0,
    )
    list_cons = list_n.child("cons").constructor(
        levels=[u],
        type=forall(alpha_fv, hd.binder(alpha_fv), tl.binder(list_u.app(alpha_fv)))(
            list_u.app(alpha_fv),
        ),
        num_params=1, cidx=1,
    )
    list_ind = list_n.inductive(
        levels=[u], type=arrow(type_u, type_u),
        constructors=[list_nil, list_cons],
        num_params=1, is_recursive=True,
    )

    # Option.{none, some}
    opt_n = Name.simple("MyOpt")
    opt_u = opt_n.const([u_lvl])
    opt_none = opt_n.child("none").constructor(
        levels=[u], type=forall(alpha_fv)(opt_u.app(alpha_fv)),
        num_params=1, cidx=0,
    )
    opt_some = opt_n.child("some").constructor(
        levels=[u], type=forall(alpha_fv, a.binder(alpha_fv))(opt_u.app(alpha_fv)),
        num_params=1, cidx=1,
    )
    opt_ind = opt_n.inductive(
        levels=[u], type=arrow(type_u, type_u),
        constructors=[opt_none, opt_some],
        num_params=1, is_recursive=False,
    )

    # Binary Tree.{leaf, node} (two recursive fields!)
    tree_n = Name.simple("BinTree")
    tree_t = tree_n.const()
    tree_leaf = tree_n.child("leaf").constructor(
        type=arrow(NAT, tree_t), cidx=0,
    )
    tree_node = tree_n.child("node").constructor(
        type=arrow(tree_t, tree_t, tree_t), cidx=1,
    )
    tree_ind = tree_n.inductive(
        type=TYPE, constructors=[tree_leaf, tree_node], is_recursive=True,
    )

    # Reflexive tree: RTree.rnode (f : Nat -> RTree) — non-canonical fallback!
    rtree_n = Name.simple("RTree")
    rtree_t = rtree_n.const()
    rtree_rleaf = rtree_n.child("rleaf").constructor(
        type=arrow(NAT, rtree_t), cidx=0,
    )
    rtree_rnode = rtree_n.child("rnode").constructor(
        type=arrow(arrow(NAT, rtree_t), rtree_t), cidx=1,
    )
    rtree_ind = rtree_n.inductive(
        type=TYPE, constructors=[rtree_rleaf, rtree_rnode], is_recursive=True,
    )

    # Non-VClosure minor helper definition: `consSum hd tl ih := hd + ih`
    list_nat = list_n.const([LEVEL_ZERO]).app(NAT)
    cons_sum = Name.simple("consSum").definition(
        type=arrow(NAT, list_nat, NAT, NAT),
        value=fun(hd.binder(NAT), tl.binder(list_nat), ih.binder(NAT))(
            NAT_ADD.app(BVar(2), BVar(0)),
        ),
    )

    env = _bool_nat_env(extra=[list_ind, opt_ind, tree_ind, rtree_ind, cons_sum])
    env.add_recursors(list_ind)
    env.add_recursors(opt_ind)
    env.add_recursors(tree_ind)
    env.add_recursors(rtree_ind)

    cache = CodeCache(env.store)
    list_rec = list_n.child("rec").const([LEVEL_ONE, LEVEL_ZERO])
    opt_rec = opt_n.child("rec").const([LEVEL_ONE, LEVEL_ZERO])
    tree_rec = tree_n.child("rec").const([LEVEL_ONE])
    rtree_rec = rtree_n.child("rec").const([LEVEL_ONE])

    lr_node = cache.const_node(list_rec)
    assert isinstance(lr_node, CRec)
    assert isinstance(lr_node.rules_plans[0], CRecPlan)
    assert lr_node.rules_plans[0].minor_idx == 2 and lr_node.rules_plans[0].entries == []
    assert isinstance(lr_node.rules_plans[1], CRecPlan)
    assert lr_node.rules_plans[1].minor_idx == 3 and lr_node.rules_plans[1].entries == [0, 1, -2]

    or_node = cache.const_node(opt_rec)
    assert isinstance(or_node, CRec)
    assert or_node.rules_plans[0].entries == []
    assert or_node.rules_plans[1].entries == [0]

    tr_node = cache.const_node(tree_rec)
    assert isinstance(tr_node, CRec)
    assert tr_node.rules_plans[0].entries == [0]
    assert tr_node.rules_plans[1].entries == [0, 1, -1, -2]

    # Reflexive rule (`fun x => rtree_rec ... (f x)`) must stay non-canonical (`None`).
    rtr_node = cache.const_node(rtree_rec)
    assert isinstance(rtr_node, CRec)
    assert rtr_node.rules_plans[0] is not None
    assert rtr_node.rules_plans[1] is None

    # 1. List.rec sum via VClosure minor + non-VClosure CDef minor (`consSum`)
    xs = list_cons.const([LEVEL_ZERO]).app(
        NAT, LitNat.int(10),
        list_cons.const([LEVEL_ZERO]).app(
            NAT, LitNat.int(20),
            list_cons.const([LEVEL_ZERO]).app(
                NAT, LitNat.int(12),
                list_nil.const([LEVEL_ZERO]).app(NAT),
            ),
        ),
    )
    sum_vclos = list_rec.app(
        NAT, fun(x.binder(list_nat))(NAT), LitNat.int(0),
        fun(hd.binder(NAT), tl.binder(list_nat), ih.binder(NAT))(
            NAT_ADD.app(BVar(2), BVar(0)),
        ),
        xs,
    )
    sum_cdef = list_rec.app(
        NAT, fun(x.binder(list_nat))(NAT), LitNat.int(0),
        cons_sum.const(), xs,
    )
    assert syntactic_eq(env.eval_scalar(sum_vclos), LitNat.int(42))
    assert syntactic_eq(env.eval_scalar(sum_cdef), LitNat.int(42))

    # 2. Unused-ih casesOn pattern on List.rec (returns head = 10 without forcing tail)
    head_or_0 = list_rec.app(
        NAT, fun(x.binder(list_nat))(NAT), LitNat.int(0),
        fun(hd.binder(NAT), tl.binder(list_nat), ih.binder(NAT))(BVar(2)),
        xs,
    )
    assert syntactic_eq(env.eval_scalar(head_or_0), LitNat.int(10))

    # 3. Option.rec none and some
    opt_nat = opt_n.const([LEVEL_ZERO]).app(NAT)
    opt_none_val = opt_rec.app(
        NAT, fun(x.binder(opt_nat))(NAT), LitNat.int(7),
        fun(a.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
        opt_none.const([LEVEL_ZERO]).app(NAT),
    )
    opt_some_val = opt_rec.app(
        NAT, fun(x.binder(opt_nat))(NAT), LitNat.int(7),
        fun(a.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
        opt_some.const([LEVEL_ZERO]).app(NAT, LitNat.int(41)),
    )
    assert syntactic_eq(env.eval_scalar(opt_none_val), LitNat.int(7))
    assert syntactic_eq(env.eval_scalar(opt_some_val), LitNat.int(42))

    # 4. Multi-recursive BinTree sum: node(node(leaf 10, leaf 12), leaf 20) == 42
    t = tree_node.app(
        tree_node.app(tree_leaf.app(LitNat.int(10)), tree_leaf.app(LitNat.int(12))),
        tree_leaf.app(LitNat.int(20)),
    )
    tree_sum = tree_rec.app(
        fun(x.binder(tree_t))(NAT),
        fun(n.binder(NAT))(BVar(0)),
        fun(l.binder(tree_t), r.binder(tree_t), ihl.binder(NAT), ihr.binder(NAT))(
            NAT_ADD.app(BVar(1), BVar(0)),
        ),
        t,
    )
    assert syntactic_eq(env.eval_scalar(tree_sum), LitNat.int(42))

    # 5. Non-canonical reflexive RTree fallback: rnode (fun k => rleaf (k + 10))
    #    summed at k=0 and k=1 -> 10 + 11 = 21
    rt = rtree_rnode.app(fun(n.binder(NAT))(rtree_rleaf.app(NAT_ADD.app(BVar(0), LitNat.int(10)))))
    rt_sum = rtree_rec.app(
        fun(x.binder(rtree_t))(NAT),
        fun(n.binder(NAT))(BVar(0)),
        fun(l.binder(arrow(NAT, rtree_t)), ih.binder(arrow(NAT, NAT)))(
            NAT_ADD.app(BVar(0).app(LitNat.int(0)), BVar(0).app(LitNat.int(1))),
        ),
        rt,
    )
    assert syntactic_eq(env.eval_scalar(rt_sum), LitNat.int(21))

    # 6. Higher-order closure loop (`g 14 0` = 16384 steps > _JIT_MIN_NONREC_STEPS = 8192)
    #    promotes `lam_hot` on the higher-order lambda `fun a => ih (ih a)`.
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
    g_expr = nat_rec.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(a.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), a.binder(NAT))(
            BVar(1).app(BVar(1).app(BVar(0))),
        ),
        LitNat.int(14),
        LitNat.int(0),
    )
    with env.checker() as tc:
        g_code = cache.compile_expr(g_expr, None)
        assert eval_whnf(g_code, cache, tc).n == 16384
        rec_app = g_code.thunk.code if hasattr(g_code, "thunk") else g_code
        ho_lam = rec_app.args[2].body.body
        assert isinstance(ho_lam, CLam) and ho_lam.lam_hot is True

    # 7. Higher-order recursor `ho_lam` specialization + `steps` reset:
    #    A shared combinator `hoListRec (xs : MyList Nat) (step : Nat -> Nat -> Nat)`
    #    closes over `step` in its `cons` minor's `target.env.slot`.
    #    Running a 3050-element list with `hot_step` promotes `hot_step.jit_hot`
    #    (not the shared combinator body) and resets `steps = 0`, so a subsequent
    #    5-element call with `cold_step` in the same `eval_whnf` leaves
    #    `cold_step.jit_hot == False`.
    step_ty = arrow(NAT, NAT, NAT)
    f_var = Name.simple("f")
    ho_list_rec = Name.simple("hoListRec").definition(
        type=arrow(list_nat, step_ty, NAT),
        value=fun(x.binder(list_nat), f_var.binder(step_ty))(
            list_rec.app(
                NAT, fun(tl.binder(list_nat))(NAT), LitNat.int(0),
                fun(hd.binder(NAT), tl.binder(list_nat), ih.binder(NAT))(
                    BVar(3).app(BVar(2), BVar(0)),
                ),
                BVar(1),
            ),
        ),
    )
    env2 = _bool_nat_env(extra=[list_ind, ho_list_rec])
    env2.add_recursors(list_ind)
    cache2 = CodeCache(env2.store)
    mk_list = lambda count: nat_rec.app(
        fun(n.binder(NAT))(list_nat),
        list_nil.const([LEVEL_ZERO]).app(NAT),
        fun(n.binder(NAT), ih.binder(list_nat))(
            list_cons.const([LEVEL_ZERO]).app(NAT, LitNat.int(1), BVar(0)),
        ),
        LitNat.int(count),
    )
    hot_step = fun(a.binder(NAT), x.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0)))
    cold_step = fun(a.binder(NAT), x.binder(NAT))(
        NAT_ADD.app(NAT_ADD.app(BVar(1), LitNat.int(1)), BVar(0)),
    )
    combo_expr = NAT_ADD.app(
        ho_list_rec.const().app(mk_list(3050), hot_step),
        ho_list_rec.const().app(mk_list(5), cold_step),
    )
    with env2.checker() as tc2:
        combo_code = cache2.compile_expr(combo_expr, None)
        assert eval_whnf(combo_code, cache2, tc2).n == 3050 + 10
        root_app = combo_code.thunk.code if hasattr(combo_code, "thunk") else combo_code
        hot_call = root_app.args[0].thunk.code
        cold_call = root_app.args[1].thunk.code
        assert hot_call.args[1].jit_hot is True
        assert cold_call.args[1].jit_hot is False
        ho_def = cache2.const_node(ho_list_rec.const())
        shared_body = ho_def.body.body.body.args[3].body.body.body
        assert shared_body.jit_hot is False


def test_linear_brec_on_deforestation():
    """`CBrecOn` / `VBrecBelow` / `KBrecMajor` deforests verified linear
    `T.brecOn` calls (both `List.brecOn` and `Nat.brecOn`, with 0 or >0 extra
    args, `CDef` / `CApp(CDef)` / `CThunk` step functions, and trailing-arg
    `casesOn` splitters), while rejecting non-linear / course-of-values /
    under-applied / adversarial callers and falling back cleanly."""
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import CBrecOn, CLam
    from rpylean._scalar._vm import eval_whnf
    from rpylean.objects import Let

    a, b, f, hd, tl, ih, idx, m, n, t, x, d = names(
        "a", "b", "f", "hd", "tl", "ih", "idx", "m", "n", "t", "x", "d",
    )
    a_fv = a.binder(TYPE).fvar()
    b_fv = b.binder(TYPE).fvar()

    # PUnit and PProd
    punit_n = Name.simple("MyPUnit")
    punit_mk = punit_n.child("unit").constructor(type=punit_n.const(), cidx=0)
    punit_ind = punit_n.structure(type=TYPE, constructor=punit_mk)

    pprod_n = Name.simple("MyPProd")
    pprod_mk = pprod_n.child("mk").constructor(
        type=forall(a_fv, b_fv, x.binder(a_fv), d.binder(b_fv))(
            pprod_n.app(a_fv, b_fv),
        ),
        num_params=2,
    )
    pprod_ind = pprod_n.structure(
        type=arrow(TYPE, TYPE, TYPE), constructor=pprod_mk, num_params=2,
    )

    # MyList (α : Type)
    list_n = Name.simple("MyList")
    list_a = list_n.app(a_fv)
    list_nil = list_n.child("nil").constructor(
        type=forall(a_fv)(list_a), cidx=0, num_params=1,
    )
    list_cons = list_n.child("cons").constructor(
        type=forall(a_fv, hd.binder(a_fv), tl.binder(list_a))(list_a),
        cidx=1, num_params=1,
    )
    list_ind = list_n.inductive(
        type=arrow(TYPE, TYPE),
        constructors=[list_nil, list_cons],
        num_params=1,
        is_recursive=True,
    )
    list_nat = list_n.app(NAT)
    list_rec = list_n.child("rec").const([LEVEL_ONE])
    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])

    # MyList.casesOn & Nat.casesOn (splitters)
    list_cases_on = list_n.child("casesOn").definition(
        type=arrow(TYPE, TYPE, TYPE, TYPE, TYPE, TYPE),
        value=fun(
            a.binder(TYPE), m.binder(TYPE), t.binder(TYPE),
            x.binder(TYPE), f.binder(TYPE),
        )(
            list_rec.app(
                BVar(4), BVar(3), BVar(1),
                fun(hd.binder(TYPE), tl.binder(TYPE), ih.binder(TYPE))(
                    BVar(3).app(BVar(2), BVar(1)),
                ),
                BVar(2),
            ),
        ),
    )
    nat_cases_on = NAT.name.child("casesOn").definition(
        type=arrow(TYPE, NAT, TYPE, TYPE, TYPE),
        value=fun(
            m.binder(TYPE), t.binder(NAT), x.binder(TYPE), f.binder(TYPE),
        )(
            nat_rec.app(
                BVar(3), BVar(1),
                fun(n.binder(NAT), ih.binder(TYPE))(BVar(2).app(BVar(1))),
                BVar(2),
            ),
        ),
    )

    # Standard MyList.brecOn.go and MyList.brecOn
    list_brec_go = list_n.child("brecOn").child("go").definition(
        type=arrow(TYPE, TYPE, TYPE, TYPE, TYPE),
        value=fun(a.binder(TYPE), m.binder(TYPE), t.binder(TYPE), f.binder(TYPE))(
            list_rec.app(
                BVar(3), BVar(2),
                pprod_mk.app(
                    TYPE, TYPE,
                    BVar(0).app(list_nil.app(BVar(3)), punit_mk.const()),
                    punit_mk.const(),
                ),
                fun(hd.binder(TYPE), tl.binder(TYPE), ih.binder(TYPE))(
                    pprod_mk.app(
                        TYPE, TYPE,
                        BVar(3).app(
                            list_cons.app(BVar(6), BVar(2), BVar(1)),
                            BVar(0),
                        ),
                        BVar(0),
                    ),
                ),
                BVar(1),
            ),
        ),
    )
    list_brec_on = list_n.child("brecOn").definition(
        type=arrow(TYPE, TYPE, TYPE, TYPE, TYPE),
        value=fun(a.binder(TYPE), m.binder(TYPE), t.binder(TYPE), f.binder(TYPE))(
            pprod_n.proj(
                0, list_brec_go.app(BVar(3), BVar(2), BVar(1), BVar(0)),
            ),
        ),
    )

    # Standard Nat.brecOn.go and Nat.brecOn
    nat_brec_go = NAT.name.child("brecOn").child("go").definition(
        type=arrow(TYPE, NAT, TYPE, TYPE),
        value=fun(m.binder(TYPE), t.binder(NAT), f.binder(TYPE))(
            nat_rec.app(
                BVar(2),
                pprod_mk.app(
                    TYPE, TYPE,
                    BVar(0).app(LitNat.int(0), punit_mk.const()),
                    punit_mk.const(),
                ),
                fun(n.binder(NAT), ih.binder(TYPE))(
                    pprod_mk.app(
                        TYPE, TYPE,
                        BVar(2).app(NAT_SUCC.app(BVar(1)), BVar(0)),
                        BVar(0),
                    ),
                ),
                BVar(1),
            ),
        ),
    )
    nat_brec_on = NAT.name.child("brecOn").definition(
        type=arrow(TYPE, NAT, TYPE, TYPE),
        value=fun(m.binder(TYPE), t.binder(NAT), f.binder(TYPE))(
            pprod_n.proj(0, nat_brec_go.app(BVar(2), BVar(1), BVar(0))),
        ),
    )

    # Adversarial fake brecOn that swaps the PProd.mk fields (must NOT be CBrecOn)
    fake_brec_go = Name.simple("FakeList").child("brecOn").child("go").definition(
        type=arrow(TYPE, TYPE, TYPE, TYPE, TYPE),
        value=fun(a.binder(TYPE), m.binder(TYPE), t.binder(TYPE), f.binder(TYPE))(
            list_rec.app(
                BVar(3), BVar(2),
                pprod_mk.app(
                    TYPE, TYPE,
                    punit_mk.const(),
                    BVar(0).app(list_nil.app(BVar(3)), punit_mk.const()),
                ),
                fun(hd.binder(TYPE), tl.binder(TYPE), ih.binder(TYPE))(
                    pprod_mk.app(
                        TYPE, TYPE,
                        BVar(0),
                        BVar(3).app(
                            list_cons.app(BVar(6), BVar(2), BVar(1)),
                            BVar(0),
                        ),
                    ),
                ),
                BVar(1),
            ),
        ),
    )
    fake_brec_on = Name.simple("FakeList").child("brecOn").definition(
        type=arrow(TYPE, TYPE, TYPE, TYPE, TYPE),
        value=fun(a.binder(TYPE), m.binder(TYPE), t.binder(TYPE), f.binder(TYPE))(
            pprod_n.proj(
                0, fake_brec_go.app(BVar(3), BVar(2), BVar(1), BVar(0)),
            ),
        ),
    )

    # Step helper `getDF (dflt : Nat) (t : MyList Nat) (below : ...) (idx : Nat)`
    # matching Lean 4's `List.get!Internal._f` shape with trailing `below` to casesOn!
    getd_f = Name.simple("getDF").definition(
        type=arrow(NAT, list_nat, TYPE, NAT, NAT),
        value=fun(d.binder(NAT), t.binder(list_nat), ih.binder(TYPE), idx.binder(NAT))(
            list_cases_on.app(
                NAT, TYPE, BVar(2),
                fun(x.binder(TYPE))(BVar(4)),
                fun(hd.binder(NAT), tl.binder(list_nat), x.binder(TYPE))(
                    nat_cases_on.app(
                        TYPE, BVar(3),
                        BVar(2),
                        fun(n.binder(NAT))(pprod_n.proj(0, BVar(1)).app(BVar(0))),
                    ),
                ),
                BVar(1),
            ),
        ),
    )

    env = _bool_nat_env(extra=[
        punit_ind, pprod_ind, list_ind,
        list_cases_on, nat_cases_on,
        list_brec_go, list_brec_on,
        nat_brec_go, nat_brec_on,
        fake_brec_go, fake_brec_on,
        getd_f,
    ])
    env.add_recursors(punit_ind)
    env.add_recursors(pprod_ind)
    env.add_recursors(list_ind)
    cache = CodeCache(env.store)

    # Structural verification: real brecOns extract CBrecOn, fake stays CLam.
    lb_def = cache.const_node(list_brec_on.const())
    lb_body = cache.ensure_def_body(lb_def)
    assert isinstance(lb_body, CBrecOn)
    assert lb_body.num_args == 4
    assert lb_body.rules_rec_field == [-1, 1]

    nb_def = cache.const_node(nat_brec_on.const())
    nb_body = cache.ensure_def_body(nb_def)
    assert isinstance(nb_body, CBrecOn)
    assert nb_body.num_args == 3
    assert nb_body.rules_rec_field == [-1, 0]

    fb_def = cache.const_node(fake_brec_on.const())
    fb_body = cache.ensure_def_body(fb_def)
    assert isinstance(fb_body, CLam)

    # Build list [50, 49, ..., 1] via Nat.rec
    mk_nat_list = lambda count: nat_rec.app(
        fun(n.binder(NAT))(list_nat),
        list_nil.app(NAT),
        fun(n.binder(NAT), ih.binder(list_nat))(
            list_cons.app(NAT, NAT_ADD.app(BVar(1), LitNat.int(1)), BVar(0)),
        ),
        LitNat.int(count),
    )

    unwrap = lambda node: node.thunk.code if hasattr(node, "thunk") else node

    # 1. Linear MyList.brecOn with 0 extra args (`sum`), even on FIRST call!
    sum_step = fun(t.binder(list_nat), ih.binder(TYPE))(
        list_cases_on.app(
            NAT, TYPE, BVar(1),
            LitNat.int(0),
            fun(hd.binder(NAT), tl.binder(list_nat))(
                NAT_ADD.app(BVar(1), pprod_n.proj(0, BVar(2))),
            ),
        ),
    )
    sum_expr = list_brec_on.app(NAT, TYPE, mk_nat_list(50), sum_step)
    with env.checker() as tc:
        c_sum = cache.compile_expr(sum_expr, None)
        assert eval_whnf(c_sum, cache, tc).n == 50 * 51 // 2
        sum_lam = unwrap(unwrap(c_sum).args[3])
        assert isinstance(sum_lam, CLam)
        assert sum_lam.brec_linear_extra == 0

    # 2. Linear MyList.brecOn with 1 extra arg (`getDF` via CApp(CDef) + trailing below)
    getd_hit = list_brec_on.app(
        NAT, TYPE, mk_nat_list(50), getd_f.app(LitNat.int(999)), LitNat.int(10),
    )
    getd_oob = list_brec_on.app(
        NAT, TYPE, mk_nat_list(50), getd_f.app(LitNat.int(999)), LitNat.int(75),
    )
    with env.checker() as tc:
        c_hit = cache.compile_expr(getd_hit, None)
        assert eval_whnf(c_hit, cache, tc).n == 40
        c_oob = cache.compile_expr(getd_oob, None)
        assert eval_whnf(c_oob, cache, tc).n == 999
        getd_lam = cache.const_node(getd_f.const()).body.body
        assert isinstance(getd_lam, CLam)
        assert getd_lam.brec_linear_extra == 1

    # 3. Partially applied MyList.brecOn (n_extra = 0 < min_extra = 1) falls back cleanly
    getd_partial = list_brec_on.app(
        NAT, TYPE, mk_nat_list(10), getd_f.app(LitNat.int(999)),
    ).app(LitNat.int(3))
    assert syntactic_eq(env.eval_scalar(getd_partial), LitNat.int(7))

    # 4. Linear Nat.brecOn (sum 0..n) on literal and Nat.succ chain
    nat_sum_step = fun(t.binder(NAT), ih.binder(TYPE))(
        nat_cases_on.app(
            TYPE, BVar(1),
            LitNat.int(0),
            fun(n.binder(NAT))(
                NAT_ADD.app(NAT_ADD.app(BVar(0), LitNat.int(1)), pprod_n.proj(0, BVar(1))),
            ),
        ),
    )
    nat_sum_expr = nat_brec_on.app(TYPE, LitNat.int(40), nat_sum_step)
    nat_succ_chain = NAT_SUCC.app(NAT_SUCC.app(NAT_SUCC.app(LitNat.int(0))))
    nat_sum_succ = nat_brec_on.app(TYPE, nat_succ_chain, nat_sum_step)
    with env.checker() as tc:
        c_ns = cache.compile_expr(nat_sum_expr, None)
        assert eval_whnf(c_ns, cache, tc).n == 40 * 41 // 2
        ns_lam = unwrap(unwrap(c_ns).args[2])
        assert isinstance(ns_lam, CLam)
        assert ns_lam.brec_linear_extra == 0
        c_nss = cache.compile_expr(nat_sum_succ, None)
        assert eval_whnf(c_nss, cache, tc).n == 6

    # 5. Course-of-values Fibonacci (`below.1 + below.2.1`) MUST be rejected
    #    (`brec_linear_extra == -1`) and run in O(n) via fallback_body!
    fib_step = fun(t.binder(NAT), ih.binder(TYPE))(
        nat_cases_on.app(
            TYPE, BVar(1),
            LitNat.int(0),
            fun(n.binder(NAT))(
                nat_cases_on.app(
                    TYPE, BVar(0),
                    LitNat.int(1),
                    fun(m.binder(NAT))(
                        NAT_ADD.app(
                            pprod_n.proj(0, BVar(2)),
                            pprod_n.proj(0, pprod_n.proj(1, BVar(2))),
                        ),
                    ),
                ),
            ),
        ),
    )
    fib_expr = nat_brec_on.app(TYPE, LitNat.int(30), fib_step)
    with env.checker() as tc:
        c_fib = cache.compile_expr(fib_expr, None)
        assert eval_whnf(c_fib, cache, tc).n == 832040
        fib_lam = unwrap(unwrap(c_fib).args[2])
        assert isinstance(fib_lam, CLam)
        assert fib_lam.brec_linear_extra == -1

    # 6. Double use (`below.1 + below.1`) MUST be rejected (`-1`) and stay O(n)!
    pow2_step = fun(t.binder(NAT), ih.binder(TYPE))(
        nat_cases_on.app(
            TYPE, BVar(1),
            LitNat.int(1),
            fun(n.binder(NAT))(
                NAT_ADD.app(pprod_n.proj(0, BVar(1)), pprod_n.proj(0, BVar(1))),
            ),
        ),
    )
    pow2_expr = nat_brec_on.app(TYPE, LitNat.int(25), pow2_step)
    with env.checker() as tc:
        c_p2 = cache.compile_expr(pow2_expr, None)
        assert eval_whnf(c_p2, cache, tc).n == (1 << 25)
        p2_lam = unwrap(unwrap(c_p2).args[2])
        assert isinstance(p2_lam, CLam)
        assert p2_lam.brec_linear_extra == -1

    # 7. Under-applied `below.1` inside `let g := below.1; g 1 + g 2` (extra=1)
    #    and escaped `below` under unapplied `CLam` MUST both be rejected (`-1`)!
    sneaky_step = fun(t.binder(NAT), ih.binder(TYPE), idx.binder(NAT))(
        nat_cases_on.app(
            TYPE, BVar(2),
            BVar(0),
            fun(n.binder(NAT))(
                Let(
                    f, arrow(NAT, NAT), pprod_n.proj(0, BVar(2)),
                    NAT_ADD.app(BVar(0).app(LitNat.int(1)), BVar(0).app(LitNat.int(2))),
                ),
            ),
        ),
    )
    sneaky_expr = nat_brec_on.app(TYPE, LitNat.int(4), sneaky_step, LitNat.int(0))
    with env.checker() as tc:
        c_sn = cache.compile_expr(sneaky_expr, None)
        assert eval_whnf(c_sn, cache, tc).n == 24
        sn_lam = unwrap(unwrap(c_sn).args[2])
        assert isinstance(sn_lam, CLam)
        assert sn_lam.brec_linear_extra == -1

    escape_step = fun(t.binder(NAT), ih.binder(TYPE))(
        nat_cases_on.app(
            TYPE, BVar(1),
            fun(x.binder(NAT))(BVar(0)),
            fun(n.binder(NAT))(
                fun(x.binder(NAT))(
                    NAT_ADD.app(pprod_n.proj(0, BVar(2)).app(BVar(0)), LitNat.int(1)),
                ),
            ),
        ),
    )
    escape_expr = nat_brec_on.app(TYPE, LitNat.int(5), escape_step, LitNat.int(10))
    with env.checker() as tc:
        c_es = cache.compile_expr(escape_expr, None)
        assert eval_whnf(c_es, cache, tc).n == 15
        es_lam = unwrap(unwrap(c_es).args[2])
        assert isinstance(es_lam, CLam)
        assert es_lam.brec_linear_extra == -1


def test_head_strictness_and_apply_strict():
    """`compute_lam_strict_mode` and `KApplyStrict` evaluate arguments eagerly
    for statically verified head-strict lambdas (direct `Nat` ops, typeclass
    projections, `CProj`, `CRec` majors, and inductive `Nat.rec` compositions
    like `fun a => ih (ih a)`), while preserving exact call-by-need laziness
    for non-strict lambdas and non-strict `Nat.rec` bases."""
    from rpylean._scalar._analysis import compute_lam_strict_mode
    from rpylean._scalar._code import CodeCache
    from rpylean._scalar._nodes import CLam
    from rpylean._scalar._vm import eval_whnf

    a, b, f, ih, n, x, y = names("a", "b", "f", "ih", "n", "x", "y")
    a_fv = a.binder(TYPE).fvar()

    # Structure `Box (x : Nat)` and typeclass `MyAdd (α : Type)` with `add : α → α → α`.
    box_n = Name.simple("Box")
    box_mk = box_n.child("mk").constructor(type=arrow(NAT, box_n.const()), cidx=0)
    box_ind = box_n.structure(type=TYPE, constructor=box_mk)

    add_n = Name.simple("MyAdd")
    add_mk = add_n.child("mk").constructor(
        type=forall(a_fv, f.binder(arrow(a_fv, a_fv, a_fv)))(add_n.app(a_fv)),
        num_params=1,
    )
    add_ind = add_n.structure(
        type=arrow(TYPE, TYPE), constructor=add_mk, num_params=1,
    )
    add_add = add_n.child("add").definition(
        type=arrow(TYPE, TYPE, TYPE),
        value=fun(a.binder(TYPE), x.binder(TYPE))(add_n.proj(0, BVar(0))),
    )
    inst_add_nat = Name.simple("instMyAddNat").definition(
        type=add_n.app(NAT),
        value=add_mk.app(NAT, NAT_ADD),
    )
    # Opaque Nat axiom that would bail if ever forced!
    bad_nat = Name.simple("badNat").axiom(type=NAT)
    bad_expr = NAT_ADD.app(bad_nat.const(), LitNat.int(1))

    env = _bool_nat_env(extra=[box_ind, add_ind, add_add, inst_add_nat, bad_nat])
    env.add_recursors(env.declarations[BOOL.name])
    env.add_recursors(box_ind)
    env.add_recursors(add_ind)
    cache = CodeCache(env.store)

    nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
    bool_rec = BOOL.name.child("rec").const([LEVEL_ONE])

    # 1. Unconditionally head-strict lambdas (`strict_mode == 0`)
    lam_add_l = cache.compile_expr(
        fun(x.binder(NAT))(NAT_ADD.app(BVar(0), LitNat.int(1))), None,
    )
    lam_add_r = cache.compile_expr(
        fun(x.binder(NAT))(NAT_ADD.app(LitNat.int(1), BVar(0))), None,
    )
    lam_tc_add = cache.compile_expr(
        fun(x.binder(NAT))(
            add_add.app(NAT, inst_add_nat.const(), BVar(0), LitNat.int(1)),
        ),
        None,
    )
    lam_id = cache.compile_expr(fun(x.binder(NAT))(BVar(0)), None)
    lam_proj = cache.compile_expr(
        fun(x.binder(box_n.const()))(box_n.proj(0, BVar(0))), None,
    )
    lam_rec = cache.compile_expr(
        fun(x.binder(NAT))(
            nat_rec.app(
                fun(n.binder(NAT))(NAT), LitNat.int(0),
                fun(n.binder(NAT), ih.binder(NAT))(BVar(1)), BVar(0),
            ),
        ),
        None,
    )
    for lam in (lam_add_l, lam_add_r, lam_tc_add, lam_id, lam_proj, lam_rec):
        assert isinstance(lam, CLam)
        assert compute_lam_strict_mode(cache, lam) == 0

    # 2. Non-strict lambdas MUST be rejected (`strict_mode == -1`)
    lam_unused = cache.compile_expr(fun(x.binder(NAT))(LitNat.int(42)), None)
    lam_ctor = cache.compile_expr(
        fun(x.binder(NAT))(box_mk.app(BVar(0))), None,
    )
    lam_curried = cache.compile_expr(
        fun(x.binder(NAT), y.binder(NAT))(NAT_ADD.app(BVar(1), BVar(0))), None,
    )
    lam_branch = cache.compile_expr(
        fun(x.binder(NAT))(
            bool_rec.app(
                fun(b.binder(BOOL))(NAT), LitNat.int(7), BVar(0), BOOL_FALSE,
            ),
        ),
        None,
    )
    for lam in (lam_unused, lam_ctor, lam_curried, lam_branch):
        assert isinstance(lam, CLam)
        assert compute_lam_strict_mode(cache, lam) == -1

    # Lazy non-strict calls MUST NOT force `bad_expr`!
    lazy_branch_call = fun(x.binder(NAT))(
        bool_rec.app(
            fun(b.binder(BOOL))(NAT), LitNat.int(7), BVar(0), BOOL_FALSE,
        ),
    ).app(bad_expr)
    assert syntactic_eq(env.eval_scalar(lazy_branch_call), LitNat.int(7))

    # 3. Inductive Nat.rec strictness (`g 15 0 == 32768`) via typeclass add
    g_strict = nat_rec.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(a.binder(NAT))(
            add_add.app(NAT, inst_add_nat.const(), BVar(0), LitNat.int(1)),
        ),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), a.binder(NAT))(
            BVar(1).app(BVar(1).app(BVar(0))),
        ),
        LitNat.int(15),
        LitNat.int(0),
    )
    with env.checker() as tc:
        c_gs = cache.compile_expr(g_strict, None)
        assert eval_whnf(c_gs, cache, tc).n == 32768
        rec_app = c_gs.thunk.code if hasattr(c_gs, "thunk") else c_gs
        assert rec_app.args[1].strict_mode == 0
        assert rec_app.args[2].body.body.strict_mode == 1

    # 4. Non-strict Nat.rec base (`fun a => 42`) MUST NOT force `bad_expr`!
    g_lazy = nat_rec.app(
        fun(n.binder(NAT))(arrow(NAT, NAT)),
        fun(a.binder(NAT))(LitNat.int(42)),
        fun(n.binder(NAT), ih.binder(arrow(NAT, NAT)), a.binder(NAT))(
            BVar(1).app(BVar(1).app(BVar(0))),
        ),
        LitNat.int(5),
        bad_expr,
    )
    assert syntactic_eq(env.eval_scalar(g_lazy), LitNat.int(42))
