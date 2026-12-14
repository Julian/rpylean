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
    """String literals expand lazily through `String.ofList` on projection."""
    u = Name.simple("u")
    u_lvl = u.as_level_param()
    alpha, a, h, t, cs = names("α", "a", "h", "t", "cs")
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
        code = cache.compile_dag(dag, nid, {u: LEVEL_ZERO, v: LEVEL_ONE})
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
    """`Quot.lift` reduces through `_pop_prefix_keep(args, 6, 6)` and
    `_peel_nat_succ` peels runtime `Nat.succ` chains while bailing cleanly on
    non-`Nat.succ` 1-field constructors."""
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
