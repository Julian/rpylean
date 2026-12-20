"""
Self-contained unit tests for the Lean v4.38 kernel logic renovation
(Lean issue #14977, export format 3.2.0):

- Strict UTF-8 and Unicode scalar validation for strings and names (#16877)
- Complete universe level comparison (#15198)
- Per-inductive feature flags: isImpredicative, isK, hasProjections,
  hasEta, hasLargeElim (#16595)
- `Quot` living in `Sort (max 1 u)` (#15023)
- ByteArray literals, native `ByteArray.size` / `ByteArray.getAsNat!`,
  and UTF-8 `String` projection (#16917)
- Extended eta rules: major-premise structure eta before `whnf` (#15371),
  recursive unit-like eta with memoization (#15372 / #16896), and
  partial-application eta for constructors and recursors (#15373 / #15374)
- Reviewer soundness regressions (nested impredicative containers, cyclic
  `hasEta` stage isolation, lazy-delta `ByteArray` / `Nat` binop interaction)
"""

from collections import OrderedDict
import json

import pytest

from rpylean._rlib import rjson
from rpylean.environment import Environment
from rpylean.exceptions import (
    DeepRecursion,
    ExportError,
    InvalidProjection,
    TypeMismatch,
    UniverseTooHigh,
)
from rpylean.objects import (
    BOOL,
    BOOL_TRUE,
    BYTE_ARRAY,
    LEVEL_ONE,
    LEVEL_ZERO,
    NAT,
    NAT_ADD,
    NAT_POW,
    NAT_SHIFT_LEFT,
    NAT_SUCC,
    NAT_ZERO,
    PROP,
    STRING,
    TYPE,
    BVar,
    LitByteArray,
    LitNat,
    LitStr,
    Name,
    Quotient,
    arrow,
    forall,
    fun,
    names,
)
from rpylean.parser import from_export_str

# ---- Strict UTF-8 & Unicode scalar validation (Lean #16877) ---------------

class TestStrictUtf8Validation(object):
    @pytest.mark.parametrize("raw", [
        "",
        "hello",
        "\xc3\xa9",              # U+00E9 (2-byte)
        "\xe2\x82\xac",          # U+20AC (3-byte)
        "\xed\x9f\xbf",          # U+D7FF (last scalar before surrogates)
        "\xee\x80\x80",          # U+E000 (first scalar after surrogates)
        "\xf0\x9f\x98\x80",      # U+1F600 (4-byte)
        "\xf4\x8f\xbf\xbf",      # U+10FFFF (max Unicode scalar)
    ])
    def test_valid_utf8_accepted(self, raw):
        assert rjson.loads('"%s"' % raw).as_str() == raw

    @pytest.mark.parametrize("raw", [
        "\x80",                  # stray continuation byte
        "\xc0\xaf",              # overlong 2-byte '/'
        "\xc1\xbf",              # overlong 2-byte
        "\xe0\x80\xaf",          # overlong 3-byte
        "\xe0\x9f\xbf",          # overlong 3-byte
        "\xed\xa0\x80",          # UTF-8 high surrogate U+D800
        "\xed\xbf\xbf",          # UTF-8 low surrogate U+DFFF
        "\xf0\x80\x80\x80",      # overlong 4-byte
        "\xf4\x90\x80\x80",      # > U+10FFFF
        "\xf5\x80\x80\x80",      # invalid lead byte 0xF5
        "\xff",                  # invalid lead byte 0xFF
        "\xc3",                  # truncated 2-byte
        "\xe2\x82",              # truncated 3-byte
        "\xf0\x9f\x98",          # truncated 4-byte
        "\xc3\x20",              # bad continuation byte
    ])
    def test_invalid_utf8_rejected(self, raw):
        with pytest.raises(rjson.JSONError):
            rjson.loads('"%s"' % raw)

    @pytest.mark.parametrize("payload", [
        '{"ie":0,"strVal":"\x80"}\n',
        '{"ie":0,"strVal":"\xed\xa0\x80"}\n',
        '{"ie":0,"strVal":"\xc0\xaf"}\n',
        '{"ie":0,"strVal":"\xf4\x90\x80\x80"}\n',
        '{"ie":0,"strVal":"\\uD800"}\n',
        '{"ie":0,"strVal":"\\uDFFF"}\n',
        '{"ie":0,"strVal":"\\uD800a"}\n',
        '{"in":1,"str":{"pre":0,"str":"\x80"}}\n',
        '{"in":1,"str":{"pre":0,"str":"\xed\xa0\x80"}}\n',
        '{"in":1,"str":{"pre":0,"str":"\\uD800"}}\n',
    ])
    def test_parser_rejects_invalid_utf8_and_surrogates(self, payload):
        with pytest.raises(ExportError):
            from_export_str(payload)

    def test_parser_accepts_valid_utf8_and_surrogate_pairs(self):
        ndjson = (
            '{"meta":{"format":{"version":"3.2.0"}}}\n'
            '{"in":1,"str":{"pre":0,"str":"a\xc3\xa9"}}\n'
            '{"ie":0,"strVal":"\\uD83D\\uDE00"}\n'
            '{"ie":1,"sort":0}\n'
            '{"axiom":{"levelParams":[],"name":1,"type":1}}\n'
        )
        env = from_export_str(ndjson)
        try:
            assert Name.simple("a\xc3\xa9") in env.declarations
        finally:
            env.close()


# ---- Complete universe level comparison (Lean PR #15198) ------------------

def _eval_level(lvl, assign):
    """Evaluate a `Level` under a valuation ``assign : dict[str, int]``."""
    from rpylean.objects import LevelIMax, LevelMax, LevelParam, LevelSucc, LevelZero

    if isinstance(lvl, LevelZero):
        return 0
    if isinstance(lvl, LevelSucc):
        return _eval_level(lvl.parent, assign) + 1
    if isinstance(lvl, LevelMax):
        a = _eval_level(lvl.lhs, assign)
        b = _eval_level(lvl.rhs, assign)
        return a if a >= b else b
    if isinstance(lvl, LevelIMax):
        b = _eval_level(lvl.rhs, assign)
        if b == 0:
            return 0
        a = _eval_level(lvl.lhs, assign)
        return a if a >= b else b
    assert isinstance(lvl, LevelParam)
    return assign[lvl.name.str()]


class TestCompleteLevelComparison(object):
    def test_renovation_level_identities_and_inequalities(self):
        u = Name.simple("u").level()
        v = Name.simple("v").level()
        w = Name.simple("w").level()

        # Bas's pair: imax (u + 1) u =?= u vs max (imax (u + 1) u) 1
        bas = u.succ().imax(u)
        assert bas.leq(u.succ())
        assert u.leq(bas)
        assert not bas.leq(u)
        assert not bas.max(LEVEL_ONE).leq(u)
        assert bas.max(LEVEL_ONE).leq(u.succ())
        assert not u.succ().leq(bas)

        # Case-splitting on imax RHS parameter
        assert u.imax(v).leq(u.max(v))
        assert v.leq(u.imax(v))
        assert u.imax(v).imax(w).leq(u.max(v).imax(w))
        assert u.max(v).imax(w).leq(u.imax(w).max(v.imax(w)))
        assert u.imax(w).max(v.imax(w)).leq(u.max(v).imax(w))
        assert u.imax(v.imax(w)).eq(u.max(v).imax(w))
        assert u.imax(v).imax(w).leq(u.imax(v.imax(w)))
        assert not u.imax(v.imax(w)).leq(u.imax(v).imax(w))
        # imax (u + 1) v <= (imax u v) + 1 (holds for v = 0 and v >= 1)
        assert u.succ().imax(v).leq(u.imax(v).succ())
        assert not u.succ().imax(v).leq(u.imax(v).max(v.succ()))
        # max (imax u v) 1 = max (imax (max u 1) v) 1? Check: v=0 => 1=1; v>=1 => max u v 1 = max u v 1
        assert u.imax(v).max(LEVEL_ONE).eq(u.max(LEVEL_ONE).imax(v).max(LEVEL_ONE))

    def test_exhaustive_small_level_completeness_2_params(self):
        """For all generated levels over 2 params, `a.leq(b)` matches
        semantic validity over valuations in `{0, 1, 2, 3}`."""
        u = Name.simple("u").level()
        v = Name.simple("v").level()
        atoms = [LEVEL_ZERO, LEVEL_ONE, u, v, u.succ(), v.succ()]
        pool = list(atoms)
        for a in atoms:
            for b in atoms:
                pool.append(a.imax(b))
                pool.append(a.max(b))
        # Deduplicate structurally
        seen = {}
        unique = []
        for lv in pool:
            s = lv.str()
            if s not in seen:
                seen[s] = True
                unique.append(lv)
        vals = [{"u": i, "v": j} for i in range(4) for j in range(4)]
        for a in unique:
            ea = [_eval_level(a, m) for m in vals]
            for b in unique:
                eb = [_eval_level(b, m) for m in vals]
                sem_leq = all(x <= y for x, y in zip(ea, eb))
                assert a.leq(b) == sem_leq, (a.str(), b.str(), sem_leq)


# ---- Format 3.2.0 inductive flags & Quot in Sort (max 1 u) ----------------

class TestFormat32FlagsAndQuot(object):
    def test_parser_rejects_mixed_partial_and_v32_is_reflexive(self):
        base = '{"meta":{"format":{"version":"3.2.0"}}}\n{"in":1,"str":{"pre":0,"str":"I"}}\n{"ie":0,"sort":0}\n'
        # isReflexive forbidden under format 3.2.0
        with pytest.raises(ExportError):
            from_export_str(
                base + '{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1],"ctors":[],"isRec":false,"isReflexive":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}\n'
            )
        # Missing one of the 5 feature flags
        with pytest.raises(ExportError):
            from_export_str(
                base + '{"inductive":{"ctors":[],"recs":[],"types":[{"all":[1],"ctors":[],"hasEta":false,"hasLargeElim":false,"hasProjections":false,"isImpredicative":false,"isRec":false,"isUnsafe":false,"levelParams":[],"name":1,"numIndices":0,"numNested":0,"numParams":0,"type":0}]}}\n'
            )
        # Legacy version 3.1.0 is rejected
        with pytest.raises(ExportError):
            from_export_str(
                '{"meta":{"format":{"version":"3.1.0"}}}\n'
            )

    def test_inductive_flags_enforced(self):
        # 1. Non-impredicative Prop cannot have a Type field
        P = Name.simple("PredEx")
        c = P.child("intro").constructor(type=arrow(TYPE, P.const()))
        ind = P.inductive(
            type=PROP, constructors=[c],
            is_impredicative=False, has_large_elim=False,
        )
        env = Environment.having([ind])
        try:
            with pytest.raises(UniverseTooHigh):
                env.add_recursors(ind)
        finally:
            env.close()

        # 2. Impredicative Prop CAN have a Type field
        I = Name.simple("ImpEx")
        ci = I.child("intro").constructor(type=arrow(TYPE, I.const()))
        indi = I.inductive(
            type=PROP, constructors=[ci],
            is_impredicative=True, has_large_elim=False,
        )
        env2 = Environment.having([indi])
        env2.add_recursors(indi)
        try:
            assert list(env2.type_check()) == []
            # hasLargeElim=False => recursor has empty rules!
            rec = env2[I.child("rec")]
            assert rec.kind.rules == []
        finally:
            env2.close()

        # 3. Projection requires hasProjections=True
        S = Name.simple("NoProj")
        cs = S.child("mk").constructor(type=arrow(PROP, S.const()))
        inds = S.inductive(
            type=TYPE, constructors=[cs],
            has_projections=False, has_large_elim=True,
        )
        x = Name.simple("x").binder(S.const())
        use_proj = Name.simple("useProj").definition(
            type=arrow(S.const(), PROP),
            value=fun(x)(S.proj(0, BVar(0))),
        )
        env3 = Environment.having([inds, use_proj])
        env3.add_recursors(inds)
        try:
            err = env3.type_check_one(use_proj).error
            assert isinstance(err.inner, InvalidProjection)
            assert "projections" in str(err)
        finally:
            env3.close()

    def test_quot_in_sort_max_1_u_and_no_proof_irrel(self):
        u = Name.simple("u")
        u_l = u.level()
        v = Name.simple("v")
        v_l = v.level()
        a_n, r_n, x_n, y_n, b_n, f_n, q_n = names("a", "r", "x", "y", "b", "f", "q")
        a_fv = a_n.binder(u_l.sort()).fvar()
        r_ty = arrow(a_fv, a_fv, PROP)
        r_fv = r_n.binder(r_ty).fvar()
        x_fv = x_n.binder(a_fv).fvar()
        y_fv = y_n.binder(a_fv).fvar()

        Eq_n = Name.simple("Eq")
        eq_refl = Eq_n.child("refl").constructor(
            levels=[u],
            type=forall(a_fv, x_fv)(Eq_n.const([u_l]).app(a_fv, x_fv, x_fv)),
            num_params=2,
        )
        eq_ind = Eq_n.inductive(
            levels=[u],
            type=forall(a_fv, x_fv, y_fv)(PROP),
            constructors=[eq_refl], num_params=2, num_indices=1,
            is_k=True, has_large_elim=True,
        )

        Quot_n = Name.simple("Quot")
        Quot_u = Quot_n.const([u_l])
        q_decl = Quot_n.quotient(
            levels=[u],
            type=forall(a_fv, r_fv)(LEVEL_ONE.max(u_l).sort()),
            kind=Quotient.KIND_TYPE,
        )
        mk_decl = Quot_n.child("mk").quotient(
            levels=[u],
            type=forall(a_fv, r_fv, x_fv)(Quot_u.app(a_fv, r_fv)),
            kind=Quotient.KIND_CTOR,
        )
        b_fv = b_n.binder(v_l.sort()).fvar()
        f_fv = f_n.binder(arrow(a_fv, b_fv)).fvar()
        lift_decl = Quot_n.child("lift").quotient(
            levels=[u, v],
            type=forall(a_fv, r_fv, b_fv, f_fv)(
                arrow(
                    forall(x_fv, y_fv)(
                        arrow(
                            r_fv.app(x_fv, y_fv),
                            Eq_n.const([v_l]).app(b_fv, f_fv.app(x_fv), f_fv.app(y_fv)),
                        )
                    ),
                    Quot_u.app(a_fv, r_fv),
                    b_fv,
                )
            ),
            kind=Quotient.KIND_LIFT,
        )
        q_ty = Quot_u.app(a_fv, r_fv)
        bp_fv = b_n.binder(arrow(q_ty, PROP)).fvar()
        q_fv = q_n.binder(q_ty).fvar()
        ind_decl = Quot_n.child("ind").quotient(
            levels=[u],
            type=forall(a_fv, r_fv, bp_fv)(
                arrow(
                    forall(x_fv)(bp_fv.app(mk_decl.const([u_l]).app(a_fv, r_fv, x_fv))),
                    forall(q_fv)(bp_fv.app(q_fv)),
                )
            ),
            kind=Quotient.KIND_IND,
        )

        # Quot.{0} of a Prop lives in Type (Sort 1), NOT Prop:
        # proof irrelevance MUST NOT equate distinct elements of Quot.{0}!
        True_n = Name.simple("True")
        t_intro = True_n.child("intro").constructor(type=True_n.const())
        t_ind = True_n.inductive(
            type=PROP, constructors=[t_intro],
            is_k=True, has_projections=True, has_eta=True, has_large_elim=True,
        )
        qt = Quot_n.const([LEVEL_ZERO]).app(
            True_n.const(),
            fun(x_n.binder(True_n.const()), y_n.binder(True_n.const()))(True_n.const()),
        )
        good_type = Name.simple("quotOfPropIsType").definition(type=TYPE, value=qt)
        q1_fv = x_n.binder(qt).fvar()
        q2_fv = y_n.binder(qt).fvar()
        bad_pi = Name.simple("quotOfPropNoProofIrrel").theorem(
            type=forall(q1_fv, q2_fv)(Eq_n.const([LEVEL_ONE]).app(qt, q1_fv, q2_fv)),
            value=fun(q1_fv, q2_fv)(eq_refl.const([LEVEL_ONE]).app(qt, q1_fv)),
        )
        env = Environment.having([eq_ind, t_ind, q_decl, mk_decl, lift_decl, ind_decl, good_type, bad_pi])
        env.add_recursors(eq_ind)
        env.add_recursors(t_ind)
        try:
            assert env.type_check_one(q_decl).error is None
            assert env.type_check_one(good_type).error is None
            assert env.type_check_one(bad_pi).error is not None
        finally:
            env.close()

        # Legacy `Quot : Sort u` MUST be rejected.
        legacy_q = Quot_n.quotient(
            levels=[u], type=forall(a_fv, r_fv)(u_l.sort()), kind=Quotient.KIND_TYPE,
        )
        env_bad = Environment.having([eq_ind, legacy_q])
        try:
            assert env_bad.type_check_one(legacy_q).error is not None
        finally:
            env_bad.close()


# ---- ByteArray literals and String projection (Lean PR #16917) ------------

def _byte_array_env():
    """Minimal 3.2.0 environment with Nat, UInt8, List, Array, ByteArray, String."""
    u = Name.simple("u")
    u_l = u.level()
    a_n, x_n, xs_n, bs_n, p_n = names("a", "x", "xs", "bs", "p")

    nat_z = NAT.name.child("zero").constructor(type=NAT, cidx=0)
    nat_s = NAT.name.child("succ").constructor(type=arrow(NAT, NAT), cidx=1)
    nat_ind = NAT.name.inductive(
        type=TYPE, constructors=[nat_z, nat_s], is_recursive=True,
        has_large_elim=True,
    )

    uint8_n = Name.simple("UInt8")
    uint8_ind = uint8_n.inductive(
        type=TYPE, constructors=[], has_large_elim=True,
    )
    uint8_of_nat = uint8_n.child("ofNat").axiom(type=arrow(NAT, uint8_n.const()))

    a_fv = a_n.binder(u_l.succ().sort()).fvar()
    list_n = Name.simple("List")
    list_u = list_n.const([u_l])
    list_nil = list_n.child("nil").constructor(
        levels=[u], type=forall(a_fv)(list_u.app(a_fv)), num_params=1, cidx=0,
    )
    list_cons = list_n.child("cons").constructor(
        levels=[u],
        type=forall(a_fv, x_n.binder(a_fv), xs_n.binder(list_u.app(a_fv)))(list_u.app(a_fv)),
        num_params=1, cidx=1,
    )
    list_ind = list_n.inductive(
        levels=[u], type=forall(a_fv)(u_l.succ().sort()),
        constructors=[list_nil, list_cons], num_params=1, is_recursive=True,
        has_large_elim=True,
    )

    arr_n = Name.simple("Array")
    arr_u = arr_n.const([u_l])
    arr_mk = arr_n.child("mk").constructor(
        levels=[u],
        type=forall(a_fv, xs_n.binder(list_u.app(a_fv)))(arr_u.app(a_fv)),
        num_params=1,
    )
    arr_ind = arr_n.inductive(
        levels=[u], type=forall(a_fv)(u_l.succ().sort()),
        constructors=[arr_mk], num_params=1,
        has_projections=True, has_eta=True, has_large_elim=True,
    )

    arr_u8 = arr_n.const([LEVEL_ZERO]).app(uint8_n.const())
    ba_mk = BYTE_ARRAY.name.child("mk").constructor(type=arrow(arr_u8, BYTE_ARRAY))
    ba_ind = BYTE_ARRAY.name.inductive(
        type=TYPE, constructors=[ba_mk],
        has_projections=True, has_eta=True, has_large_elim=True,
    )
    ba_size = BYTE_ARRAY.name.child("size").definition(
        type=arrow(BYTE_ARRAY, NAT), value=fun(bs_n.binder(BYTE_ARRAY))(NAT_ZERO),
    )
    ba_get = BYTE_ARRAY.name.child("getAsNat!").definition(
        type=arrow(BYTE_ARRAY, NAT, NAT),
        value=fun(bs_n.binder(BYTE_ARRAY), x_n.binder(NAT))(NAT_ZERO),
    )

    is_valid_utf8_decl = BYTE_ARRAY.name.child("IsValidUTF8").axiom(
        type=arrow(BYTE_ARRAY, PROP),
    )
    bs_fv = bs_n.binder(BYTE_ARRAY).fvar()
    str_of_ba = STRING.name.child("ofByteArray").constructor(
        type=forall(bs_fv, p_n.binder(is_valid_utf8_decl.app(bs_fv)))(STRING),
    )
    str_ind = STRING.name.inductive(
        type=TYPE, constructors=[str_of_ba],
        has_projections=True, has_eta=True, has_large_elim=True,
    )

    env = Environment.having([
        nat_ind, uint8_ind, uint8_of_nat, list_ind, arr_ind,
        ba_ind, ba_size, ba_get, is_valid_utf8_decl, str_ind,
    ])
    for ind in (nat_ind, uint8_ind, list_ind, arr_ind, ba_ind, str_ind):
        env.add_recursors(ind)
    return env


class TestByteArrayAndStringReduction(object):
    @pytest.mark.parametrize("bad_line", [
        '{"ie":0,"byteArrayVal":"AB"}\n',
        '{"ie":0,"byteArrayVal":"abc"}\n',
        '{"ie":0,"byteArrayVal":"zz"}\n',
        '{"ie":0,"byteArrayVal":"0xab"}\n',
        '{"ie":0,"byteArrayVal":[171]}\n',
    ])
    def test_parser_rejects_malformed_byte_array_hex(self, bad_line):
        with pytest.raises(ExportError):
            from_export_str('{"meta":{"format":{"version":"3.2.0"}}}\n' + bad_line)

    def test_parser_accepts_escaped_and_empty_byte_array_hex(self):
        ndjson = (
            '{"meta":{"format":{"version":"3.2.0"}}}\n'
            '{"in":1,"str":{"pre":0,"str":"ByteArray"}}\n'
            '{"in":2,"str":{"pre":0,"str":"a"}}\n'
            '{"in":3,"str":{"pre":0,"str":"b"}}\n'
            '{"il":1,"succ":0}\n'
            '{"ie":0,"sort":1}\n'
            '{"axiom":{"levelParams":[],"name":1,"type":0}}\n'
            '{"const":{"name":1,"us":[]},"ie":1}\n'
            '{"ie":2,"byteArrayVal":"\\u0061b"}\n'
            '{"ie":3,"byteArrayVal":""}\n'
            '{"def":{"all":[2],"hints":"opaque","levelParams":[],"name":2,"safety":"safe","type":1,"value":2}}\n'
            '{"def":{"all":[3],"hints":"opaque","levelParams":[],"name":3,"safety":"safe","type":1,"value":3}}\n'
        )
        env = from_export_str(ndjson)
        try:
            assert env["a"].kind.value == LitByteArray("\xab")
            assert env["b"].kind.value == LitByteArray("")
            assert list(env.type_check()) == []
        finally:
            env.close()

    def test_native_ops_proj_eta_and_string_utf8_projection(self):
        env = _byte_array_env()
        try:
            ba_size = BYTE_ARRAY.name.child("size").const()
            ba_get = BYTE_ARRAY.name.child("getAsNat!").const()
            arr_mk = Name.from_str("Array.mk").const([LEVEL_ZERO])
            list_cons = Name.from_str("List.cons").const([LEVEL_ZERO])
            list_nil = Name.from_str("List.nil").const([LEVEL_ZERO])
            uint8 = Name.simple("UInt8").const()
            u8_of_nat = Name.from_str("UInt8.ofNat").const()
            ba_mk = BYTE_ARRAY.name.child("mk").const()

            abc = LitByteArray("abc")
            empty = LitByteArray("")
            hex4 = LitByteArray("\x00\x7f\x80\xff")

            assert env.def_eq(ba_size.app(abc), LitNat.int(3))
            assert env.def_eq(ba_size.app(empty), LitNat.int(0))
            assert not env.def_eq(ba_size.app(abc), LitNat.int(4))
            assert env.def_eq(ba_get.app(abc, LitNat.int(1)), LitNat.int(98))
            assert env.def_eq(ba_get.app(hex4, LitNat.int(3)), LitNat.int(255))
            assert env.def_eq(ba_get.app(abc, LitNat.int(3)), LitNat.int(0))
            assert not env.def_eq(ba_get.app(abc, LitNat.int(3)), LitNat.int(97))
            assert not env.def_eq(LitByteArray("ab"), LitByteArray("ac"))

            # Proj ByteArray 0 LitByteArray -> Array.mk UInt8 [UInt8.ofNat ...]
            expected_arr = arr_mk.app(
                uint8,
                list_cons.app(
                    uint8, u8_of_nat.app(LitNat.int(1)),
                    list_cons.app(
                        uint8, u8_of_nat.app(LitNat.int(255)),
                        list_nil.app(uint8),
                    ),
                ),
            )
            b2 = LitByteArray("\x01\xff")
            assert env.def_eq(BYTE_ARRAY.name.proj(0, b2), expected_arr)
            # Structure eta on ByteArray equates LitByteArray to ByteArray.mk
            assert env.def_eq(b2, ba_mk.app(expected_arr))

            # String projection reduces to LitByteArray of UTF-8 bytes
            ae = LitStr("a\xc3\xa9")
            assert env.def_eq(STRING.name.proj(0, ae), LitByteArray("a\xc3\xa9"))
            assert not env.def_eq(STRING.name.proj(0, ae), LitByteArray("a\xe9"))
            assert env.def_eq(ba_size.app(STRING.name.proj(0, ae)), LitNat.int(3))

            # ByteArray.rec eta-expands LitByteArray major
            ba_rec = BYTE_ARRAY.name.child("rec").const([LEVEL_ONE])
            d_b = Name.simple("d").binder(
                Name.simple("Array").const([LEVEL_ZERO]).app(uint8),
            )
            ba_b = Name.simple("b").binder(BYTE_ARRAY)
            rec_expr = ba_rec.app(
                fun(ba_b)(Name.simple("Array").const([LEVEL_ZERO]).app(uint8)),
                fun(d_b)(BVar(0)),
                b2,
            )
            assert env.def_eq(rec_expr, expected_arr)
        finally:
            env.close()


# ---- Extended eta rules & memoization (Lean PRs #15371-#15374, #16896) ----

class TestExtendedEtaAndMemoization(object):
    def test_unit_like_eta_positive_negative_and_s22_memoization(self):
        # Build Unit, True, Bool, UnitField, ProofField, BoolField, UnitFieldNoEta, S0..S22
        u_n = Name.simple("Unit")
        u_mk = u_n.child("unit").constructor(type=u_n.const())
        u_ind = u_n.inductive(
            type=TYPE, constructors=[u_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        t_n = Name.simple("True")
        t_mk = t_n.child("intro").constructor(type=t_n.const())
        t_ind = t_n.inductive(
            type=PROP, constructors=[t_mk],
            is_k=True, has_projections=True, has_eta=True, has_large_elim=True,
        )
        b_f = BOOL.name.child("false").constructor(type=BOOL, cidx=0)
        b_t = BOOL.name.child("true").constructor(type=BOOL, cidx=1)
        b_ind = BOOL.name.inductive(
            type=TYPE, constructors=[b_f, b_t],
            has_large_elim=True,
        )
        uf_n = Name.simple("UnitField")
        uf_ind = uf_n.inductive(
            type=TYPE,
            constructors=[uf_n.child("mk").constructor(type=arrow(u_n.const(), uf_n.const()))],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        pf_n = Name.simple("ProofField")
        pf_ind = pf_n.inductive(
            type=TYPE,
            constructors=[pf_n.child("mk").constructor(type=arrow(t_n.const(), pf_n.const()))],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        bf_n = Name.simple("BoolField")
        bf_ind = bf_n.inductive(
            type=TYPE,
            constructors=[bf_n.child("mk").constructor(type=arrow(BOOL, bf_n.const()))],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        noeta_n = Name.simple("UnitFieldNoEta")
        noeta_ind = noeta_n.inductive(
            type=TYPE,
            constructors=[noeta_n.child("mk").constructor(type=arrow(u_n.const(), noeta_n.const()))],
            has_projections=True, has_eta=False, has_large_elim=True,
        )

        # Binary tree S0..S22 (2^22 = 4,194,304 leaves without memoization)
        s_inds = []
        s0_n = Name.simple("S0")
        s_inds.append(s0_n.inductive(
            type=TYPE,
            constructors=[s0_n.child("mk").constructor(type=arrow(u_n.const(), s0_n.const()))],
            has_projections=True, has_eta=True, has_large_elim=True,
        ))
        for k in range(22):
            prev_c = Name.simple("S%d" % k).const()
            cur_n = Name.simple("S%d" % (k + 1))
            s_inds.append(cur_n.inductive(
                type=TYPE,
                constructors=[cur_n.child("mk").constructor(type=arrow(prev_c, prev_c, cur_n.const()))],
                has_projections=True, has_eta=True, has_large_elim=True,
            ))

        s22_c = Name.simple("S22").const()
        p_uf = Name.simple("p_uf").axiom(type=uf_n.const())
        q_uf = Name.simple("q_uf").axiom(type=uf_n.const())
        p_pf = Name.simple("p_pf").axiom(type=pf_n.const())
        q_pf = Name.simple("q_pf").axiom(type=pf_n.const())
        p_pi = Name.simple("p_pi").axiom(type=arrow(BOOL, uf_n.const()))
        q_pi = Name.simple("q_pi").axiom(type=arrow(BOOL, uf_n.const()))
        p_bf = Name.simple("p_bf").axiom(type=bf_n.const())
        q_bf = Name.simple("q_bf").axiom(type=bf_n.const())
        p_bpi = Name.simple("p_bpi").axiom(type=arrow(BOOL, BOOL))
        q_bpi = Name.simple("q_bpi").axiom(type=arrow(BOOL, BOOL))
        p_ne = Name.simple("p_ne").axiom(type=noeta_n.const())
        q_ne = Name.simple("q_ne").axiom(type=noeta_n.const())
        p_s22 = Name.simple("p_s22").axiom(type=s22_c)
        q_s22 = Name.simple("q_s22").axiom(type=s22_c)

        env = Environment.having(
            [u_ind, t_ind, b_ind, uf_ind, pf_ind, bf_ind, noeta_ind]
            + s_inds
            + [p_uf, q_uf, p_pf, q_pf, p_pi, q_pi, p_bf, q_bf,
               p_bpi, q_bpi, p_ne, q_ne, p_s22, q_s22]
        )
        try:
            assert env.def_eq(p_uf.const(), q_uf.const())
            assert env.def_eq(p_pf.const(), q_pf.const())
            assert env.def_eq(p_pi.const(), q_pi.const())
            assert env.def_eq(p_s22.const(), q_s22.const())
            assert not env.def_eq(p_bf.const(), q_bf.const())
            assert not env.def_eq(p_bpi.const(), q_bpi.const())
            assert not env.def_eq(p_ne.const(), q_ne.const())
        finally:
            env.close()

    def test_partial_ctor_rec_and_prop_major_eta(self):
        u = Name.simple("u")
        u_l = u.level()
        t_n = Name.simple("True")
        t_intro = t_n.child("intro").constructor(type=t_n.const())
        t_ind = t_n.inductive(
            type=PROP, constructors=[t_intro],
            is_k=True, has_projections=True, has_eta=True, has_large_elim=True,
        )
        b_f = BOOL.name.child("false").constructor(type=BOOL, cidx=0)
        b_t = BOOL.name.child("true").constructor(type=BOOL, cidx=1)
        b_ind = BOOL.name.inductive(
            type=TYPE, constructors=[b_f, b_t],
            has_large_elim=True,
        )

        # CtorEtaT (hasEta=True) vs CtorNoEtaT (hasEta=False)
        ce_n = Name.simple("CtorEtaT")
        ce_mk = ce_n.child("mk").constructor(type=arrow(BOOL, t_n.const(), ce_n.const()))
        ce_ind = ce_n.inductive(
            type=TYPE, constructors=[ce_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        cne_n = Name.simple("CtorNoEtaT")
        cne_mk = cne_n.child("mk").constructor(type=arrow(BOOL, t_n.const(), cne_n.const()))
        cne_ind = cne_n.inductive(
            type=TYPE, constructors=[cne_mk],
            has_projections=True, has_eta=False, has_large_elim=True,
        )

        # And (Prop structure with hasEta=True, hasLargeElim=True)
        P_fv = Name.simple("P").binder(PROP).fvar()
        Q_fv = Name.simple("Q").binder(PROP).fvar()
        and_n = Name.simple("And")
        and_intro = and_n.child("intro").constructor(
            type=forall(P_fv, Q_fv)(arrow(P_fv, Q_fv, and_n.app(P_fv, Q_fv))),
            num_params=2,
        )
        and_ind = and_n.inductive(
            type=arrow(PROP, PROP, PROP), constructors=[and_intro], num_params=2,
            has_projections=True, has_eta=True, has_large_elim=True,
        )

        # Eq (with isK=True)
        a_fv = Name.simple("a").binder(u_l.sort()).fvar()
        x_fv = Name.simple("x").binder(a_fv).fvar()
        y_fv = Name.simple("y").binder(a_fv).fvar()
        eq_n = Name.simple("Eq")
        eq_refl = eq_n.child("refl").constructor(
            levels=[u],
            type=forall(a_fv, x_fv)(eq_n.const([u_l]).app(a_fv, x_fv, x_fv)),
            num_params=2,
        )
        eq_ind = eq_n.inductive(
            levels=[u], type=forall(a_fv, x_fv, y_fv)(PROP),
            constructors=[eq_refl], num_params=2, num_indices=1,
            is_k=True, has_large_elim=True,
        )

        x_ce = Name.simple("x_ce").axiom(type=arrow(t_n.const(), ce_n.const()))
        x_cne = Name.simple("x_cne").axiom(type=arrow(t_n.const(), cne_n.const()))
        fn_ce = Name.simple("fn_ce").axiom(type=arrow(ce_n.const(), BOOL))
        fn_cne = Name.simple("fn_cne").axiom(type=arrow(cne_n.const(), BOOL))
        eq_tt = eq_n.const([LEVEL_ONE]).app(BOOL, BOOL_TRUE, BOOL_TRUE)
        fn_eq = Name.simple("fn_eq").axiom(type=arrow(eq_tt, BOOL))
        P_ax = Name.simple("P_ax").axiom(type=PROP)
        Q_ax = Name.simple("Q_ax").axiom(type=PROP)
        f_and = Name.simple("f_and").axiom(type=arrow(P_ax.const(), Q_ax.const(), BOOL))
        h_and = Name.simple("h_and").axiom(type=and_n.app(P_ax.const(), Q_ax.const()))

        env = Environment.having([
            t_ind, b_ind, ce_ind, cne_ind, and_ind, eq_ind,
            x_ce, x_cne, fn_ce, fn_cne, fn_eq, P_ax, Q_ax, f_and, h_and,
        ])
        for ind in (t_ind, b_ind, ce_ind, cne_ind, and_ind, eq_ind):
            env.add_recursors(ind)
        try:
            # Partial ctor eta: hasEta succeeds, no-hasEta fails
            lhs_ce = ce_mk.app(ce_n.proj(0, x_ce.app(t_intro.const())))
            assert env.def_eq(lhs_ce, x_ce.const())
            lhs_cne = cne_mk.app(cne_n.proj(0, x_cne.app(t_intro.const())))
            assert not env.def_eq(lhs_cne, x_cne.const())

            # Partial recursor eta (structure): hasEta succeeds, no-hasEta fails
            b_b = Name.simple("b").binder(BOOL)
            p_b = Name.simple("p").binder(t_n.const())
            ce_rec = ce_n.child("rec").const([LEVEL_ONE]).app(
                fun(Name.simple("s").binder(ce_n.const()))(BOOL),
                fun(b_b, p_b)(fn_ce.app(ce_mk.app(BVar(1), BVar(0)))),
            )
            assert env.def_eq(ce_rec, fn_ce.const())
            cne_rec = cne_n.child("rec").const([LEVEL_ONE]).app(
                fun(Name.simple("s").binder(cne_n.const()))(BOOL),
                fun(b_b, p_b)(fn_cne.app(cne_mk.app(BVar(1), BVar(0)))),
            )
            assert not env.def_eq(cne_rec, fn_cne.const())

            # Partial recursor eta (rule K): Eq.rec missing major
            eq_rec_k = eq_n.child("rec").const([LEVEL_ONE, LEVEL_ONE]).app(
                BOOL,
                BOOL_TRUE,
                fun(
                    Name.simple("z").binder(BOOL),
                    Name.simple("h").binder(eq_n.const([LEVEL_ONE]).app(BOOL, BOOL_TRUE, BVar(0))),
                )(BOOL),
                fn_eq.app(eq_refl.const([LEVEL_ONE]).app(BOOL, BOOL_TRUE)),
                BOOL_TRUE,
            )
            assert env.def_eq(eq_rec_k, fn_eq.const())

            # Prop structure major-premise eta: And.rec f h == f h.0 h.1
            and_rec_app = and_n.child("rec").const([LEVEL_ONE]).app(
                P_ax.const(),
                Q_ax.const(),
                fun(Name.simple("h").binder(and_n.app(P_ax.const(), Q_ax.const())))(BOOL),
                f_and.const(),
                h_and.const(),
            )
            rhs_and = f_and.app(and_n.proj(0, h_and.const()), and_n.proj(1, h_and.const()))
            assert env.def_eq(and_rec_app, rhs_and)
        finally:
            env.close()


# ---- Exporter format 3.2.0 & LitByteArray roundtrip -----------------------

class TestExporterV32(object):
    def test_v32_inductive_flags_and_byte_array_roundtrip_sorted_keys(self):
        ba_mk = BYTE_ARRAY.name.child("mk").constructor(type=BYTE_ARRAY)
        ba_ind = BYTE_ARRAY.name.inductive(
            type=TYPE, constructors=[ba_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        lit_def = Name.simple("sampleBytes").definition(
            type=BYTE_ARRAY, value=LitByteArray("\x00\xab\xff"),
        )
        src = Environment.having([ba_ind, lit_def])
        src.add_recursors(ba_ind)
        try:
            out = src.to_export_str()
        finally:
            src.close()

        lines = out.splitlines()
        meta = json.loads(lines[0])
        assert meta["meta"]["format"]["version"] == "3.2.0"
        assert '"byteArrayVal":"00abff"' in out
        assert '"hasEta":true' in out
        assert '"isReflexive"' not in out

        def check_sorted(obj):
            if isinstance(obj, OrderedDict):
                ks = list(obj.keys())
                assert ks == sorted(ks), "unsorted keys: %r" % (ks,)
                for v in obj.values():
                    check_sorted(v)
            elif isinstance(obj, list):
                for item in obj:
                    check_sorted(item)

        for line in lines:
            check_sorted(json.loads(line, object_pairs_hook=OrderedDict))

        rt = from_export_str(out)
        try:
            assert rt["sampleBytes"].kind.value == LitByteArray("\x00\xab\xff")
            ba_k = rt[BYTE_ARRAY.name].kind
            assert ba_k.has_eta
            assert ba_k.has_projections
            assert ba_k.has_large_elim
            assert not ba_k.is_impredicative
            assert not ba_k.is_k
            assert list(rt.type_check()) == []
        finally:
            rt.close()


class TestReviewerSoundnessRegressions(object):
    def test_non_impredicative_cannot_nest_through_impredicative_type_field(self):
        """A non-impredicative Prop inductive nesting through an impredicative
        container carrying a Type field must be rejected (`UniverseTooHigh`)."""
        nat_ind = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT.name.child("zero").constructor(type=NAT, cidx=0),
                NAT.name.child("succ").constructor(type=arrow(NAT, NAT), cidx=1),
            ],
            is_recursive=True,
        )
        Box = Name.simple("ImpBox")
        P_fv = Name.simple("P").binder(PROP).fvar()
        box_mk = Box.child("mk").constructor(
            type=forall(P_fv)(arrow(NAT, P_fv, Box.app(P_fv))),
            num_params=1,
        )
        box_ind = Box.inductive(
            type=arrow(PROP, PROP),
            constructors=[box_mk],
            num_params=1,
            is_impredicative=True,
            has_large_elim=False,
        )
        T = Name.simple("BadNest")
        t_mk = T.child("mk").constructor(type=arrow(Box.app(T.const()), T.const()))
        t_ind = T.inductive(
            type=PROP,
            constructors=[t_mk],
            num_nested=1,
            is_recursive=True,
            is_impredicative=False,
            has_projections=True,
            has_large_elim=False,
        )
        env = Environment.having([nat_ind, box_ind, t_ind])
        try:
            env.add_recursors(nat_ind)
            env.add_recursors(box_ind)
            with pytest.raises(UniverseTooHigh):
                env.add_recursors(t_ind)
        finally:
            env.close()

    def test_cyclic_forged_has_eta_does_not_stack_overflow(self):
        """A forged recursive `hasEta` inductive whose constructor triggers
        `def_eq` during `STAGE_IND_ONLY` must not overflow the stack."""
        u = Name.simple("u")
        u_l = u.level()
        a_fv = Name.simple("α").implicit_binder(u_l.sort()).fvar()
        x_fv = Name.simple("x").binder(a_fv).fvar()
        y_fv = Name.simple("y").binder(a_fv).fvar()
        Eq = Name.simple("Eq")
        eq_u = Eq.const([u_l])
        eq_refl = Eq.child("refl").constructor(
            levels=[u],
            type=forall(a_fv, x_fv)(eq_u.app(a_fv, x_fv, x_fv)),
            num_params=2,
        )
        eq_ind = Eq.inductive(
            levels=[u],
            type=forall(a_fv, x_fv, y_fv)(PROP),
            constructors=[eq_refl],
            num_params=2,
            num_indices=1,
            is_k=True,
            has_large_elim=True,
        )
        Bad = Name.simple("CyclicBad")
        bx = Name.simple("x").binder(Bad.const()).fvar()
        by = Name.simple("y").binder(Bad.const()).fvar()
        eq_xy = Eq.const([LEVEL_ONE]).app(Bad.const(), bx, by)
        # (fun (_ : Eq Bad x y) => Prop) (Eq.refl Bad x) forces def_eq(x, y) -> def_eq_unit!
        bad_arg = fun(Name.simple("h").binder(eq_xy))(PROP).app(
            eq_refl.const([LEVEL_ONE]).app(Bad.const(), bx),
        )
        bad_mk = Bad.child("mk").constructor(
            type=forall(bx, by, Name.simple("z").binder(bad_arg))(Bad.const()),
        )
        bad_ind = Bad.inductive(
            type=TYPE,
            constructors=[bad_mk],
            is_recursive=True,
            has_projections=True,
            has_eta=True,
            has_large_elim=True,
        )
        env = Environment.having([eq_ind, bad_ind])
        try:
            env.add_recursors(eq_ind)
            errors = list(env.type_check([bad_ind]))
            assert len(errors) >= 1
            assert not isinstance(errors[0], DeepRecursion)
        finally:
            env.close()

    def test_byte_array_size_def_eq_prefers_same_const_and_reduces_lazy(self):
        env = _byte_array_env()
        try:
            ba_size = BYTE_ARRAY.name.child("size")
            id_ba = Name.simple("idBA").definition(
                type=arrow(BYTE_ARRAY, BYTE_ARRAY),
                value=fun(Name.simple("b").binder(BYTE_ARRAY))(BVar(0)),
            )
            id_nat = Name.simple("idNat").definition(
                type=arrow(NAT, NAT),
                value=fun(Name.simple("n").binder(NAT))(BVar(0)),
            )
            nat_add_def = NAT_ADD.name.definition(
                type=arrow(NAT, NAT, NAT),
                value=fun(Name.simple("a").binder(NAT), Name.simple("b").binder(NAT))(NAT_ZERO),
            )
            env.register_declaration(id_ba)
            env.register_declaration(id_nat)
            env.register_declaration(nat_add_def)
            # Direct literal and wrapped literal both reduce to 3.
            assert env.def_eq(ba_size.app(LitByteArray("abc")), LitNat.int(3))
            assert env.def_eq(
                ba_size.app(id_ba.app(LitByteArray("abc"))), LitNat.int(3),
            )
            # ByteArray.size paired against a closed Nat binop must reduce natively
            # (NOT unfold ByteArray.size to its stub body `Nat.zero`!).
            lhs = ba_size.app(id_ba.app(LitByteArray("abc")))
            rhs = NAT_ADD.app(id_nat.app(LitNat.int(1)), LitNat.int(2))
            assert env.def_eq(lhs, rhs)
            assert env.def_eq(rhs, lhs)
        finally:
            env.close()

        # With opaque/axiom ByteArray.size: native reduction still fires in def_eq,
        # same-const matches distinct def-eq args, and distinct axioms stay unequal.
        ba_ind = BYTE_ARRAY.name.inductive(
            type=TYPE,
            constructors=[BYTE_ARRAY.name.child("mk").constructor(type=arrow(NAT, BYTE_ARRAY))],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        nat_ind = NAT.name.inductive(
            type=TYPE,
            constructors=[
                NAT.name.child("zero").constructor(type=NAT, cidx=0),
                NAT.name.child("succ").constructor(type=arrow(NAT, NAT), cidx=1),
            ],
            is_recursive=True,
        )
        ba_size_ax = BYTE_ARRAY.name.child("size").axiom(type=arrow(BYTE_ARRAY, NAT))
        id_ba2 = Name.simple("idBA").definition(
            type=arrow(BYTE_ARRAY, BYTE_ARRAY),
            value=fun(Name.simple("b").binder(BYTE_ARRAY))(BVar(0)),
        )
        x_ba = Name.simple("xBA").axiom(type=BYTE_ARRAY)
        y_ba = Name.simple("yBA").axiom(type=BYTE_ARRAY)
        env2 = Environment.having([nat_ind, ba_ind, ba_size_ax, id_ba2, x_ba, y_ba])
        try:
            assert env2.def_eq(
                ba_size_ax.app(id_ba2.app(LitByteArray("abc"))), LitNat.int(3),
            )
            assert env2.def_eq(
                ba_size_ax.app(id_ba2.app(x_ba.const())),
                ba_size_ax.app(x_ba.const()),
            )
            assert not env2.def_eq(
                ba_size_ax.app(x_ba.const()),
                ba_size_ax.app(y_ba.const()),
            )
        finally:
            env2.close()

    def test_partial_ctor_eta_no_recursion_on_same_arity_or_alias(self):
        """Regression tests for partial constructor eta (`_try_partial_struct_eta`):
        1. `bugs/eta-ctor-alias` (`f : BoxFn` vs `Box.mk` where `BoxFn := Bool -> Box`)
           must reject with `TypeMismatch` (not `DeepRecursion`).
        2. Valid same-arity structure eta `Box.mk (f x).0 = f x` must succeed
           without looping in `_def_eq_app(Box.mk, f)`.
        3. Multi-field (`missing >= 2` with dependent binders), `n < num_params`,
           domain mismatch, phantom-param mismatch, and forged `has_eta` flags."""
        b_ind = _bool_ind()
        nat_ind = _nat_ind()
        eq_n, eq_refl, eq_ind = _eq_ind()

        # structure Unit where mk : Unit
        u_n = Name.simple("MyUnit")
        u_mk = u_n.child("mk").constructor(type=u_n.const())
        u_ind = u_n.inductive(
            type=TYPE, constructors=[u_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )

        # structure Box where val : Bool
        box_n = Name.simple("Box")
        box_mk = box_n.child("mk").constructor(type=arrow(BOOL, box_n.const()))
        box_ind = box_n.inductive(
            type=TYPE, constructors=[box_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )
        box_fn = Name.simple("BoxFn").definition(
            type=TYPE, value=arrow(BOOL, box_n.const()),
        )

        # structure Pair (α β : Type) where fst : α; snd : β
        alpha_fv = Name.simple("alpha").binder(TYPE).fvar()
        beta_fv = Name.simple("beta").binder(TYPE).fvar()
        pair_n = Name.simple("Pair")
        pair_mk = pair_n.child("mk").constructor(
            type=forall(alpha_fv, beta_fv)(
                arrow(alpha_fv, beta_fv, pair_n.app(alpha_fv, beta_fv)),
            ),
            num_params=2,
        )
        pair_ind = pair_n.inductive(
            type=arrow(TYPE, TYPE, TYPE), constructors=[pair_mk],
            num_params=2, has_projections=True, has_eta=True, has_large_elim=True,
        )

        # structure Phantom (α : Type) where val : Bool
        ph_n = Name.simple("Phantom")
        ph_mk = ph_n.child("mk").constructor(
            type=forall(alpha_fv)(arrow(BOOL, ph_n.app(alpha_fv))),
            num_params=1,
        )
        ph_ind = ph_n.inductive(
            type=arrow(TYPE, TYPE), constructors=[ph_mk],
            num_params=1, has_projections=True, has_eta=True, has_large_elim=True,
        )

        # structure Dep2 where val : Bool; u : MyUnit; pf : Eq MyUnit u u
        # Non-unit-like (field 0 is Bool), so `def_eq_unit` cannot fire;
        # leaving 2 missing binders exercises `missing >= 2`, `apply_buf_rev`,
        # and dependent binder instantiation (`loose_bvar_range > 0`).
        du_fv = Name.simple("u").binder(u_n.const()).fvar()
        dep2_n = Name.simple("Dep2")
        dep2_mk = dep2_n.child("mk").constructor(
            type=arrow(
                BOOL,
                forall(du_fv)(
                    arrow(
                        eq_n.const([LEVEL_ONE]).app(u_n.const(), du_fv, du_fv),
                        dep2_n.const(),
                    ),
                ),
            ),
        )
        dep2_ind = dep2_n.inductive(
            type=TYPE, constructors=[dep2_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )

        # structure ParamBox (α : Type) where val : α  (tests n=0 < num_params=1)
        pbox_n = Name.simple("ParamBox")
        pbox_mk = pbox_n.child("mk").constructor(
            type=forall(alpha_fv)(arrow(alpha_fv, pbox_n.app(alpha_fv))),
            num_params=1,
        )
        pbox_ind = pbox_n.inductive(
            type=arrow(TYPE, TYPE), constructors=[pbox_mk],
            num_params=1, has_projections=True, has_eta=True, has_large_elim=True,
        )

        # Forged inductives with bogus `has_eta=True` flags
        noproj_n = Name.simple("ForgedNoProj")
        noproj_mk = noproj_n.child("mk").constructor(
            type=arrow(BOOL, noproj_n.const()),
        )
        noproj_ind = noproj_n.inductive(
            type=TYPE, constructors=[noproj_mk],
            has_projections=False, has_eta=True, has_large_elim=True,
        )
        noproj0_n = Name.simple("ForgedNoProj0")
        noproj0_mk = noproj0_n.child("mk").constructor(type=noproj0_n.const())
        noproj0_ind = noproj0_n.inductive(
            type=TYPE, constructors=[noproj0_mk],
            has_projections=False, has_eta=True, has_large_elim=True,
        )
        twoctor_n = Name.simple("ForgedTwoCtor")
        twoctor_c0 = twoctor_n.child("c0").constructor(
            type=twoctor_n.const(), cidx=0,
        )
        twoctor_c1 = twoctor_n.child("c1").constructor(
            type=twoctor_n.const(), cidx=1,
        )
        twoctor_ind = twoctor_n.inductive(
            type=TYPE, constructors=[twoctor_c0, twoctor_c1],
            has_projections=True, has_eta=True, has_large_elim=True,
        )

        # Invalid theorem mirroring `bugs/eta-ctor-alias`:
        # ∀ f : BoxFn, Eq BoxFn f Box.mk := fun f => Eq.refl BoxFn f
        f_b = Name.simple("f").binder(box_fn.const())
        eta_alias_bad = Name.simple("etaCtorAlias").theorem(
            type=forall(f_b)(
                eq_n.const([LEVEL_ONE]).app(box_fn.const(), BVar(0), box_mk.const()),
            ),
            value=fun(f_b)(
                eq_refl.const([LEVEL_ONE]).app(box_fn.const(), BVar(0)),
            ),
        )

        # Valid same-arity structure eta theorem:
        # ∀ (f : Bool → Box) (x : Bool), Eq Box (Box.mk (f x).0) (f x) := fun f x => rfl
        f_b2 = Name.simple("f").binder(arrow(BOOL, box_n.const()))
        x_b = Name.simple("x").binder(BOOL)
        fx = BVar(1).app(BVar(0))
        valid_struct_eta = Name.simple("validStructEta").theorem(
            type=forall(f_b2, x_b)(
                eq_n.const([LEVEL_ONE]).app(
                    box_n.const(), box_mk.app(box_n.proj(0, fx)), fx,
                ),
            ),
            value=fun(f_b2, x_b)(
                eq_refl.const([LEVEL_ONE]).app(box_n.const(), fx),
            ),
        )

        f_ax = Name.simple("f_ax").axiom(type=box_fn.const())
        h_nat = Name.simple("h_nat").axiom(type=arrow(NAT, box_n.const()))
        g_pair = Name.simple("g_pair").axiom(
            type=arrow(NAT, BOOL, pair_n.app(NAT, BOOL)),
        )
        g_dep2 = Name.simple("g_dep2").axiom(
            type=forall(du_fv)(
                arrow(
                    eq_n.const([LEVEL_ONE]).app(u_n.const(), du_fv, du_fv),
                    dep2_n.const(),
                ),
            ),
        )
        g_pbox = Name.simple("g_pbox").axiom(
            type=forall(alpha_fv)(arrow(alpha_fv, pbox_n.app(alpha_fv))),
        )
        x_noproj = Name.simple("x_noproj").axiom(type=noproj_n.const())
        f_noproj = Name.simple("f_noproj").axiom(
            type=arrow(BOOL, noproj_n.const()),
        )
        x_noproj0 = Name.simple("x_noproj0").axiom(type=noproj0_n.const())

        valid_inds = [
            b_ind, nat_ind, eq_ind, u_ind,
            box_ind, pair_ind, ph_ind, dep2_ind, pbox_ind,
        ]
        forged_inds = [noproj_ind, noproj0_ind, twoctor_ind]
        env = Environment.having(valid_inds + forged_inds + [
            box_fn, f_ax, h_nat, g_pair, g_dep2, g_pbox,
            x_noproj, f_noproj, x_noproj0,
            eta_alias_bad, valid_struct_eta,
        ])
        for ind in valid_inds:
            env.add_recursors(ind)
        try:
            # 1. `etaCtorAlias` rejects cleanly with TypeMismatch (never DeepRecursion)
            bad_errs = list(env.type_check([eta_alias_bad]))
            assert len(bad_errs) == 1
            assert isinstance(bad_errs[0], TypeMismatch)
            assert not env.def_eq(f_ax.const(), box_mk.const())
            assert not env.def_eq(box_mk.const(), f_ax.const())
            assert not env.def_eq(
                box_mk.const(),
                fun(Name.simple("b").binder(BOOL))(f_ax.app(BVar(0))),
            )

            # 2. Valid same-arity structure eta passes cleanly
            assert list(env.type_check([valid_struct_eta])) == []
            assert env.def_eq(
                box_mk.app(box_n.proj(0, f_ax.app(BOOL_TRUE))),
                f_ax.app(BOOL_TRUE),
            )
            assert env.def_eq(
                f_ax.app(BOOL_TRUE),
                box_mk.app(box_n.proj(0, f_ax.app(BOOL_TRUE))),
            )
            assert env.def_eq(
                box_mk.const(),
                fun(Name.simple("b").binder(BOOL))(box_mk.app(BVar(0))),
            )

            # 3. Domain mismatch, phantom param mismatch, multi-field & n<np non-equal
            assert not env.def_eq(box_mk.const(), h_nat.const())
            assert not env.def_eq(ph_mk.app(NAT), ph_mk.app(BOOL))
            assert not env.def_eq(pair_mk.app(NAT, BOOL), g_pair.const())
            assert not env.def_eq(g_pair.const(), pair_mk.app(NAT, BOOL))
            assert not env.def_eq(pbox_mk.const(), g_pbox.const())
            assert not env.def_eq(g_pbox.const(), pbox_mk.const())

            # 4. Positive missing=2 with dependent binder (non-unit-like Dep2)
            dep2_sample = g_dep2.app(
                u_mk.const(), eq_refl.const([LEVEL_ONE]).app(u_n.const(), u_mk.const()),
            )
            dep2_lhs = dep2_mk.app(dep2_n.proj(0, dep2_sample))
            assert env.def_eq(dep2_lhs, g_dep2.const())
            assert env.def_eq(g_dep2.const(), dep2_lhs)

            # 5. Forged has_eta inductives never raise InvalidProjection or equate falsely
            assert not env.def_eq(noproj_mk.app(BOOL_TRUE), x_noproj.const())
            assert not env.def_eq(noproj_mk.const(), f_noproj.const())
            assert not env.def_eq(noproj0_mk.const(), x_noproj0.const())
            assert not env.def_eq(twoctor_c0.const(), twoctor_c1.const())
        finally:
            env.close()

    def test_nat_pow_and_shift_huge_exponent_stay_stuck_not_hanging(self):
        """Oversized `Nat.pow` / `Nat.shiftLeft` decline native reduction and
        stay stuck instead of unfolding into unary `Nat.rec` over 2^64 steps,
        while speculative `def_eq`, non-strict ops, trivial bases/exponents,
        and fallback delta unfolding all remain complete."""
        eq_n, eq_refl, eq_ind = _eq_ind()
        nat_ind = _nat_ind()
        u_n = Name.simple("U")
        u_mk = u_n.child("mk").constructor(type=u_n.const())
        u_ind = u_n.inductive(
            type=TYPE, constructors=[u_mk],
            has_projections=True, has_eta=True, has_large_elim=True,
        )

        m_b = Name.simple("m").binder(NAT)
        n_b = Name.simple("n").binder(NAT)
        nat_rec = NAT.name.child("rec").const([LEVEL_ONE])
        nat_add_def = NAT_ADD.name.definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(m_b, n_b)(
                nat_rec.app(
                    fun(Name.simple("_").binder(NAT))(NAT),
                    BVar(1),
                    fun(Name.simple("_").binder(NAT), Name.simple("ih").binder(NAT))(
                        NAT_SUCC.app(BVar(0)),
                    ),
                    BVar(0),
                ),
            ),
        )
        # Define Nat.pow and Nat.shiftLeft via Nat.rec with high hint (10) so
        # unfolding them on 2^64 would hang and `myPow` (hint 1) tests fallback.
        nat_pow_def = NAT_POW.name.definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(m_b, n_b)(
                nat_rec.app(
                    fun(Name.simple("_").binder(NAT))(NAT),
                    LitNat.int(1),
                    fun(Name.simple("_").binder(NAT), Name.simple("ih").binder(NAT))(
                        BVar(0),
                    ),
                    BVar(0),
                ),
            ),
            hint=10,
        )
        nat_shl_def = NAT_SHIFT_LEFT.name.definition(
            type=arrow(NAT, NAT, NAT),
            value=fun(m_b, n_b)(
                nat_rec.app(
                    fun(Name.simple("_").binder(NAT))(NAT),
                    BVar(1),
                    fun(Name.simple("_").binder(NAT), Name.simple("ih").binder(NAT))(
                        BVar(0),
                    ),
                    BVar(0),
                ),
            ),
            hint=10,
        )
        huge = LitNat.long(1 << 64)
        pow_huge = NAT_POW.app(LitNat.int(2), huge)
        shl_huge = NAT_SHIFT_LEFT.app(LitNat.int(1), huge)

        # Regular def that discards its argument (tests speculative same-head def_eq)
        discard_f = Name.simple("discardF").definition(
            type=arrow(NAT, NAT),
            value=fun(Name.simple("k").binder(NAT))(LitNat.int(0)),
            hint=1,
        )
        # Lower-hint alias of `Nat.pow 2 (2^64)` (tests fallback to other delta side)
        my_pow = Name.simple("myPow").definition(
            type=NAT, value=pow_huge, hint=1,
        )
        g_unit = Name.simple("gUnit").axiom(type=arrow(NAT, u_n.const()))

        bad_pow = Name.simple("natPowTwoHuge").theorem(
            type=eq_n.const([LEVEL_ONE]).app(NAT, pow_huge, LitNat.int(0)),
            value=eq_refl.const([LEVEL_ONE]).app(NAT, LitNat.int(0)),
        )
        bad_shl = Name.simple("natShlOneHuge").theorem(
            type=eq_n.const([LEVEL_ONE]).app(NAT, shl_huge, LitNat.int(0)),
            value=eq_refl.const([LEVEL_ONE]).app(NAT, LitNat.int(0)),
        )
        # Open term with FVar: ∀ x : Nat, Nat.pow ((fun _ => 2) x) (2^64) = 0
        x_b = Name.simple("x").binder(NAT)
        open_pow = NAT_POW.app(
            fun(Name.simple("_").binder(NAT))(LitNat.int(2)).app(BVar(0)),
            huge,
        )
        bad_open = Name.simple("natPowOpenHuge").theorem(
            type=forall(x_b)(
                eq_n.const([LEVEL_ONE]).app(NAT, open_pow, LitNat.int(0)),
            ),
            value=fun(x_b)(eq_refl.const([LEVEL_ONE]).app(NAT, LitNat.int(0))),
        )

        env = Environment.having([
            eq_ind, nat_ind, u_ind,
            nat_add_def, nat_pow_def, nat_shl_def,
            discard_f, my_pow, g_unit,
            bad_pow, bad_shl, bad_open,
        ])
        env.add_recursors(eq_ind)
        env.add_recursors(nat_ind)
        env.add_recursors(u_ind)
        try:
            # 1. Trivial bases/exponents reduce natively even for huge exponents
            assert env.def_eq(NAT_POW.app(LitNat.int(0), huge), LitNat.int(0))
            assert env.def_eq(NAT_POW.app(LitNat.int(1), huge), LitNat.int(1))
            assert env.def_eq(NAT_POW.app(huge, LitNat.int(0)), LitNat.int(1))
            assert env.def_eq(NAT_SHIFT_LEFT.app(LitNat.int(0), huge), LitNat.int(0))
            assert env.def_eq(NAT_SHIFT_LEFT.app(LitNat.int(42), LitNat.int(0)), LitNat.int(42))

            # 2. Same-head & lower-hint alias equalities succeed
            assert env.def_eq(pow_huge, pow_huge)
            assert env.def_eq(
                NAT_POW.app(NAT_ADD.app(LitNat.int(1), LitNat.int(1)), huge),
                pow_huge,
            )
            assert env.def_eq(pow_huge, my_pow.const())
            assert env.def_eq(my_pow.const(), pow_huge)
            # Both heads are Nat binops with hint(Nat.pow) > hint(Nat.add):
            # exercises `_try_lazy_delta` fallback to the other delta side.
            assert env.def_eq(pow_huge, NAT_ADD.app(pow_huge, LitNat.int(0)))
            assert env.def_eq(NAT_ADD.app(pow_huge, LitNat.int(0)), pow_huge)

            # 3. Speculative def_eq & non-strict Nat ops succeed without aborting
            assert env.def_eq(discard_f.app(pow_huge), discard_f.app(LitNat.int(0)))
            assert env.def_eq(g_unit.app(pow_huge), g_unit.app(LitNat.int(0)))
            assert env.def_eq(NAT_POW.app(pow_huge, LitNat.int(0)), LitNat.int(1))
            assert env.def_eq(
                NAT_ADD.app(pow_huge, LitNat.int(1)),
                NAT_SUCC.app(pow_huge),
            )

            # 4. Unequal huge Nat.pow / Nat.shiftLeft (closed and open) reject cleanly
            assert not env.def_eq(pow_huge, LitNat.int(0))
            assert not env.def_eq(shl_huge, LitNat.int(0))
            for thm in (bad_pow, bad_shl, bad_open):
                errs = list(env.type_check([thm]))
                assert len(errs) == 1
                assert isinstance(errs[0], TypeMismatch)
        finally:
            env.close()


def _bool_ind():
    b_f = BOOL.name.child("false").constructor(type=BOOL, cidx=0)
    b_t = BOOL.name.child("true").constructor(type=BOOL, cidx=1)
    return BOOL.name.inductive(
        type=TYPE, constructors=[b_f, b_t], has_large_elim=True,
    )


def _nat_ind():
    return NAT.name.inductive(
        type=TYPE,
        constructors=[
            NAT.name.child("zero").constructor(type=NAT, cidx=0),
            NAT.name.child("succ").constructor(type=arrow(NAT, NAT), cidx=1),
        ],
        is_recursive=True,
    )


def _eq_ind():
    u = Name.simple("u")
    u_l = u.level()
    a_fv = Name.simple("a").binder(u_l.sort()).fvar()
    x_fv = Name.simple("x").binder(a_fv).fvar()
    y_fv = Name.simple("y").binder(a_fv).fvar()
    eq_n = Name.simple("Eq")
    eq_refl = eq_n.child("refl").constructor(
        levels=[u],
        type=forall(a_fv, x_fv)(eq_n.const([u_l]).app(a_fv, x_fv, x_fv)),
        num_params=2,
    )
    eq_ind = eq_n.inductive(
        levels=[u], type=forall(a_fv, x_fv, y_fv)(PROP),
        constructors=[eq_refl], num_params=2, num_indices=1,
        is_k=True, has_large_elim=True,
    )
    return eq_n, eq_refl, eq_ind
