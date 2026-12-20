"""
`ScalarVM`: optional meta-traced call-by-need VM (Krivine / CEK) over
persistent immutable code nodes for closed Nat/Bool scalar evaluation.

Every Lean expression evaluated here is compiled once into an immutable
`CodeNode` graph (persistent across declarations in an `Environment`).
The JIT's green variables are `(rec_edge, code)` — the Lean expression's own
program counter — so hot recursive Lean definitions (`Nat.rec`, `List.rec`,
`brecOn`, `match_1`, `decide +kernel` evaluators) are traced with AST
dispatch, delta lookups, and recursor rule dispatch constant-folded away,
and transient closures / argument nodes / continuations virtualized.

`can_enter_jit` fires only on true recursive recursor back-edges (`Nat.rec`
on `n > 0` and recursive `CRec` rules, landed on the caller's minor premise),
and ordinary declarations never enter this machine unless they compare a
closed compound term against a `Bool` or `Nat` scalar, so non-looping type
checking pays negligible JIT bookkeeping overhead.
"""

from rpython.rlib import jit, rgc
from rpython.rlib.objectmodel import always_inline, dont_inline, we_are_translated
from rpython.rlib.rbigint import rbigint

from rpylean._objects._exprs import (
    _BIG_ONE,
    _BIG_ZERO,
)
from rpylean._rlib import rgcstats
from rpylean._scalar._analysis import (
    _peel_clams,
    compute_brec_linear_extra,
    compute_lam_strict_mode,
)
from rpylean._scalar._code import CodeCache
from rpylean._scalar._nodes import (
    _V_ATOM,
    _VCLOSURE_NOMEMO,
    _VCLOSURE_SEEN,
    _VCLOSURE_SEEN2,
    CTOR_NAT_SUCC,
    CTOR_QUOT_MK,
    TAG_APP,
    TAG_BREC_ON,
    TAG_BVAR,
    TAG_CTOR,
    TAG_DEF,
    TAG_FULL_CTOR,
    TAG_INDUCT,
    TAG_LAM,
    TAG_LET,
    TAG_NAT_OP,
    TAG_PROJ,
    TAG_QUOT_LIFT,
    TAG_REC,
    TAG_THUNK,
    TAG_VAL,
    ArgNode,
    CApp,
    CBrecOn,
    CBVar,
    CCtor,
    CDef,
    CFullCtor,
    CInduct,
    CLam,
    CLet,
    CNatOp,
    CProj,
    CRec,
    CThunk,
    CVal,
    KApplyStrict,
    KBrecMajor,
    KEqRecA,
    KEqRecB,
    KMemoUpdate,
    KNatOp1,
    KNatOp2,
    KNatSucc,
    KProj,
    KQuotLift,
    KRecMajor,
    KUpdate,
    RecThunk,
    Thunk,
    Val,
    VBigNat,
    VBrecBelow,
    VClosedAtom,
    VClosure,
    VClosureMemo,
    VCtor,
    VCtor0,
    VCtor1,
    VCtor2,
    VCtorN,
    VFinClosure,
    VInduct0,
    VInductN,
    VLitByteArray,
    VLitStr,
    VPartialApp,
    VSmallNat,
    _add_small_int,
    _eval_nat_op,
    _EvalBail,
    extend_env,
    lookup_env,
    mk_nat_from_bigint,
    mk_small_nat,
)
from rpylean.objects import NAT_OP_NONE as OP_NONE

# ---- The meta-traced call-by-need abstract machine -----------------------

_TAG_NAMES = [
    None, "bvar", "lam", "app", "let", "proj", "ctor",
    None, None, None, None, "nat_op", "full_ctor", "thunk", "induct",
    "brec_on",
]


def _printable_location(rec_edge, has_limits, code, ho_lam):
    tag = code.tag
    if tag == TAG_DEF:
        assert isinstance(code, CDef)
        return "def:%s" % code.name_str
    if tag == TAG_REC:
        assert isinstance(code, CRec)
        return "rec:%s" % code.name_str
    if 0 <= tag < len(_TAG_NAMES):
        name = _TAG_NAMES[tag]
        if name is not None:
            return name
    return "eval:%d" % tag


_JIT_MIN_CALL_STEPS = 1500
_JIT_MIN_NONREC_STEPS = 8192

scalar_jitdriver = jit.JitDriver(
    greens=['rec_edge', 'has_limits', 'code', 'ho_lam'],
    reds=['steps', 'nonrec_steps', 'env', 'args', 'cont', 'cache', 'checker'],
    name='scalar_vm',
    get_printable_location=_printable_location,
)


def configure_jit_defaults():
    """Tune RPython JIT parameters for Lean kernel evaluation workloads.

    Combined with per-CodeNode hot promotion (`_JIT_MIN_CALL_STEPS`), only
    loops proven hot inside a single long evaluation call enter the JIT.
    Disabling `function_threshold` avoids compiling cold entry bridges, while
    moderate loop/bridge thresholds give fast warmup on proven-hot loops.
    Users can still override any parameter via `--jit ...`.
    """
    jit.set_param(scalar_jitdriver, 'threshold', 1500)
    jit.set_param(scalar_jitdriver, 'function_threshold', -1)
    jit.set_param(scalar_jitdriver, 'trace_eagerness', 1000)


@jit.dont_look_inside
def _check_limits(checker):
    checker.check_limits()


class _ThunkUnforced(Exception):
    pass


_THUNK_UNFORCED = _ThunkUnforced()


@jit.elidable
def _forced_thunk_val(th):
    """Elidable read of a write-once `Thunk.val`.

    In call-by-need, `Thunk.val` transitions `None -> Val` at most once and
    never mutates afterwards. Raising `_THUNK_UNFORCED` when `val is None`
    causes RPython's JIT to ignore `@jit.elidable` for unforced thunks while
    constant-folding already-forced constant thunks (typeclass dicts, closed
    definitions) to `ConstPtr(val)` with zero guards and zero quasi-immut
    aborts.
    """
    val = th.val
    if val is None:
        raise _THUNK_UNFORCED
    return val


@jit.elidable
def _elidable_peek_thunk_val(th):
    return th.val


@always_inline
def _peek_const_thunk_val(th):
    """Zero-op speculative unwrap of a constant `Thunk` at sites where
    keeping the `Thunk` wrapped when `None` is always semantically sound
    (e.g. `_arg_to_slot`, fast-path unwraps). Avoids emitting residual
    `call_r(_forced_thunk_val)` + `guard_exception` in traces that carry an
    unforced constant `CThunk` across a loop."""
    if jit.isconstant(th):
        return _elidable_peek_thunk_val(th)
    return th.val


@always_inline
def _read_thunk_val(th):
    if jit.isconstant(th):
        try:
            return _forced_thunk_val(th)
        except _ThunkUnforced:
            return None
    return th.val


@dont_inline
@jit.dont_look_inside
def _expand_litbytearray_data(val, cache, checker):
    code = cache.compile_litbytearray_data(val.lit)
    exp = eval_whnf(code, cache, checker)
    val.expanded = exp
    return exp


# Pin stack checks onto the cold recursive entry helpers rather than letting
# RPython's `break_cycles_v` insert a stack check into `eval_whnf` / `portal`.
_expand_litbytearray_data.insert_stack_check_here = True


def _force_slot_for_eq(slot, cache, checker):
    if isinstance(slot, Val):
        val = slot
    else:
        assert isinstance(slot, Thunk)
        cached = slot.val
        if cached is not None:
            val = cached
        else:
            val = eval_whnf(CThunk(slot), cache, checker)
    if isinstance(val, VCtor1) and val.ctor_node.tag_kind == CTOR_NAT_SUCC:
        peeled = _force_nat_succs(val, cache, checker)
        if peeled is not None:
            return peeled
    return val


_EQ_REC_DEEP_BUDGET = 4096


def _eq_rec_deep_eq_inner(v1, v2, cache, checker, depth, budget):
    rem = budget[0] - 1
    if rem < 0 or depth > 128:
        return False
    budget[0] = rem
    if isinstance(v1, VClosedAtom):
        return isinstance(v2, VClosedAtom) and v1 is v2
    if isinstance(v1, VSmallNat):
        if isinstance(v2, VSmallNat):
            return v1.n == v2.n
        if isinstance(v2, VBigNat):
            return v2.big.eq(rbigint.fromint(v1.n))
        return False
    if isinstance(v1, VBigNat):
        if isinstance(v2, VBigNat):
            return v1.big.eq(v2.big)
        if isinstance(v2, VSmallNat):
            return v1.big.eq(rbigint.fromint(v2.n))
        return False
    if isinstance(v1, VLitStr):
        return isinstance(v2, VLitStr) and v1.lit.val == v2.lit.val
    if isinstance(v1, VLitByteArray):
        return isinstance(v2, VLitByteArray) and v1.lit.val == v2.lit.val
    if isinstance(v1, VInduct0):
        return isinstance(v2, VInduct0) and v1.ind_node is v2.ind_node
    if isinstance(v1, VInductN):
        if not isinstance(v2, VInductN) or v1.ind_node is not v2.ind_node:
            return False
        a1 = v1.ind_args
        a2 = v2.ind_args
        n = len(a1)
        if n != len(a2):
            return False
        i = 0
        while i < n:
            s1 = _force_slot_for_eq(a1[i], cache, checker)
            s2 = _force_slot_for_eq(a2[i], cache, checker)
            if not _eq_rec_deep_eq_inner(s1, s2, cache, checker, depth + 1, budget):
                return False
            i += 1
        return True
    if isinstance(v1, VCtor):
        if not isinstance(v2, VCtor) or v1.ctor_node is not v2.ctor_node:
            return False
        if isinstance(v1, VCtor0):
            return isinstance(v2, VCtor0)
        pmask = v1.ctor_node.prop_field_mask
        if isinstance(v1, VCtor1):
            if not isinstance(v2, VCtor1):
                return False
            if (pmask & 1) != 0:
                return True
            s1 = _force_slot_for_eq(v1.f0, cache, checker)
            s2 = _force_slot_for_eq(v2.f0, cache, checker)
            return _eq_rec_deep_eq_inner(s1, s2, cache, checker, depth + 1, budget)
        if isinstance(v1, VCtor2):
            if not isinstance(v2, VCtor2):
                return False
            if (pmask & 1) == 0:
                s1 = _force_slot_for_eq(v1.f0, cache, checker)
                s2 = _force_slot_for_eq(v2.f0, cache, checker)
                if not _eq_rec_deep_eq_inner(s1, s2, cache, checker, depth + 1, budget):
                    return False
            if (pmask & 2) == 0:
                s1 = _force_slot_for_eq(v1.f1, cache, checker)
                s2 = _force_slot_for_eq(v2.f1, cache, checker)
                if not _eq_rec_deep_eq_inner(s1, s2, cache, checker, depth + 1, budget):
                    return False
            return True
        if isinstance(v1, VCtorN):
            if not isinstance(v2, VCtorN):
                return False
            f1 = v1.fields
            f2 = v2.fields
            n = len(f1)
            if n != len(f2):
                return False
            i = 0
            while i < n:
                if i < 61 and (pmask & (1 << i)) != 0:
                    i += 1
                    continue
                s1 = _force_slot_for_eq(f1[i], cache, checker)
                s2 = _force_slot_for_eq(f2[i], cache, checker)
                if not _eq_rec_deep_eq_inner(s1, s2, cache, checker, depth + 1, budget):
                    return False
                i += 1
            return True
    return False


@dont_inline
@jit.dont_look_inside
def _eq_rec_deep_eq(v1, v2, cache, checker):
    """Conservative structural equality for K-like `Eq.rec` indices. Returns
    `True` only when `v1` and `v2` are provably definitionally equal concrete
    values within `_EQ_REC_DEEP_BUDGET` node visits; catches `_EvalBail` and
    returns `False` so the caller falls back to forcing the major premise."""
    budget = [_EQ_REC_DEEP_BUDGET]
    try:
        return _eq_rec_deep_eq_inner(v1, v2, cache, checker, 0, budget)
    except _EvalBail:
        return False


_eq_rec_deep_eq.insert_stack_check_here = True


@always_inline
def _eq_rec_is_concrete_head(val):
    return (
        isinstance(val, VSmallNat)
        or isinstance(val, VClosedAtom)
        or isinstance(val, VCtor)
        or isinstance(val, VInduct0)
        or isinstance(val, VInductN)
        or isinstance(val, VBigNat)
        or isinstance(val, VLitStr)
        or isinstance(val, VLitByteArray)
    )


_CLOSURE_MEMO_LIMIT = 16


def _peek_eval_slot(arg_code, env):
    """Zero-allocation peek at an already-evaluated argument slot, or `None`."""
    tag = arg_code.tag
    if tag == TAG_BVAR:
        if env is None:
            return None
        assert isinstance(arg_code, CBVar)
        return lookup_env(env, arg_code.idx)
    if tag == TAG_VAL:
        assert isinstance(arg_code, CVal)
        return arg_code.val
    if tag == TAG_THUNK:
        assert isinstance(arg_code, CThunk)
        return _peek_const_thunk_val(arg_code.thunk)
    if tag == TAG_DEF:
        assert isinstance(arg_code, CDef)
        return _peek_const_thunk_val(arg_code.self_thunk)
    return None


@always_inline
def _fin_nat_key(f0):
    if isinstance(f0, Thunk):
        f0 = _peek_const_thunk_val(f0)
    if isinstance(f0, VSmallNat):
        k = f0.n
        if 0 <= k < _CLOSURE_MEMO_LIMIT:
            return k, f0
        return -2, None
    if isinstance(f0, VBigNat):
        return -2, None
    return -1, None


def _fin_full_ctor_key(cfull, env):
    """If `cfull` is a `Fin`-like `CFullCtor` (`prop_field_mask == 2`, 2 fields)
    whose field 0 is already a `VSmallNat` in `0..15`, return `(cnode, k, f0)`;
    if field 0 is an out-of-range `Nat` (`VSmallNat >= 16` or `VBigNat`),
    return `(None, -2, None)`; else `(None, -1, None)`."""
    cnode = cfull.ctor_node
    if cnode.prop_field_mask == 2 and len(cfull.field_codes) == 2:
        f0 = _peek_eval_slot(cfull.field_codes[0], env)
        if f0 is not None:
            k, f0_val = _fin_nat_key(f0)
            if k >= 0:
                return cnode, k, f0_val
            return None, k, None
    return None, -1, None


@dont_inline
def _fin_memo_key(slot):
    """If `slot` is a `Fin`-like `VCtor2` (directly, via a forced `Thunk`, or
    via an unforced `Thunk(CFullCtor)` whose field 0 is a `VSmallNat` in
    `0..15`), return `(ctor_node, k, bind_slot)` with any forced `Thunk`
    unwrapped; if field 0 is `>= 16`, return `(None, -2, slot)`; else
    `(None, -1, slot)`. Because `prop_field_mask == 2` erases field 1 to
    `_V_ATOM`, `(ctor_node, k)` uniquely identifies the value."""
    if isinstance(slot, Thunk):
        val = _peek_const_thunk_val(slot)
        if val is not None:
            slot = val
        elif slot.code.tag == TAG_FULL_CTOR:
            cfull = jit.promote(slot.code)
            assert isinstance(cfull, CFullCtor)
            cnode, k, _ = _fin_full_ctor_key(cfull, slot.env)
            return cnode, k, slot
        else:
            return None, -1, slot
    if isinstance(slot, VCtor2):
        cnode = slot.ctor_node
        if cnode.prop_field_mask == 2:
            k, _ = _fin_nat_key(slot.f0)
            return (cnode if k >= 0 else None), k, slot
    return None, -1, slot


@dont_inline
def _peek_fin_code(arg_code, env):
    """Zero-allocation peek at `cargs[0]` in `TAG_APP`. Returns
    `(cnode, k, bind_slot, f0_val)` where `bind_slot` is `None` and `f0_val` is
    the `VSmallNat` for `CFullCtor` (so cache hits allocate nothing and misses
    materialize `VCtor2(cnode, f0_val, _V_ATOM)` without a `Thunk`). Returns
    `k == -2` for out-of-range `Fin` (`>= 16`)."""
    if arg_code.tag == TAG_FULL_CTOR:
        assert isinstance(arg_code, CFullCtor)
        cnode, k, f0 = _fin_full_ctor_key(arg_code, env)
        if cnode is not None:
            return cnode, k, None, f0
        return None, k, None, None
    peek0 = _peek_eval_slot(arg_code, env)
    if peek0 is not None:
        cnode, k, bslot = _fin_memo_key(peek0)
        if cnode is not None:
            return cnode, k, bslot, None
        return None, k, None, None
    return None, -1, None, None


def _is_unforced_fin_full_ctor(cfull, env):
    cnode = cfull.ctor_node
    if cnode.prop_field_mask != 2 or len(cfull.field_codes) != 2:
        return False
    f0 = _peek_eval_slot(cfull.field_codes[0], env)
    return f0 is None or (isinstance(f0, Thunk) and f0.val is None)


def _is_unforced_fin_slot(slot):
    """Cold classifier for `_probe_fin_memo_*`: returns `True` when `slot` is
    still unforced (or a lazy `Fin`-like `VCtor2` with unforced `f0`) and could
    still evaluate to a `Fin 0..15` value on a subsequent call."""
    if isinstance(slot, Thunk):
        val = slot.val
        if val is None:
            if slot.code.tag == TAG_FULL_CTOR:
                cfull = slot.code
                assert isinstance(cfull, CFullCtor)
                return _is_unforced_fin_full_ctor(cfull, slot.env)
            return True
        slot = val
    if isinstance(slot, VCtor2) and slot.ctor_node.prop_field_mask == 2:
        f0 = slot.f0
        return isinstance(f0, Thunk) and f0.val is None
    return False


def _retire_or_retry_memo(clos, is_unforced):
    if is_unforced and clos.memo is _VCLOSURE_SEEN:
        clos.memo = _VCLOSURE_SEEN2
    else:
        clos.memo = _VCLOSURE_NOMEMO


@dont_inline
@jit.dont_look_inside
def _probe_fin_memo_slot(clos, arg0):
    """Cold 2nd-call probe for a reused `VFinClosure` (inner apply).
    Invisible to the JIT so non-`Fin` / large-`Fin` closures retire cleanly."""
    cnode, k, bslot = _fin_memo_key(arg0)
    if cnode is not None:
        memo_obj = VClosureMemo(cnode, [None] * _CLOSURE_MEMO_LIMIT)
        clos.memo = memo_obj
        return memo_obj, k, bslot
    _retire_or_retry_memo(clos, _is_unforced_fin_slot(arg0))
    return None, -1, arg0


@dont_inline
@jit.dont_look_inside
def _probe_fin_memo_code(clos, arg_code, env):
    """Cold 2nd-call probe for a reused `VFinClosure` (`TAG_APP`)."""
    cnode, k, bslot, f0 = _peek_fin_code(arg_code, env)
    if cnode is not None:
        memo_obj = VClosureMemo(cnode, [None] * _CLOSURE_MEMO_LIMIT)
        clos.memo = memo_obj
        if bslot is None:
            assert f0 is not None
            bslot = VCtor2(cnode, f0, _V_ATOM)
        return memo_obj, k, bslot
    if arg_code.tag == TAG_FULL_CTOR:
        assert isinstance(arg_code, CFullCtor)
        is_unforced = _is_unforced_fin_full_ctor(arg_code, env)
    else:
        peek0 = _peek_eval_slot(arg_code, env)
        is_unforced = True if peek0 is None else _is_unforced_fin_slot(peek0)
    _retire_or_retry_memo(clos, is_unforced)
    return None, -1, None


@dont_inline
@jit.dont_look_inside
def _maybe_enable_fin_memo_slot(lam, arg0):
    """Interpreter-only discovery for polymorphic `memo_eligible` lambdas
    (e.g. `Matrix.mul` over `i : m`): promote `lam.memo_fin = True` on the
    first `Fin 0..15` call so subsequent closures allocate `VFinClosure`."""
    cnode, _, _ = _fin_memo_key(arg0)
    if cnode is not None:
        lam.memo_fin = True


@dont_inline
@jit.dont_look_inside
def _maybe_enable_fin_memo_code(lam, arg_code, env):
    """Interpreter-only discovery for polymorphic `memo_eligible` lambdas in
    `TAG_APP`."""
    cnode, _, _, _ = _peek_fin_code(arg_code, env)
    if cnode is not None:
        lam.memo_fin = True


@always_inline
def _tick_limits(steps, has_limits, checker):
    if has_limits and not jit.we_are_jitted():
        steps += 1
        if (steps & 16383) == 0:
            _check_limits(checker)
    return steps


@always_inline
def _peel_nat_succ(val):
    if jit.promote(val.ctor_node).tag_kind == CTOR_NAT_SUCC:
        return val.f0
    raise _EvalBail()


def _arg_to_slot(arg_code, env):
    tag = arg_code.tag
    if tag == TAG_VAL:
        assert isinstance(arg_code, CVal)
        return arg_code.val
    if tag == TAG_BVAR:
        assert isinstance(arg_code, CBVar)
        return lookup_env(env, arg_code.idx)
    if tag == TAG_THUNK:
        assert isinstance(arg_code, CThunk)
        th = arg_code.thunk
        cached = _peek_const_thunk_val(th)
        if cached is not None:
            return cached
        return th
    if tag == TAG_DEF:
        assert isinstance(arg_code, CDef)
        th = arg_code.self_thunk
        cached = _peek_const_thunk_val(th)
        if cached is not None:
            return cached
        return th
    if tag == TAG_LAM:
        assert isinstance(arg_code, CLam)
        cv = arg_code.closed_val
        if cv is not None:
            return cv
        if arg_code.memo_fin:
            return VFinClosure(arg_code, env)
        return VClosure(arg_code, env)
    return Thunk(arg_code, env)


@jit.unroll_safe
def _push_spine_from(cargs, start, env, args):
    i = len(cargs) - 1
    while i >= start:
        args = ArgNode(_arg_to_slot(cargs[i], env), args)
        i -= 1
    return args


@jit.unroll_safe
def _eval_prefix(cargs, skip, env):
    prefix = [None] * skip
    i = 0
    while i < skip:
        prefix[i] = _arg_to_slot(cargs[i], env)
        i += 1
    return prefix


_UNUSED_SLOT = _V_ATOM


@always_inline
def _bind_unused(base, body):
    if base is not None or body._bvar_mask != 0:
        return extend_env(base, _UNUSED_SLOT)
    return None


@always_inline
def _bind_lam_slot(lam, env, slot):
    base = None if lam.closed_val is not None else env
    if lam.uses_arg:
        return extend_env(base, slot)
    return _bind_unused(base, lam.body)


@jit.unroll_safe
def _apply_cargs_to_lam(cur, cargs, call_env, target_env, args):
    """Bind leading `CLam` parameters directly from `cargs` without allocating
    throwaway `ArgNode`s (and skipping `_arg_to_slot` for unused binders);
    push any remaining trailing arguments onto `args`."""
    n = len(cargs)
    i = 0
    while i < n and cur.tag == TAG_LAM:
        assert isinstance(cur, CLam)
        base = None if cur.closed_val is not None else target_env
        if cur.uses_arg:
            target_env = extend_env(base, _arg_to_slot(cargs[i], call_env))
        else:
            target_env = _bind_unused(base, cur.body)
        cur = cur.body
        i += 1
    if i < n:
        args = _push_spine_from(cargs, i, call_env, args)
    return cur, target_env, args


@always_inline
def _check_vctor_nfields(val, nfields):
    if isinstance(val, VCtor0):
        return nfields == 0
    if isinstance(val, VCtor1):
        return nfields == 1
    if isinstance(val, VCtor2):
        return nfields == 2
    if isinstance(val, VCtorN):
        return nfields == len(val.fields)
    return False


@always_inline
def _vctor_field(val, fi):
    if isinstance(val, VCtor1):
        return val.f0
    if isinstance(val, VCtor2):
        return val.f0 if fi == 0 else val.f1
    assert isinstance(val, VCtorN)
    return val.fields[fi]


@jit.unroll_safe
def _push_rec_plan_args(rec_node, prefix, val, entries, start, trailing):
    args = trailing
    i = len(entries) - 1
    while i >= start:
        e = entries[i]
        if e >= 0:
            slot = _vctor_field(val, e)
        else:
            slot = RecThunk(rec_node, prefix, _vctor_field(val, -(e + 1)))
        args = ArgNode(slot, args)
        i -= 1
    return args


@jit.unroll_safe
def _apply_rec_plan_to_lam(cur, rec_node, prefix, val, entries, target_env, trailing):
    """Bind leading `CLam` parameters of a canonical recursor minor directly
    from `val`'s constructor fields and lazy `RecThunk`s (skipping `RecThunk`
    allocation whenever the corresponding `ih` binder is unused). Also returns
    whether any recursive `RecThunk` was actually bound or pushed."""
    used_rec = False
    n = len(entries)
    i = 0
    while i < n and cur.tag == TAG_LAM:
        assert isinstance(cur, CLam)
        base = None if cur.closed_val is not None else target_env
        if cur.uses_arg:
            e = entries[i]
            if e >= 0:
                slot = _vctor_field(val, e)
            else:
                slot = RecThunk(rec_node, prefix, _vctor_field(val, -(e + 1)))
                used_rec = True
            target_env = extend_env(base, slot)
        else:
            target_env = _bind_unused(base, cur.body)
        cur = cur.body
        i += 1
    if i < n:
        trailing = _push_rec_plan_args(rec_node, prefix, val, entries, i, trailing)
        used_rec = True
    return cur, target_env, trailing, used_rec


@jit.unroll_safe
def _bind_rec_rule(rhs, prefix, keep, val, nfields, trailing):
    """Validate `val`'s field count against `nfields` and bind a recursor
    rule's leading `CLam`s directly from `prefix[0..keep)` and `val`'s
    constructor fields without allocating intermediate `ArgNode`s."""
    new_env = None
    i = 0
    while i < keep and rhs.tag == TAG_LAM:
        assert isinstance(rhs, CLam)
        new_env = _bind_lam_slot(rhs, new_env, prefix[i])
        rhs = rhs.body
        i += 1
    if i < keep:
        new_args = trailing
        if isinstance(val, VCtor0):
            if nfields != 0:
                raise _EvalBail()
        elif isinstance(val, VCtor1):
            if nfields != 1:
                raise _EvalBail()
            new_args = ArgNode(val.f0, new_args)
        elif isinstance(val, VCtor2):
            if nfields != 2:
                raise _EvalBail()
            new_args = ArgNode(val.f0, ArgNode(val.f1, new_args))
        elif isinstance(val, VCtorN):
            if nfields != len(val.fields):
                raise _EvalBail()
            new_args = _prepend_collected(val.fields, new_args)
        else:
            raise _EvalBail()
        j = keep - 1
        while j >= i:
            new_args = ArgNode(prefix[j], new_args)
            j -= 1
        return rhs, new_env, new_args
    if isinstance(val, VCtor0):
        if nfields != 0:
            raise _EvalBail()
        return rhs, new_env, trailing
    if isinstance(val, VCtor1):
        if nfields != 1:
            raise _EvalBail()
        if rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, val.f0)
            return rhs.body, new_env, trailing
        return rhs, new_env, ArgNode(val.f0, trailing)
    if isinstance(val, VCtor2):
        if nfields != 2:
            raise _EvalBail()
        if rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, val.f0)
            rhs = rhs.body
            if rhs.tag == TAG_LAM:
                assert isinstance(rhs, CLam)
                new_env = _bind_lam_slot(rhs, new_env, val.f1)
                return rhs.body, new_env, trailing
            return rhs, new_env, ArgNode(val.f1, trailing)
        return rhs, new_env, ArgNode(val.f0, ArgNode(val.f1, trailing))
    if isinstance(val, VCtorN):
        fields = val.fields
        if nfields != len(fields):
            raise _EvalBail()
        fi = 0
        while fi < nfields and rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, fields[fi])
            rhs = rhs.body
            fi += 1
        new_args = trailing
        if fi < nfields:
            j = nfields - 1
            while j >= fi:
                new_args = ArgNode(fields[j], new_args)
                j -= 1
        return rhs, new_env, new_args
    raise _EvalBail()


@jit.unroll_safe
def _eval_ctor_fields(fc, env):
    nf = len(fc)
    out = [None] * nf
    i = 0
    while i < nf:
        out[i] = _arg_to_slot(fc[i], env)
        i += 1
    return out


@jit.unroll_safe
def _pop_rec_args(args, skip, keep):
    """Pop either a saturated recursor prefix (`prefix[:keep]`, `major`, `rem`)
    or, when fewer than `skip + 1` args are available, `(collected, None, None)`
    for `VPartialApp` — allocating exactly one list on either path."""
    n = 0
    cur = args
    need = skip + 1
    while n < need and cur is not None:
        n += 1
        cur = cur.tail
    if n < need:
        collected = [None] * n
        i = 0
        while i < n:
            collected[i] = args.slot
            args = args.tail
            i += 1
        return collected, None, None
    prefix = [None] * keep
    i = 0
    while i < keep:
        prefix[i] = args.slot
        args = args.tail
        i += 1
    while i < skip:
        args = args.tail
        i += 1
    major = args.slot
    return prefix, major, args.tail


@jit.unroll_safe
def _pop_ctor_args(args, arity):
    n = 0
    cur = args
    while n < arity and cur is not None:
        n += 1
        cur = cur.tail
    collected = [None] * n
    i = 0
    while i < n:
        collected[i] = args.slot
        args = args.tail
        i += 1
    return collected, args


@jit.unroll_safe
def _mk_vctor_from_all_args(ctor_node, all_args):
    nf = ctor_node.num_fields
    if nf == 0:
        return ctor_node.zero_field_val
    np = ctor_node.num_params
    pmask = ctor_node.prop_field_mask
    if nf == 1:
        f0 = _V_ATOM if (pmask & 1) != 0 else all_args[np]
        return VCtor1(ctor_node, f0)
    if nf == 2:
        f0 = _V_ATOM if (pmask & 1) != 0 else all_args[np]
        f1 = _V_ATOM if (pmask & 2) != 0 else all_args[np + 1]
        return VCtor2(ctor_node, f0, f1)
    fields = [None] * nf
    i = 0
    while i < nf:
        if i < 61 and (pmask & (1 << i)) != 0:
            fields[i] = _V_ATOM
        else:
            fields[i] = all_args[np + i]
        i += 1
    return VCtorN(ctor_node, fields)


@jit.unroll_safe
def _prepend_collected(collected, args):
    i = len(collected) - 1
    while i >= 0:
        args = ArgNode(collected[i], args)
        i -= 1
    return args


def _collect_args_onto(existing, args):
    extra = 0
    cur = args
    while cur is not None:
        extra += 1
        cur = cur.tail
    n_exist = len(existing)
    out = [None] * (n_exist + extra)
    i = 0
    while i < n_exist:
        out[i] = existing[i]
        i += 1
    while args is not None:
        out[i] = args.slot
        args = args.tail
        i += 1
    return out


class _CacheUnset(Exception):
    pass


_CACHE_UNSET = _CacheUnset()


@always_inline
def _deref_const_thunk(slot):
    if isinstance(slot, Thunk):
        cached = _peek_const_thunk_val(slot)
        if cached is not None:
            return cached
    return slot


@jit.elidable
def _elidable_brec_extra(lam, pprod_id):
    if lam.brec_pprod_id != pprod_id:
        raise _CACHE_UNSET
    return lam.brec_linear_extra


@jit.elidable
def _elidable_strict_mode(lam):
    mode = lam.strict_mode
    if mode == -2:
        raise _CACHE_UNSET
    return mode


@always_inline
def _get_strict_mode(cache, lam):
    if jit.isconstant(lam):
        try:
            return _elidable_strict_mode(lam)
        except _CacheUnset:
            pass
    elif lam.strict_mode != -2:
        return lam.strict_mode
    return compute_lam_strict_mode(cache, lam)


@always_inline
def _is_compound_arg(node):
    t = node.tag
    return t == TAG_APP or t == TAG_PROJ or t == TAG_LET or t == TAG_FULL_CTOR


@always_inline
def _is_strict_nat_rec_thunk(cache, rt, lam):
    """Inductive head-strictness proof for `Nat.rec motive base step n`: if
    `base` is unconditionally head-strict (`strict_mode == 0`) and `step` is
    `fun n ih => lam` (where `lam` has `strict_mode == 1`, i.e. strict whenever
    `ih` is strict), then every `RecThunk(Nat.rec, prefix, pred)` evaluates to
    a head-strict `VClosure` for all `n`."""
    rnode = jit.promote(rt.code)
    if not (isinstance(rnode, CRec) and rnode.is_nat_rec):
        return False
    prefix = rt.prefix
    base = _deref_const_thunk(prefix[1])
    if not isinstance(base, VClosure):
        return False
    if _get_strict_mode(cache, jit.promote(base.lam_node)) != 0:
        return False
    step = _deref_const_thunk(prefix[2])
    if not isinstance(step, VClosure):
        return False
    slam = jit.promote(step.lam_node)
    sb = slam.body
    if sb.tag == TAG_LAM:
        assert isinstance(sb, CLam)
        return sb.body is lam
    return False


@always_inline
def _is_strict_closure(cache, fslot, lam):
    mode = _get_strict_mode(cache, lam)
    if mode == 0:
        return True
    if mode > 0:
        fenv = fslot.env
        if fenv is not None:
            s = lookup_env(fenv, mode - 1)
            if mode == 1 and isinstance(s, RecThunk):
                return _is_strict_nat_rec_thunk(cache, s, lam)
            s = _deref_const_thunk(s)
            if isinstance(s, VClosure):
                return _get_strict_mode(cache, jit.promote(s.lam_node)) == 0
    return False


@always_inline
def _get_brec_linear_extra(cache, lam, pprod_id):
    if jit.isconstant(lam) and jit.isconstant(pprod_id):
        try:
            return _elidable_brec_extra(lam, pprod_id)
        except _CacheUnset:
            pass
    elif lam.brec_pprod_id == pprod_id:
        return lam.brec_linear_extra
    return compute_brec_linear_extra(cache, lam, pprod_id)


@always_inline
def _resolve_brec_fn_lam(fn_code, cache):
    tag = fn_code.tag
    if tag == TAG_THUNK:
        assert isinstance(fn_code, CThunk)
        fn_code = fn_code.thunk.code
        tag = fn_code.tag
    if tag == TAG_LAM:
        assert isinstance(fn_code, CLam)
        return fn_code
    if tag == TAG_DEF:
        assert isinstance(fn_code, CDef)
        if fn_code.nat_op != OP_NONE:
            return None
        fb = fn_code.body if fn_code.is_compiled else cache.ensure_def_body(fn_code)
        if fb.tag == TAG_LAM:
            assert isinstance(fb, CLam)
            return fb
        return None
    if tag == TAG_APP:
        assert isinstance(fn_code, CApp)
        sub = fn_code.fn
        if sub.tag == TAG_DEF:
            assert isinstance(sub, CDef)
            if sub.nat_op != OP_NONE:
                return None
            fb = sub.body if sub.is_compiled else cache.ensure_def_body(sub)
            p = _peel_clams(fb, len(fn_code.args))
            if p is not None and p.tag == TAG_LAM:
                assert isinstance(p, CLam)
                return p
    return None


@always_inline
def _materialize_brec_fn(fn_code, lam, env):
    if lam.memo_fin:
        return None
    orig_thunk = None
    tag = fn_code.tag
    if tag == TAG_THUNK:
        assert isinstance(fn_code, CThunk)
        orig_thunk = fn_code.thunk
        cached = _peek_const_thunk_val(orig_thunk)
        if (
            isinstance(cached, VClosure)
            and not isinstance(cached, VFinClosure)
            and jit.promote(cached.lam_node) is lam
        ):
            return cached
        fn_code = orig_thunk.code
        tag = fn_code.tag
        env = None
    res = None
    if tag == TAG_LAM:
        cv = lam.closed_val
        res = cv if cv is not None else VClosure(lam, env)
    elif tag == TAG_DEF:
        cv = lam.closed_val
        res = cv if cv is not None else VClosure(lam, None)
    elif tag == TAG_APP:
        assert isinstance(fn_code, CApp)
        sub = fn_code.fn
        assert isinstance(sub, CDef)
        cur, f_env, rem = _apply_cargs_to_lam(
            sub.body, fn_code.args, env, None, None,
        )
        assert cur is lam and rem is None
        cv = lam.closed_val
        res = cv if cv is not None else VClosure(lam, f_env)
    if orig_thunk is not None and res is not None and orig_thunk.val is None:
        orig_thunk.val = res
        orig_thunk.env = None
    return res


@jit.unroll_safe
def _bind_brec_args(lam, target_env, val, below, trailing):
    env = _bind_lam_slot(lam, target_env, val)
    cur = lam.body
    assert isinstance(cur, CLam)
    env = _bind_lam_slot(cur, env, below)
    cur = cur.body
    while trailing is not None and cur.tag == TAG_LAM:
        assert isinstance(cur, CLam)
        env = _bind_lam_slot(cur, env, trailing.slot)
        trailing = trailing.tail
        cur = cur.body
    return cur, env, trailing


@always_inline
def _rec_ho_lam(target):
    """Return the promoted `CLam` of a loop-invariant closure captured at the
    head of a recursor minor's environment (e.g. `F` in `List.brecOn` /
    `Nat.brecOn`, or the callback in higher-order recursors). Keying
    `scalar_jitdriver` and `jit_hot` on this `CLam` gives each hot caller its
    own O(1) loop and keeps cold callers out of hot bridge chains."""
    tenv = target.env
    if tenv is not None:
        s0 = _deref_const_thunk(tenv.slot)
        if isinstance(s0, VClosure):
            return jit.promote(s0.lam_node)
    return None


def eval_whnf(root_code, cache, checker):
    """Evaluate closed `root_code` to WHNF `Val`, or raise `_EvalBail`."""
    code = root_code
    rec_edge = False
    has_limits = checker.has_limits
    ho_lam = None
    env = None
    args = None
    cont = None
    steps = 0
    nonrec_steps = 0

    while True:
        scalar_jitdriver.jit_merge_point(
            rec_edge=rec_edge, has_limits=has_limits, code=code, ho_lam=ho_lam,
            steps=steps, nonrec_steps=nonrec_steps,
            env=env, args=args, cont=cont,
            cache=cache, checker=checker,
        )

        ho_lam = None
        is_backedge = False
        lam_backedge = False
        slot = None
        tag = code.tag

        if tag == TAG_APP:
            assert isinstance(code, CApp)
            fn = code.fn
            cargs = code.args
            fn_tag = fn.tag
            if fn_tag == TAG_DEF:
                assert isinstance(fn, CDef)
                op_id = fn.nat_op
                if op_id != OP_NONE and len(cargs) == 2:
                    rec_edge = False
                    arg1 = _arg_to_slot(cargs[0], env)
                    arg2 = _arg_to_slot(cargs[1], env)
                    if isinstance(arg1, VSmallNat) and isinstance(arg2, VSmallNat):
                        slot = _eval_nat_op(op_id, arg1, arg2, cache)
                    else:
                        cont = KNatOp1(op_id, arg2, args, cont)
                        args = None
                        slot = arg1
                    env = None
                elif not rec_edge:
                    steps = _tick_limits(steps, has_limits, checker)
                    body = fn.body if fn.is_compiled else cache.ensure_def_body(fn)
                    if body.tag == TAG_BREC_ON:
                        assert isinstance(body, CBrecOn)
                        na = body.num_args
                        if len(cargs) >= na:
                            fn_code = cargs[na - 1]
                            lam = _resolve_brec_fn_lam(fn_code, cache)
                            if lam is not None:
                                min_extra = _get_brec_linear_extra(
                                    cache, lam, body.pprod_id,
                                )
                                n_extra = len(cargs) - na
                                if min_extra >= 0 and n_extra >= min_extra:
                                    fn_val = _materialize_brec_fn(
                                        fn_code, lam, env,
                                    )
                                    if fn_val is not None:
                                        t_slot = _arg_to_slot(cargs[na - 2], env)
                                        if n_extra > 0:
                                            args = _push_spine_from(
                                                cargs, na, env, args,
                                            )
                                        cont = KBrecMajor(
                                            body, fn_val, _rec_ho_lam(fn_val),
                                            args, cont, False,
                                        )
                                        args = None
                                        env = None
                                        slot = t_slot
                        if slot is None:
                            fb = body.fallback_body
                            if fb.tag == TAG_LAM:
                                code, env, args = _apply_cargs_to_lam(
                                    fb, cargs, env, None, args,
                                )
                            else:
                                args = _push_spine_from(cargs, 0, env, args)
                                code = fb
                                env = None
                            continue
                    elif body.tag == TAG_LAM:
                        assert isinstance(body, CLam)
                        if (len(cargs) == 1
                                and _is_compound_arg(cargs[0])
                                and body.closed_val is not None
                                and _get_strict_mode(cache, body) == 0):
                            cont = KApplyStrict(body.closed_val, args, cont)
                            args = None
                            code = cargs[0]
                            continue
                        code, env, args = _apply_cargs_to_lam(
                            body, cargs, env, None, args,
                        )
                        continue
                    else:
                        args = _push_spine_from(cargs, 0, env, args)
                        code = body
                        env = None
                        continue
                else:
                    args = _push_spine_from(cargs, 0, env, args)
                    code = fn
                    continue
            elif fn_tag == TAG_LAM:
                assert isinstance(fn, CLam)
                if (len(cargs) == 1
                        and _is_compound_arg(cargs[0])
                        and fn.closed_val is not None
                        and _get_strict_mode(cache, fn) == 0):
                    cont = KApplyStrict(fn.closed_val, args, cont)
                    args = None
                    code = cargs[0]
                    continue
                code, env, args = _apply_cargs_to_lam(
                    fn, cargs, env, env, args,
                )
                continue
            elif fn_tag == TAG_BVAR and not rec_edge:
                assert isinstance(fn, CBVar)
                fslot = lookup_env(env, fn.idx)
                if isinstance(fslot, Thunk):
                    cached = _peek_const_thunk_val(fslot)
                    if cached is not None:
                        fslot = cached
                if isinstance(fslot, VClosure):
                    lam = jit.promote(fslot.lam_node)
                    if isinstance(fslot, VFinClosure) and len(cargs) >= 1:
                        memo = fslot.memo
                        if memo is None:
                            fslot.memo = _VCLOSURE_SEEN
                        elif memo is not _VCLOSURE_NOMEMO:
                            miss_memo = None
                            miss_k = -1
                            miss_bslot = None
                            if isinstance(memo, VClosureMemo):
                                cnode, k, bslot, f0 = _peek_fin_code(cargs[0], env)
                                if cnode is not None and memo.ctor_node is cnode:
                                    assert k >= 0
                                    hit = memo.vals[k]
                                    if hit is not None:
                                        if len(cargs) > 1:
                                            args = _push_spine_from(
                                                cargs, 1, env, args,
                                            )
                                        env = None
                                        slot = hit
                                    else:
                                        miss_memo = memo
                                        miss_k = k
                                        if bslot is not None:
                                            miss_bslot = bslot
                                        else:
                                            assert f0 is not None
                                            miss_bslot = VCtor2(cnode, f0, _V_ATOM)
                                elif k == -2:
                                    # Large `Fin n` (`n > 16`, e.g. `Fin 36`): retire
                                    # partial cache so JIT traces don't split on `k < 16`.
                                    fslot.memo = _VCLOSURE_NOMEMO
                            else:
                                miss_memo, miss_k, miss_bslot = _probe_fin_memo_code(
                                    fslot, cargs[0], env,
                                )
                            if miss_memo is not None:
                                assert miss_k >= 0
                                assert miss_bslot is not None
                                if len(cargs) > 1:
                                    args = _push_spine_from(cargs, 1, env, args)
                                cont = KMemoUpdate(miss_memo, miss_k, args, cont)
                                args = None
                                env = _bind_lam_slot(lam, fslot.env, miss_bslot)
                                code = lam.body
                                continue
                        if slot is None:
                            code, env, args = _apply_cargs_to_lam(
                                lam, cargs, env, fslot.env, args,
                            )
                            if lam.lam_hot:
                                is_backedge = True
                                lam_backedge = True
                            elif not jit.we_are_jitted():
                                nonrec_steps += 1
                                if (nonrec_steps >= _JIT_MIN_NONREC_STEPS
                                        and code.tag == TAG_APP
                                        and isinstance(code, CApp)
                                        and code.fn.tag == TAG_BVAR):
                                    lam.lam_hot = True
                                    nonrec_steps = 0
                                    is_backedge = True
                                    lam_backedge = True
                            if not is_backedge:
                                continue
                    else:
                        if (not jit.we_are_jitted()
                                and lam.memo_eligible
                                and not lam.memo_fin
                                and fslot.env is not None
                                and len(cargs) >= 1):
                            _maybe_enable_fin_memo_code(lam, cargs[0], env)
                        if (len(cargs) == 1
                                and _is_compound_arg(cargs[0])
                                and _is_strict_closure(cache, fslot, lam)):
                            cont = KApplyStrict(fslot, args, cont)
                            args = None
                            code = cargs[0]
                            continue
                        code, env, args = _apply_cargs_to_lam(
                            lam, cargs, env, fslot.env, args,
                        )
                        if lam.lam_hot:
                            is_backedge = True
                            lam_backedge = True
                        elif not jit.we_are_jitted():
                            nonrec_steps += 1
                            if (nonrec_steps >= _JIT_MIN_NONREC_STEPS
                                    and code.tag == TAG_APP
                                    and isinstance(code, CApp)
                                    and code.fn.tag == TAG_BVAR):
                                lam.lam_hot = True
                                nonrec_steps = 0
                                is_backedge = True
                                lam_backedge = True
                        if not is_backedge:
                            continue
                else:
                    args = _push_spine_from(cargs, 0, env, args)
                    rec_edge = False
                    env = None
                    slot = fslot
            elif fn_tag == TAG_REC:
                assert isinstance(fn, CRec)
                skip = fn.skip
                if len(cargs) > skip:
                    rec_edge = False
                    if fn.is_eq_rec:
                        a_slot = _arg_to_slot(cargs[1], env)
                        refl_slot = _arg_to_slot(cargs[3], env)
                        b_slot = _arg_to_slot(cargs[4], env)
                        major_slot = _arg_to_slot(cargs[5], env)
                        if len(cargs) > 6:
                            args = _push_spine_from(cargs, 6, env, args)
                        env = None
                        if (isinstance(major_slot, VCtor0)
                                and major_slot.ctor_node.ctor_id == fn.rules_ctor_ids[0]):
                            slot = refl_slot
                        else:
                            cont = KEqRecA(
                                fn, refl_slot, b_slot, major_slot, args, 0, cont,
                            )
                            args = None
                            slot = a_slot
                    else:
                        prefix = _eval_prefix(cargs, fn.keep, env)
                        major = _arg_to_slot(cargs[skip], env)
                        if len(cargs) > skip + 1:
                            args = _push_spine_from(cargs, skip + 1, env, args)
                        cont = KRecMajor(fn, prefix, args, cont)
                        args = None
                        env = None
                        slot = major
                else:
                    args = _push_spine_from(cargs, 0, env, args)
                    code = fn
                    continue
            else:
                args = _push_spine_from(cargs, 0, env, args)
                code = fn
                continue

        elif tag == TAG_LAM:
            assert isinstance(code, CLam)
            if args is not None:
                env = _bind_lam_slot(code, env, args.slot)
                args = args.tail
                code = code.body
                continue
            rec_edge = False
            cv = code.closed_val
            if cv is not None:
                slot = cv
            elif code.memo_fin:
                slot = VFinClosure(code, env)
            else:
                slot = VClosure(code, env)
            env = None

        elif tag == TAG_BVAR:
            assert isinstance(code, CBVar)
            slot = lookup_env(env, code.idx)
            env = None

        elif tag == TAG_THUNK:
            assert isinstance(code, CThunk)
            slot = code.thunk
            env = None

        elif tag == TAG_VAL:
            assert isinstance(code, CVal)
            rec_edge = False
            slot = code.val
            env = None

        elif tag == TAG_FULL_CTOR:
            assert isinstance(code, CFullCtor)
            if args is not None:
                raise _EvalBail()
            rec_edge = False
            fc = code.field_codes
            nf = len(fc)
            if nf == 1:
                slot = VCtor1(code.ctor_node, _arg_to_slot(fc[0], env))
            elif nf == 2:
                slot = VCtor2(
                    code.ctor_node,
                    _arg_to_slot(fc[0], env),
                    _arg_to_slot(fc[1], env),
                )
            else:
                slot = VCtorN(code.ctor_node, _eval_ctor_fields(fc, env))
            env = None

        elif tag == TAG_DEF:
            assert isinstance(code, CDef)
            op_id = code.nat_op
            if op_id != OP_NONE and args is not None and args.tail is not None:
                rec_edge = False
                arg1 = args.slot
                arg2 = args.tail.slot
                rest = args.tail.tail
                cont = KNatOp1(op_id, arg2, rest, cont)
                args = None
                env = None
                slot = arg1
            else:
                if code.is_compiled:
                    body = code.body
                else:
                    body = cache.ensure_def_body(code)
                code = body
                env = None
                if rec_edge:
                    rec_edge = False
                    is_backedge = True
                else:
                    steps = _tick_limits(steps, has_limits, checker)
                    continue

        elif tag == TAG_NAT_OP:
            assert isinstance(code, CNatOp)
            if env is None or env.prev is None:
                raise _EvalBail()
            rec_edge = False
            arg2 = env.slot
            arg1 = env.prev.slot
            cont = KNatOp1(code.op_id, arg2, args, cont)
            args = None
            env = None
            slot = arg1

        elif tag == TAG_REC:
            assert isinstance(code, CRec)
            rec_edge = False
            if code.is_eq_rec:
                collected, rem = _pop_ctor_args(args, 6)
                if len(collected) < 6:
                    slot = VPartialApp(code, collected)
                    args = None
                    env = None
                else:
                    a_slot = collected[1]
                    refl_slot = collected[3]
                    b_slot = collected[4]
                    major_slot = collected[5]
                    env = None
                    if (isinstance(major_slot, VCtor0)
                            and major_slot.ctor_node.ctor_id == code.rules_ctor_ids[0]):
                        args = rem
                        slot = refl_slot
                    else:
                        cont = KEqRecA(
                            code, refl_slot, b_slot, major_slot, rem, 0, cont,
                        )
                        args = None
                        slot = a_slot
            else:
                prefix, major, rem = _pop_rec_args(args, code.skip, code.keep)
                if major is None:
                    slot = VPartialApp(code, prefix)
                    args = None
                    env = None
                else:
                    cont = KRecMajor(code, prefix, rem, cont)
                    args = None
                    env = None
                    slot = major

        elif tag == TAG_CTOR:
            assert isinstance(code, CCtor)
            rec_edge = False
            collected, rem = _pop_ctor_args(args, code.total_arity)
            if rem is not None:
                raise _EvalBail()
            if len(collected) == code.total_arity:
                slot = _mk_vctor_from_all_args(code, collected)
            else:
                slot = VPartialApp(code, collected)
            args = None
            env = None

        elif tag == TAG_LET:
            assert isinstance(code, CLet)
            if code.uses_val:
                val_slot = _arg_to_slot(code.val_code, env)
                env = extend_env(env, val_slot)
            else:
                env = _bind_unused(env, code.body)
            code = code.body
            continue

        elif tag == TAG_PROJ:
            assert isinstance(code, CProj)
            cont = KProj(code.struct_id, code.field_idx, args, cont)
            args = None
            code = code.struct_code
            continue

        elif tag == TAG_QUOT_LIFT:
            rec_edge = False
            collected, rem = _pop_ctor_args(args, 6)
            if len(collected) < 6:
                slot = VPartialApp(code, collected)
                args = None
                env = None
            else:
                fn_slot = collected[3]
                major = collected[5]
                cont = KQuotLift(fn_slot, rem, cont)
                args = None
                env = None
                slot = major

        elif tag == TAG_INDUCT:
            assert isinstance(code, CInduct)
            rec_edge = False
            slot = code.zero_val
            env = None

        elif tag == TAG_BREC_ON:
            assert isinstance(code, CBrecOn)
            code = code.fallback_body
            continue

        else:
            # TAG_OPAQUE or unknown
            raise _EvalBail()

        # ---- Inner force / apply loop: resolve `slot` -> WHNF `val` ----
        if not is_backedge:
            assert slot is not None
            while True:
                if isinstance(slot, Val):
                    val = slot
                else:
                    assert isinstance(slot, Thunk)
                    cached = _read_thunk_val(slot)
                    if cached is not None:
                        val = cached
                    elif isinstance(slot, RecThunk):
                        rnode = jit.promote(slot.code)
                        assert isinstance(rnode, CRec)
                        cont = KRecMajor(
                            rnode, slot.prefix, None, KUpdate(slot, args, cont),
                        )
                        args = None
                        env = None
                        rec_edge = False
                        slot = slot.major_slot
                        continue
                    else:
                        cont = KUpdate(slot, args, cont)
                        args = None
                        code = jit.promote(slot.code)
                        env = slot.env
                        if rec_edge:
                            rec_edge = False
                            is_backedge = True
                        break

                if args is not None:
                    if isinstance(val, VClosure):
                        steps = _tick_limits(steps, has_limits, checker)
                        lam = jit.promote(val.lam_node)
                        arg0 = args.slot
                        if isinstance(val, VFinClosure):
                            memo = val.memo
                            if memo is None:
                                val.memo = _VCLOSURE_SEEN
                            elif memo is not _VCLOSURE_NOMEMO:
                                miss_memo = None
                                miss_k = -1
                                miss_bslot = arg0
                                if isinstance(memo, VClosureMemo):
                                    cnode, k, bslot = _fin_memo_key(arg0)
                                    if cnode is not None and memo.ctor_node is cnode:
                                        assert k >= 0
                                        hit = memo.vals[k]
                                        if hit is not None:
                                            args = args.tail
                                            slot = hit
                                            if args is None:
                                                rec_edge = False
                                            continue
                                        miss_memo = memo
                                        miss_k = k
                                        miss_bslot = bslot
                                    elif k == -2:
                                        val.memo = _VCLOSURE_NOMEMO
                                else:
                                    miss_memo, miss_k, miss_bslot = _probe_fin_memo_slot(
                                        val, arg0,
                                    )
                                if miss_memo is not None:
                                    assert miss_k >= 0
                                    cont = KMemoUpdate(
                                        miss_memo, miss_k, args.tail, cont,
                                    )
                                    args = None
                                    env = _bind_lam_slot(lam, val.env, miss_bslot)
                                    code = lam.body
                                    if rec_edge:
                                        rec_edge = False
                                        is_backedge = True
                                    break
                        elif (not jit.we_are_jitted()
                                and lam.memo_eligible
                                and not lam.memo_fin
                                and val.env is not None):
                            _maybe_enable_fin_memo_slot(lam, arg0)
                        env = _bind_lam_slot(lam, val.env, arg0)
                        args = args.tail
                        code = lam.body
                        if rec_edge:
                            rec_edge = False
                            is_backedge = True
                        elif lam.lam_hot:
                            is_backedge = True
                            lam_backedge = True
                        elif not jit.we_are_jitted():
                            nonrec_steps += 1
                            if (nonrec_steps >= _JIT_MIN_NONREC_STEPS
                                    and code.tag == TAG_APP
                                    and isinstance(code, CApp)
                                    and code.fn.tag == TAG_BVAR):
                                lam.lam_hot = True
                                nonrec_steps = 0
                                is_backedge = True
                                lam_backedge = True
                        break
                    if isinstance(val, VPartialApp):
                        args = _prepend_collected(val.collected, args)
                        code = jit.promote(val.code)
                        env = None
                        rec_edge = False
                        break
                    elif isinstance(val, VInduct0):
                        val = VInductN(val.ind_node, _collect_args_onto([], args))
                        args = None
                        rec_edge = False
                    elif isinstance(val, VInductN):
                        val = VInductN(
                            val.ind_node,
                            _collect_args_onto(val.ind_args, args),
                        )
                        args = None
                        rec_edge = False
                    else:
                        raise _EvalBail()

                if cont is None:
                    return val

                if isinstance(cont, KUpdate):
                    th = cont.thunk
                    th.val = val
                    th.env = None
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                if isinstance(cont, KApplyStrict):
                    steps = _tick_limits(steps, has_limits, checker)
                    fn_val = cont.fn_val
                    lam = jit.promote(fn_val.lam_node)
                    env = _bind_lam_slot(lam, fn_val.env, val)
                    args = cont.args
                    cont = cont.next
                    code = lam.body
                    rec_edge = False
                    if lam.lam_hot:
                        is_backedge = True
                        lam_backedge = True
                    elif not jit.we_are_jitted():
                        nonrec_steps += 1
                        if (nonrec_steps >= _JIT_MIN_NONREC_STEPS
                                and code.tag == TAG_APP
                                and isinstance(code, CApp)
                                and code.fn.tag == TAG_BVAR):
                            lam.lam_hot = True
                            nonrec_steps = 0
                            is_backedge = True
                            lam_backedge = True
                    break

                if isinstance(cont, KRecMajor):
                    if not jit.we_are_jitted():
                        nonrec_steps = 0
                    rec_node = jit.promote(cont.rec_node)
                    prefix = cont.prefix
                    trailing = cont.args
                    next_cont = cont.next

                    if rec_node.is_nat_rec:
                        if isinstance(val, VSmallNat):
                            n = val.n
                            if n == 0:
                                cont = next_cont
                                args = trailing
                                rec_edge = False
                                slot = prefix[1]
                                continue
                            pred = mk_small_nat(n - 1)
                        elif isinstance(val, VBigNat):
                            if val.big.eq(_BIG_ZERO):
                                cont = next_cont
                                args = trailing
                                rec_edge = False
                                slot = prefix[1]
                                continue
                            pred = mk_nat_from_bigint(val.big.sub(_BIG_ONE))
                        elif isinstance(val, VCtor1):
                            pred = _peel_nat_succ(val)
                        else:
                            raise _EvalBail()

                        target = prefix[2]
                        if isinstance(target, Thunk):
                            cached = _peek_const_thunk_val(target)
                            if cached is not None:
                                target = cached
                        cont = next_cont
                        if isinstance(target, VClosure):
                            lam = jit.promote(target.lam_node)
                            env = _bind_lam_slot(lam, target.env, pred)
                            body = lam.body
                            if body.tag == TAG_LAM:
                                assert isinstance(body, CLam)
                                base2 = None if body.closed_val is not None else env
                                if body.uses_arg:
                                    ih = RecThunk(rec_node, prefix, pred)
                                    env = extend_env(base2, ih)
                                    ho_lam = _rec_ho_lam(target)
                                    is_backedge = True
                                else:
                                    env = _bind_unused(base2, body.body)
                                code = body.body
                                args = trailing
                            else:
                                ih = RecThunk(rec_node, prefix, pred)
                                code = body
                                args = ArgNode(ih, trailing)
                                ho_lam = _rec_ho_lam(target)
                                is_backedge = True
                            rec_edge = False
                            break
                        ih = RecThunk(rec_node, prefix, pred)
                        args = ArgNode(pred, ArgNode(ih, trailing))
                        rec_edge = True
                        slot = target
                        continue

                    if isinstance(val, VCtor):
                        cnode = jit.promote(val.ctor_node)
                        ridx = rec_node.rule_index(cnode)
                        if ridx < 0:
                            raise _EvalBail()
                        plan = rec_node.rules_plans[ridx]
                        if plan is not None:
                            if not _check_vctor_nfields(val, rec_node.rules_nfields[ridx]):
                                raise _EvalBail()
                            target = prefix[plan.minor_idx]
                            if isinstance(target, Thunk):
                                cached = _peek_const_thunk_val(target)
                                if cached is not None:
                                    target = cached
                            entries = plan.entries
                            cont = next_cont
                            if len(entries) == 0:
                                args = trailing
                                rec_edge = False
                                slot = target
                                continue
                            if (isinstance(target, VClosure)
                                    and not isinstance(target, VFinClosure)):
                                lam = jit.promote(target.lam_node)
                                if (not jit.we_are_jitted()
                                        and lam.memo_eligible
                                        and not lam.memo_fin
                                        and target.env is not None
                                        and entries[0] >= 0):
                                    _maybe_enable_fin_memo_slot(
                                        lam, _vctor_field(val, entries[0]),
                                    )
                                code, env, args, used_rec = _apply_rec_plan_to_lam(
                                    lam, rec_node, prefix, val, entries,
                                    target.env, trailing,
                                )
                                rec_edge = False
                                if rec_node.rules_is_rec[ridx] and used_rec:
                                    ho_lam = _rec_ho_lam(target)
                                    is_backedge = True
                                break
                            args = _push_rec_plan_args(
                                rec_node, prefix, val, entries, 0, trailing,
                            )
                            rec_edge = rec_node.rules_is_rec[ridx]
                            slot = target
                            continue
                        code, env, args = _bind_rec_rule(
                            rec_node.rules_rhs[ridx],
                            prefix,
                            rec_node.keep,
                            val,
                            rec_node.rules_nfields[ridx],
                            trailing,
                        )
                        cont = next_cont
                        rec_edge = rec_node.rules_is_rec[ridx]
                        break

                    raise _EvalBail()

                if isinstance(cont, KBrecMajor):
                    if not jit.we_are_jitted():
                        nonrec_steps = 0
                    brec = jit.promote(cont.brec_node)
                    rec_node = brec.rec_node
                    fn_val = cont.fn_val
                    fn_ho = jit.promote(cont.fn_ho)
                    trailing = cont.args
                    is_step = cont.is_step
                    next_cont = cont.next
                    is_rec = False
                    if rec_node.is_nat_rec:
                        if isinstance(val, VSmallNat):
                            n = val.n
                            if n == 0:
                                below = brec.punit_val
                            else:
                                below = VBrecBelow(
                                    brec, fn_val, fn_ho, mk_small_nat(n - 1),
                                )
                                is_rec = True
                        elif isinstance(val, VBigNat):
                            if val.big.eq(_BIG_ZERO):
                                below = brec.punit_val
                            else:
                                below = VBrecBelow(
                                    brec, fn_val, fn_ho,
                                    mk_nat_from_bigint(val.big.sub(_BIG_ONE)),
                                )
                                is_rec = True
                        elif isinstance(val, VCtor1):
                            pred = _peel_nat_succ(val)
                            below = VBrecBelow(brec, fn_val, fn_ho, pred)
                            is_rec = True
                        else:
                            raise _EvalBail()
                    elif isinstance(val, VCtor):
                        cnode = jit.promote(val.ctor_node)
                        ridx = rec_node.rule_index(cnode)
                        if (ridx < 0
                                or not _check_vctor_nfields(
                                    val, rec_node.rules_nfields[ridx],
                                )):
                            raise _EvalBail()
                        rec_fi = brec.rules_rec_field[ridx]
                        if rec_fi < 0:
                            below = brec.punit_val
                        else:
                            below = VBrecBelow(
                                brec, fn_val, fn_ho, _vctor_field(val, rec_fi),
                            )
                            is_rec = True
                    else:
                        raise _EvalBail()
                    lam = jit.promote(fn_val.lam_node)
                    code, env, args = _bind_brec_args(
                        lam, fn_val.env, val, below, trailing,
                    )
                    cont = next_cont
                    rec_edge = False
                    if is_rec and is_step:
                        ho_lam = fn_ho
                        if ho_lam is None and env is not None:
                            s0 = env.slot
                            if isinstance(s0, VClosure):
                                ho_lam = jit.promote(s0.lam_node)
                        is_backedge = True
                    break

                if isinstance(cont, KProj):
                    fidx = jit.promote(cont.field_idx)
                    sid = jit.promote(cont.struct_id)
                    if isinstance(val, VBrecBelow):
                        brec = jit.promote(val.brec_node)
                        if fidx != 0 or sid != brec.pprod_id:
                            raise _EvalBail()
                        cont = KBrecMajor(
                            brec, val.fn_val, val.fn_ho, cont.args, cont.next, True,
                        )
                        args = None
                        slot = val.major_slot
                        continue
                    if not isinstance(val, VCtor):
                        if isinstance(val, VLitStr):
                            if fidx != 0 or sid != cache.string_id:
                                raise _EvalBail()
                            slot = val.ba_val
                        elif isinstance(val, VLitByteArray):
                            if fidx != 0 or sid != cache.byte_array_id:
                                raise _EvalBail()
                            slot = val.expanded
                            if slot is None:
                                slot = _expand_litbytearray_data(
                                    val, cache, checker,
                                )
                        else:
                            raise _EvalBail()
                        args = cont.args
                        cont = cont.next
                        continue
                    cnode = jit.promote(val.ctor_node)
                    if cnode.tag_kind == CTOR_QUOT_MK or cnode.induct_id != sid:
                        raise _EvalBail()
                    if isinstance(val, VCtor1):
                        if fidx != 0:
                            raise _EvalBail()
                        slot = val.f0
                    elif isinstance(val, VCtor2):
                        if fidx == 0:
                            slot = val.f0
                        elif fidx == 1:
                            slot = val.f1
                        else:
                            raise _EvalBail()
                    elif isinstance(val, VCtorN):
                        if fidx < 0 or fidx >= len(val.fields):
                            raise _EvalBail()
                        slot = val.fields[fidx]
                    else:
                        raise _EvalBail()
                    args = cont.args
                    cont = cont.next
                    continue

                if isinstance(cont, KNatOp1):
                    if isinstance(val, VCtor1):
                        slot = _peel_nat_succ(val)
                        cont = KNatSucc(1, cont)
                        continue
                    if not (isinstance(val, VSmallNat) or isinstance(val, VBigNat)):
                        raise _EvalBail()
                    arg2 = cont.arg2
                    if isinstance(arg2, Thunk):
                        cached = _peek_const_thunk_val(arg2)
                        if cached is not None:
                            arg2 = cached
                    if isinstance(arg2, VSmallNat) or isinstance(arg2, VBigNat):
                        op_id = jit.promote(cont.op_id)
                        val = _eval_nat_op(op_id, val, arg2, cache)
                        args = cont.args
                        cont = cont.next
                        slot = val
                        continue
                    slot = arg2
                    cont = KNatOp2(cont.op_id, val, cont.args, cont.next)
                    continue

                if isinstance(cont, KNatOp2):
                    if isinstance(val, VCtor1):
                        slot = _peel_nat_succ(val)
                        cont = KNatSucc(1, cont)
                        continue
                    if not (isinstance(val, VSmallNat) or isinstance(val, VBigNat)):
                        raise _EvalBail()
                    op_id = jit.promote(cont.op_id)
                    val = _eval_nat_op(op_id, cont.v1, val, cache)
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                if isinstance(cont, KNatSucc):
                    if isinstance(val, VCtor1):
                        slot = _peel_nat_succ(val)
                        cont = KNatSucc(cont.succs + 1, cont.next)
                        continue
                    if isinstance(val, VSmallNat):
                        val = _add_small_int(val.n, cont.succs)
                        cont = cont.next
                        slot = val
                        continue
                    if isinstance(val, VBigNat):
                        val = VBigNat(val.big.add(rbigint.fromint(cont.succs)))
                        cont = cont.next
                        slot = val
                        continue
                    raise _EvalBail()

                if isinstance(cont, KQuotLift):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_QUOT_MK:
                            slot = cont.fn_slot
                            args = ArgNode(val.f0, cont.args)
                            cont = cont.next
                            continue
                    raise _EvalBail()

                if isinstance(cont, KMemoUpdate):
                    cont.memo.vals[cont.key] = val
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                # K-like Eq.rec forces `a` and `b` directly in the JIT loop so
                # hot `Fin.mk` / `VClosedAtom` casts stay virtualized (an opaque
                # axiom inside `a`/`b` bails cleanly to `KernelChecker`).
                if isinstance(cont, KEqRecA):
                    if (isinstance(val, VCtor1)
                            and val.ctor_node.tag_kind == CTOR_NAT_SUCC):
                        slot = val.f0
                        cont = KNatSucc(1, cont)
                        continue
                    if _eq_rec_is_concrete_head(val):
                        slot = cont.b_slot
                        cont = KEqRecB(
                            cont.rec_node, val, cont.refl_slot,
                            cont.major_slot, cont.args, cont.depth, cont.next,
                        )
                        continue
                    prefix = [_V_ATOM, _V_ATOM, _V_ATOM, cont.refl_slot]
                    slot = cont.major_slot
                    cont = KRecMajor(cont.rec_node, prefix, cont.args, cont.next)
                    args = None
                    continue

                if isinstance(cont, KEqRecB):
                    if (isinstance(val, VCtor1)
                            and val.ctor_node.tag_kind == CTOR_NAT_SUCC):
                        slot = val.f0
                        cont = KNatSucc(1, cont)
                        continue
                    v1 = cont.v1
                    eq = False
                    f1 = None
                    f2 = None
                    if isinstance(v1, VClosedAtom):
                        eq = isinstance(val, VClosedAtom) and v1 is val
                    elif isinstance(v1, VSmallNat):
                        if isinstance(val, VSmallNat):
                            eq = v1.n == val.n
                        elif isinstance(val, VBigNat):
                            eq = _eq_rec_deep_eq(v1, val, cache, checker)
                    elif isinstance(v1, VInduct0):
                        eq = isinstance(val, VInduct0) and v1.ind_node is val.ind_node
                    elif isinstance(v1, VCtor0):
                        eq = isinstance(val, VCtor0) and v1.ctor_node is val.ctor_node
                    elif isinstance(v1, VCtor2):
                        if isinstance(val, VCtor2) and v1.ctor_node is val.ctor_node:
                            pmask = jit.promote(v1.ctor_node).prop_field_mask
                            if pmask == 3:
                                eq = True
                            elif pmask == 2:
                                f1, f2 = v1.f0, val.f0
                            elif pmask == 1:
                                f1, f2 = v1.f1, val.f1
                            else:
                                eq = _eq_rec_deep_eq(v1, val, cache, checker)
                    elif isinstance(v1, VCtor1):
                        if isinstance(val, VCtor1) and v1.ctor_node is val.ctor_node:
                            pmask = jit.promote(v1.ctor_node).prop_field_mask
                            if (pmask & 1) != 0:
                                eq = True
                            else:
                                f1, f2 = v1.f0, val.f0
                    else:
                        eq = _eq_rec_deep_eq(v1, val, cache, checker)
                    if f1 is not None:
                        assert f2 is not None
                        if isinstance(f1, VSmallNat) and isinstance(f2, VSmallNat):
                            eq = f1.n == f2.n
                        elif cont.depth < 16:
                            slot = f1
                            cont = KEqRecA(
                                cont.rec_node, cont.refl_slot, f2,
                                cont.major_slot, cont.args,
                                cont.depth + 1, cont.next,
                            )
                            args = None
                            continue
                        else:
                            eq = _eq_rec_deep_eq(v1, val, cache, checker)
                    if eq:
                        slot = cont.refl_slot
                        args = cont.args
                        cont = cont.next
                        continue
                    prefix = [_V_ATOM, _V_ATOM, _V_ATOM, cont.refl_slot]
                    slot = cont.major_slot
                    cont = KRecMajor(cont.rec_node, prefix, cont.args, cont.next)
                    args = None
                    continue

                raise _EvalBail()

        if is_backedge:
            if not jit.we_are_jitted():
                nonrec_steps = 0
            if has_limits:
                steps += 1
                if (steps & 16383) == 0:
                    _check_limits(checker)
            elif not jit.we_are_jitted():
                steps += 1
            hot_node = ho_lam if ho_lam is not None else code
            if not lam_backedge and not jit.we_are_jitted() and not hot_node.jit_hot:
                if steps < _JIT_MIN_CALL_STEPS:
                    ho_lam = None
                    continue
                hot_node.jit_hot = True
                if has_limits:
                    _check_limits(checker)
                steps = 0
            scalar_jitdriver.can_enter_jit(
                rec_edge=rec_edge, has_limits=has_limits, code=code, ho_lam=ho_lam,
                steps=steps, nonrec_steps=nonrec_steps,
                env=env, args=args, cont=cont,
                cache=cache, checker=checker,
            )


# ---- Entry point from KernelChecker --------------------------------------

def _force_nat_succs(val, cache, checker):
    """Peel a chain of `Nat.succ` constructor wrappers into a Nat scalar."""
    succs = 0
    cur = val
    while isinstance(cur, VCtor1) and cur.ctor_node.tag_kind == CTOR_NAT_SUCC:
        succs += 1
        slot = cur.f0
        if isinstance(slot, Val):
            cur = slot
        else:
            assert isinstance(slot, Thunk)
            cached = slot.val
            if cached is not None:
                cur = cached
            else:
                cur = eval_whnf(CThunk(slot), cache, checker)
    if isinstance(cur, VSmallNat):
        return _add_small_int(cur.n, succs)
    if isinstance(cur, VBigNat):
        return VBigNat(cur.big.add(rbigint.fromint(succs)))
    return None


# When a single `eval_whnf` call grows live memory by >= 48 MB (e.g. a deep
# call-by-need continuation chain whose temporary frames become 100% dead on
# return, while JIT virtualization reduces nursery churn enough that
# IncrementalMiniMarkGC lags a wave behind), run one major GC when GC is
# enabled so consecutive evaluations reuse the heap instead of stacking peaks.
_SCALAR_GC_RECLAIM_BYTES = 48 * 1024 * 1024


class ScalarVM(object):
    """Persistent per-`Environment` JIT scalar VM for closed Nat/Bool terms."""

    _attrs_ = ['code_cache']
    _immutable_fields_ = ['code_cache']

    def __init__(self, store):
        self.code_cache = CodeCache(store)

    def eval_closed(self, checker, expr_id):
        """Evaluate a closed term `ExprId` to a Bool or Nat scalar `ExprId`
        in ``checker.arena``, or return 0 if evaluation bails or yields a
        non-scalar."""
        cache = self.code_cache
        cache.refresh_bools()
        memo = checker._scalar_memo
        if memo is None:
            memo = {}
            checker._scalar_memo = memo
        try:
            root = cache.compile_expr_id(checker.arena, expr_id, memo)
        except _EvalBail:
            return 0
        live_before = rgcstats.live_memory()
        handle = 0
        try:
            val = eval_whnf(root, cache, checker)
            if isinstance(val, VCtor1) and val.ctor_node.tag_kind == CTOR_NAT_SUCC:
                val = _force_nat_succs(val, cache, checker)
                if val is not None:
                    handle = val.to_arena_handle(checker)
            else:
                handle = val.to_arena_handle(checker)
        except _EvalBail:
            handle = 0
        root = None
        val = None
        if (we_are_translated() and rgc.isenabled()
                and rgcstats.live_memory() - live_before >= _SCALAR_GC_RECLAIM_BYTES):
            checker._scalar_memo = None
            rgc.collect()
        return handle


@dont_inline
def eval_closed_scalar(checker, expr_id):
    """
    Evaluate a closed term `ExprId` to a Bool or Nat scalar `ExprId` in
    ``checker.arena``, or return 0 if evaluation bails or yields a non-scalar.
    """
    return checker.env.scalar_vm().eval_closed(checker, expr_id)
