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

from rpython.rlib import jit
from rpython.rlib.objectmodel import always_inline, dont_inline
from rpython.rlib.rbigint import rbigint

from rpylean._scalar._code import CodeCache
from rpylean._scalar._nodes import (
    CTOR_BOOL_FALSE,
    CTOR_BOOL_TRUE,
    CTOR_NAT_SUCC,
    CTOR_QUOT_MK,
    TAG_APP,
    TAG_BVAR,
    TAG_CTOR,
    TAG_DEF,
    TAG_FULL_CTOR,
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
    CBVar,
    CCtor,
    CDef,
    CFullCtor,
    CLam,
    CLet,
    CNatOp,
    CProj,
    CRec,
    CThunk,
    CVal,
    KNatOp1,
    KNatOp2,
    KNatSucc,
    KProj,
    KQuotLift,
    KRecMajor,
    KUpdate,
    RecNatThunk,
    Thunk,
    VBigNat,
    VClosure,
    VCtor,
    VCtor0,
    VCtor1,
    VCtor2,
    VCtorN,
    VLitStr,
    VPartialCtor,
    VSmallNat,
    Val,
    _EvalBail,
    _V_ATOM,
    _add_small_int,
    _eval_nat_op,
    extend_env,
    lookup_env,
    mk_nat_from_bigint,
    mk_small_nat,
)
from rpylean.objects import (
    NAT_OP_NONE as OP_NONE,
    _BIG_ONE,
    _BIG_ZERO,
    _mk_litnat,
)


# ---- The meta-traced call-by-need abstract machine -----------------------

def _printable_location(rec_edge, code):
    tag = code.tag
    if tag == TAG_DEF:
        assert isinstance(code, CDef)
        return "def:%s" % code.name_str
    if tag == TAG_REC:
        assert isinstance(code, CRec)
        return "rec:%s" % code.name_str
    if tag == TAG_LAM:
        return "lam"
    if tag == TAG_APP:
        return "app"
    if tag == TAG_BVAR:
        return "bvar"
    if tag == TAG_PROJ:
        return "proj"
    if tag == TAG_LET:
        return "let"
    if tag == TAG_CTOR:
        return "ctor"
    if tag == TAG_FULL_CTOR:
        return "full_ctor"
    if tag == TAG_NAT_OP:
        return "nat_op"
    if tag == TAG_THUNK:
        return "thunk"
    return "eval:%d" % tag


_JIT_MIN_CALL_STEPS = 3000

scalar_jitdriver = jit.JitDriver(
    greens=['rec_edge', 'code'],
    reds=['steps', 'env', 'args', 'cont', 'cache', 'checker'],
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
    if checker.has_limits:
        checker.tick_wall_time()


@jit.dont_look_inside
def _expand_litstr(val, cache, checker):
    exp = val.expanded
    if exp is not None:
        return exp
    code = cache.compile_expr(val.lit.build_str_expr(), None)
    exp = eval_whnf(code, cache, checker)
    val.expanded = exp
    return exp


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
        cached = th.val
        if cached is not None:
            return cached
        return th
    if tag == TAG_DEF:
        assert isinstance(arg_code, CDef)
        th = arg_code.self_thunk
        cached = th.val
        if cached is not None:
            return cached
        return th
    if tag == TAG_LAM:
        assert isinstance(arg_code, CLam)
        cv = arg_code.closed_val
        if cv is not None:
            return cv
        return VClosure(arg_code, env)
    if tag == TAG_CTOR:
        assert isinstance(arg_code, CCtor)
        if arg_code.singleton_val is not None:
            return arg_code.singleton_val
    return Thunk(arg_code, env)


@jit.unroll_safe
def _push_spine(cargs, env, args):
    i = len(cargs) - 1
    while i >= 0:
        args = ArgNode(_arg_to_slot(cargs[i], env), args)
        i -= 1
    return args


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


@jit.unroll_safe
def _bind_rec_rule(rhs, prefix, keep, val, nfields, trailing):
    """Bind a recursor rule's leading `CLam`s directly from `prefix[0..keep)`
    and `val`'s constructor fields without allocating intermediate `ArgNode`s."""
    new_env = None
    i = 0
    while i < keep and rhs.tag == TAG_LAM:
        assert isinstance(rhs, CLam)
        new_env = _bind_lam_slot(rhs, new_env, prefix[i])
        rhs = rhs.body
        i += 1
    if i < keep:
        new_args = trailing
        if isinstance(val, VCtor1):
            new_args = ArgNode(val.f0, new_args)
        elif isinstance(val, VCtor2):
            new_args = ArgNode(val.f0, ArgNode(val.f1, new_args))
        elif isinstance(val, VCtorN):
            new_args = _push_ctor_fields(val.fields, nfields, new_args)
        j = keep - 1
        while j >= i:
            new_args = ArgNode(prefix[j], new_args)
            j -= 1
        return rhs, new_env, new_args
    if isinstance(val, VCtor0):
        return rhs, new_env, trailing
    if isinstance(val, VCtor1):
        if rhs.tag == TAG_LAM:
            assert isinstance(rhs, CLam)
            new_env = _bind_lam_slot(rhs, new_env, val.f0)
            return rhs.body, new_env, trailing
        return rhs, new_env, ArgNode(val.f0, trailing)
    if isinstance(val, VCtor2):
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
    assert isinstance(val, VCtorN)
    fields = val.fields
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
def _pop_prefix(args, skip):
    prefix = [None] * skip
    i = 0
    while i < skip:
        if args is None:
            raise _EvalBail()
        prefix[i] = args.slot
        args = args.tail
        i += 1
    return prefix, args


@jit.unroll_safe
def _pop_prefix_keep(args, skip, keep):
    prefix = [None] * keep
    i = 0
    while i < keep:
        if args is None:
            raise _EvalBail()
        prefix[i] = args.slot
        args = args.tail
        i += 1
    while i < skip:
        if args is None:
            raise _EvalBail()
        args = args.tail
        i += 1
    return prefix, args


@jit.unroll_safe
def _push_ctor_fields(fields, count, args):
    i = count - 1
    while i >= 0:
        args = ArgNode(fields[i], args)
        i -= 1
    return args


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


def _collect_partial_ctor(existing, args):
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


def eval_whnf(root_code, cache, checker):
    """Evaluate closed `root_code` to WHNF `Val`, or raise `_EvalBail`."""
    code = root_code
    rec_edge = False
    env = None
    args = None
    cont = None
    steps = 0

    while True:
        scalar_jitdriver.jit_merge_point(
            code=code, rec_edge=rec_edge,
            steps=steps, env=env, args=args, cont=cont,
            cache=cache, checker=checker,
        )

        is_backedge = False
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
                    cont = KNatOp1(op_id, arg2, args, cont)
                    args = None
                    env = None
                    slot = arg1
                elif fn.is_compiled and not rec_edge:
                    if not jit.we_are_jitted() and checker.has_limits:
                        steps += 1
                        if (steps & 16383) == 0:
                            _check_limits(checker)
                    body = fn.body
                    if body.tag == TAG_LAM:
                        code, env, args = _apply_cargs_to_lam(
                            body, cargs, env, None, args,
                        )
                    else:
                        args = _push_spine(cargs, env, args)
                        code = body
                        env = None
                    continue
                else:
                    args = _push_spine(cargs, env, args)
                    code = fn
                    continue
            elif fn_tag == TAG_LAM:
                assert isinstance(fn, CLam)
                code, env, args = _apply_cargs_to_lam(
                    fn, cargs, env, env, args,
                )
                continue
            elif fn_tag == TAG_BVAR and not rec_edge:
                assert isinstance(fn, CBVar)
                fslot = lookup_env(env, fn.idx)
                if isinstance(fslot, VClosure):
                    lam = jit.promote(fslot.lam_node)
                    code, env, args = _apply_cargs_to_lam(
                        lam, cargs, env, fslot.env, args,
                    )
                    continue
                args = _push_spine(cargs, env, args)
                rec_edge = False
                env = None
                slot = fslot
            elif fn_tag == TAG_REC:
                assert isinstance(fn, CRec)
                skip = fn.skip
                if len(cargs) > skip:
                    rec_edge = False
                    prefix = _eval_prefix(cargs, fn.keep, env)
                    major = _arg_to_slot(cargs[skip], env)
                    if len(cargs) > skip + 1:
                        args = _push_spine_from(cargs, skip + 1, env, args)
                    cont = KRecMajor(fn, prefix, args, cont)
                    args = None
                    env = None
                    slot = major
                else:
                    args = _push_spine(cargs, env, args)
                    code = fn
                    continue
            else:
                args = _push_spine(cargs, env, args)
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
                    if not jit.we_are_jitted() and checker.has_limits:
                        steps += 1
                        if (steps & 16383) == 0:
                            _check_limits(checker)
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
            prefix, rem = _pop_prefix_keep(args, code.skip, code.keep)
            if rem is None:
                raise _EvalBail()
            major = rem.slot
            trailing = rem.tail
            cont = KRecMajor(code, prefix, trailing, cont)
            args = None
            env = None
            slot = major

        elif tag == TAG_CTOR:
            assert isinstance(code, CCtor)
            rec_edge = False
            if code.singleton_val is not None:
                slot = code.singleton_val
                env = None
            else:
                collected, rem = _pop_ctor_args(args, code.total_arity)
                if rem is not None:
                    raise _EvalBail()
                if len(collected) == code.total_arity:
                    slot = _mk_vctor_from_all_args(code, collected)
                else:
                    slot = VPartialCtor(code, collected)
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
            prefix, rem = _pop_prefix(args, 6)
            fn_slot = prefix[3]
            major = prefix[5]
            cont = KQuotLift(fn_slot, rem, cont)
            args = None
            env = None
            slot = major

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
                    cached = slot.val
                    if cached is not None:
                        val = cached
                    elif isinstance(slot, RecNatThunk):
                        cont = KUpdate(slot, args, cont)
                        args = ArgNode(
                            slot.motive,
                            ArgNode(
                                slot.zero_case,
                                ArgNode(
                                    slot.succ_case,
                                    ArgNode(slot.pred_slot, None),
                                ),
                            ),
                        )
                        code = jit.promote(slot.code)
                        env = None
                        rec_edge = False
                        break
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
                        if not jit.we_are_jitted() and checker.has_limits:
                            steps += 1
                            if (steps & 16383) == 0:
                                _check_limits(checker)
                        lam = jit.promote(val.lam_node)
                        env = _bind_lam_slot(lam, val.env, args.slot)
                        args = args.tail
                        code = lam.body
                        if rec_edge:
                            rec_edge = False
                            is_backedge = True
                        break
                    if isinstance(val, VPartialCtor):
                        ctor_node = jit.promote(val.ctor_node)
                        new_args = _collect_partial_ctor(val.collected, args)
                        if len(new_args) > ctor_node.total_arity:
                            raise _EvalBail()
                        if len(new_args) == ctor_node.total_arity:
                            val = _mk_vctor_from_all_args(ctor_node, new_args)
                        else:
                            val = VPartialCtor(ctor_node, new_args)
                        args = None
                        rec_edge = False
                    else:
                        raise _EvalBail()

                if cont is None:
                    return val

                if isinstance(cont, KUpdate):
                    cont.thunk.val = val
                    args = cont.args
                    cont = cont.next
                    slot = val
                    continue

                if isinstance(cont, KRecMajor):
                    rec_node = jit.promote(cont.rec_node)
                    prefix = cont.prefix
                    trailing = cont.args
                    next_cont = cont.next

                    if isinstance(val, VLitStr):
                        exp = val.expanded
                        if exp is None:
                            exp = _expand_litstr(val, cache, checker)
                        val = exp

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
                            cnode = jit.promote(val.ctor_node)
                            if cnode.tag_kind == CTOR_NAT_SUCC:
                                pred = val.f0
                            else:
                                raise _EvalBail()
                        else:
                            raise _EvalBail()

                        target = prefix[2]
                        cont = next_cont
                        if isinstance(target, VClosure):
                            lam = jit.promote(target.lam_node)
                            env = _bind_lam_slot(lam, target.env, pred)
                            body = lam.body
                            if body.tag == TAG_LAM:
                                assert isinstance(body, CLam)
                                base2 = None if body.closed_val is not None else env
                                if body.uses_arg:
                                    ih = RecNatThunk(
                                        rec_node, prefix[0], prefix[1], target, pred,
                                    )
                                    env = extend_env(base2, ih)
                                else:
                                    env = _bind_unused(base2, body.body)
                                code = body.body
                                args = trailing
                            else:
                                ih = RecNatThunk(
                                    rec_node, prefix[0], prefix[1], target, pred,
                                )
                                code = body
                                args = ArgNode(ih, trailing)
                            rec_edge = False
                            is_backedge = True
                            break
                        ih = RecNatThunk(
                            rec_node, prefix[0], prefix[1], target, pred,
                        )
                        args = ArgNode(pred, ArgNode(ih, trailing))
                        rec_edge = True
                        slot = target
                        continue

                    if isinstance(val, VCtor):
                        cnode = jit.promote(val.ctor_node)
                        ridx = rec_node.rule_index(cnode)
                        if ridx < 0:
                            raise _EvalBail()
                        rhs = rec_node.rules_rhs[ridx]
                        nfields = rec_node.rules_nfields[ridx]
                        if isinstance(val, VCtor0):
                            if nfields != 0:
                                raise _EvalBail()
                        elif isinstance(val, VCtor1):
                            if nfields != 1:
                                raise _EvalBail()
                        elif isinstance(val, VCtor2):
                            if nfields != 2:
                                raise _EvalBail()
                        elif isinstance(val, VCtorN):
                            if nfields != len(val.fields):
                                raise _EvalBail()
                        else:
                            raise _EvalBail()
                        code, env, args = _bind_rec_rule(
                            rhs, prefix, rec_node.keep, val, nfields, trailing,
                        )
                        cont = next_cont
                        rec_edge = rec_node.rules_is_rec[ridx]
                        break

                    raise _EvalBail()

                if isinstance(cont, KProj):
                    fidx = jit.promote(cont.field_idx)
                    sid = jit.promote(cont.struct_id)
                    if isinstance(val, VLitStr):
                        exp = val.expanded
                        if exp is None:
                            exp = _expand_litstr(val, cache, checker)
                        val = exp
                    if not isinstance(val, VCtor):
                        raise _EvalBail()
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
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(1, cont)
                            continue
                        raise _EvalBail()
                    if not (isinstance(val, VSmallNat) or isinstance(val, VBigNat)):
                        raise _EvalBail()
                    slot = cont.arg2
                    cont = KNatOp2(cont.op_id, val, cont.args, cont.next)
                    continue

                if isinstance(cont, KNatOp2):
                    if isinstance(val, VCtor1):
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(1, cont)
                            continue
                        raise _EvalBail()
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
                        cnode = jit.promote(val.ctor_node)
                        if cnode.tag_kind == CTOR_NAT_SUCC:
                            slot = val.f0
                            cont = KNatSucc(cont.succs + 1, cont.next)
                            continue
                        raise _EvalBail()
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

                raise _EvalBail()

        if is_backedge:
            steps += 1
            if (steps & 16383) == 0:
                _check_limits(checker)
            if not code.jit_hot:
                if steps < _JIT_MIN_CALL_STEPS:
                    continue
                code.jit_hot = True
            scalar_jitdriver.can_enter_jit(
                code=code, rec_edge=rec_edge,
                steps=steps, env=env, args=args, cont=cont,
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


class ScalarVM(object):
    """Persistent per-`Environment` JIT scalar VM for closed Nat/Bool terms."""

    _attrs_ = ['code_cache']
    _immutable_fields_ = ['code_cache']

    def __init__(self, declarations, dag=None, prop_masks=None):
        self.code_cache = CodeCache(declarations, dag, prop_masks)

    def eval_closed(self, checker, expr_id):
        """Evaluate a closed term `ExprId` to a Bool or Nat scalar `ExprId`
        in ``checker.arena``, or return 0 if evaluation bails or yields a
        non-scalar."""
        cache = self.code_cache
        cache.refresh_bools()
        try:
            root = cache.compile_expr_id(checker.arena, expr_id)
            val = eval_whnf(root, cache, checker)
            if isinstance(val, VCtor1) and val.ctor_node.tag_kind == CTOR_NAT_SUCC:
                val = _force_nat_succs(val, cache, checker)
                if val is None:
                    return 0
        except _EvalBail:
            return 0
        if isinstance(val, VSmallNat):
            return checker.arena.leaf_for(_mk_litnat(rbigint.fromint(val.n)))
        if isinstance(val, VBigNat):
            return checker.arena.leaf_for(_mk_litnat(val.big))
        if isinstance(val, VCtor):
            tk = val.ctor_node.tag_kind
            if tk == CTOR_BOOL_TRUE:
                return checker.h_true
            if tk == CTOR_BOOL_FALSE:
                return checker.h_false
        return 0


@dont_inline
def eval_closed_scalar(checker, expr_id):
    """
    Evaluate a closed term `ExprId` to a Bool or Nat scalar `ExprId` in
    ``checker.arena``, or return 0 if evaluation bails or yields a non-scalar.
    """
    return checker.env.scalar_vm().eval_closed(checker, expr_id)
