"""
Static `CodeNode` analyses for rpylean's JIT-traced scalar VM:

1. Structural `T.brecOn` verification (`_try_extract_brec_on`) and linear
   single-use `below` analysis (`compute_brec_linear_extra`), allowing linear
   course-of-values recursors like `List.«get!Internal»` and
   `Nat.decidableBallLT` to step directly without materializing the `below`
   `PProd` spine.
2. Static head-strictness analysis (`compute_lam_strict_mode`), identifying
   lambdas that unconditionally force their argument first so call sites can
   evaluate compound arguments eagerly via `KApplyStrict` instead of building
   deep `Thunk` / `KUpdate` chains.
"""

from rpython.rlib import jit

from rpylean._scalar._nodes import (
    _BVAR_OVERFLOW_BIT,
    _C_ATOM,
    CTOR_NAT_SUCC,
    TAG_APP,
    TAG_BREC_ON,
    TAG_BVAR,
    TAG_DEF,
    TAG_FULL_CTOR,
    TAG_LAM,
    TAG_LET,
    TAG_PROJ,
    TAG_REC,
    TAG_THUNK,
    CApp,
    CBrecOn,
    CBVar,
    CDef,
    CFullCtor,
    CLam,
    CLet,
    CProj,
    CRec,
    CThunk,
    CVal,
    Thunk,
    VBigNat,
    VClosure,
    VCtor0,
    VCtor1,
    VCtor2,
    VCtorN,
    VSmallNat,
    _EvalBail,
)
from rpylean.objects import NAT_OP_NONE as OP_NONE


@jit.unroll_safe
def _peel_clams(node, count):
    cur = node
    i = 0
    while i < count:
        if not isinstance(cur, CLam):
            return None
        cur = cur.body
        i += 1
    return cur


def _is_cbvar_idx(node, idx):
    return isinstance(node, CBVar) and node.idx == idx


def _peel_capp(node, arity):
    if isinstance(node, CApp) and len(node.args) == arity:
        return node
    return None


def _bvar_free_at(node, depth):
    bm = node._bvar_mask
    if (bm & _BVAR_OVERFLOW_BIT) != 0:
        return True
    if depth >= 61:
        return False
    return (bm & (1 << depth)) != 0


def _node_param_mask(node, num_params, depth_offset):
    """Bitmask of parameters `0 <= p < num_params` referenced in `node` at
    `depth_offset`, or `-1` on `_BVAR_OVERFLOW_BIT`."""
    bm = node._bvar_mask
    if (bm & _BVAR_OVERFLOW_BIT) != 0:
        return -1
    if depth_offset >= 61:
        return 0
    shifted = bm >> depth_offset
    if shifted == 0:
        return 0
    if num_params >= 61:
        return -1
    mask = 0
    for k in range(num_params):
        if (shifted & (1 << k)) != 0:
            mask |= 1 << (num_params - 1 - k)
    return mask


# ---- Structural `T.brecOn` verification ----------------------------------


def _match_brec_pprod(node, pprod_id):
    """Verify `node` is `CFullCtor(pprod_mk, [f0, f1])` with `induct_id == pprod_id`
    and intact non-Prop fields."""
    if not isinstance(node, CFullCtor):
        return None
    cc = node.ctor_node
    if (cc.induct_id != pprod_id
            or cc.num_fields != 2
            or (cc.prop_field_mask & 3) != 0
            or len(node.field_codes) != 2):
        return None
    return node


def _match_brec_base_pprod(node, pprod_id, fn_bvar, punit_val):
    """Verify a base-case `brecOn.go` minor `PProd.mk (F ctor PUnit.unit) PUnit.unit`.
    Returns `(ctor_arg, punit_val)` or `(None, None)`."""
    mp = _match_brec_pprod(node, pprod_id)
    if mp is None:
        return None, None
    f1 = mp.field_codes[1]
    if not isinstance(f1, CVal):
        return None, None
    v1 = f1.val
    if not isinstance(v1, VCtor0):
        return None, None
    if punit_val is None:
        punit_val = v1
    elif v1 is not punit_val:
        return None, None
    f0 = _peel_capp(mp.field_codes[0], 2)
    if f0 is None or not _is_cbvar_idx(f0.fn, fn_bvar):
        return None, None
    pu_arg = f0.args[1]
    if not (isinstance(pu_arg, CVal) and pu_arg.val is punit_val):
        return None, None
    return f0.args[0], punit_val


def _match_brec_ctor(node, expected_ctor_id, nf, shift):
    """Verify `node` reconstructs constructor `expected_ctor_id` from fields
    `BVar(nf - 1 + shift) .. BVar(shift)` (with erased Prop fields `_C_ATOM`)."""
    if nf == 0:
        if isinstance(node, CVal):
            v = node.val
            if isinstance(v, VCtor0) and v.ctor_node.ctor_id == expected_ctor_id:
                return True
        return False
    if not isinstance(node, CFullCtor):
        return False
    cc = node.ctor_node
    fcs = node.field_codes
    if cc.ctor_id != expected_ctor_id or len(fcs) != nf:
        return False
    pmask = cc.prop_field_mask
    for j in range(nf):
        if j < 61 and (pmask & (1 << j)) != 0:
            if fcs[j] is not _C_ATOM:
                return False
        elif not _is_cbvar_idx(fcs[j], nf - 1 - j + shift):
            return False
    return True


def _try_extract_brec_on(cache, cdef, body):
    """Structurally verify that `cdef` is Lean 4's standard `T.brecOn`
    (`fun p... motive t F => (T.brecOn.go p... motive t F).1`) over a
    non-indexed recursor with at most 1 recursive field per constructor.
    Returns `CBrecOn` (carrying `body` as exact fallback) or `None`."""
    cur = body
    num_args = 0
    while isinstance(cur, CLam):
        num_args += 1
        cur = cur.body
    if num_args < 3 or not isinstance(cur, CProj) or cur.field_idx != 0:
        return None
    pprod_id = cur.struct_id
    go_app = _peel_capp(cur.struct_code, num_args)
    if go_app is None:
        return None
    go_fn = go_app.fn
    if not isinstance(go_fn, CDef) or go_fn is cdef:
        return None
    for j in range(num_args):
        if not _is_cbvar_idx(go_app.args[j], num_args - 1 - j):
            return None
    try:
        go_body = cache.ensure_def_body(go_fn)
    except _EvalBail:
        return None
    rec_node_app = _peel_clams(go_body, num_args)
    if not isinstance(rec_node_app, CApp):
        return None
    rec_node = rec_node_app.fn
    if (not isinstance(rec_node, CRec)
            or rec_node.skip != rec_node.keep
            or rec_node.is_eq_rec):
        return None
    rargs = rec_node_app.args
    nrules = len(rec_node.rules_rhs)
    np = num_args - 3
    if (rec_node.keep != np + 1 + nrules
            or len(rargs) != rec_node.keep + 1
            or not _is_cbvar_idx(rargs[rec_node.keep], 1)):
        return None
    for j in range(np):
        if not _is_cbvar_idx(rargs[j], num_args - 1 - j):
            return None

    punit_val = None
    rules_rec_field = [-1] * nrules
    has_rec = False

    if rec_node.is_nat_rec:
        if np != 0 or nrules != 2:
            return None
        z_arg, punit_val = _match_brec_base_pprod(rargs[1], pprod_id, 0, None)
        if not isinstance(z_arg, CVal):
            return None
        z_val = z_arg.val
        if not (isinstance(z_val, VSmallNat) and z_val.n == 0):
            return None
        m1 = _match_brec_pprod(_peel_clams(rargs[2], 2), pprod_id)
        if m1 is None or not _is_cbvar_idx(m1.field_codes[1], 0):
            return None
        f0_1 = _peel_capp(m1.field_codes[0], 2)
        if (f0_1 is None
                or not _is_cbvar_idx(f0_1.fn, 2)
                or not _is_cbvar_idx(f0_1.args[1], 0)):
            return None
        succ_c = f0_1.args[0]
        if not (isinstance(succ_c, CFullCtor)
                and succ_c.ctor_node.tag_kind == CTOR_NAT_SUCC
                and len(succ_c.field_codes) == 1
                and _is_cbvar_idx(succ_c.field_codes[0], 1)):
            return None
        rules_rec_field[1] = 0
        has_rec = True
    else:
        for ridx in range(nrules):
            plan = rec_node.rules_plans[ridx]
            if plan is None or plan.minor_idx != np + 1 + ridx:
                return None
            nf = rec_node.rules_nfields[ridx]
            entries = plan.entries
            minor = rargs[np + 1 + ridx]
            if len(entries) != nf and len(entries) != nf + 1:
                return None
            for j in range(nf):
                if entries[j] != j:
                    return None
            if len(entries) == nf:
                c_arg, punit_val = _match_brec_base_pprod(
                    _peel_clams(minor, nf), pprod_id, nf, punit_val,
                )
                if c_arg is None or not _match_brec_ctor(
                    c_arg, rec_node.rules_ctor_ids[ridx], nf, 0,
                ):
                    return None
            else:
                e_rec = entries[nf]
                rec_fi = -(e_rec + 1)
                if e_rec >= 0 or not (0 <= rec_fi < nf):
                    return None
                mp = _match_brec_pprod(_peel_clams(minor, nf + 1), pprod_id)
                if mp is None or not _is_cbvar_idx(mp.field_codes[1], 0):
                    return None
                f0 = _peel_capp(mp.field_codes[0], 2)
                if (f0 is None
                        or not _is_cbvar_idx(f0.fn, nf + 1)
                        or not _match_brec_ctor(
                            f0.args[0], rec_node.rules_ctor_ids[ridx], nf, 1,
                        )
                        or not _is_cbvar_idx(f0.args[1], 0)):
                    return None
                rules_rec_field[ridx] = rec_fi
                has_rec = True

    if punit_val is None or not has_rec:
        return None
    return CBrecOn(rec_node, pprod_id, punit_val, num_args, rules_rec_field, body)


# ---- Linear `below` usage analysis ---------------------------------------


def _extract_rec_minors(rec_node, allow_rec_rules):
    """Extract `(is_minor, minor_indices, minor_arities)` for a non-Eq `CRec`,
    or `(None, None, None)` if any rule lacks a canonical plan or (when
    `allow_rec_rules` is False) is recursive."""
    nrules = len(rec_node.rules_rhs)
    is_minor = [False] * (rec_node.skip + 1)
    minor_indices = [0] * nrules
    minor_arities = [0] * nrules
    if rec_node.is_nat_rec:
        minor_indices[0] = 1
        minor_indices[1] = 2
        minor_arities[0] = 0
        minor_arities[1] = 2
        is_minor[1] = True
        is_minor[2] = True
        return is_minor, minor_indices, minor_arities
    for ridx in range(nrules):
        plan = rec_node.rules_plans[ridx]
        if plan is None or (not allow_rec_rules and rec_node.rules_is_rec[ridx]):
            return None, None, None
        mi = plan.minor_idx
        if not (0 <= mi < rec_node.keep) or is_minor[mi]:
            return None, None, None
        is_minor[mi] = True
        minor_indices[ridx] = mi
        minor_arities[ridx] = len(plan.entries)
    return is_minor, minor_indices, minor_arities


def _resolve_splitter_param(idx, num_params, depth_offset, tail_lams):
    if 0 <= idx < tail_lams:
        return num_params + (tail_lams - 1 - idx)
    rel = idx - (depth_offset + tail_lams)
    if 0 <= rel < num_params:
        return num_params - 1 - rel
    return -1


def _record_splitter_leaf(node, num_params, depth_offset, tail_lams, rem_arity,
                          out_arities, nb_box):
    """Match a case-tree leaf `p_idx` or `p_idx a_0 ... a_{k-1}`, marking any
    parameters used in `a_i` as non-branch parameters and recording branch arity."""
    if isinstance(node, CBVar):
        p_idx = _resolve_splitter_param(
            node.idx, num_params, depth_offset, tail_lams,
        )
        if p_idx < 0:
            return False
        ar = rem_arity
    elif isinstance(node, CApp):
        cfn = node.fn
        if not isinstance(cfn, CBVar):
            return False
        p_idx = _resolve_splitter_param(
            cfn.idx, num_params, depth_offset, tail_lams,
        )
        if p_idx < 0:
            return False
        for a in node.args:
            m = _node_param_mask(a, num_params, depth_offset + tail_lams)
            if m < 0:
                return False
            nb_box[0] |= m
            for tk in range(tail_lams):
                if _bvar_free_at(a, tk):
                    nb_box[0] |= 1 << (num_params + (tail_lams - 1 - tk))
        ar = len(node.args) + rem_arity
    else:
        return False
    prev = out_arities[p_idx]
    if prev == -2:
        out_arities[p_idx] = ar
        return True
    return prev == ar


def _walk_case_tree(cache, node, num_params, depth_offset, out_arities,
                    nb_box, def_budget, tail_lams=0):
    """Verify `node` is a pure mutually-exclusive case tree whose leaves only
    tail-call parameters `p_idx` of the enclosing splitter `CDef`.

    When `tail_lams > 0` (e.g. `_sparseCasesOn_*`, which binds a final `else`
    branch parameter inside each `CRec` minor instead of outside the `CRec`),
    each leaf peels `tail_lams` lambdas and treats them as trailing parameters."""
    if tail_lams > 0:
        cur = _peel_clams(node, tail_lams)
        if cur is not None:
            return _record_splitter_leaf(
                cur, num_params, depth_offset, tail_lams, 0,
                out_arities, nb_box,
            )
    elif _record_splitter_leaf(
        node, num_params, depth_offset, 0, 0, out_arities, nb_box,
    ):
        return True
    if not isinstance(node, CApp):
        return False
    fn = node.fn
    cargs = node.args
    if isinstance(fn, CRec):
        if fn.is_eq_rec or len(cargs) < fn.skip + 1:
            return False
        is_minor, minor_indices, minor_arities = _extract_rec_minors(fn, True)
        if is_minor is None:
            return False
        extra_tr = len(cargs) - (fn.skip + 1)
        for i in range(len(cargs)):
            if i >= fn.skip + 1 or not is_minor[i]:
                m = _node_param_mask(cargs[i], num_params, depth_offset)
                if m < 0:
                    return False
                nb_box[0] |= m
        nrules = len(fn.rules_rhs)
        for ridx in range(nrules):
            mi = minor_indices[ridx]
            m_len = minor_arities[ridx]
            cur = cargs[mi]
            if fn.is_nat_rec:
                if ridx == 1:
                    if not isinstance(cur, CLam):
                        return False
                    cur = cur.body
                    if not isinstance(cur, CLam) or cur.uses_arg:
                        return False
                    cur = cur.body
            else:
                plan = fn.rules_plans[ridx]
                assert plan is not None
                entries = plan.entries
                for k in range(m_len):
                    if not isinstance(cur, CLam):
                        return False
                    if entries[k] < 0 and cur.uses_arg:
                        return False
                    cur = cur.body
            cur = _peel_clams(cur, extra_tr)
            if cur is None or not _walk_case_tree(
                cache, cur, num_params, depth_offset + m_len + extra_tr,
                out_arities, nb_box, def_budget, tail_lams,
            ):
                return False
        return True
    if isinstance(fn, CDef) and def_budget > 0:
        sub_ar = _get_splitter_arities(cache, fn, def_budget - 1)
        if sub_ar is None or len(cargs) < len(sub_ar):
            return False
        n_sub = len(sub_ar)
        extra_tr = len(cargs) - n_sub
        for i in range(n_sub, len(cargs)):
            m = _node_param_mask(cargs[i], num_params, depth_offset)
            if m < 0:
                return False
            nb_box[0] |= m
        for i in range(n_sub):
            ar = sub_ar[i]
            if ar < 0:
                m = _node_param_mask(cargs[i], num_params, depth_offset)
                if m < 0:
                    return False
                nb_box[0] |= m
                continue
            tot_peel = ar + extra_tr
            cur = cargs[i]
            peeled = 0
            while peeled < tot_peel and isinstance(cur, CLam):
                cur = cur.body
                peeled += 1
            if peeled == tot_peel:
                if not _walk_case_tree(
                    cache, cur, num_params, depth_offset + tot_peel,
                    out_arities, nb_box, def_budget, tail_lams,
                ):
                    return False
            elif tail_lams == 0:
                if not _record_splitter_leaf(
                    cur, num_params, depth_offset + peeled, 0,
                    tot_peel - peeled, out_arities, nb_box,
                ):
                    return False
            else:
                return False
        return True
    return False


def _get_splitter_arities(cache, cdef, def_budget):
    """If `cdef` is a pure mutually-exclusive case splitter (e.g. `casesOn`,
    `match_1`, `_sparseCasesOn_*`, `ite`, `dite`), return a list mapping each
    parameter to its branch arity (`>= 0`) or `-1` (non-branch param).
    Otherwise return `None`."""
    try:
        body = cache.ensure_def_body(cdef)
    except _EvalBail:
        return None
    cur = body
    num_params = 0
    while isinstance(cur, CLam):
        num_params += 1
        cur = cur.body
    if num_params == 0 or num_params >= 60:
        return None
    for tail_lams in range(2):
        tot = num_params + tail_lams
        out_arities = [-2] * tot
        nb_box = [0]
        if _walk_case_tree(
            cache, cur, num_params, 0, out_arities, nb_box, def_budget,
            tail_lams,
        ):
            nb_mask = nb_box[0]
            has_branch = False
            ok = True
            for j in range(tot):
                if out_arities[j] >= 0:
                    if (nb_mask & (1 << j)) != 0:
                        ok = False
                        break
                    has_branch = True
                else:
                    out_arities[j] = -1
            if ok and has_branch:
                return out_arities
    return None


def _analyze_brec_uses(cache, node, depth, pprod_id, min_call_args, def_budget):
    """Count occurrences of `BVar(depth)` (`below`) along any single execution
    path of `node`. Returns `0` (unused), `1` (used linearly at most once via
    `CProj(pprod_id, 0, BVar(depth))` with `>= min_call_args` applied args),
    or `-1` (non-linear, `.2` projection, escaped, or under unapplied lambda)."""
    if not _bvar_free_at(node, depth):
        return 0
    tag = node.tag
    if tag == TAG_BVAR:
        return -1
    if tag == TAG_PROJ:
        assert isinstance(node, CProj)
        sc = node.struct_code
        if isinstance(sc, CBVar) and sc.idx == depth:
            if node.struct_id == pprod_id and node.field_idx == 0 and min_call_args == 0:
                return 1
            return -1
        return _analyze_brec_uses(
            cache, sc, depth, pprod_id, min_call_args, def_budget,
        )
    if tag == TAG_LET:
        assert isinstance(node, CLet)
        c1 = _analyze_brec_uses(
            cache, node.val_code, depth, pprod_id, min_call_args, def_budget,
        )
        if c1 < 0:
            return -1
        c2 = _analyze_brec_uses(
            cache, node.body, depth + 1, pprod_id, min_call_args, def_budget,
        )
        if c2 < 0 or c1 + c2 > 1:
            return -1
        return c1 + c2
    if tag == TAG_FULL_CTOR:
        assert isinstance(node, CFullCtor)
        total = 0
        for f in node.field_codes:
            c = _analyze_brec_uses(
                cache, f, depth, pprod_id, min_call_args, def_budget,
            )
            if c < 0:
                return -1
            total += c
            if total > 1:
                return -1
        return total
    if tag == TAG_APP:
        assert isinstance(node, CApp)
        fn = node.fn
        cargs = node.args
        # Direct call `(below.1) a_0 ... a_{k-1}`: valid if `k >= min_call_args`
        # and `below` does not also appear inside any argument `a_i`.
        if isinstance(fn, CProj):
            sc = fn.struct_code
            if isinstance(sc, CBVar) and sc.idx == depth:
                if (fn.struct_id != pprod_id
                        or fn.field_idx != 0
                        or len(cargs) < min_call_args):
                    return -1
                for a in cargs:
                    if _bvar_free_at(a, depth):
                        return -1
                return 1
        # Case-splitter `CDef` (`match_1`, `casesOn`, `ite`, `dite`, ...):
        if isinstance(fn, CDef) and def_budget > 0:
            arities = _get_splitter_arities(cache, fn, 4)
            if arities is not None:
                n_sp = len(arities)
                trailing_below = (
                    len(cargs) == n_sp + 1 and _is_cbvar_idx(cargs[n_sp], depth)
                )
                if trailing_below or len(cargs) == n_sp:
                    ok = True
                    for i in range(n_sp):
                        if ((trailing_below or arities[i] < 0)
                                and _bvar_free_at(cargs[i], depth)):
                            ok = False
                            break
                    if ok:
                        max_u = 0
                        for i in range(n_sp):
                            ar = arities[i]
                            if ar < 0:
                                continue
                            br = _peel_clams(
                                cargs[i], ar + 1 if trailing_below else ar,
                            )
                            if br is None:
                                ok = False
                                break
                            u = _analyze_brec_uses(
                                cache, br, 0 if trailing_below else depth + ar,
                                pprod_id, min_call_args, def_budget - 1,
                            )
                            if u < 0:
                                ok = False
                                break
                            if u > max_u:
                                max_u = u
                        if ok:
                            return max_u
        # Direct non-recursive `CRec` (`Bool.rec`, `Decidable.rec`, ...):
        if isinstance(fn, CRec) and not fn.is_eq_rec and len(cargs) == fn.skip + 1:
            is_minor, minor_indices, minor_arities = _extract_rec_minors(fn, False)
            can_split = is_minor is not None
            if can_split:
                for i in range(len(cargs)):
                    if not is_minor[i] and _bvar_free_at(cargs[i], depth):
                        can_split = False
                        break
            if can_split and fn.is_nat_rec:
                m1 = cargs[2]
                if not isinstance(m1, CLam):
                    can_split = False
                else:
                    m1b = m1.body
                    if not (isinstance(m1b, CLam) and not m1b.uses_arg):
                        can_split = False
            if can_split:
                max_u = 0
                for ridx in range(len(fn.rules_rhs)):
                    ar = minor_arities[ridx]
                    br = _peel_clams(cargs[minor_indices[ridx]], ar)
                    if br is None:
                        can_split = False
                        break
                    u = _analyze_brec_uses(
                        cache, br, depth + ar, pprod_id, min_call_args,
                        def_budget - 1,
                    )
                    if u < 0:
                        can_split = False
                        break
                    if u > max_u:
                        max_u = u
                if can_split:
                    return max_u
        # Ordinary application: sum uses across `fn` and all `cargs`.
        total = _analyze_brec_uses(
            cache, fn, depth, pprod_id, min_call_args, def_budget,
        )
        if total < 0:
            return -1
        for a in cargs:
            c = _analyze_brec_uses(
                cache, a, depth, pprod_id, min_call_args, def_budget,
            )
            if c < 0:
                return -1
            total += c
            if total > 1:
                return -1
        return total
    return -1


@jit.dont_look_inside
def compute_brec_linear_extra(cache, lam, pprod_id):
    """Analyze a `brecOn` step lambda `lam = fun t below a_0..a_{k-1} => body`
    once and cache `lam.brec_linear_extra` (`>= 0` if linear in `below` and
    requiring `k` trailing args to saturate, `-1` if non-linear / course-of-values)."""
    if lam.brec_pprod_id == pprod_id:
        return lam.brec_linear_extra
    res = -1
    b_lam = lam.body
    if isinstance(b_lam, CLam):
        cur = b_lam.body
        extra = 0
        while isinstance(cur, CLam):
            extra += 1
            cur = cur.body
        if _analyze_brec_uses(cache, cur, extra, pprod_id, extra, 6) >= 0:
            res = extra
    lam.brec_linear_extra = res
    lam.brec_pprod_id = pprod_id
    return res


# ---- Static head-strictness analysis -------------------------------------


def _strict_resolve_arg(arg, env_args):
    """Map `arg` from `env_args` scope back into the outer lambda's scope
    (returning `None` if `arg` cannot be represented without substitution)."""
    if env_args is None:
        return arg
    if isinstance(arg, CBVar):
        idx = arg.idx
        n = len(env_args)
        if 0 <= idx < n:
            return env_args[n - 1 - idx]
        return None
    if arg._bvar_mask == 0:
        return arg
    return None


def _strict_whnf(cache, node, cur_env, extra, budget):
    """Step `(node, cur_env, extra)` through thunks, bound-arg lookups, apps,
    beta-redexes, lets, and ordinary definitions within `budget`, stopping at
    a head (`CBVar`, `CDef(nat_op)`, `CBrecOn`, `CRec`, `CProj`, `CFullCtor`,
    `CVal`, or unapplied `CLam`)."""
    while budget > 0 and node is not None:
        tag = node.tag
        if tag == TAG_THUNK:
            assert isinstance(node, CThunk)
            node = node.thunk.code
            cur_env = None
            budget -= 1
            continue
        if tag == TAG_BVAR and cur_env is not None:
            assert isinstance(node, CBVar)
            node = _strict_resolve_arg(node, cur_env)
            cur_env = None
            budget -= 1
            continue
        if tag == TAG_APP:
            assert isinstance(node, CApp)
            cargs = node.args
            nc = len(cargs)
            new_extra = [None] * (nc + len(extra))
            for i in range(nc):
                new_extra[i] = _strict_resolve_arg(cargs[i], cur_env)
            for i in range(len(extra)):
                new_extra[nc + i] = extra[i]
            extra = new_extra
            node = node.fn
            budget -= 1
            continue
        if tag == TAG_LAM and len(extra) > 0:
            assert isinstance(node, CLam)
            if cur_env is None:
                if node.closed_val is None:
                    return None, None, extra, 0
                cur_env = []
            else:
                cur_env = list(cur_env)
            ei = 0
            ne = len(extra)
            while ei < ne and node.tag == TAG_LAM:
                assert isinstance(node, CLam)
                cur_env.append(extra[ei])
                node = node.body
                ei += 1
            extra = extra[ei:]
            budget -= 1
            continue
        if tag == TAG_DEF:
            assert isinstance(node, CDef)
            if node.nat_op != OP_NONE:
                break
            try:
                body = node.body if node.is_compiled else cache.ensure_def_body(node)
            except _EvalBail:
                return None, None, extra, 0
            budget -= 1
            if isinstance(body, CBrecOn):
                return body, None, extra, budget
            node = body
            cur_env = []
            continue
        if tag == TAG_LET and cur_env is not None:
            assert isinstance(node, CLet)
            cur_env = list(cur_env)
            cur_env.append(_strict_resolve_arg(node.val_code, cur_env))
            node = node.body
            budget -= 1
            continue
        break
    return node, cur_env, extra, budget


def _strict_resolve_ctor_field(cache, sc, env_args, struct_id, field_idx, budget):
    """Statically reduce a closed/dictionary `struct_code` to a constructor
    (`CFullCtor` or `CVal(VCtor)`) and extract `field_idx`, returning
    `(field_node, field_env_args)` or `(None, None)`."""
    node, cur_env, extra, _ = _strict_whnf(cache, sc, env_args, [], budget)
    if node is None or len(extra) != 0:
        return None, None
    if node.tag == TAG_FULL_CTOR:
        assert isinstance(node, CFullCtor)
        cn = node.ctor_node
        fcs = node.field_codes
        if (cn.induct_id != struct_id
                or field_idx < 0
                or field_idx >= len(fcs)
                or (field_idx < 61 and (cn.prop_field_mask & (1 << field_idx)) != 0)):
            return None, None
        return fcs[field_idx], cur_env
    if isinstance(node, CVal):
        v = node.val
        slot = None
        if isinstance(v, VCtor1):
            cn = v.ctor_node
            if (cn.induct_id == struct_id and field_idx == 0
                    and (cn.prop_field_mask & 1) == 0):
                slot = v.f0
        elif isinstance(v, VCtor2):
            cn = v.ctor_node
            if (cn.induct_id == struct_id
                    and (field_idx == 0 or field_idx == 1)
                    and (cn.prop_field_mask & (1 << field_idx)) == 0):
                slot = v.f0 if field_idx == 0 else v.f1
        elif isinstance(v, VCtorN):
            cn = v.ctor_node
            if (cn.induct_id == struct_id
                    and 0 <= field_idx < len(v.fields)
                    and (field_idx >= 61
                         or (cn.prop_field_mask & (1 << field_idx)) == 0)):
                slot = v.fields[field_idx]
        if slot is None:
            return None, None
        if isinstance(slot, Thunk) and slot.env is None:
            return slot.code, []
        if isinstance(slot, VClosure) and slot.env is None:
            return slot.lam_node, []
    return None, None


def _head_forces(cache, node, env_args, target_depth, budget):
    """Determine if evaluating `node` to WHNF unconditionally forces
    `BVar(target_depth)` first. Returns `0` (unconditionally strict),
    `k >= 1` (strict whenever `BVar(target_depth + k)` is strict), or `-1`."""
    cur_env = env_args
    extra = []
    while budget > 0 and node is not None:
        node, cur_env, extra, budget = _strict_whnf(
            cache, node, cur_env, extra, budget,
        )
        if node is None:
            return -1
        budget -= 1
        tag = node.tag
        if tag == TAG_BVAR:
            if cur_env is not None:
                return -1
            assert isinstance(node, CBVar)
            idx = node.idx
            if idx == target_depth:
                return 0
            if idx > target_depth and len(extra) >= 1:
                k = idx - target_depth
                a0 = extra[0]
                if a0 is not None:
                    r = _head_forces(cache, a0, None, target_depth, budget)
                    if r == 0 or r == k:
                        return k
            return -1
        if tag == TAG_DEF:
            assert isinstance(node, CDef)
            if node.nat_op != OP_NONE and len(extra) >= 2:
                a0 = extra[0]
                if a0 is not None:
                    r0 = _head_forces(cache, a0, None, target_depth, budget)
                    if r0 >= 0:
                        return r0
                    if isinstance(a0, CVal):
                        v0 = a0.val
                        if isinstance(v0, VSmallNat) or isinstance(v0, VBigNat):
                            a1 = extra[1]
                            if a1 is not None:
                                return _head_forces(
                                    cache, a1, None, target_depth, budget,
                                )
            return -1
        if tag == TAG_BREC_ON:
            assert isinstance(node, CBrecOn)
            if len(extra) >= node.num_args:
                maj = extra[node.num_args - 2]
                if maj is not None:
                    return _head_forces(cache, maj, None, target_depth, budget)
            return -1
        if tag == TAG_REC:
            assert isinstance(node, CRec)
            if not node.is_eq_rec and len(extra) >= node.skip + 1:
                maj = extra[node.skip]
                if maj is not None:
                    return _head_forces(cache, maj, None, target_depth, budget)
            return -1
        if tag == TAG_PROJ:
            assert isinstance(node, CProj)
            r_sc = _head_forces(cache, node.struct_code, cur_env, target_depth, budget)
            if r_sc >= 0:
                return r_sc
            if len(extra) > 0:
                fnode, fenv = _strict_resolve_ctor_field(
                    cache, node.struct_code, cur_env,
                    node.struct_id, node.field_idx, budget,
                )
                if fnode is not None:
                    node = fnode
                    cur_env = fenv
                    continue
            return -1
        return -1
    return -1


@jit.dont_look_inside
def compute_lam_strict_mode(cache, lam):
    """Analyze whether `lam = fun x => body` head-forces `x` (`BVar(0)`) before
    returning or evaluating anything else. Caches `lam.strict_mode`:
      - `-1`: not proven head-strict
      - `0`: unconditionally head-strict in `x`
      - `k >= 1`: head-strict in `x` whenever `VClosure.env` slot `k - 1` is strict."""
    if lam.strict_mode != -2:
        return lam.strict_mode
    if not lam.uses_arg:
        lam.strict_mode = -1
        return -1
    res = _head_forces(cache, lam.body, None, 0, 12)
    lam.strict_mode = res
    return res
