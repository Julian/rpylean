"""
Static AST analyses used by `rpylean._machine`:
- Prop-argument bitmasks (`init_prop_mask`, `_PROP_MASK_DONE`, `_PROP_MASK_PLANS`)
- Recursor rule simple-minor detection (`simple_minor`)
- Fast projection/argument-picker definition encoding (`simple_proj`)
- Fused cases/recursor wrapper analysis (`init_cases_body`, `_CasesBody`)
- Lazy constructor-body projection/mask/peel analysis (`init_ctor_body`, `_CtorBody`)
- Structure projection field-type cache (`init_proj_cache`)
- Intrusive bound-variable occurrence & bitmask helpers (`_expr_has_bvar_lt`,
  `_expr_bvar_mask`)
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, r_dict

from rpylean._lookup import find_decl
from rpylean.objects import (
    W_App,
    W_Axiom,
    W_BVar,
    W_Const,
    W_Constructor,
    W_Definition,
    W_ForAll,
    W_FunBase,
    W_Inductive,
    W_LEVEL_ZERO,
    W_Lambda,
    W_Let,
    W_LevelParam,
    W_LevelZero,
    W_Opaque,
    W_Proj,
    W_Quotient,
    W_Recursor,
    W_Sort,
    _COW_FLAG,
    _next_cache_gen,
)


# ---- Recursor rule simple-minor analysis -----------------------------------

def simple_minor(rule, rec_decl, num_params, num_motives, num_minors, num_indices):
    """Cached 0-based minor index for standard recursor rules, or -1."""
    m = rule._simple_minor
    if m != -2:
        return m
    m = _compute_simple_minor(
        rule, rec_decl, num_params, num_motives, num_minors, num_indices,
    )
    rule._simple_minor = m
    return m


@dont_inline
def _compute_simple_minor(
    rule, rec_decl, num_params, num_motives, num_minors, num_indices,
):
    nf = rule.num_fields
    total = num_params + num_motives + num_minors
    expected = total + nf
    cur = rule.rhs
    k = 0
    while k < expected:
        if not isinstance(cur, W_Lambda):
            return -1
        cur = cur.body
        k += 1
    rev_args = []
    while isinstance(cur, W_App):
        rev_args.append(cur.arg)
        cur = cur.fn
    if not isinstance(cur, W_BVar):
        return -1
    minor_bvar = cur.id
    if minor_bvar < nf or minor_bvar >= nf + num_minors:
        return -1
    n_app = len(rev_args)
    if n_app < nf:
        return -1
    k = 0
    while k < nf:
        arg = rev_args[n_app - 1 - k]
        if not isinstance(arg, W_BVar) or arg.id != nf - 1 - k:
            return -1
        k += 1
    sminor = (nf + num_minors - 1) - minor_bvar
    if n_app == nf:
        rule._rec_fields = None
        return sminor
    if num_indices != 0:
        return -1
    dlvls = rec_decl.levels
    nlvls = len(dlvls)
    rec_fields = []
    idx = n_app - nf - 1
    while idx >= 0:
        rarg = rev_args[idx]
        if not isinstance(rarg, W_App):
            return -1
        rfield = rarg.arg
        if not isinstance(rfield, W_BVar):
            return -1
        fbvar = rfield.id
        if fbvar < 0 or fbvar >= nf:
            return -1
        rcur = rarg.fn
        t = 0
        while t < total:
            if not isinstance(rcur, W_App):
                return -1
            ra = rcur.arg
            if not isinstance(ra, W_BVar) or ra.id != nf + t:
                return -1
            rcur = rcur.fn
            t += 1
        if not isinstance(rcur, W_Const):
            return -1
        if rcur.name is not rec_decl.name:
            return -1
        rlvls = rcur.levels
        if len(rlvls) != nlvls:
            return -1
        u = 0
        while u < nlvls:
            if rlvls[u] is not dlvls[u].as_level_param():
                return -1
            u += 1
        rec_fields.append(nf - 1 - fbvar)
        idx -= 1
    rule._rec_fields = rec_fields
    return sminor


# ---- Static prop-argument bitmask analysis ---------------------------------

#: Bit 62 marks a computed prop-argument bitmask; bits `0..61` indicate that
#: argument `k` of a declaration's type lives in `Prop`.
_PROP_MASK_DONE = 1 << 62

_PM_SORT_UNKNOWN = 0
_PM_SORT_PROP = 1
_PM_SORT_NON_PROP = 2
_PM_SORT_LEVEL = 3


class _PropMaskPlanTable(object):
    """Runtime table of level-dependent `_PropMaskPlan`s indexed by
    `(-_prop_mask) - 2` so `W_Declaration` avoids carrying an extra GC
    pointer slot for the ~95% of declarations whose prop mask is
    level-independent.

    Held on an instance with a runtime-allocated list rather than a
    module-level `[]` literal so RPython's flowspace cannot constant-fold
    `len(...)` to 0 at translation time.
    """

    _attrs_ = ['plans']

    def __init__(self):
        self.plans = None

    def add(self, plan):
        plans = self.plans
        if plans is None:
            plans = []
            self.plans = plans
        idx = len(plans)
        plans.append(plan)
        return idx

    def get(self, idx):
        plans = self.plans
        assert plans is not None
        return plans[idx]


_PROP_MASK_PLANS = _PropMaskPlanTable()

#: Reusable scratch arrays for non-reentrant `init_prop_mask`,
#: avoiding per-declaration list allocations.
_PM_BINDER_ARITY = [0] * 62
_PM_BINDER_SORT = [0] * 62
_PM_BINDER_LVL = [None] * 62


class _PropMaskPlan(object):
    """Level-parameter-dependent prop-argument bitmask plan for a
    `W_Declaration`. Bits in `base_mask` (with `_PROP_MASK_DONE` set) are
    unconditionally `Prop`; each entry `(bits[i], param_idxs[i], levels[i])`
    adds `1 << bits[i]` when the instantiated universe level normalizes to
    zero (`param_idxs[i] >= 0` indexes `e_levels` directly without
    substitution)."""

    _attrs_ = ['base_mask', 'bits', 'param_idxs', 'levels']
    _immutable_fields_ = ['base_mask', 'bits', 'param_idxs', 'levels']

    def __init__(self, base_mask, bits, param_idxs, levels):
        self.base_mask = base_mask
        self.bits = bits
        self.param_idxs = param_idxs
        self.levels = levels

    def eval(self, decl_levels, e_levels):
        mask = self.base_mask
        bits = self.bits
        pidxs = self.param_idxs
        lvls = self.levels
        i = 0
        n = len(bits)
        while i < n:
            pi = pidxs[i]
            if pi >= 0:
                slvl = e_levels[pi]
            else:
                slvl = lvls[i].subst_levels_lists(decl_levels, e_levels)
            if (isinstance(slvl, W_LevelZero)
                    or isinstance(slvl.normalize(), W_LevelZero)):
                mask |= (1 << bits[i])
            i += 1
        return mask


def _pm_level_sort_class(lvl):
    if isinstance(lvl, W_LevelZero):
        return _PM_SORT_PROP
    if lvl.is_not_zero():
        return _PM_SORT_NON_PROP
    if isinstance(lvl.normalize(), W_LevelZero):
        return _PM_SORT_PROP
    return _PM_SORT_LEVEL


def _pm_decl_ret_sort(decl):
    cur = decl.type
    m = 0
    while isinstance(cur, W_ForAll):
        cur = cur.body
        m += 1
    if isinstance(cur, W_Sort):
        return m, cur.level
    return -1, None


def _pm_unwrap_id_wrapper(e, declarations):
    """Unwrap transparent identity wrappers such as `outParam A`,
    `semiOutParam A`, `optParam A v`, and `autoParam A t`."""
    depth = 0
    while isinstance(e, W_App) and depth < 4:
        fn = e.fn
        if isinstance(fn, W_Const):
            hd = find_decl(declarations, fn.name)
            if hd is not None:
                wk = hd.w_kind
                if isinstance(wk, W_Definition):
                    val = wk.value
                    if isinstance(val, W_Lambda):
                        body = val.body
                        if isinstance(body, W_BVar) and body.id == 0:
                            e = e.arg
                            depth += 1
                            continue
        elif isinstance(fn, W_App):
            fn2 = fn.fn
            if isinstance(fn2, W_Const):
                hd = find_decl(declarations, fn2.name)
                if hd is not None:
                    wk = hd.w_kind
                    if isinstance(wk, W_Definition):
                        val = wk.value
                        if isinstance(val, W_Lambda):
                            b1 = val.body
                            if isinstance(b1, W_Lambda):
                                b2 = b1.body
                                if isinstance(b2, W_BVar) and b2.id == 1:
                                    e = fn.arg
                                    depth += 1
                                    continue
        break
    return e


def _pm_is_opaque_type_head(wk):
    if (isinstance(wk, W_Inductive)
            or isinstance(wk, W_Constructor)
            or isinstance(wk, W_Axiom)
            or isinstance(wk, W_Opaque)):
        return True
    if isinstance(wk, W_Quotient) and wk.kind == W_Quotient.KIND_TYPE:
        return True
    return False


def _pm_const_tail_safe(const_e, nargs, declarations, depth, allow_set_alias=False):
    hd = find_decl(declarations, const_e.name)
    if hd is None:
        return False
    wk = hd.w_kind
    if _pm_is_opaque_type_head(wk):
        return True
    if depth <= 0 or not isinstance(wk, W_Definition):
        return False
    val = wk.value
    m = 0
    while isinstance(val, W_Lambda):
        val = val.body
        m += 1
    if nargs < m:
        return False
    if isinstance(val, W_Sort):
        return nargs == m
    vhead = val
    vnargs = 0
    while isinstance(vhead, W_App):
        vhead = vhead.fn
        vnargs += 1
    if isinstance(vhead, W_Const):
        return _pm_const_tail_safe(
            vhead, vnargs + (nargs - m), declarations, depth - 1,
        )
    # Handle `Set`-like aliases (`def Set (α : Type u) := α → Prop`) whose
    # sole unfolded binder domain is guaranteed non-Prop and ends in a Sort.
    if (allow_set_alias and nargs == m
            and isinstance(val, W_ForAll) and isinstance(val.body, W_Sort)):
        vdom = val.type
        if isinstance(vdom, W_BVar):
            pidx = m - 1 - vdom.id
            if 0 <= pidx < m:
                tcur = hd.type
                ti = 0
                while ti < pidx and isinstance(tcur, W_ForAll):
                    tcur = tcur.body
                    ti += 1
                if isinstance(tcur, W_ForAll):
                    pdom = _pm_unwrap_id_wrapper(tcur.type, declarations)
                    if isinstance(pdom, W_Sort) and pdom.level.is_not_zero():
                        return True
    return False


def _pm_tail_has_no_prop_args(cur, declarations, depth):
    """Whether ``cur`` (the trailing return type after all syntactic
    `W_ForAll`s) cannot WHNF to a `W_ForAll` with any `Prop`-typed argument."""
    if isinstance(cur, W_Sort):
        return True
    head = cur
    nargs = 0
    while isinstance(head, W_App):
        head = head.fn
        nargs += 1
    if isinstance(head, W_BVar):
        return True
    if not isinstance(head, W_Const):
        return False
    return _pm_const_tail_safe(head, nargs, declarations, depth, True)


@dont_inline
def init_prop_mask(decl, declarations):
    """Statically analyze `decl.type` once to cache which argument positions
    (0..61) live in `Prop`, avoiding `TermStore` instantiation and type
    inference in `Machine._compute_prop_mask`."""
    cur = decl.type
    mask = 0
    cond_bits = None
    cond_pidxs = None
    cond_lvls = None
    binder_arity = _PM_BINDER_ARITY
    binder_sort = _PM_BINDER_SORT
    binder_lvl = _PM_BINDER_LVL
    lvl_dirty = False
    ok = True
    k = 0
    while isinstance(cur, W_ForAll) and k < 62:
        dom = _pm_unwrap_id_wrapper(cur.type, declarations)
        inner = dom
        p = 0
        while isinstance(inner, W_ForAll):
            inner = _pm_unwrap_id_wrapper(inner.body, declarations)
            p += 1
        if isinstance(inner, W_Sort):
            sc = _pm_level_sort_class(inner.level)
            binder_arity[k] = p
            binder_sort[k] = sc
            if sc == _PM_SORT_LEVEL:
                binder_lvl[k] = inner.level
                lvl_dirty = True
            cls = _PM_SORT_NON_PROP
            lvl = None
        else:
            binder_arity[k] = -1
            binder_sort[k] = _PM_SORT_UNKNOWN
            head = inner
            nargs = 0
            while isinstance(head, W_App):
                head = head.fn
                nargs += 1
            if isinstance(head, W_BVar):
                bid = head.id
                if bid >= p:
                    j = k - 1 - (bid - p)
                    if 0 <= j < k and binder_arity[j] == nargs:
                        cls = binder_sort[j]
                        lvl = binder_lvl[j]
                    else:
                        ok = False
                        break
                else:
                    ok = False
                    break
            elif isinstance(head, W_Const):
                hd = find_decl(declarations, head.name)
                if hd is None:
                    ok = False
                    break
                m, rlvl = _pm_decl_ret_sort(hd)
                if m < 0 or nargs != m:
                    ok = False
                    break
                assert rlvl is not None
                cls = _pm_level_sort_class(rlvl)
                lvl = None
                if cls == _PM_SORT_LEVEL:
                    if len(head.levels) != len(hd.levels):
                        ok = False
                        break
                    slvl = rlvl.subst_levels_lists(hd.levels, head.levels)
                    cls = _pm_level_sort_class(slvl)
                    if cls == _PM_SORT_LEVEL:
                        lvl = slvl
            else:
                ok = False
                break
        if cls == _PM_SORT_UNKNOWN:
            ok = False
            break
        if cls == _PM_SORT_PROP:
            mask |= (1 << k)
        elif cls == _PM_SORT_LEVEL:
            assert lvl is not None
            if cond_bits is None:
                cond_bits = []
                cond_pidxs = []
                cond_lvls = []
            pidx = -1
            if isinstance(lvl, W_LevelParam):
                dlevels = decl.levels
                pi = 0
                nl = len(dlevels)
                while pi < nl:
                    if dlevels[pi].syntactic_eq(lvl.name):
                        pidx = pi
                        break
                    pi += 1
            cond_bits.append(k)
            cond_pidxs.append(pidx)
            cond_lvls.append(W_LEVEL_ZERO if pidx >= 0 else lvl)
        cur = cur.body
        k += 1
    if lvl_dirty:
        ci = 0
        while ci < k:
            binder_lvl[ci] = None
            ci += 1
    if not ok:
        decl._prop_mask = -1
        return -1
    if k < 62:
        tail = _pm_unwrap_id_wrapper(cur, declarations)
        if not _pm_tail_has_no_prop_args(tail, declarations, 3):
            decl._prop_mask = -1
            return -1
    base = _PROP_MASK_DONE | mask
    if cond_bits is None:
        decl._prop_mask = base
        return base
    idx = _PROP_MASK_PLANS.add(
        _PropMaskPlan(base, cond_bits, cond_pidxs, cond_lvls),
    )
    dm = -(idx + 2)
    decl._prop_mask = dm
    return dm


# ---- Bound-variable occurrence & bitmask helpers ---------------------------

def _expr_has_bvar_lt(e, k, depth):
    """Whether ``e`` contains a bound variable referring to indices
    ``[depth, depth + k)`` (used to test whether a structure field type
    depends on earlier fields)."""
    if k <= 0 or e.loose_bvar_range() <= depth:
        return False
    if depth > 256:
        return True
    if isinstance(e, W_BVar):
        return depth <= e.id < depth + k
    if isinstance(e, W_App):
        return (
            _expr_has_bvar_lt(e.fn, k, depth)
            or _expr_has_bvar_lt(e.arg, k, depth)
        )
    if isinstance(e, W_FunBase):
        return (
            _expr_has_bvar_lt(e.type, k, depth)
            or _expr_has_bvar_lt(e.body, k, depth + 1)
        )
    if isinstance(e, W_Let):
        return (
            _expr_has_bvar_lt(e.type, k, depth)
            or _expr_has_bvar_lt(e.value, k, depth)
            or _expr_has_bvar_lt(e.body, k, depth + 1)
        )
    if isinstance(e, W_Proj):
        return _expr_has_bvar_lt(e.struct_expr, k, depth)
    return False


def _mask_key_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _mask_key_hash(k):
    return k[0].hash() ^ (k[1] * 1000003)


class _MaskMemo(object):
    """Intrusive `W_Expr._cache` memo for `_expr_bvar_mask`: avoids Python
    dict / `(e, depth)` tuple / GC identity-hash shadow allocations on the
    99.9% single-depth path, falling back to a dict only on multi-depth
    DAG collisions, COW-parallel mode, or cache-generation exhaustion."""

    _attrs_ = ['base_gen', 'gens', 'vals', 'overflow']

    def __init__(self):
        g0 = 0 if _COW_FLAG.enabled else _next_cache_gen()
        self.base_gen = g0
        self.gens = [g0]
        self.vals = []
        self.overflow = None

    def gen_for_depth(self, depth):
        gens = self.gens
        while depth >= len(gens):
            gens.append(0)
        g = gens[depth]
        if g == 0:
            g = _next_cache_gen()
            gens[depth] = g
        return g


def _expr_bvar_mask(e, limit, depth, seen):
    """Bitmask of bound-variable indices ``b`` in ``[0, limit)`` occurring
    free in ``e`` at binder depth ``depth``. Memoized intrusively on
    `W_Expr._cache` via ``seen`` so shared DAGs run in O(nodes) with zero
    GC shadow allocations."""
    if limit <= 0 or e.loose_bvar_range() <= depth:
        return 0
    if limit > 62 or depth > 128:
        return -1
    if isinstance(e, W_BVar):
        b = e.id - depth
        if 0 <= b < limit:
            return 1 << b
        return 0
    dgen = seen.gen_for_depth(depth) if seen.base_gen > 0 else -1
    if dgen > 0:
        c = e._cache
        cg = c >> 32
        if cg == dgen:
            return seen.vals[c & 0xFFFFFFFF]
        if cg >= seen.base_gen and seen.overflow is not None:
            cached = seen.overflow.get((e, depth), -2)
            if cached != -2:
                return cached
    elif seen.overflow is not None:
        cached = seen.overflow.get((e, depth), -2)
        if cached != -2:
            return cached
    total = len(seen.vals) + (len(seen.overflow) if seen.overflow is not None else 0)
    if total >= 4096:
        return -1
    if isinstance(e, W_App):
        m1 = _expr_bvar_mask(e.fn, limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _expr_bvar_mask(e.arg, limit, depth, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif isinstance(e, W_FunBase):
        m1 = _expr_bvar_mask(e.type, limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _expr_bvar_mask(e.body, limit, depth + 1, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif isinstance(e, W_Let):
        m1 = _expr_bvar_mask(e.type, limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _expr_bvar_mask(e.value, limit, depth, seen)
            if m2 < 0:
                res = -1
            else:
                m3 = _expr_bvar_mask(e.body, limit, depth + 1, seen)
                res = -1 if m3 < 0 else (m1 | m2 | m3)
    elif isinstance(e, W_Proj):
        res = _expr_bvar_mask(e.struct_expr, limit, depth, seen)
    else:
        res = 0
    if dgen > 0:
        cg = e._cache >> 32
        if cg < seen.base_gen:
            idx = len(seen.vals)
            seen.vals.append(res)
            e._cache = (dgen << 32) | idx
        elif cg != dgen:
            ov = seen.overflow
            if ov is None:
                ov = seen.overflow = r_dict(_mask_key_eq, _mask_key_hash)
            ov[(e, depth)] = res
    else:
        ov = seen.overflow
        if ov is None:
            ov = seen.overflow = r_dict(_mask_key_eq, _mask_key_hash)
        ov[(e, depth)] = res
    return res


# ---- Simple projection / argument-picker encoding --------------------------

def simple_proj(wk):
    """Cached encoding for simple argument-picker (`λ... => BVar(b)`) or
    projection-wrapper (`λ... => Proj(S, fidx, BVar(b))`) definitions.
    Returns ``-1`` otherwise."""
    v = wk._simple_proj
    if v != -2:
        return v
    return _init_simple_proj(wk)


@dont_inline
def _init_simple_proj(wk):
    target = wk.get_delta_reduce_target()
    if target is None:
        wk._simple_proj = -1
        return -1
    m = 0
    cur = target
    while isinstance(cur, W_Lambda):
        cur = cur.body
        m += 1
    if 0 < m < 1024:
        if isinstance(cur, W_BVar):
            bid = cur.id
            if 0 <= bid < m:
                v = (m << 10) | bid
                wk._simple_proj = v
                return v
        elif isinstance(cur, W_Proj):
            inner = cur.struct_expr
            fidx = cur.field_index
            if isinstance(inner, W_BVar) and 0 <= fidx < 1024:
                bid = inner.id
                if 0 <= bid < m:
                    v = (1 << 30) | (fidx << 20) | (m << 10) | bid
                    wk._simple_proj = v
                    wk._simple_proj_name = cur.struct_name
                    return v
    wk._simple_proj = -1
    return -1


# ---- Lazy constructor-body & projection-chain analysis ---------------------

class _ProjFieldRule(object):
    """Static projection-chain shortcut for a `DirectCB` field
    `cb.args[num_params + fidx]` whose beta/delta expansion on `req_extra`
    applied arguments reduces directly to a pure chain of kernel projections
    `Proj(S_r, i_r, ... Proj(S_1, i_1, target) ...)` (stored innermost-first)
    applied to the remaining trailing arguments starting at `tail_start`."""

    _attrs_ = [
        'req_extra', 'target_bvar', 'target_extra', 'tail_start',
        'struct_names', 'field_indices',
    ]
    _immutable_fields_ = [
        'req_extra', 'target_bvar', 'target_extra', 'tail_start',
        'struct_names', 'field_indices',
    ]

    def __init__(self, req_extra, target_bvar, target_extra, tail_start,
                 struct_names, field_indices):
        self.req_extra = req_extra
        self.target_bvar = target_bvar
        self.target_extra = target_extra
        self.tail_start = tail_start
        self.struct_names = struct_names
        self.field_indices = field_indices


_NO_PROJ_RULE = _ProjFieldRule(-1, -1, -1, 0, [], [])


def _match_proj_wrapper(decl):
    """If ``decl`` is a transparent `W_Definition` of the form
    `λ x_0 ... x_{m-1} => Proj(S, idx, BVar(b))` (with `0 <= b < m`),
    return `(m, b, S, idx)`; otherwise return `(-1, -1, None, -1)`."""
    wk = decl.w_kind
    if not isinstance(wk, W_Definition):
        return -1, -1, None, -1
    sp = simple_proj(wk)
    if sp >= 0 and (sp & (1 << 30)) != 0:
        return (sp >> 10) & 0x3FF, sp & 0x3FF, wk._simple_proj_name, (sp >> 20) & 0x3FF
    return -1, -1, None, -1


def _peel_proj_chain(expr, declarations, allow_eta_short, max_depth):
    """Walk ``expr`` outside-in peeling `W_Proj` nodes and saturated (or
    `DFunLike.coe`-style) projection-wrapper applications.

    Returns `(end_expr, eta_short, names_innermost, indices_innermost)` where
    `names_innermost` / `indices_innermost` are empty on failure."""
    names_rev = []
    indices_rev = []
    cur = expr
    eta_short = False
    steps = 0
    while steps < 16:
        steps += 1
        if isinstance(cur, W_Proj):
            names_rev.append(cur.struct_name)
            indices_rev.append(cur.field_index)
            cur = cur.struct_expr
            continue
        if isinstance(cur, W_App):
            rev_args = []
            node = cur
            while isinstance(node, W_App):
                rev_args.append(node.arg)
                node = node.fn
            if not isinstance(node, W_Const):
                break
            g_decl = find_decl(declarations, node.name)
            if g_decl is None or len(node.levels) != len(g_decl.levels):
                break
            mg, bg, sname, fidx = _match_proj_wrapper(g_decl)
            if mg < 0 or sname is None:
                break
            na = len(rev_args)
            if na == mg:
                names_rev.append(sname)
                indices_rev.append(fidx)
                cur = rev_args[bg]
                continue
            if na == mg + 1 and max_depth > 0:
                # e.g. `DFunLike.coe α β (LinearMap.instFunLike ...) x`
                inst_ast = rev_args[1 + bg]
                in_node = inst_ast
                in_na = 0
                while isinstance(in_node, W_App):
                    in_node = in_node.fn
                    in_na += 1
                if not isinstance(in_node, W_Const):
                    break
                h_decl = find_decl(declarations, in_node.name)
                if h_decl is None or len(in_node.levels) != len(h_decl.levels):
                    break
                h_wk = h_decl.w_kind
                if not isinstance(h_wk, W_Definition):
                    break
                h_cb = h_wk._ctor_body
                if h_cb is None:
                    h_cb = init_ctor_body(h_wk, declarations)
                if (h_cb.m < 0
                        or h_cb.delegate_const is not None
                        or h_cb.let_vals is not None
                        or in_na < h_cb.m):
                    break
                sub = h_cb.proj_field_rule(fidx, declarations, max_depth - 1)
                if (sub is None
                        or sub.req_extra != 1
                        or sub.target_extra != 0
                        or sub.tail_start != 1):
                    break
                j = len(sub.struct_names) - 1
                while j >= 0:
                    names_rev.append(sub.struct_names[j])
                    indices_rev.append(sub.field_indices[j])
                    j -= 1
                cur = rev_args[0]
                continue
            if (allow_eta_short
                    and len(names_rev) == 0
                    and na == mg - 1
                    and bg == 0):
                # e.g. `ContinuousMap.instFunLike.field[0] = ContinuousMap.toFun α β tα tβ`
                names_rev.append(sname)
                indices_rev.append(fidx)
                eta_short = True
                break
        break
    n = len(names_rev)
    if n == 0:
        return cur, False, [], []
    names = [names_rev[n - 1 - i] for i in range(n)]
    indices = [indices_rev[n - 1 - i] for i in range(n)]
    return cur, eta_short, names, indices


class _PeelResult(object):
    """Cached static result of peeling a projection chain `(f0, f1, ...)` on a
    `_CtorBody` (direct or delegating)."""

    _attrs_ = ['raw_field', 'cur_nlets', 'popped', 'bvar_id', 'arg_idx', 'inner_mask']
    _immutable_fields_ = [
        'raw_field', 'cur_nlets', 'popped', 'bvar_id', 'arg_idx', 'inner_mask',
    ]

    def __init__(self, raw_field, cur_nlets, popped, bvar_id, arg_idx, inner_mask):
        self.raw_field = raw_field
        self.cur_nlets = cur_nlets
        self.popped = popped
        self.bvar_id = bvar_id
        self.arg_idx = arg_idx
        self.inner_mask = inner_mask


_NO_PEEL = _PeelResult(None, 0, 0, -1, -1, -2)


@always_inline
def pack_proj_chain_key(fidxs, pbase, ptop):
    """Pack up to 4 innermost projection indices `fidxs[ptop-1 .. ptop-d]` into
    a positive 28-bit integer key whose low 3 bits hold ``d`` (1..4), or 0."""
    d = ptop - pbase
    if d <= 0:
        return 0
    if d > 4:
        d = 4
    key = d
    shift = 3
    i = 0
    while i < d:
        f = fidxs[ptop - 1 - i]
        if f < 0 or f >= 64:
            if i == 0:
                return 0
            return (key & ~7) | i
        key |= f << shift
        shift += 6
        i += 1
    return key


def _app_nth_from_right(expr, steps):
    cur_app = expr
    while steps > 0:
        assert isinstance(cur_app, W_App)
        cur_app = cur_app.fn
        steps -= 1
    assert isinstance(cur_app, W_App)
    return cur_app.arg


def _expand_let_mask(em, cur_nlets, let_masks):
    rm = em >> cur_nlets
    b = 0
    while b < cur_nlets:
        if (em & (1 << b)) != 0:
            pm = let_masks[cur_nlets - 1 - b]
            if pm < 0:
                return -1
            rm |= pm
        b += 1
    return rm


class _CtorBody(object):
    """Pre-stripped constructor body for a `W_Definition` of the form
    `λ... => let... => Ctor p_0 ... p_{np-1} f_0 ...` (direct:
    ``delegate_const is None``) or a saturated wrapper
    `λ... => let... => Inner a_0 ... a_{k-1}` whose target ``Inner`` itself
    has a valid `_CtorBody` (delegating: ``delegate_const is not None``)."""

    _attrs_ = [
        'm', 'num_params', 'let_vals', 'args', 'uses_lets',
        'delegate_const', 'delegate_decl', 'field_masks', 'proj_rules',
        'peel_cache',
    ]
    _immutable_fields_ = [
        'm', 'num_params', 'let_vals', 'args', 'uses_lets',
        'delegate_const', 'delegate_decl',
    ]

    def __init__(self, m, num_params, let_vals, args, uses_lets,
                 delegate_const=None, delegate_decl=None):
        self.m = m
        self.num_params = num_params
        self.let_vals = let_vals
        self.args = args
        self.uses_lets = uses_lets
        self.delegate_const = delegate_const
        self.delegate_decl = delegate_decl
        self.field_masks = None
        self.proj_rules = None
        self.peel_cache = None

    def _inner_cb(self):
        inner_decl = self.delegate_decl
        assert inner_decl is not None
        inner_kind = inner_decl.w_kind
        assert isinstance(inner_kind, W_Definition)
        inner_cb = inner_kind._ctor_body
        assert inner_cb is not None
        return inner_cb

    def proj_field_rule(self, fidx, declarations, max_depth=4):
        """Return a `_ProjFieldRule` if this direct `_CtorBody`'s field
        ``fidx`` statically collapses to a pure projection chain, else None."""
        if fidx < 0 or self.delegate_const is not None or self.let_vals is not None:
            return None
        pr = self.proj_rules
        if pr is not None and fidx < len(pr):
            r = pr[fidx]
            if r is not None:
                return r if r.req_extra >= 0 else None
        if pr is None:
            pr = [None] * (fidx + 1)
            self.proj_rules = pr
        elif fidx >= len(pr):
            pr.extend([None] * (fidx + 1 - len(pr)))
        # Install negative sentinel before recursing so cycles terminate.
        pr[fidx] = _NO_PROJ_RULE
        rule = self._compute_proj_field_rule(fidx, declarations, max_depth)
        if rule is not None:
            pr[fidx] = rule
        return rule

    @dont_inline
    def _compute_proj_field_rule(self, fidx, declarations, max_depth):
        idx = self.num_params + fidx
        if idx >= len(self.args):
            return None
        raw = self.args[idx]
        k = 0
        cur = raw
        while isinstance(cur, W_Lambda):
            cur = cur.body
            k += 1
        # Case 1: direct projection chain (k == 0 or k == 1).
        if k <= 1:
            end, eta_short, names, indices = _peel_proj_chain(
                cur, declarations, k == 0, max_depth,
            )
            if len(names) > 0:
                if eta_short:
                    return _ProjFieldRule(1, -1, 0, 1, names, indices)
                if isinstance(end, W_BVar):
                    bid = end.id
                    if k == 0 and 0 <= bid < self.m:
                        return _ProjFieldRule(0, bid, -1, 0, names, indices)
                    if k == 1 and bid == 0:
                        return _ProjFieldRule(1, -1, 0, 1, names, indices)
        # Case 2: k >= 1 lambdas whose trailing arguments pass through to a
        # projection chain on a constructor-wrapper BVar (e.g. `instHAdd`,
        # `instHMul`, `instHSub`, `instHPow`) or on the first lambda arg.
        if k >= 1:
            base_expr = cur
            stripped = 0
            while stripped < k and isinstance(base_expr, W_App):
                arg = base_expr.arg
                if not isinstance(arg, W_BVar) or arg.id != stripped:
                    break
                base_expr = base_expr.fn
                stripped += 1
            if stripped == k:
                end, eta_short, names, indices = _peel_proj_chain(
                    base_expr, declarations, False, max_depth,
                )
                if len(names) > 0 and not eta_short and isinstance(end, W_BVar):
                    bid = end.id
                    if k <= bid < k + self.m:
                        return _ProjFieldRule(
                            k, bid - k, -1, 0, names, indices,
                        )
            elif stripped == k - 1 and stripped > 0:
                end, eta_short, names, indices = _peel_proj_chain(
                    base_expr, declarations, False, max_depth,
                )
                if len(names) > 0 and not eta_short and isinstance(end, W_BVar):
                    if end.id == stripped:
                        return _ProjFieldRule(k, -1, 0, 1, names, indices)
        return None

    def field_mask(self, fidx):
        """Bitmask of this definition's ``m`` lambda BVars (``0 .. m-1``,
        shifted past ``len(let_vals)`` if any) needed to compute structure
        field ``fidx``, or ``-1`` if all arguments must be materialized, or
        ``-2`` if ``fidx`` is out of range."""
        if fidx < 0:
            return -2
        fm = self.field_masks
        if fm is not None and fidx < len(fm):
            v = fm[fidx]
            if v != -3:
                return v
        res = self._compute_field_mask(fidx)
        if fm is None:
            fm = [-3] * (fidx + 1)
            self.field_masks = fm
        elif fidx >= len(fm):
            fm.extend([-3] * (fidx + 1 - len(fm)))
        fm[fidx] = res
        return res

    def _resolve_let_bvar(self, expr):
        """If ``expr`` is a `W_BVar` pointing (possibly through `let_vals`) to
        one of this `_CtorBody`'s ``m`` lambda arguments, return its lambda
        BVar index ``0 <= bid < self.m``; otherwise return ``-1``."""
        let_vals = self.let_vals
        cur_nlets = 0 if let_vals is None else len(let_vals)
        cur = expr
        while isinstance(cur, W_BVar):
            bid = cur.id
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
            if 0 <= bid < cur_nlets:
                assert let_vals is not None
                li = cur_nlets - 1 - bid
                cur = let_vals[li]
                cur_nlets = li
                continue
            return -1
        return -1

    def bvar_field(self, fidx):
        """When this `_CtorBody` selects a single lambda argument ``BVar(bid)``
        for structure field ``fidx`` (chaining through any `let_vals` and
        delegating `_CtorBody`s), return ``bid`` (``0 <= bid < self.m``);
        otherwise return ``-1``."""
        if fidx < 0:
            return -1
        if self.delegate_const is None:
            idx = self.num_params + fidx
            if idx >= len(self.args):
                return -1
            return self._resolve_let_bvar(self.args[idx])
        inner_cb = self._inner_cb()
        ibid = inner_cb.bvar_field(fidx)
        if ibid < 0:
            return -1
        return self._resolve_let_bvar(self.args[inner_cb.m - 1 - ibid])

    def _peel_ast_expr(self, expr, cur_nlets, fidxs, pbase, rem, decls, depth=6):
        """Follow ``let_vals`` bindings and pending outer projection indices
        `fidxs[pbase .. rem)` on an AST expression ``expr`` in this
        `_CtorBody`'s scope (with ``cur_nlets`` active lets below ``self.m``
        lambda arguments).

        Returns ``(expr, cur_nlets, popped_extra)`` where ``popped_extra`` is
        the number of additional projection layers consumed beyond the
        innermost one (``0 <= popped_extra <= rem - pbase``)."""
        let_vals = self.let_vals
        popped_extra = 0
        while True:
            while cur_nlets > 0 and isinstance(expr, W_BVar):
                bid = expr.id
                if 0 <= bid < cur_nlets:
                    assert let_vals is not None
                    li = cur_nlets - 1 - bid
                    expr = let_vals[li]
                    cur_nlets = li
                else:
                    break
            if rem <= pbase or not isinstance(expr, W_App):
                break
            node = expr
            n_app = 0
            while isinstance(node, W_App):
                node = node.fn
                n_app += 1
            if not isinstance(node, W_Const):
                break
            c2_decl = find_decl(decls, node.name)
            if c2_decl is None or len(node.levels) != len(c2_decl.levels):
                break
            c2_kind = c2_decl.w_kind
            if isinstance(c2_kind, W_Constructor):
                idx2 = c2_kind.num_params + fidxs[rem - 1]
                if idx2 >= n_app:
                    break
                expr = _app_nth_from_right(expr, n_app - 1 - idx2)
                rem -= 1
                popped_extra += 1
                continue
            if isinstance(c2_kind, W_Definition):
                sp = simple_proj(c2_kind)
                if sp >= 0 and (sp & (1 << 30)) == 0:
                    sm = (sp >> 10) & 0x3FF
                    sb = sp & 0x3FF
                    if n_app == sm:
                        expr = _app_nth_from_right(expr, sb)
                        continue
                cb2 = c2_kind._ctor_body
                if cb2 is None:
                    cb2 = init_ctor_body(c2_kind, decls)
                m2 = cb2.m
                if m2 < 0 or n_app < m2:
                    break
                if depth > 0 and (cb2.delegate_const is None or n_app == m2):
                    bid2, pop2 = cb2.bvar_field_chain(
                        fidxs, pbase, rem, decls, depth - 1,
                    )
                    if bid2 >= 0:
                        expr = _app_nth_from_right(expr, n_app - m2 + bid2)
                        rem -= pop2
                        popped_extra += pop2
                        continue
                if cb2.delegate_const is None and cb2.let_vals is None and n_app > m2:
                    idx2 = cb2.num_params + fidxs[rem - 1]
                    nargs2 = len(cb2.args)
                    if nargs2 <= idx2 < nargs2 + (n_app - m2):
                        arg_idx = m2 + (idx2 - nargs2)
                        expr = _app_nth_from_right(expr, n_app - 1 - arg_idx)
                        rem -= 1
                        popped_extra += 1
                        continue
            break
        return expr, cur_nlets, popped_extra

    def _peel_bvar_id(self, raw_field, cur_nlets):
        if isinstance(raw_field, W_BVar):
            bid = raw_field.id
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
        return -1

    def bvar_field_chain(self, fidxs, pbase, ptop, decls, depth=6):
        """When applying the projection chain `fidxs[pbase .. ptop)` (innermost
        first at `ptop - 1`) to this `_CtorBody` statically selects one of its
        lambda arguments ``BVar(bid)`` (chaining through `let_vals`, delegating
        `_CtorBody`s, and inline nested constructors / `_CtorBody`s), return
        ``(bid, popped)`` with ``1 <= popped <= ptop - pbase``; else ``(-1, 0)``."""
        if ptop <= pbase:
            return -1, 0
        if ptop - pbase == 1:
            bid = self.bvar_field(fidxs[ptop - 1])
            if bid >= 0:
                return bid, 1
            return -1, 0
        if depth <= 0:
            return -1, 0
        let_vals = self.let_vals
        nlets = 0 if let_vals is None else len(let_vals)
        if self.delegate_const is None:
            fidx = fidxs[ptop - 1]
            if fidx < 0:
                return -1, 0
            idx = self.num_params + fidx
            if idx >= len(self.args):
                return -1, 0
            arg = self.args[idx]
            ipop = 1
        else:
            inner_cb = self._inner_cb()
            ibid, ipop = inner_cb.bvar_field_chain(
                fidxs, pbase, ptop, decls, depth - 1,
            )
            if ibid < 0:
                return -1, 0
            arg = self.args[inner_cb.m - 1 - ibid]
        expr, cur_nlets, extra = self._peel_ast_expr(
            arg, nlets, fidxs, pbase, ptop - ipop, decls, depth - 1,
        )
        bid = self._peel_bvar_id(expr, cur_nlets)
        if bid >= 0:
            return bid, ipop + extra
        return -1, 0

    def _expr_mask_at_nlets(self, expr, cur_nlets):
        """Return the bitmask of this `_CtorBody`'s ``m`` lambda arguments
        referenced by ``expr`` at ``cur_nlets`` active let bindings (or ``-1``)."""
        if cur_nlets == 0:
            return _expr_bvar_mask(expr, self.m, 0, _MaskMemo())
        let_masks = self._compute_let_masks()
        if let_masks is None:
            return -1
        em = _expr_bvar_mask(expr, self.m + cur_nlets, 0, _MaskMemo())
        if em < 0:
            return -1
        return _expand_let_mask(em, cur_nlets, let_masks)

    def _delegate_out_mask(self, inner_m, inner_mask, nlets):
        """Project an inner `_CtorBody`'s required-argument bitmask back onto
        this delegating `_CtorBody`'s ``m`` lambda arguments."""
        if inner_m > 62:
            return -1
        out_mask = 0
        uses = self.uses_lets
        let_masks = None
        seen = _MaskMemo()
        seen_lets = None
        bid = 0
        while bid < inner_m:
            if (inner_mask & (1 << bid)) != 0:
                arg_idx = inner_m - 1 - bid
                if nlets > 0:
                    assert uses is not None
                    if uses[arg_idx] != 0:
                        if let_masks is None:
                            let_masks = self._compute_let_masks()
                            if let_masks is None:
                                return -1
                            seen_lets = _MaskMemo()
                        assert seen_lets is not None
                        em = _expr_bvar_mask(
                            self.args[arg_idx], self.m + nlets, 0, seen_lets,
                        )
                        if em < 0:
                            return -1
                        rm = _expand_let_mask(em, nlets, let_masks)
                        if rm < 0:
                            return -1
                        out_mask |= rm
                        bid += 1
                        continue
                bm = _expr_bvar_mask(self.args[arg_idx], self.m, nlets, seen)
                if bm < 0:
                    return -1
                out_mask |= bm
            bid += 1
        return out_mask

    def field_mask_chain(self, fidxs, pbase, ptop, decls, depth=6):
        """Tight bitmask of this `_CtorBody`'s ``m`` lambda arguments needed to
        evaluate the pending projection chain `fidxs[pbase .. ptop)`."""
        if ptop <= pbase:
            return -2
        fidx = fidxs[ptop - 1]
        if ptop - pbase == 1 or depth <= 0:
            return self.field_mask(fidx)
        if fidx < 0:
            return -2
        let_vals = self.let_vals
        nlets = 0 if let_vals is None else len(let_vals)
        if self.delegate_const is None:
            idx = self.num_params + fidx
            if idx >= len(self.args):
                return -2
            expr, cur_nlets, extra = self._peel_ast_expr(
                self.args[idx], nlets, fidxs, pbase, ptop - 1, decls, depth - 1,
            )
            if extra == 0:
                return self.field_mask(fidx)
            return self._expr_mask_at_nlets(expr, cur_nlets)
        inner_cb = self._inner_cb()
        ibid, ipop = inner_cb.bvar_field_chain(
            fidxs, pbase, ptop, decls, depth - 1,
        )
        if ibid >= 0:
            expr, cur_nlets, extra = self._peel_ast_expr(
                self.args[inner_cb.m - 1 - ibid], nlets,
                fidxs, pbase, ptop - ipop, decls, depth - 1,
            )
            return self._expr_mask_at_nlets(expr, cur_nlets)
        inner_mask = inner_cb.field_mask_chain(
            fidxs, pbase, ptop, decls, depth - 1,
        )
        if inner_mask < 0:
            return inner_mask
        return self._delegate_out_mask(inner_cb.m, inner_mask, nlets)

    @dont_inline
    def get_peel_result(self, ckey, fidxs, pbase, ptop, decls):
        """Return the cached `_PeelResult` for packed chain ``ckey`` on this
        `_CtorBody` (computing and caching it on first sight)."""
        pc = self.peel_cache
        if pc is not None:
            res = pc.get(ckey, None)
            if res is not None:
                return res
        else:
            pc = {}
            self.peel_cache = pc
        res = self._compute_peel_result(fidxs, pbase, ptop, decls)
        pc[ckey] = res
        return res

    def _compute_peel_result(self, fidxs, pbase, ptop, decls):
        let_vals = self.let_vals
        nlets = 0 if let_vals is None else len(let_vals)
        if self.delegate_const is None:
            fidx = fidxs[ptop - 1]
            idx = self.num_params + fidx
            if fidx < 0 or idx >= len(self.args):
                return _NO_PEEL
            raw_field, cur_nlets, extra = self._peel_ast_expr(
                self.args[idx], nlets, fidxs, pbase, ptop - 1, decls,
            )
            bvar_id = self._peel_bvar_id(raw_field, cur_nlets)
            return _PeelResult(raw_field, cur_nlets, 1 + extra, bvar_id, idx, -2)
        inner_cb = self._inner_cb()
        inner_m = inner_cb.m
        ibid, ipop = inner_cb.bvar_field_chain(fidxs, pbase, ptop, decls)
        if ibid >= 0:
            arg_idx = inner_m - 1 - ibid
            raw_field, cur_nlets, extra = self._peel_ast_expr(
                self.args[arg_idx], nlets, fidxs, pbase, ptop - ipop, decls,
            )
            bvar_id = self._peel_bvar_id(raw_field, cur_nlets)
            return _PeelResult(raw_field, cur_nlets, ipop + extra, bvar_id, arg_idx, -2)
        inner_mask = inner_cb.field_mask_chain(fidxs, pbase, ptop, decls)
        if inner_mask < 0:
            return _NO_PEEL
        if inner_m <= 62:
            if inner_mask == ((1 << inner_m) - 1):
                return _NO_PEEL
            used_cnt = 0
            tmp_m = inner_mask
            while tmp_m != 0:
                tmp_m &= tmp_m - 1
                used_cnt += 1
            if used_cnt > 8 and used_cnt * 2 > inner_m:
                return _NO_PEEL
        return _PeelResult(None, 0, 0, -1, -1, inner_mask)

    def _compute_let_masks(self):
        """For each `let_vals[li]`, return the transitive bitmask of this
        `_CtorBody`'s ``m`` lambda arguments it depends on (or ``-1``)."""
        let_vals = self.let_vals
        assert let_vals is not None
        nlets = len(let_vals)
        m = self.m
        if m + nlets > 62:
            return None
        let_masks = [0] * nlets
        li = 0
        while li < nlets:
            lm = _expr_bvar_mask(let_vals[li], m + li, 0, _MaskMemo())
            if lm < 0:
                let_masks[li] = -1
            else:
                let_masks[li] = _expand_let_mask(lm, li, let_masks)
            li += 1
        return let_masks

    def _compute_field_mask(self, fidx):
        let_vals = self.let_vals
        nlets = 0 if let_vals is None else len(let_vals)
        if self.delegate_const is None:
            idx = self.num_params + fidx
            if idx >= len(self.args):
                return -2
            if nlets == 0:
                return _expr_bvar_mask(self.args[idx], self.m, 0, _MaskMemo())
            uses = self.uses_lets
            assert uses is not None
            if uses[idx] == 0:
                return _expr_bvar_mask(self.args[idx], self.m, nlets, _MaskMemo())
            return self._expr_mask_at_nlets(self.args[idx], nlets)
        inner_cb = self._inner_cb()
        inner_mask = inner_cb.field_mask(fidx)
        if inner_mask < 0:
            return inner_mask
        return self._delegate_out_mask(inner_cb.m, inner_mask, nlets)


def _expand_let_deps(bm, nlets, let_deps):
    d = 0
    b = 0
    while b < nlets:
        if (bm & (1 << b)) != 0:
            prev = nlets - 1 - b
            d |= (1 << prev) | let_deps[prev]
        b += 1
    return d


def _compute_uses_lets_masks(let_vals, args):
    """Precompute for each `args[i]` an 8-bit bitmask of which `let_vals[li]`
    (bit ``li``) it transitively depends on."""
    nlets = len(let_vals)
    # Transitive let-dependency mask of each let_vals[li] (bits 0..li-1).
    let_deps = [0] * nlets
    li = 1
    while li < nlets:
        lm = _expr_bvar_mask(let_vals[li], li, 0, _MaskMemo())
        if lm < 0:
            let_deps[li] = (1 << li) - 1
        else:
            let_deps[li] = _expand_let_deps(lm, li, let_deps)
        li += 1
    seen = _MaskMemo()
    out = []
    i = 0
    nargs = len(args)
    while i < nargs:
        bm = _expr_bvar_mask(args[i], nlets, 0, seen)
        if bm < 0:
            out.append((1 << nlets) - 1)
        elif bm == 0:
            out.append(0)
        else:
            out.append(_expand_let_deps(bm, nlets, let_deps))
        i += 1
    return out


_NO_CTOR_BODY = _CtorBody(-1, 0, None, [], None)


def _reverse_args(rev_args):
    n = len(rev_args)
    return [rev_args[n - 1 - i] for i in range(n)]


@dont_inline
def init_ctor_body(wk, declarations, max_depth=6):
    """Inspect `wk.value` once and cache a `_CtorBody` when it peels via
    leading lambdas (and up to 8 leading lets) to a constructor application
    or to a saturated application of another `_CtorBody` definition."""
    target = wk.get_delta_reduce_target()
    if target is None:
        wk._ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    cur = target
    m = 0
    while isinstance(cur, W_Lambda):
        cur = cur.body
        m += 1
    let_vals = None
    while isinstance(cur, W_Let):
        if let_vals is None:
            let_vals = []
        elif len(let_vals) >= 8:
            wk._ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        let_vals.append(cur.value)
        cur = cur.body
    if not isinstance(cur, W_App):
        wk._ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    rev_args = []
    node = cur
    while isinstance(node, W_App):
        rev_args.append(node.arg)
        node = node.fn
    if not isinstance(node, W_Const):
        wk._ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_decl = find_decl(declarations, node.name)
    if target_decl is None or len(node.levels) != len(target_decl.levels):
        wk._ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_kind = target_decl.w_kind
    if isinstance(target_kind, W_Constructor):
        args = _reverse_args(rev_args)
        uses_lets = (
            _compute_uses_lets_masks(let_vals, args)
            if let_vals is not None
            else None
        )
        cb = _CtorBody(m, target_kind.num_params, let_vals, args, uses_lets)
        wk._ctor_body = cb
        return cb
    if max_depth > 0 and isinstance(target_kind, W_Definition):
        # Install negative sentinel before recursing so self/mutual cycles
        # terminate immediately.
        wk._ctor_body = _NO_CTOR_BODY
        inner_cb = target_kind._ctor_body
        if inner_cb is None:
            inner_cb = init_ctor_body(target_kind, declarations, max_depth - 1)
        if inner_cb.m >= 0 and len(rev_args) == inner_cb.m:
            args = _reverse_args(rev_args)
            uses_lets = (
                _compute_uses_lets_masks(let_vals, args)
                if let_vals is not None
                else None
            )
            cb = _CtorBody(m, 0, let_vals, args, uses_lets, node, target_decl)
            wk._ctor_body = cb
            return cb
    wk._ctor_body = _NO_CTOR_BODY
    return _NO_CTOR_BODY


# ---- Fused casesOn / recOn / match_1 analysis ------------------------------

class _CasesBody(object):
    """Pre-analysed recursor-wrapper body for a `W_Definition` (such as
    `Foo.casesOn`, non-recursive `Foo.recOn`, or a single-scrutinee `match_1`
    wrapper) whose value peels via ``m`` leading lambdas to a fully-applied
    recursor `Rec ... major` (or another `_CasesBody`) with `major = BVar(major_bvar)`
    and minor premises passing `BVar(minor_bvars[r])` directly or via a
    casesOn lambda wrapper discarding induction hypotheses."""

    _attrs_ = ['m', 'major_bvar', 'rec_decl', 'minor_bvars']
    _immutable_fields_ = ['m', 'major_bvar', 'rec_decl', 'minor_bvars']

    def __init__(self, m, major_bvar, rec_decl, minor_bvars):
        self.m = m
        self.major_bvar = major_bvar
        self.rec_decl = rec_decl
        self.minor_bvars = minor_bvars


_NO_CASES_BODY = _CasesBody(-1, 0, None, None)


@dont_inline
def init_cases_body(wk, declarations, max_depth=2):
    """Inspect `wk.value` once and cache a `_CasesBody` when it peels via
    leading lambdas to a fully-applied `W_Recursor` (or another `_CasesBody`
    definition) whose major premise is a lambda `BVar` and at least one
    constructor minor premise maps cleanly to a lambda `BVar` without using
    induction hypotheses."""
    target = wk.get_delta_reduce_target()
    if target is None:
        wk._cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    cur = target
    m = 0
    while isinstance(cur, W_Lambda):
        cur = cur.body
        m += 1
    if m < 2 or not isinstance(cur, W_App):
        wk._cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    rev_args = []
    node = cur
    while isinstance(node, W_App):
        rev_args.append(node.arg)
        node = node.fn
    if not isinstance(node, W_Const):
        wk._cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_decl = find_decl(declarations, node.name)
    if target_decl is None or len(node.levels) != len(target_decl.levels):
        wk._cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_kind = target_decl.w_kind
    n_app = len(rev_args)
    if isinstance(target_kind, W_Recursor):
        skip = (
            target_kind.num_params
            + target_kind.num_motives
            + target_kind.num_minors
            + target_kind.num_indices
        )
        if n_app != skip + 1 or target_kind.num_minors <= 0:
            wk._cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_arg = rev_args[0]
        if not isinstance(major_arg, W_BVar):
            wk._cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_bvar = major_arg.id
        if major_bvar < 0 or major_bvar >= m:
            wk._cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        minor_bvars = [-1] * target_kind.num_minors
        any_ok = False
        for rule in target_kind.rules:
            sminor = simple_minor(
                rule,
                target_decl,
                target_kind.num_params,
                target_kind.num_motives,
                target_kind.num_minors,
                target_kind.num_indices,
            )
            if sminor < 0 or sminor >= target_kind.num_minors:
                continue
            pos = target_kind.num_params + target_kind.num_motives + sminor
            marg = rev_args[n_app - 1 - pos]
            nf = rule.num_fields
            nr = 0 if rule._rec_fields is None else len(rule._rec_fields)
            if nr == 0 and isinstance(marg, W_BVar):
                bid = marg.id
                if 0 <= bid < m:
                    minor_bvars[sminor] = bid
                    any_ok = True
                continue
            k = 0
            wcur = marg
            while isinstance(wcur, W_Lambda):
                wcur = wcur.body
                k += 1
            if k == 0 or k != nf + nr:
                continue
            wrev = []
            wnode = wcur
            while isinstance(wnode, W_App):
                wrev.append(wnode.arg)
                wnode = wnode.fn
            if len(wrev) != nf or not isinstance(wnode, W_BVar):
                continue
            hbid = wnode.id
            if hbid < k or hbid >= k + m:
                continue
            ok = True
            i = 0
            while i < nf:
                fa = wrev[nf - 1 - i]
                if not isinstance(fa, W_BVar) or fa.id != k - 1 - i:
                    ok = False
                    break
                i += 1
            if ok:
                minor_bvars[sminor] = hbid - k
                any_ok = True
        if any_ok:
            cb = _CasesBody(m, major_bvar, target_decl, minor_bvars)
            wk._cases_body = cb
            return cb
        wk._cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    if max_depth > 0 and isinstance(target_kind, W_Definition):
        wk._cases_body = _NO_CASES_BODY
        inner = target_kind._cases_body
        if inner is None:
            inner = init_cases_body(target_kind, declarations, max_depth - 1)
        if inner.m >= 0 and n_app == inner.m:
            major_arg = rev_args[inner.major_bvar]
            if isinstance(major_arg, W_BVar):
                outer_major = major_arg.id
                if 0 <= outer_major < m:
                    in_minors = inner.minor_bvars
                    assert in_minors is not None
                    nmin = len(in_minors)
                    out_minors = [-1] * nmin
                    any_ok = False
                    r = 0
                    while r < nmin:
                        imb = in_minors[r]
                        if imb >= 0:
                            ma = rev_args[imb]
                            if isinstance(ma, W_BVar):
                                ob = ma.id
                                if 0 <= ob < m:
                                    out_minors[r] = ob
                                    any_ok = True
                        r += 1
                    if any_ok:
                        cb = _CasesBody(m, outer_major, inner.rec_decl, out_minors)
                        wk._cases_body = cb
                        return cb
    wk._cases_body = _NO_CASES_BODY
    return _NO_CASES_BODY


# ---- Structure projection field-type cache ---------------------------------

@dont_inline
def init_proj_cache(ind, struct_decl, ctor_decl):
    """Cache the sole constructor, pre-stripped field domain types, and
    result sort (after peeling ``num_params`` syntactic binders) on ``ind``
    for fast projection type inference."""
    ind._proj_ctor = ctor_decl
    np = ind.num_params
    rsort = None
    if ind.num_indices == 0:
        rcur = struct_decl.type
        k = 0
        while k < np:
            if not isinstance(rcur, W_ForAll):
                rcur = None
                break
            rcur = rcur.body
            k += 1
        if isinstance(rcur, W_Sort):
            rsort = rcur
    ind._proj_result_sort = rsort
    cur = ctor_decl.type
    ok = True
    k = 0
    while k < np:
        if not isinstance(cur, W_ForAll):
            ok = False
            break
        cur = cur.body
        k += 1
    fields = []
    uses = []
    if ok:
        fi = 0
        while isinstance(cur, W_ForAll):
            ft = cur.type
            fields.append(ft)
            uses.append(_expr_has_bvar_lt(ft, fi, 0))
            cur = cur.body
            fi += 1
    ind._proj_fields = fields
    ind._proj_field_uses_earlier = uses
