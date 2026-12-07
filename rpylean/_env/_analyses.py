"""
Static AST analyses used by `rpylean._kernel`:
- Prop-argument bitmasks (`init_prop_mask`, `_PROP_MASK_DONE`, `_PROP_MASK_PLANS`)
- Recursor rule simple-minor detection (`simple_minor`)
- Fast projection/argument-picker definition encoding (`simple_proj`)
- Fused cases/recursor wrapper analysis (`init_cases_body`, `_CasesBody`)
- Lazy constructor-body projection/mask/peel analysis (`init_ctor_body`, `_CtorBody`)
- Structure projection field-type cache (`init_proj_cache`)
- Intrusive bound-variable bitmask helper (`_expr_bvar_mask`)
"""

from rpython.rlib.objectmodel import always_inline, dont_inline, r_dict

from rpylean._env._lookup import find_decl
from rpylean._rlib.rraw import s32 as _s32
from rpylean.objects import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LBR_SHIFT,
    DAG_LET,
    DAG_PROJ,
    DAG_SHARED_BIT,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    ForAll,
    FunBase,
    LEVEL_ZERO,
    Lambda,
    Let,
    LevelParam,
    LevelZero,
    Proj,
    Recursor,
    Sort,
    _COW_FLAG,
    _next_cache_gen,
    expr_has_bvar_lt,
)


# ---- Recursor rule simple-minor analysis -----------------------------------

def simple_minor(rule, rec_decl, num_params, num_motives, num_minors, num_indices, dag=None):
    """Cached 0-based minor index for standard recursor rules, or -1."""
    m = rule._simple_minor
    if m != -2:
        return m
    if rule.rhs is not None:
        m = _compute_simple_minor(
            rule, rec_decl, num_params, num_motives, num_minors, num_indices,
        )
    elif rule.rhs_id >= 0 and dag is not None:
        m = _compute_simple_minor_dag(
            rule, rec_decl, num_params, num_motives, num_minors, num_indices, dag,
        )
    else:
        m = -1
    rule._simple_minor = m
    return m


@dont_inline
def _compute_simple_minor_dag(
    rule, rec_decl, num_params, num_motives, num_minors, num_indices, dag,
):
    nodes = dag.nodes
    nf = rule.num_fields
    total = num_params + num_motives + num_minors
    expected = total + nf
    cur = rule.rhs_id
    k = 0
    while k < expected:
        if (_s32(nodes[cur * 3]) & DAG_TAG_MASK) != DAG_LAM:
            return -1
        cur = _s32(nodes[cur * 3 + 2])
        k += 1
    rev_args = []
    while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_APP:
        rev_args.append(_s32(nodes[cur * 3 + 2]))
        cur = _s32(nodes[cur * 3 + 1])
    if (_s32(nodes[cur * 3]) & DAG_TAG_MASK) != DAG_BVAR:
        return -1
    minor_bvar = _s32(nodes[cur * 3 + 1])
    if minor_bvar < nf or minor_bvar >= nf + num_minors:
        return -1
    n_app = len(rev_args)
    if n_app < nf:
        return -1
    k = 0
    while k < nf:
        arg = rev_args[n_app - 1 - k]
        if ((_s32(nodes[arg * 3]) & DAG_TAG_MASK) != DAG_BVAR
                or _s32(nodes[arg * 3 + 1]) != nf - 1 - k):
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
        if (_s32(nodes[rarg * 3]) & DAG_TAG_MASK) != DAG_APP:
            return -1
        rfield = _s32(nodes[rarg * 3 + 2])
        if (_s32(nodes[rfield * 3]) & DAG_TAG_MASK) != DAG_BVAR:
            return -1
        fbvar = _s32(nodes[rfield * 3 + 1])
        if fbvar < 0 or fbvar >= nf:
            return -1
        rcur = _s32(nodes[rarg * 3 + 1])
        t = 0
        while t < total:
            if (_s32(nodes[rcur * 3]) & DAG_TAG_MASK) != DAG_APP:
                return -1
            ra = _s32(nodes[rcur * 3 + 2])
            if ((_s32(nodes[ra * 3]) & DAG_TAG_MASK) != DAG_BVAR
                    or _s32(nodes[ra * 3 + 1]) != nf + t):
                return -1
            rcur = _s32(nodes[rcur * 3 + 1])
            t += 1
        meta = _s32(nodes[rcur * 3])
        if (meta & DAG_TAG_MASK) != DAG_CONST:
            return -1
        if dag.names[_s32(nodes[rcur * 3 + 1])] is not rec_decl.name:
            return -1
        sub = (meta >> DAG_SUB_SHIFT) & DAG_SUB_MASK
        if sub == 0:
            if nlvls != 0:
                return -1
        elif sub == 1:
            if nlvls != 1:
                return -1
            if dag.levels[_s32(nodes[rcur * 3 + 2])] is not dlvls[0].as_level_param():
                return -1
        else:
            start = _s32(nodes[rcur * 3 + 2])
            lids = dag.level_ids
            cnt = _s32(lids[start])
            if cnt != nlvls:
                return -1
            lvls = dag.levels
            u = 0
            while u < nlvls:
                if lvls[_s32(lids[start + 1 + u])] is not dlvls[u].as_level_param():
                    return -1
                u += 1
        rec_fields.append(nf - 1 - fbvar)
        idx -= 1
    rule._rec_fields = rec_fields
    return sminor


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
        if not isinstance(cur, Lambda):
            return -1
        cur = cur.body
        k += 1
    rev_args = []
    while isinstance(cur, App):
        rev_args.append(cur.arg)
        cur = cur.fn
    if not isinstance(cur, BVar):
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
        if not isinstance(arg, BVar) or arg.id != nf - 1 - k:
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
        if not isinstance(rarg, App):
            return -1
        rfield = rarg.arg
        if not isinstance(rfield, BVar):
            return -1
        fbvar = rfield.id
        if fbvar < 0 or fbvar >= nf:
            return -1
        rcur = rarg.fn
        t = 0
        while t < total:
            if not isinstance(rcur, App):
                return -1
            ra = rcur.arg
            if not isinstance(ra, BVar) or ra.id != nf + t:
                return -1
            rcur = rcur.fn
            t += 1
        if not isinstance(rcur, Const):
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
    `(-_prop_mask) - 2` so `Declaration` avoids carrying an extra GC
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
    `Declaration`. Bits in `base_mask` (with `_PROP_MASK_DONE` set) are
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
            if (isinstance(slvl, LevelZero)
                    or isinstance(slvl.normalize(), LevelZero)):
                mask |= (1 << bits[i])
            i += 1
        return mask


def _pm_level_sort_class(lvl):
    if isinstance(lvl, LevelZero):
        return _PM_SORT_PROP
    if lvl.is_not_zero():
        return _PM_SORT_NON_PROP
    if isinstance(lvl.normalize(), LevelZero):
        return _PM_SORT_PROP
    return _PM_SORT_LEVEL


def _pm_decl_ret_sort(decl, dag=None):
    cur = decl.type
    if cur is None:
        if decl.type_id >= 0 and dag is not None:
            nodes = dag.nodes
            cur_id = decl.type_id
            m = 0
            while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                cur_id = _s32(nodes[cur_id * 3 + 2])
                m += 1
            if (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_SORT:
                return m, dag.levels[_s32(nodes[cur_id * 3 + 1])]
        return -1, None
    m = 0
    while isinstance(cur, ForAll):
        cur = cur.body
        m += 1
    if isinstance(cur, Sort):
        return m, cur.level
    return -1, None


def _pm_unwrap_id_wrapper(e, declarations, dag=None):
    """Unwrap transparent identity wrappers such as `outParam A`,
    `semiOutParam A`, `optParam A v`, and `autoParam A t`."""
    depth = 0
    while isinstance(e, App) and depth < 4:
        fn = e.fn
        if isinstance(fn, Const):
            hd = find_decl(declarations, fn.name)
            if hd is not None:
                kind = hd.kind
                if isinstance(kind, Definition) and simple_proj(kind, dag) == (1 << 10):
                    e = e.arg
                    depth += 1
                    continue
        elif isinstance(fn, App):
            fn2 = fn.fn
            if isinstance(fn2, Const):
                hd = find_decl(declarations, fn2.name)
                if hd is not None:
                    kind = hd.kind
                    if (isinstance(kind, Definition)
                            and simple_proj(kind, dag) == ((2 << 10) | 1)):
                        e = fn.arg
                        depth += 1
                        continue
        break
    return e


def _pm_unwrap_id_wrapper_dag(eidx, declarations, dag):
    """FlatDAG counterpart of `_pm_unwrap_id_wrapper`."""
    nodes = dag.nodes
    names = dag.names
    depth = 0
    while (_s32(nodes[eidx * 3]) & DAG_TAG_MASK) == DAG_APP and depth < 4:
        fn_id = _s32(nodes[eidx * 3 + 1])
        fn_tag = _s32(nodes[fn_id * 3]) & DAG_TAG_MASK
        if fn_tag == DAG_CONST:
            hd = find_decl(declarations, names[_s32(nodes[fn_id * 3 + 1])])
            if hd is not None:
                kind = hd.kind
                if isinstance(kind, Definition) and simple_proj(kind, dag) == (1 << 10):
                    eidx = _s32(nodes[eidx * 3 + 2])
                    depth += 1
                    continue
        elif fn_tag == DAG_APP:
            fn2_id = _s32(nodes[fn_id * 3 + 1])
            if (_s32(nodes[fn2_id * 3]) & DAG_TAG_MASK) == DAG_CONST:
                hd = find_decl(declarations, names[_s32(nodes[fn2_id * 3 + 1])])
                if hd is not None:
                    kind = hd.kind
                    if (isinstance(kind, Definition)
                            and simple_proj(kind, dag) == ((2 << 10) | 1)):
                        eidx = _s32(nodes[fn_id * 3 + 2])
                        depth += 1
                        continue
        break
    return eidx


def _pm_const_tail_safe(const_name, nargs, declarations, depth,
                        allow_set_alias=False, dag=None):
    hd = find_decl(declarations, const_name)
    if hd is None:
        return False
    kind = hd.kind
    if kind.is_opaque_type_head():
        return True
    if depth <= 0 or not isinstance(kind, Definition):
        return False
    val = kind.value
    if val is None and kind.value_id >= 0 and dag is not None:
        nodes = dag.nodes
        val_id = kind.value_id
        m = 0
        while (_s32(nodes[val_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
            val_id = _s32(nodes[val_id * 3 + 2])
            m += 1
        if nargs < m:
            return False
        vtag = _s32(nodes[val_id * 3]) & DAG_TAG_MASK
        if vtag == DAG_SORT:
            return nargs == m
        vhead_id = val_id
        vnargs = 0
        while (_s32(nodes[vhead_id * 3]) & DAG_TAG_MASK) == DAG_APP:
            vhead_id = _s32(nodes[vhead_id * 3 + 1])
            vnargs += 1
        if (_s32(nodes[vhead_id * 3]) & DAG_TAG_MASK) == DAG_CONST:
            return _pm_const_tail_safe(
                dag.names[_s32(nodes[vhead_id * 3 + 1])],
                vnargs + (nargs - m), declarations, depth - 1, False, dag,
            )
        if (allow_set_alias and nargs == m and vtag == DAG_FORALL
                and (_s32(nodes[_s32(nodes[val_id * 3 + 2]) * 3]) & DAG_TAG_MASK) == DAG_SORT):
            vdom_id = _s32(nodes[val_id * 3 + 1])
            if (_s32(nodes[vdom_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                pidx = m - 1 - _s32(nodes[vdom_id * 3 + 1])
                if 0 <= pidx < m:
                    if hd.type is None and hd.type_id >= 0:
                        tid = hd.type_id
                        ti = 0
                        while ti < pidx and (_s32(nodes[tid * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                            tid = _s32(nodes[tid * 3 + 2])
                            ti += 1
                        if (_s32(nodes[tid * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                            pdom_id = _pm_unwrap_id_wrapper_dag(
                                _s32(nodes[tid * 3 + 1]), declarations, dag,
                            )
                            if (_s32(nodes[pdom_id * 3]) & DAG_TAG_MASK) == DAG_SORT:
                                if dag.levels[_s32(nodes[pdom_id * 3 + 1])].is_not_zero():
                                    return True
                    elif hd.type is not None:
                        tcur = hd.type
                        ti = 0
                        while ti < pidx and isinstance(tcur, ForAll):
                            tcur = tcur.body
                            ti += 1
                        if isinstance(tcur, ForAll):
                            pdom = _pm_unwrap_id_wrapper(tcur.type, declarations, dag)
                            if isinstance(pdom, Sort) and pdom.level.is_not_zero():
                                return True
        return False
    if val is None:
        return False
    m = 0
    while isinstance(val, Lambda):
        val = val.body
        m += 1
    if nargs < m:
        return False
    if isinstance(val, Sort):
        return nargs == m
    vhead = val
    vnargs = 0
    while isinstance(vhead, App):
        vhead = vhead.fn
        vnargs += 1
    if isinstance(vhead, Const):
        return _pm_const_tail_safe(
            vhead.name, vnargs + (nargs - m), declarations, depth - 1, False, dag,
        )
    # Handle `Set`-like aliases (`def Set (α : Type u) := α → Prop`) whose
    # sole unfolded binder domain is guaranteed non-Prop and ends in a Sort.
    if (allow_set_alias and nargs == m
            and isinstance(val, ForAll) and isinstance(val.body, Sort)):
        vdom = val.type
        if isinstance(vdom, BVar):
            pidx = m - 1 - vdom.id
            if 0 <= pidx < m:
                tcur = hd.type
                if tcur is None and hd.type_id >= 0 and dag is not None:
                    nodes = dag.nodes
                    tid = hd.type_id
                    ti = 0
                    while ti < pidx and (_s32(nodes[tid * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                        tid = _s32(nodes[tid * 3 + 2])
                        ti += 1
                    if (_s32(nodes[tid * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                        pdom_id = _pm_unwrap_id_wrapper_dag(
                            _s32(nodes[tid * 3 + 1]), declarations, dag,
                        )
                        if (_s32(nodes[pdom_id * 3]) & DAG_TAG_MASK) == DAG_SORT:
                            if dag.levels[_s32(nodes[pdom_id * 3 + 1])].is_not_zero():
                                return True
                    return False
                ti = 0
                while ti < pidx and isinstance(tcur, ForAll):
                    tcur = tcur.body
                    ti += 1
                if isinstance(tcur, ForAll):
                    pdom = _pm_unwrap_id_wrapper(tcur.type, declarations, dag)
                    if isinstance(pdom, Sort) and pdom.level.is_not_zero():
                        return True
    return False


def _pm_tail_has_no_prop_args(cur, declarations, depth, dag=None):
    """Whether ``cur`` (the trailing return type after all syntactic
    `ForAll`s) cannot WHNF to a `ForAll` with any `Prop`-typed argument."""
    if isinstance(cur, Sort):
        return True
    head = cur
    nargs = 0
    while isinstance(head, App):
        head = head.fn
        nargs += 1
    if isinstance(head, BVar):
        return True
    if not isinstance(head, Const):
        return False
    return _pm_const_tail_safe(head.name, nargs, declarations, depth, True, dag)


def _pm_tail_has_no_prop_args_dag(cur_id, declarations, depth, dag):
    """FlatDAG counterpart of `_pm_tail_has_no_prop_args`."""
    nodes = dag.nodes
    if (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_SORT:
        return True
    head_id = cur_id
    nargs = 0
    while (_s32(nodes[head_id * 3]) & DAG_TAG_MASK) == DAG_APP:
        head_id = _s32(nodes[head_id * 3 + 1])
        nargs += 1
    htag = _s32(nodes[head_id * 3]) & DAG_TAG_MASK
    if htag == DAG_BVAR:
        return True
    if htag != DAG_CONST:
        return False
    return _pm_const_tail_safe(
        dag.names[_s32(nodes[head_id * 3 + 1])],
        nargs, declarations, depth, True, dag,
    )


@dont_inline
def _init_prop_mask_dag(decl, declarations, dag):
    """FlatDAG-native `init_prop_mask` with zero `Expr` materialization."""
    nodes = dag.nodes
    cur_id = decl.type_id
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
    while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_FORALL and k < 62:
        dom_id = _pm_unwrap_id_wrapper_dag(
            _s32(nodes[cur_id * 3 + 1]), declarations, dag,
        )
        inner_id = dom_id
        p = 0
        while (_s32(nodes[inner_id * 3]) & DAG_TAG_MASK) == DAG_FORALL:
            inner_id = _pm_unwrap_id_wrapper_dag(
                _s32(nodes[inner_id * 3 + 2]), declarations, dag,
            )
            p += 1
        ihdr = _s32(nodes[inner_id * 3])
        if (ihdr & DAG_TAG_MASK) == DAG_SORT:
            ilvl = dag.levels[_s32(nodes[inner_id * 3 + 1])]
            sc = _pm_level_sort_class(ilvl)
            binder_arity[k] = p
            binder_sort[k] = sc
            if sc == _PM_SORT_LEVEL:
                binder_lvl[k] = ilvl
                lvl_dirty = True
            cls = _PM_SORT_NON_PROP
            lvl = None
        else:
            binder_arity[k] = -1
            binder_sort[k] = _PM_SORT_UNKNOWN
            head_id = inner_id
            nargs = 0
            while (_s32(nodes[head_id * 3]) & DAG_TAG_MASK) == DAG_APP:
                head_id = _s32(nodes[head_id * 3 + 1])
                nargs += 1
            hhdr = _s32(nodes[head_id * 3])
            htag = hhdr & DAG_TAG_MASK
            if htag == DAG_BVAR:
                bid = _s32(nodes[head_id * 3 + 1])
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
            elif htag == DAG_CONST:
                hname = dag.names[_s32(nodes[head_id * 3 + 1])]
                hd = find_decl(declarations, hname)
                if hd is None:
                    ok = False
                    break
                m, rlvl = _pm_decl_ret_sort(hd, dag)
                if m < 0 or nargs != m:
                    ok = False
                    break
                assert rlvl is not None
                cls = _pm_level_sort_class(rlvl)
                lvl = None
                if cls == _PM_SORT_LEVEL:
                    sub = (hhdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
                    if sub == 0:
                        hlvls = []
                    elif sub == 1:
                        hlvls = [dag.levels[_s32(nodes[head_id * 3 + 2])]]
                    else:
                        start = _s32(nodes[head_id * 3 + 2])
                        lids = dag.level_ids
                        cnt = _s32(lids[start])
                        hlvls = [
                            dag.levels[_s32(lids[start + 1 + li])]
                            for li in range(cnt)
                        ]
                    if len(hlvls) != len(hd.levels):
                        ok = False
                        break
                    slvl = rlvl.subst_levels_lists(hd.levels, hlvls)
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
            if isinstance(lvl, LevelParam):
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
            cond_lvls.append(LEVEL_ZERO if pidx >= 0 else lvl)
        cur_id = _s32(nodes[cur_id * 3 + 2])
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
        tail_id = _pm_unwrap_id_wrapper_dag(cur_id, declarations, dag)
        if not _pm_tail_has_no_prop_args_dag(tail_id, declarations, 3, dag):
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


@dont_inline
def init_prop_mask(decl, declarations, dag=None):
    """Statically analyze `decl.type` once to cache which argument positions
    (0..61) live in `Prop`, avoiding `ExprArena` instantiation and type
    inference in `KernelChecker._compute_prop_mask`."""
    cur = decl.type
    if cur is None:
        if decl.type_id >= 0 and dag is not None:
            return _init_prop_mask_dag(decl, declarations, dag)
        return -1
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
    while isinstance(cur, ForAll) and k < 62:
        dom = _pm_unwrap_id_wrapper(cur.type, declarations, dag)
        inner = dom
        p = 0
        while isinstance(inner, ForAll):
            inner = _pm_unwrap_id_wrapper(inner.body, declarations, dag)
            p += 1
        if isinstance(inner, Sort):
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
            while isinstance(head, App):
                head = head.fn
                nargs += 1
            if isinstance(head, BVar):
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
            elif isinstance(head, Const):
                hd = find_decl(declarations, head.name)
                if hd is None:
                    ok = False
                    break
                m, rlvl = _pm_decl_ret_sort(hd, dag)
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
            if isinstance(lvl, LevelParam):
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
            cond_lvls.append(LEVEL_ZERO if pidx >= 0 else lvl)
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
        tail = _pm_unwrap_id_wrapper(cur, declarations, dag)
        if not _pm_tail_has_no_prop_args(tail, declarations, 3, dag):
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

def _mask_key_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _mask_key_hash(k):
    return k[0].hash() ^ (k[1] * 1000003)


class _MaskMemo(object):
    """Intrusive `Expr._cache` memo for `_expr_bvar_mask`: avoids Python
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
    `Expr._cache` via ``seen`` so shared DAGs run in O(nodes) with zero
    GC shadow allocations."""
    if limit <= 0 or e.loose_bvar_range() <= depth:
        return 0
    if limit > 62 or depth > 128:
        return -1
    if isinstance(e, BVar):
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
    if isinstance(e, App):
        m1 = _expr_bvar_mask(e.fn, limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _expr_bvar_mask(e.arg, limit, depth, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif isinstance(e, FunBase):
        m1 = _expr_bvar_mask(e.type, limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _expr_bvar_mask(e.body, limit, depth + 1, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif isinstance(e, Let):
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
    elif isinstance(e, Proj):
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


def _dag_bvar_mask(dag, nid, limit, depth, seen):
    """FlatDAG counterpart of `_expr_bvar_mask`."""
    if limit <= 0:
        return 0
    nodes = dag.nodes
    base = nid * 3
    hdr = _s32(nodes[base])
    if (hdr >> DAG_LBR_SHIFT) <= depth:
        return 0
    if limit > 62 or depth > 128:
        return -1
    tag = hdr & DAG_TAG_MASK
    if tag == DAG_BVAR:
        b = _s32(nodes[base + 1]) - depth
        if 0 <= b < limit:
            return 1 << b
        return 0
    shared = (hdr & DAG_SHARED_BIT) != 0
    key = (nid << 8) | depth
    if shared:
        cached = seen.get(key, -2)
        if cached != -2:
            return cached
        if len(seen) >= 4096:
            return -1
    if tag == DAG_APP:
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(nodes[base + 2]), limit, depth, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif tag == DAG_LAM or tag == DAG_FORALL:
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(nodes[base + 2]), limit, depth + 1, seen)
            res = -1 if m2 < 0 else (m1 | m2)
    elif tag == DAG_LET:
        pidx = _s32(nodes[base + 2])
        lpairs = dag.let_pairs
        m1 = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
        if m1 < 0:
            res = -1
        else:
            m2 = _dag_bvar_mask(dag, _s32(lpairs[pidx << 1]), limit, depth, seen)
            if m2 < 0:
                res = -1
            else:
                m3 = _dag_bvar_mask(
                    dag, _s32(lpairs[(pidx << 1) + 1]), limit, depth + 1, seen,
                )
                res = -1 if m3 < 0 else (m1 | m2 | m3)
    elif tag == DAG_PROJ:
        res = _dag_bvar_mask(dag, _s32(nodes[base + 1]), limit, depth, seen)
    else:
        res = 0
    if shared:
        seen[key] = res
    return res


@always_inline
def _dag_const_nlevels(dag, nid, hdr):
    sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
    if sub == 0:
        return 0
    if sub == 1:
        return 1
    return _s32(dag.level_ids[_s32(dag.nodes[nid * 3 + 2])])


# ---- Simple projection / argument-picker encoding --------------------------

def simple_proj(kind, dag=None):
    """Cached encoding for simple argument-picker (`λ... => BVar(b)`) or
    projection-wrapper (`λ... => Proj(S, fidx, BVar(b))`) definitions.
    Returns ``-1`` otherwise."""
    c = kind._cache
    if c is not None:
        v = c.simple_proj
        if v != -2:
            return v
    return _init_simple_proj(kind, dag)


@dont_inline
def _init_simple_proj(kind, dag=None):
    c = kind._ensure_cache()
    if kind.value is None and kind.value_id >= 0 and dag is not None:
        nodes = dag.nodes
        cur_id = kind.value_id
        m = 0
        while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
            cur_id = _s32(nodes[cur_id * 3 + 2])
            m += 1
        if 0 < m < 1024:
            cbase = cur_id * 3
            tag = _s32(nodes[cbase]) & DAG_TAG_MASK
            if tag == DAG_BVAR:
                bid = _s32(nodes[cbase + 1])
                if 0 <= bid < m:
                    v = (m << 10) | bid
                    c.simple_proj = v
                    return v
            elif tag == DAG_PROJ:
                inner_id = _s32(nodes[cbase + 1])
                pidx = _s32(nodes[cbase + 2])
                ppairs = dag.proj_pairs
                fidx = _s32(ppairs[(pidx << 1) + 1])
                if ((_s32(nodes[inner_id * 3]) & DAG_TAG_MASK) == DAG_BVAR
                        and 0 <= fidx < 1024):
                    bid = _s32(nodes[inner_id * 3 + 1])
                    if 0 <= bid < m:
                        v = (1 << 30) | (fidx << 20) | (m << 10) | bid
                        c.simple_proj = v
                        c.simple_proj_name = dag.names[_s32(ppairs[pidx << 1])]
                        return v
        c.simple_proj = -1
        return -1
    target = kind.get_delta_reduce_target(dag)
    if target is None:
        c.simple_proj = -1
        return -1
    m = 0
    cur = target
    while isinstance(cur, Lambda):
        cur = cur.body
        m += 1
    if 0 < m < 1024:
        if isinstance(cur, BVar):
            bid = cur.id
            if 0 <= bid < m:
                v = (m << 10) | bid
                c.simple_proj = v
                return v
        elif isinstance(cur, Proj):
            inner = cur.struct_expr
            fidx = cur.field_index
            if isinstance(inner, BVar) and 0 <= fidx < 1024:
                bid = inner.id
                if 0 <= bid < m:
                    v = (1 << 30) | (fidx << 20) | (m << 10) | bid
                    c.simple_proj = v
                    c.simple_proj_name = cur.struct_name
                    return v
    c.simple_proj = -1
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


def _match_proj_wrapper(decl, dag=None):
    """If ``decl`` is a transparent `Definition` of the form
    `λ x_0 ... x_{m-1} => Proj(S, idx, BVar(b))` (with `0 <= b < m`),
    return `(m, b, S, idx)`; otherwise return `(-1, -1, None, -1)`."""
    kind = decl.kind
    if not isinstance(kind, Definition):
        return -1, -1, None, -1
    sp = simple_proj(kind, dag)
    if sp >= 0 and (sp & (1 << 30)) != 0:
        c = kind._cache
        assert c is not None
        return (
            (sp >> 10) & 0x3FF,
            sp & 0x3FF,
            c.simple_proj_name,
            (sp >> 20) & 0x3FF,
        )
    return -1, -1, None, -1


def _peel_proj_chain(expr, declarations, allow_eta_short, max_depth, dag=None):
    """Walk ``expr`` outside-in peeling `Proj` nodes and saturated (or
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
        if isinstance(cur, Proj):
            names_rev.append(cur.struct_name)
            indices_rev.append(cur.field_index)
            cur = cur.struct_expr
            continue
        if isinstance(cur, App):
            rev_args = []
            node = cur
            while isinstance(node, App):
                rev_args.append(node.arg)
                node = node.fn
            if not isinstance(node, Const):
                break
            g_decl = find_decl(declarations, node.name)
            if g_decl is None or len(node.levels) != len(g_decl.levels):
                break
            mg, bg, sname, fidx = _match_proj_wrapper(g_decl, dag)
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
                while isinstance(in_node, App):
                    in_node = in_node.fn
                    in_na += 1
                if not isinstance(in_node, Const):
                    break
                h_decl = find_decl(declarations, in_node.name)
                if h_decl is None or len(in_node.levels) != len(h_decl.levels):
                    break
                h_kind = h_decl.kind
                if not isinstance(h_kind, Definition):
                    break
                h_c = h_kind._cache
                h_cb = h_c.ctor_body if h_c is not None else None
                if h_cb is None:
                    h_cb = init_ctor_body(h_kind, declarations, dag=dag)
                if (h_cb.m < 0
                        or h_cb.delegate_decl is not None
                        or h_cb.nlets > 0
                        or in_na < h_cb.m):
                    break
                sub = h_cb.proj_field_rule(fidx, declarations, max_depth - 1, dag)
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


def _peel_proj_chain_dag(dag, nid, declarations, allow_eta_short, max_depth):
    """FlatDAG counterpart of `_peel_proj_chain`."""
    nodes = dag.nodes
    ppairs = dag.proj_pairs
    names_rev = []
    indices_rev = []
    cur = nid
    eta_short = False
    steps = 0
    while steps < 16:
        steps += 1
        cbase = cur * 3
        ctag = _s32(nodes[cbase]) & DAG_TAG_MASK
        if ctag == DAG_PROJ:
            pidx = _s32(nodes[cbase + 2])
            names_rev.append(dag.names[_s32(ppairs[pidx << 1])])
            indices_rev.append(_s32(ppairs[(pidx << 1) + 1]))
            cur = _s32(nodes[cbase + 1])
            continue
        if ctag == DAG_APP:
            rev_args = []
            node = cur
            while (_s32(nodes[node * 3]) & DAG_TAG_MASK) == DAG_APP:
                rev_args.append(_s32(nodes[node * 3 + 2]))
                node = _s32(nodes[node * 3 + 1])
            nhdr = _s32(nodes[node * 3])
            if (nhdr & DAG_TAG_MASK) != DAG_CONST:
                break
            g_decl = find_decl(declarations, dag.names[_s32(nodes[node * 3 + 1])])
            if g_decl is None or _dag_const_nlevels(dag, node, nhdr) != len(g_decl.levels):
                break
            mg, bg, sname, fidx = _match_proj_wrapper(g_decl, dag)
            if mg < 0 or sname is None:
                break
            na = len(rev_args)
            if na == mg:
                names_rev.append(sname)
                indices_rev.append(fidx)
                cur = rev_args[bg]
                continue
            if na == mg + 1 and max_depth > 0:
                in_node = rev_args[1 + bg]
                in_na = 0
                while (_s32(nodes[in_node * 3]) & DAG_TAG_MASK) == DAG_APP:
                    in_node = _s32(nodes[in_node * 3 + 1])
                    in_na += 1
                inhdr = _s32(nodes[in_node * 3])
                if (inhdr & DAG_TAG_MASK) != DAG_CONST:
                    break
                h_decl = find_decl(declarations, dag.names[_s32(nodes[in_node * 3 + 1])])
                if (h_decl is None
                        or _dag_const_nlevels(dag, in_node, inhdr) != len(h_decl.levels)):
                    break
                h_kind = h_decl.kind
                if not isinstance(h_kind, Definition):
                    break
                h_c = h_kind._cache
                h_cb = h_c.ctor_body if h_c is not None else None
                if h_cb is None:
                    h_cb = init_ctor_body(h_kind, declarations, dag=dag)
                if (h_cb.m < 0
                        or h_cb.delegate_decl is not None
                        or h_cb.nlets > 0
                        or in_na < h_cb.m):
                    break
                sub = h_cb.proj_field_rule(fidx, declarations, max_depth - 1, dag)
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

    _attrs_ = [
        'raw_field', 'raw_field_id', 'cur_nlets', 'popped',
        'bvar_id', 'arg_idx', 'inner_mask',
    ]
    _immutable_fields_ = [
        'raw_field', 'raw_field_id', 'cur_nlets', 'popped',
        'bvar_id', 'arg_idx', 'inner_mask',
    ]

    def __init__(self, raw_field, cur_nlets, popped, bvar_id, arg_idx, inner_mask,
                 raw_field_id=-1):
        self.raw_field = raw_field
        self.raw_field_id = raw_field_id
        self.cur_nlets = cur_nlets
        self.popped = popped
        self.bvar_id = bvar_id
        self.arg_idx = arg_idx
        self.inner_mask = inner_mask


_NO_PEEL = _PeelResult(None, 0, 0, -1, -1, -2, -1)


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
        assert isinstance(cur_app, App)
        cur_app = cur_app.fn
        steps -= 1
    assert isinstance(cur_app, App)
    return cur_app.arg


def _dag_app_nth_from_right(dag, nid, steps):
    nodes = dag.nodes
    cur = nid
    while steps > 0:
        cur = _s32(nodes[cur * 3 + 1])
        steps -= 1
    return _s32(nodes[cur * 3 + 2])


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
    """Pre-stripped constructor body for a `Definition` of the form
    `λ... => let... => Ctor p_0 ... p_{np-1} f_0 ...` (direct:
    ``delegate_const is None``) or a saturated wrapper
    `λ... => let... => Inner a_0 ... a_{k-1}` whose target ``Inner`` itself
    has a valid `_CtorBody` (delegating: ``delegate_const is not None``)."""

    _attrs_ = [
        'm', 'num_params', 'nargs', 'nlets', 'let_vals', 'args', 'uses_lets',
        'delegate_const', 'delegate_decl', 'field_masks', 'proj_rules',
        'peel_cache', 'let_val_ids', 'arg_ids', 'delegate_const_id',
    ]
    _immutable_fields_ = [
        'm', 'num_params', 'nargs', 'nlets', 'let_vals', 'args', 'uses_lets',
        'delegate_const', 'delegate_decl', 'let_val_ids', 'arg_ids',
        'delegate_const_id',
    ]

    def __init__(self, m, num_params, let_vals, args, uses_lets,
                 delegate_const=None, delegate_decl=None,
                 let_val_ids=None, arg_ids=None, delegate_const_id=-1):
        self.m = m
        self.num_params = num_params
        self.nargs = (
            len(arg_ids) if arg_ids is not None
            else (len(args) if args is not None else 0)
        )
        self.nlets = (
            len(let_val_ids) if let_val_ids is not None
            else (len(let_vals) if let_vals is not None else 0)
        )
        self.let_vals = let_vals
        self.args = args
        self.uses_lets = uses_lets
        self.delegate_const = delegate_const
        self.delegate_decl = delegate_decl
        self.let_val_ids = let_val_ids
        self.arg_ids = arg_ids
        self.delegate_const_id = delegate_const_id
        self.field_masks = None
        self.proj_rules = None
        self.peel_cache = None

    def _inner_cb(self):
        inner_decl = self.delegate_decl
        assert inner_decl is not None
        inner_kind = inner_decl.kind
        assert isinstance(inner_kind, Definition)
        inner_c = inner_kind._cache
        assert inner_c is not None
        inner_cb = inner_c.ctor_body
        assert inner_cb is not None
        return inner_cb

    def proj_field_rule(self, fidx, declarations, max_depth=4, dag=None):
        """Return a `_ProjFieldRule` if this direct `_CtorBody`'s field
        ``fidx`` statically collapses to a pure projection chain, else None."""
        if (fidx < 0 or self.delegate_decl is not None
                or self.nlets > 0
                or self.num_params + fidx >= self.nargs):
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
        rule = self._compute_proj_field_rule(fidx, declarations, max_depth, dag)
        if rule is not None:
            pr[fidx] = rule
        elif max_depth < 4:
            # Don't poison the cache with a negative result that may have
            # failed only because a caller's remaining depth budget was small.
            pr[fidx] = None
        return rule

    @dont_inline
    def _compute_proj_field_rule_dag(self, fidx, declarations, max_depth, dag):
        idx = self.num_params + fidx
        arg_ids = self.arg_ids
        if arg_ids is None or idx >= len(arg_ids):
            return None
        nodes = dag.nodes
        cur = arg_ids[idx]
        k = 0
        while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_LAM:
            cur = _s32(nodes[cur * 3 + 2])
            k += 1
        if k <= 1:
            end_id, eta_short, names, indices = _peel_proj_chain_dag(
                dag, cur, declarations, k == 0, max_depth,
            )
            if len(names) > 0:
                if eta_short:
                    return _ProjFieldRule(1, -1, 0, 1, names, indices)
                if (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                    bid = _s32(nodes[end_id * 3 + 1])
                    if k == 0 and 0 <= bid < self.m:
                        return _ProjFieldRule(0, bid, -1, 0, names, indices)
                    if k == 1 and bid == 0:
                        return _ProjFieldRule(1, -1, 0, 1, names, indices)
        if k >= 1:
            base_id = cur
            stripped = 0
            while stripped < k and (_s32(nodes[base_id * 3]) & DAG_TAG_MASK) == DAG_APP:
                arg_id = _s32(nodes[base_id * 3 + 2])
                if ((_s32(nodes[arg_id * 3]) & DAG_TAG_MASK) != DAG_BVAR
                        or _s32(nodes[arg_id * 3 + 1]) != stripped):
                    break
                base_id = _s32(nodes[base_id * 3 + 1])
                stripped += 1
            if stripped == k:
                end_id, eta_short, names, indices = _peel_proj_chain_dag(
                    dag, base_id, declarations, False, max_depth,
                )
                if (len(names) > 0 and not eta_short
                        and (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR):
                    bid = _s32(nodes[end_id * 3 + 1])
                    if k <= bid < k + self.m:
                        return _ProjFieldRule(
                            k, bid - k, -1, 0, names, indices,
                        )
            elif stripped == k - 1 and stripped > 0:
                end_id, eta_short, names, indices = _peel_proj_chain_dag(
                    dag, base_id, declarations, False, max_depth,
                )
                if (len(names) > 0 and not eta_short
                        and (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR):
                    if _s32(nodes[end_id * 3 + 1]) == stripped:
                        return _ProjFieldRule(k, -1, 0, 1, names, indices)
        return None

    @dont_inline
    def _compute_proj_field_rule(self, fidx, declarations, max_depth, dag=None):
        if self.args is None:
            if dag is None:
                return None
            return self._compute_proj_field_rule_dag(
                fidx, declarations, max_depth, dag,
            )
        idx = self.num_params + fidx
        if idx >= len(self.args):
            return None
        raw = self.args[idx]
        k = 0
        cur = raw
        while isinstance(cur, Lambda):
            cur = cur.body
            k += 1
        # Case 1: direct projection chain (k == 0 or k == 1).
        if k <= 1:
            end, eta_short, names, indices = _peel_proj_chain(
                cur, declarations, k == 0, max_depth, dag,
            )
            if len(names) > 0:
                if eta_short:
                    return _ProjFieldRule(1, -1, 0, 1, names, indices)
                if isinstance(end, BVar):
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
            while stripped < k and isinstance(base_expr, App):
                arg = base_expr.arg
                if not isinstance(arg, BVar) or arg.id != stripped:
                    break
                base_expr = base_expr.fn
                stripped += 1
            if stripped == k:
                end, eta_short, names, indices = _peel_proj_chain(
                    base_expr, declarations, False, max_depth, dag,
                )
                if len(names) > 0 and not eta_short and isinstance(end, BVar):
                    bid = end.id
                    if k <= bid < k + self.m:
                        return _ProjFieldRule(
                            k, bid - k, -1, 0, names, indices,
                        )
            elif stripped == k - 1 and stripped > 0:
                end, eta_short, names, indices = _peel_proj_chain(
                    base_expr, declarations, False, max_depth, dag,
                )
                if len(names) > 0 and not eta_short and isinstance(end, BVar):
                    if end.id == stripped:
                        return _ProjFieldRule(k, -1, 0, 1, names, indices)
        return None

    def field_mask(self, fidx, dag=None):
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
        res = self._compute_field_mask(fidx, dag)
        if res == -2:
            return -2
        if fm is None:
            fm = [-3] * (fidx + 1)
            self.field_masks = fm
        elif fidx >= len(fm):
            fm.extend([-3] * (fidx + 1 - len(fm)))
        fm[fidx] = res
        return res

    def _resolve_let_bvar_dag(self, dag, nid):
        let_val_ids = self.let_val_ids
        cur_nlets = 0 if let_val_ids is None else len(let_val_ids)
        nodes = dag.nodes
        cur = nid
        while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[cur * 3 + 1])
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
            if 0 <= bid < cur_nlets:
                assert let_val_ids is not None
                li = cur_nlets - 1 - bid
                cur = let_val_ids[li]
                cur_nlets = li
                continue
            return -1
        return -1

    def _resolve_let_bvar(self, expr):
        """If ``expr`` is a `BVar` pointing (possibly through `let_vals`) to
        one of this `_CtorBody`'s ``m`` lambda arguments, return its lambda
        BVar index ``0 <= bid < self.m``; otherwise return ``-1``."""
        let_vals = self.let_vals
        cur_nlets = 0 if let_vals is None else len(let_vals)
        cur = expr
        while isinstance(cur, BVar):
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

    def bvar_field(self, fidx, dag=None):
        """When this `_CtorBody` selects a single lambda argument ``BVar(bid)``
        for structure field ``fidx`` (chaining through any `let_vals` and
        delegating `_CtorBody`s), return ``bid`` (``0 <= bid < self.m``);
        otherwise return ``-1``."""
        if fidx < 0:
            return -1
        if self.delegate_decl is None:
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -1
            if self.args is None:
                assert dag is not None and self.arg_ids is not None
                return self._resolve_let_bvar_dag(dag, self.arg_ids[idx])
            return self._resolve_let_bvar(self.args[idx])
        inner_cb = self._inner_cb()
        ibid = inner_cb.bvar_field(fidx, dag)
        if ibid < 0:
            return -1
        arg_idx = inner_cb.m - 1 - ibid
        if self.args is None:
            assert dag is not None and self.arg_ids is not None
            return self._resolve_let_bvar_dag(dag, self.arg_ids[arg_idx])
        return self._resolve_let_bvar(self.args[arg_idx])

    def _peel_dag_expr(self, dag, nid, cur_nlets, fidxs, pbase, rem, decls, depth=6):
        """FlatDAG counterpart of `_peel_ast_expr`."""
        nodes = dag.nodes
        let_val_ids = self.let_val_ids
        popped_extra = 0
        while True:
            while cur_nlets > 0 and (_s32(nodes[nid * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[nid * 3 + 1])
                if 0 <= bid < cur_nlets:
                    assert let_val_ids is not None
                    li = cur_nlets - 1 - bid
                    nid = let_val_ids[li]
                    cur_nlets = li
                else:
                    break
            if rem <= pbase or (_s32(nodes[nid * 3]) & DAG_TAG_MASK) != DAG_APP:
                break
            node = nid
            n_app = 0
            while (_s32(nodes[node * 3]) & DAG_TAG_MASK) == DAG_APP:
                node = _s32(nodes[node * 3 + 1])
                n_app += 1
            nhdr = _s32(nodes[node * 3])
            if (nhdr & DAG_TAG_MASK) != DAG_CONST:
                break
            c2_decl = find_decl(decls, dag.names[_s32(nodes[node * 3 + 1])])
            if c2_decl is None or _dag_const_nlevels(dag, node, nhdr) != len(c2_decl.levels):
                break
            c2_kind = c2_decl.kind
            if isinstance(c2_kind, Constructor):
                fidx2 = fidxs[rem - 1]
                if fidx2 < 0:
                    break
                idx2 = c2_kind.num_params + fidx2
                if idx2 >= n_app:
                    break
                nid = _dag_app_nth_from_right(dag, nid, n_app - 1 - idx2)
                rem -= 1
                popped_extra += 1
                continue
            if isinstance(c2_kind, Definition):
                sp = simple_proj(c2_kind, dag)
                if sp >= 0 and (sp & (1 << 30)) == 0:
                    sm = (sp >> 10) & 0x3FF
                    sb = sp & 0x3FF
                    if n_app == sm:
                        nid = _dag_app_nth_from_right(dag, nid, sb)
                        continue
                c2_c = c2_kind._cache
                cb2 = c2_c.ctor_body if c2_c is not None else None
                if cb2 is None:
                    cb2 = init_ctor_body(c2_kind, decls, dag=dag)
                m2 = cb2.m
                if m2 < 0 or n_app < m2:
                    break
                if depth > 0 and (cb2.delegate_decl is None or n_app == m2):
                    bid2, pop2 = cb2.bvar_field_chain(
                        fidxs, pbase, rem, decls, depth - 1, dag,
                    )
                    if bid2 >= 0:
                        nid = _dag_app_nth_from_right(dag, nid, n_app - m2 + bid2)
                        rem -= pop2
                        popped_extra += pop2
                        continue
                if cb2.delegate_decl is None and cb2.nlets == 0 and n_app > m2:
                    fidx2 = fidxs[rem - 1]
                    if fidx2 < 0:
                        break
                    idx2 = cb2.num_params + fidx2
                    nargs2 = cb2.nargs
                    if nargs2 <= idx2 < nargs2 + (n_app - m2):
                        arg_idx = m2 + (idx2 - nargs2)
                        nid = _dag_app_nth_from_right(dag, nid, n_app - 1 - arg_idx)
                        rem -= 1
                        popped_extra += 1
                        continue
            break
        return nid, cur_nlets, popped_extra

    def _peel_ast_expr(self, expr, cur_nlets, fidxs, pbase, rem, decls, depth=6, dag=None, expr_id=-1):
        """Follow ``let_vals`` bindings and pending outer projection indices
        `fidxs[pbase .. rem)` on an AST expression ``expr`` in this
        `_CtorBody`'s scope (with ``cur_nlets`` active lets below ``self.m``
        lambda arguments).

        Returns ``(expr, expr_id, cur_nlets, popped_extra)`` where
        ``popped_extra`` is the number of additional projection layers consumed
        beyond the innermost one (``0 <= popped_extra <= rem - pbase``)."""
        let_vals = self.let_vals
        let_val_ids = self.let_val_ids
        popped_extra = 0
        while True:
            while cur_nlets > 0 and isinstance(expr, BVar):
                bid = expr.id
                if 0 <= bid < cur_nlets:
                    assert let_vals is not None
                    li = cur_nlets - 1 - bid
                    expr = let_vals[li]
                    if let_val_ids is not None:
                        expr_id = let_val_ids[li]
                    else:
                        expr_id = -1
                    cur_nlets = li
                else:
                    break
            if rem <= pbase or not isinstance(expr, App):
                break
            node = expr
            n_app = 0
            while isinstance(node, App):
                node = node.fn
                n_app += 1
            if not isinstance(node, Const):
                break
            c2_decl = find_decl(decls, node.name)
            if c2_decl is None or len(node.levels) != len(c2_decl.levels):
                break
            c2_kind = c2_decl.kind
            if isinstance(c2_kind, Constructor):
                fidx2 = fidxs[rem - 1]
                if fidx2 < 0:
                    break
                idx2 = c2_kind.num_params + fidx2
                if idx2 >= n_app:
                    break
                steps = n_app - 1 - idx2
                expr = _app_nth_from_right(expr, steps)
                if expr_id >= 0 and dag is not None:
                    expr_id = _dag_app_nth_from_right(dag, expr_id, steps)
                rem -= 1
                popped_extra += 1
                continue
            if isinstance(c2_kind, Definition):
                sp = simple_proj(c2_kind, dag)
                if sp >= 0 and (sp & (1 << 30)) == 0:
                    sm = (sp >> 10) & 0x3FF
                    sb = sp & 0x3FF
                    if n_app == sm:
                        expr = _app_nth_from_right(expr, sb)
                        if expr_id >= 0 and dag is not None:
                            expr_id = _dag_app_nth_from_right(dag, expr_id, sb)
                        continue
                c2_c = c2_kind._cache
                cb2 = c2_c.ctor_body if c2_c is not None else None
                if cb2 is None:
                    cb2 = init_ctor_body(c2_kind, decls, dag=dag)
                m2 = cb2.m
                if m2 < 0 or n_app < m2:
                    break
                if depth > 0 and (cb2.delegate_decl is None or n_app == m2):
                    bid2, pop2 = cb2.bvar_field_chain(
                        fidxs, pbase, rem, decls, depth - 1, dag,
                    )
                    if bid2 >= 0:
                        steps = n_app - m2 + bid2
                        expr = _app_nth_from_right(expr, steps)
                        if expr_id >= 0 and dag is not None:
                            expr_id = _dag_app_nth_from_right(dag, expr_id, steps)
                        rem -= pop2
                        popped_extra += pop2
                        continue
                if cb2.delegate_decl is None and cb2.nlets == 0 and n_app > m2:
                    fidx2 = fidxs[rem - 1]
                    if fidx2 < 0:
                        break
                    idx2 = cb2.num_params + fidx2
                    nargs2 = cb2.nargs
                    if nargs2 <= idx2 < nargs2 + (n_app - m2):
                        arg_idx = m2 + (idx2 - nargs2)
                        steps = n_app - 1 - arg_idx
                        expr = _app_nth_from_right(expr, steps)
                        if expr_id >= 0 and dag is not None:
                            expr_id = _dag_app_nth_from_right(dag, expr_id, steps)
                        rem -= 1
                        popped_extra += 1
                        continue
            break
        return expr, expr_id, cur_nlets, popped_extra

    def _peel_bvar_id(self, raw_field, cur_nlets):
        if isinstance(raw_field, BVar):
            bid = raw_field.id
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
        return -1

    def _peel_bvar_id_dag(self, dag, nid, cur_nlets):
        nodes = dag.nodes
        if (_s32(nodes[nid * 3]) & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[nid * 3 + 1])
            if cur_nlets <= bid < cur_nlets + self.m:
                return bid - cur_nlets
        return -1

    def bvar_field_chain(self, fidxs, pbase, ptop, decls, depth=6, dag=None):
        """When applying the projection chain `fidxs[pbase .. ptop)` (innermost
        first at `ptop - 1`) to this `_CtorBody` statically selects one of its
        lambda arguments ``BVar(bid)`` (chaining through `let_vals`, delegating
        `_CtorBody`s, and inline nested constructors / `_CtorBody`s), return
        ``(bid, popped)`` with ``1 <= popped <= ptop - pbase``; else ``(-1, 0)``."""
        if ptop <= pbase:
            return -1, 0
        if ptop - pbase == 1:
            bid = self.bvar_field(fidxs[ptop - 1], dag)
            if bid >= 0:
                return bid, 1
            return -1, 0
        if depth <= 0:
            return -1, 0
        nlets = self.nlets
        if self.delegate_decl is None:
            fidx = fidxs[ptop - 1]
            if fidx < 0:
                return -1, 0
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -1, 0
            ipop = 1
        else:
            inner_cb = self._inner_cb()
            ibid, ipop = inner_cb.bvar_field_chain(
                fidxs, pbase, ptop, decls, depth - 1, dag,
            )
            if ibid < 0:
                return -1, 0
            idx = inner_cb.m - 1 - ibid
        if self.args is None:
            assert dag is not None and self.arg_ids is not None
            nid, cur_nlets, extra = self._peel_dag_expr(
                dag, self.arg_ids[idx], nlets,
                fidxs, pbase, ptop - ipop, decls, depth - 1,
            )
            bid = self._peel_bvar_id_dag(dag, nid, cur_nlets)
        else:
            expr, _, cur_nlets, extra = self._peel_ast_expr(
                self.args[idx], nlets, fidxs, pbase, ptop - ipop,
                decls, depth - 1, dag,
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

    def _dag_mask_at_nlets(self, dag, nid, cur_nlets):
        if cur_nlets == 0:
            return _dag_bvar_mask(dag, nid, self.m, 0, {})
        let_masks = self._compute_let_masks(dag)
        if let_masks is None:
            return -1
        em = _dag_bvar_mask(dag, nid, self.m + cur_nlets, 0, {})
        if em < 0:
            return -1
        return _expand_let_mask(em, cur_nlets, let_masks)

    def _delegate_out_mask(self, inner_m, inner_mask, nlets, dag=None):
        """Project an inner `_CtorBody`'s required-argument bitmask back onto
        this delegating `_CtorBody`'s ``m`` lambda arguments."""
        if inner_m > 62:
            return -1
        out_mask = 0
        uses = self.uses_lets
        let_masks = None
        if self.args is None:
            assert dag is not None and self.arg_ids is not None
            arg_ids = self.arg_ids
            seen_d = {}
            seen_lets_d = None
            bid = 0
            while bid < inner_m:
                if (inner_mask & (1 << bid)) != 0:
                    arg_idx = inner_m - 1 - bid
                    if nlets > 0:
                        assert uses is not None
                        if uses[arg_idx] != 0:
                            if let_masks is None:
                                let_masks = self._compute_let_masks(dag)
                                if let_masks is None:
                                    return -1
                                seen_lets_d = {}
                            assert seen_lets_d is not None
                            em = _dag_bvar_mask(
                                dag, arg_ids[arg_idx], self.m + nlets, 0,
                                seen_lets_d,
                            )
                            if em < 0:
                                return -1
                            rm = _expand_let_mask(em, nlets, let_masks)
                            if rm < 0:
                                return -1
                            out_mask |= rm
                            bid += 1
                            continue
                    bm = _dag_bvar_mask(
                        dag, arg_ids[arg_idx], self.m, nlets, seen_d,
                    )
                    if bm < 0:
                        return -1
                    out_mask |= bm
                bid += 1
            return out_mask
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

    def field_mask_chain(self, fidxs, pbase, ptop, decls, depth=6, dag=None):
        """Tight bitmask of this `_CtorBody`'s ``m`` lambda arguments needed to
        evaluate the pending projection chain `fidxs[pbase .. ptop)`."""
        if ptop <= pbase:
            return -2
        fidx = fidxs[ptop - 1]
        if ptop - pbase == 1 or depth <= 0:
            return self.field_mask(fidx, dag)
        if fidx < 0:
            return -2
        nlets = self.nlets
        if self.delegate_decl is None:
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -2
            if self.args is None:
                assert dag is not None and self.arg_ids is not None
                nid, cur_nlets, extra = self._peel_dag_expr(
                    dag, self.arg_ids[idx], nlets,
                    fidxs, pbase, ptop - 1, decls, depth - 1,
                )
                if extra == 0:
                    return self.field_mask(fidx, dag)
                return self._dag_mask_at_nlets(dag, nid, cur_nlets)
            expr, _, cur_nlets, extra = self._peel_ast_expr(
                self.args[idx], nlets, fidxs, pbase, ptop - 1,
                decls, depth - 1, dag,
            )
            if extra == 0:
                return self.field_mask(fidx, dag)
            return self._expr_mask_at_nlets(expr, cur_nlets)
        inner_cb = self._inner_cb()
        ibid, ipop = inner_cb.bvar_field_chain(
            fidxs, pbase, ptop, decls, depth - 1, dag,
        )
        if ibid >= 0:
            arg_idx = inner_cb.m - 1 - ibid
            if self.args is None:
                assert dag is not None and self.arg_ids is not None
                nid, cur_nlets, extra = self._peel_dag_expr(
                    dag, self.arg_ids[arg_idx], nlets,
                    fidxs, pbase, ptop - ipop, decls, depth - 1,
                )
                return self._dag_mask_at_nlets(dag, nid, cur_nlets)
            expr, _, cur_nlets, extra = self._peel_ast_expr(
                self.args[arg_idx], nlets,
                fidxs, pbase, ptop - ipop, decls, depth - 1, dag,
            )
            return self._expr_mask_at_nlets(expr, cur_nlets)
        inner_mask = inner_cb.field_mask_chain(
            fidxs, pbase, ptop, decls, depth - 1, dag,
        )
        if inner_mask < 0:
            return inner_mask
        return self._delegate_out_mask(inner_cb.m, inner_mask, nlets, dag)

    @dont_inline
    def get_peel_result(self, ckey, fidxs, pbase, ptop, decls, dag=None):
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
        res = self._compute_peel_result(fidxs, pbase, ptop, decls, dag)
        pc[ckey] = res
        return res

    def _compute_peel_result(self, fidxs, pbase, ptop, decls, dag=None):
        nlets = self.nlets
        arg_ids = self.arg_ids
        if self.delegate_decl is None:
            fidx = fidxs[ptop - 1]
            idx = self.num_params + fidx
            if fidx < 0 or idx >= self.nargs:
                return _NO_PEEL
            if self.args is None:
                assert dag is not None and arg_ids is not None
                raw_field_id, cur_nlets, extra = self._peel_dag_expr(
                    dag, arg_ids[idx], nlets, fidxs, pbase, ptop - 1, decls, 6,
                )
                bvar_id = self._peel_bvar_id_dag(dag, raw_field_id, cur_nlets)
                return _PeelResult(
                    None, cur_nlets, 1 + extra, bvar_id, idx, -2, raw_field_id,
                )
            aid = arg_ids[idx] if arg_ids is not None else -1
            raw_field, raw_field_id, cur_nlets, extra = self._peel_ast_expr(
                self.args[idx], nlets, fidxs, pbase, ptop - 1, decls, 6, dag,
                aid,
            )
            bvar_id = self._peel_bvar_id(raw_field, cur_nlets)
            return _PeelResult(
                raw_field, cur_nlets, 1 + extra, bvar_id, idx, -2, raw_field_id,
            )
        inner_cb = self._inner_cb()
        inner_m = inner_cb.m
        ibid, ipop = inner_cb.bvar_field_chain(fidxs, pbase, ptop, decls, 6, dag)
        if ibid >= 0:
            arg_idx = inner_m - 1 - ibid
            if self.args is None:
                assert dag is not None and arg_ids is not None
                raw_field_id, cur_nlets, extra = self._peel_dag_expr(
                    dag, arg_ids[arg_idx], nlets,
                    fidxs, pbase, ptop - ipop, decls, 6,
                )
                bvar_id = self._peel_bvar_id_dag(dag, raw_field_id, cur_nlets)
                return _PeelResult(
                    None, cur_nlets, ipop + extra, bvar_id, arg_idx, -2,
                    raw_field_id,
                )
            aid = arg_ids[arg_idx] if arg_ids is not None else -1
            raw_field, raw_field_id, cur_nlets, extra = self._peel_ast_expr(
                self.args[arg_idx], nlets, fidxs, pbase, ptop - ipop, decls, 6, dag,
                aid,
            )
            bvar_id = self._peel_bvar_id(raw_field, cur_nlets)
            return _PeelResult(
                raw_field, cur_nlets, ipop + extra, bvar_id, arg_idx, -2,
                raw_field_id,
            )
        inner_mask = inner_cb.field_mask_chain(fidxs, pbase, ptop, decls, 6, dag)
        if inner_mask < 0:
            return _NO_PEEL
        if inner_m <= 62 and inner_mask == ((1 << inner_m) - 1):
            return _NO_PEEL
        return _PeelResult(None, 0, 0, -1, -1, inner_mask)

    def _compute_let_masks(self, dag=None):
        """For each `let_vals[li]`, return the transitive bitmask of this
        `_CtorBody`'s ``m`` lambda arguments it depends on (or ``-1``)."""
        nlets = self.nlets
        m = self.m
        if m + nlets > 62:
            return None
        let_masks = [0] * nlets
        if self.let_vals is None:
            assert dag is not None and self.let_val_ids is not None
            let_val_ids = self.let_val_ids
            li = 0
            while li < nlets:
                lm = _dag_bvar_mask(dag, let_val_ids[li], m + li, 0, {})
                if lm < 0:
                    let_masks[li] = -1
                else:
                    let_masks[li] = _expand_let_mask(lm, li, let_masks)
                li += 1
            return let_masks
        let_vals = self.let_vals
        li = 0
        while li < nlets:
            lm = _expr_bvar_mask(let_vals[li], m + li, 0, _MaskMemo())
            if lm < 0:
                let_masks[li] = -1
            else:
                let_masks[li] = _expand_let_mask(lm, li, let_masks)
            li += 1
        return let_masks

    def _compute_field_mask(self, fidx, dag=None):
        nlets = self.nlets
        if self.delegate_decl is None:
            idx = self.num_params + fidx
            if idx >= self.nargs:
                return -2
            if self.args is None:
                assert dag is not None and self.arg_ids is not None
                aid = self.arg_ids[idx]
                if nlets == 0:
                    return _dag_bvar_mask(dag, aid, self.m, 0, {})
                uses = self.uses_lets
                assert uses is not None
                if uses[idx] == 0:
                    return _dag_bvar_mask(dag, aid, self.m, nlets, {})
                return self._dag_mask_at_nlets(dag, aid, nlets)
            if nlets == 0:
                return _expr_bvar_mask(self.args[idx], self.m, 0, _MaskMemo())
            uses = self.uses_lets
            assert uses is not None
            if uses[idx] == 0:
                return _expr_bvar_mask(self.args[idx], self.m, nlets, _MaskMemo())
            return self._expr_mask_at_nlets(self.args[idx], nlets)
        inner_cb = self._inner_cb()
        inner_mask = inner_cb.field_mask(fidx, dag)
        if inner_mask < 0:
            return inner_mask
        return self._delegate_out_mask(inner_cb.m, inner_mask, nlets, dag)


def _expand_let_deps(bm, nlets, let_deps):
    d = 0
    b = 0
    while b < nlets:
        if (bm & (1 << b)) != 0:
            prev = nlets - 1 - b
            d |= (1 << prev) | let_deps[prev]
        b += 1
    return d


def _compute_uses_lets_masks_dag(dag, let_val_ids, arg_ids):
    """FlatDAG counterpart of `_compute_uses_lets_masks`."""
    nlets = len(let_val_ids)
    let_deps = [0] * nlets
    li = 1
    while li < nlets:
        lm = _dag_bvar_mask(dag, let_val_ids[li], li, 0, {})
        if lm < 0:
            let_deps[li] = (1 << li) - 1
        else:
            let_deps[li] = _expand_let_deps(lm, li, let_deps)
        li += 1
    seen = {}
    out = []
    i = 0
    nargs = len(arg_ids)
    while i < nargs:
        bm = _dag_bvar_mask(dag, arg_ids[i], nlets, 0, seen)
        if bm < 0:
            out.append((1 << nlets) - 1)
        elif bm == 0:
            out.append(0)
        else:
            out.append(_expand_let_deps(bm, nlets, let_deps))
        i += 1
    return out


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
def init_ctor_body(kind, declarations, max_depth=6, dag=None):
    """Inspect `kind.value` once and cache a `_CtorBody` when it peels via
    leading lambdas (and up to 8 leading lets) to a constructor application
    or to a saturated application of another `_CtorBody` definition."""
    cache = kind._ensure_cache()
    if kind.value is None and kind.value_id >= 0 and dag is not None:
        nodes = dag.nodes
        cur_id = kind.value_id
        m = 0
        while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
            cur_id = _s32(nodes[cur_id * 3 + 2])
            m += 1
        dag_let_val_ids = None
        nlets = 0
        while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LET:
            nlets += 1
            if nlets > 8:
                cache.ctor_body = _NO_CTOR_BODY
                return _NO_CTOR_BODY
            pidx = _s32(nodes[cur_id * 3 + 2])
            if dag_let_val_ids is None:
                dag_let_val_ids = []
            dag_let_val_ids.append(_s32(dag.let_pairs[pidx << 1]))
            cur_id = _s32(dag.let_pairs[(pidx << 1) + 1])
        if (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) != DAG_APP:
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        dag_rev_arg_ids = []
        node_id = cur_id
        while (_s32(nodes[node_id * 3]) & DAG_TAG_MASK) == DAG_APP:
            dag_rev_arg_ids.append(_s32(nodes[node_id * 3 + 2]))
            node_id = _s32(nodes[node_id * 3 + 1])
        n_app = len(dag_rev_arg_ids)
        nhdr = _s32(nodes[node_id * 3])
        if (nhdr & DAG_TAG_MASK) != DAG_CONST:
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        target_decl = find_decl(declarations, dag.names[_s32(nodes[node_id * 3 + 1])])
        if target_decl is None:
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        if _dag_const_nlevels(dag, node_id, nhdr) != len(target_decl.levels):
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        target_kind = target_decl.kind
        if isinstance(target_kind, Constructor):
            dag_arg_ids = [dag_rev_arg_ids[n_app - 1 - i] for i in range(n_app)]
            uses_lets = (
                _compute_uses_lets_masks_dag(dag, dag_let_val_ids, dag_arg_ids)
                if dag_let_val_ids is not None
                else None
            )
            cb = _CtorBody(
                m, target_kind.num_params, None, None, uses_lets,
                let_val_ids=dag_let_val_ids, arg_ids=dag_arg_ids,
            )
            cache.ctor_body = cb
            return cb
        if isinstance(target_kind, Definition):
            if max_depth <= 0:
                return _NO_CTOR_BODY
            cache.ctor_body = _NO_CTOR_BODY
            tc = target_kind._cache
            inner_cb = tc.ctor_body if tc is not None else None
            if inner_cb is None:
                inner_cb = init_ctor_body(target_kind, declarations, max_depth - 1, dag)
            if inner_cb.m >= 0 and n_app == inner_cb.m:
                dag_arg_ids = [dag_rev_arg_ids[n_app - 1 - i] for i in range(n_app)]
                uses_lets = (
                    _compute_uses_lets_masks_dag(dag, dag_let_val_ids, dag_arg_ids)
                    if dag_let_val_ids is not None
                    else None
                )
                cb = _CtorBody(
                    m, 0, None, None, uses_lets, None, target_decl,
                    let_val_ids=dag_let_val_ids, arg_ids=dag_arg_ids,
                    delegate_const_id=node_id,
                )
                cache.ctor_body = cb
                return cb
            tc2 = target_kind._cache
            if (tc2 is None or tc2.ctor_body is None) and max_depth < 6:
                cache.ctor_body = None
            return _NO_CTOR_BODY
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target = kind.get_delta_reduce_target(dag)
    if target is None:
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    cur = target
    m = 0
    while isinstance(cur, Lambda):
        cur = cur.body
        m += 1
    let_vals = None
    while isinstance(cur, Let):
        if let_vals is None:
            let_vals = []
        elif len(let_vals) >= 8:
            cache.ctor_body = _NO_CTOR_BODY
            return _NO_CTOR_BODY
        let_vals.append(cur.value)
        cur = cur.body
    if not isinstance(cur, App):
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    rev_args = []
    node = cur
    while isinstance(node, App):
        rev_args.append(node.arg)
        node = node.fn
    if not isinstance(node, Const):
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_decl = find_decl(declarations, node.name)
    if target_decl is None or len(node.levels) != len(target_decl.levels):
        cache.ctor_body = _NO_CTOR_BODY
        return _NO_CTOR_BODY
    target_kind = target_decl.kind
    if isinstance(target_kind, Constructor):
        args = _reverse_args(rev_args)
        uses_lets = (
            _compute_uses_lets_masks(let_vals, args)
            if let_vals is not None
            else None
        )
        cb = _CtorBody(
            m, target_kind.num_params, let_vals, args, uses_lets,
        )
        cache.ctor_body = cb
        return cb
    if isinstance(target_kind, Definition):
        if max_depth <= 0:
            # Depth budget exhausted: leave `ctor_body` unset so a direct
            # query at full depth can still analyse it.
            return _NO_CTOR_BODY
        # Install negative sentinel before recursing so self/mutual cycles
        # terminate immediately.
        cache.ctor_body = _NO_CTOR_BODY
        tc = target_kind._cache
        inner_cb = tc.ctor_body if tc is not None else None
        if inner_cb is None:
            inner_cb = init_ctor_body(target_kind, declarations, max_depth - 1, dag)
        if inner_cb.m >= 0 and len(rev_args) == inner_cb.m:
            args = _reverse_args(rev_args)
            uses_lets = (
                _compute_uses_lets_masks(let_vals, args)
                if let_vals is not None
                else None
            )
            cb = _CtorBody(
                m, 0, let_vals, args, uses_lets, node, target_decl,
            )
            cache.ctor_body = cb
            return cb
        tc2 = target_kind._cache
        if (tc2 is None or tc2.ctor_body is None) and max_depth < 6:
            cache.ctor_body = None
        return _NO_CTOR_BODY
    cache.ctor_body = _NO_CTOR_BODY
    return _NO_CTOR_BODY


# ---- Fused casesOn / recOn / match_1 analysis ------------------------------

class _CasesBody(object):
    """Pre-analysed recursor-wrapper body for a `Definition` (such as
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
def _init_cases_body_dag(kind, cache, declarations, max_depth, dag):
    """FlatDAG-native `init_cases_body` with zero `Expr` materialization."""
    nodes = dag.nodes
    cur_id = kind.value_id
    m = 0
    while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
        cur_id = _s32(nodes[cur_id * 3 + 2])
        m += 1
    if m < 2 or (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) != DAG_APP:
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    rev_args = []
    node_id = cur_id
    while (_s32(nodes[node_id * 3]) & DAG_TAG_MASK) == DAG_APP:
        rev_args.append(_s32(nodes[node_id * 3 + 2]))
        node_id = _s32(nodes[node_id * 3 + 1])
    nhdr = _s32(nodes[node_id * 3])
    if (nhdr & DAG_TAG_MASK) != DAG_CONST:
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_decl = find_decl(declarations, dag.names[_s32(nodes[node_id * 3 + 1])])
    if target_decl is None:
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    sub = (nhdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
    if sub == 0:
        nlvl = 0
    elif sub == 1:
        nlvl = 1
    else:
        nlvl = _s32(dag.level_ids[_s32(nodes[node_id * 3 + 2])])
    if nlvl != len(target_decl.levels):
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_kind = target_decl.kind
    n_app = len(rev_args)
    if isinstance(target_kind, Recursor):
        skip = (
            target_kind.num_params
            + target_kind.num_motives
            + target_kind.num_minors
            + target_kind.num_indices
        )
        if n_app != skip + 1 or target_kind.num_minors <= 0:
            cache.cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_id = rev_args[0]
        if (_s32(nodes[major_id * 3]) & DAG_TAG_MASK) != DAG_BVAR:
            cache.cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_bvar = _s32(nodes[major_id * 3 + 1])
        if major_bvar < 0 or major_bvar >= m:
            cache.cases_body = _NO_CASES_BODY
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
                dag,
            )
            if sminor < 0 or sminor >= target_kind.num_minors:
                continue
            pos = target_kind.num_params + target_kind.num_motives + sminor
            marg_id = rev_args[n_app - 1 - pos]
            nf = rule.num_fields
            nr = 0 if rule._rec_fields is None else len(rule._rec_fields)
            if nr == 0 and (_s32(nodes[marg_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[marg_id * 3 + 1])
                if 0 <= bid < m:
                    minor_bvars[sminor] = bid
                    any_ok = True
                continue
            k = 0
            wcur_id = marg_id
            while (_s32(nodes[wcur_id * 3]) & DAG_TAG_MASK) == DAG_LAM:
                wcur_id = _s32(nodes[wcur_id * 3 + 2])
                k += 1
            if k == 0 or k != nf + nr:
                continue
            wrev = []
            wnode_id = wcur_id
            while (_s32(nodes[wnode_id * 3]) & DAG_TAG_MASK) == DAG_APP:
                wrev.append(_s32(nodes[wnode_id * 3 + 2]))
                wnode_id = _s32(nodes[wnode_id * 3 + 1])
            if len(wrev) != nf or (_s32(nodes[wnode_id * 3]) & DAG_TAG_MASK) != DAG_BVAR:
                continue
            hbid = _s32(nodes[wnode_id * 3 + 1])
            if hbid < k or hbid >= k + m:
                continue
            ok = True
            i = 0
            while i < nf:
                fa_id = wrev[nf - 1 - i]
                if ((_s32(nodes[fa_id * 3]) & DAG_TAG_MASK) != DAG_BVAR
                        or _s32(nodes[fa_id * 3 + 1]) != k - 1 - i):
                    ok = False
                    break
                i += 1
            if ok:
                minor_bvars[sminor] = hbid - k
                any_ok = True
        if any_ok:
            cb = _CasesBody(m, major_bvar, target_decl, minor_bvars)
            cache.cases_body = cb
            return cb
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    if isinstance(target_kind, Definition):
        if max_depth <= 0:
            return _NO_CASES_BODY
        cache.cases_body = _NO_CASES_BODY
        tc = target_kind._cache
        inner = tc.cases_body if tc is not None else None
        if inner is None:
            inner = init_cases_body(target_kind, declarations, max_depth - 1, dag)
        if inner.m >= 0 and n_app == inner.m:
            major_id = rev_args[inner.major_bvar]
            if (_s32(nodes[major_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                outer_major = _s32(nodes[major_id * 3 + 1])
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
                            ma_id = rev_args[imb]
                            if (_s32(nodes[ma_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                                ob = _s32(nodes[ma_id * 3 + 1])
                                if 0 <= ob < m:
                                    out_minors[r] = ob
                                    any_ok = True
                        r += 1
                    if any_ok:
                        cb = _CasesBody(m, outer_major, inner.rec_decl, out_minors)
                        cache.cases_body = cb
                        return cb
        tc2 = target_kind._cache
        if (tc2 is None or tc2.cases_body is None) and max_depth < 2:
            cache.cases_body = None
        return _NO_CASES_BODY
    cache.cases_body = _NO_CASES_BODY
    return _NO_CASES_BODY


@dont_inline
def init_cases_body(kind, declarations, max_depth=2, dag=None):
    """Inspect `kind.value` once and cache a `_CasesBody` when it peels via
    leading lambdas to a fully-applied `Recursor` (or another `_CasesBody`
    definition) whose major premise is a lambda `BVar` and at least one
    constructor minor premise maps cleanly to a lambda `BVar` without using
    induction hypotheses."""
    cache = kind._ensure_cache()
    if kind.value is None and kind.value_id >= 0 and dag is not None:
        return _init_cases_body_dag(kind, cache, declarations, max_depth, dag)
    target = kind.get_delta_reduce_target(dag)
    if target is None:
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    cur = target
    m = 0
    while isinstance(cur, Lambda):
        cur = cur.body
        m += 1
    if m < 2 or not isinstance(cur, App):
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    rev_args = []
    node = cur
    while isinstance(node, App):
        rev_args.append(node.arg)
        node = node.fn
    if not isinstance(node, Const):
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_decl = find_decl(declarations, node.name)
    if target_decl is None or len(node.levels) != len(target_decl.levels):
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    target_kind = target_decl.kind
    n_app = len(rev_args)
    if isinstance(target_kind, Recursor):
        skip = (
            target_kind.num_params
            + target_kind.num_motives
            + target_kind.num_minors
            + target_kind.num_indices
        )
        if n_app != skip + 1 or target_kind.num_minors <= 0:
            cache.cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_arg = rev_args[0]
        if not isinstance(major_arg, BVar):
            cache.cases_body = _NO_CASES_BODY
            return _NO_CASES_BODY
        major_bvar = major_arg.id
        if major_bvar < 0 or major_bvar >= m:
            cache.cases_body = _NO_CASES_BODY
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
                dag,
            )
            if sminor < 0 or sminor >= target_kind.num_minors:
                continue
            pos = target_kind.num_params + target_kind.num_motives + sminor
            marg = rev_args[n_app - 1 - pos]
            nf = rule.num_fields
            nr = 0 if rule._rec_fields is None else len(rule._rec_fields)
            if nr == 0 and isinstance(marg, BVar):
                bid = marg.id
                if 0 <= bid < m:
                    minor_bvars[sminor] = bid
                    any_ok = True
                continue
            k = 0
            wcur = marg
            while isinstance(wcur, Lambda):
                wcur = wcur.body
                k += 1
            if k == 0 or k != nf + nr:
                continue
            wrev = []
            wnode = wcur
            while isinstance(wnode, App):
                wrev.append(wnode.arg)
                wnode = wnode.fn
            if len(wrev) != nf or not isinstance(wnode, BVar):
                continue
            hbid = wnode.id
            if hbid < k or hbid >= k + m:
                continue
            ok = True
            i = 0
            while i < nf:
                fa = wrev[nf - 1 - i]
                if not isinstance(fa, BVar) or fa.id != k - 1 - i:
                    ok = False
                    break
                i += 1
            if ok:
                minor_bvars[sminor] = hbid - k
                any_ok = True
        if any_ok:
            cb = _CasesBody(m, major_bvar, target_decl, minor_bvars)
            cache.cases_body = cb
            return cb
        cache.cases_body = _NO_CASES_BODY
        return _NO_CASES_BODY
    if isinstance(target_kind, Definition):
        if max_depth <= 0:
            return _NO_CASES_BODY
        cache.cases_body = _NO_CASES_BODY
        tc = target_kind._cache
        inner = tc.cases_body if tc is not None else None
        if inner is None:
            inner = init_cases_body(target_kind, declarations, max_depth - 1, dag)
        if inner.m >= 0 and n_app == inner.m:
            major_arg = rev_args[inner.major_bvar]
            if isinstance(major_arg, BVar):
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
                            if isinstance(ma, BVar):
                                ob = ma.id
                                if 0 <= ob < m:
                                    out_minors[r] = ob
                                    any_ok = True
                        r += 1
                    if any_ok:
                        cb = _CasesBody(m, outer_major, inner.rec_decl, out_minors)
                        cache.cases_body = cb
                        return cb
        tc2 = target_kind._cache
        if (tc2 is None or tc2.cases_body is None) and max_depth < 2:
            cache.cases_body = None
        return _NO_CASES_BODY
    cache.cases_body = _NO_CASES_BODY
    return _NO_CASES_BODY


def _dag_has_bvar_lt(dag, nid, limit, depth):
    """Whether `FlatDAG` node ``nid`` mentions any ``BVar(j)`` with
    ``depth <= j < depth + limit``."""
    if limit <= 0:
        return False
    if dag.loose_bvar_range(nid) <= depth:
        return False
    nodes = dag.nodes
    stack_id = [nid]
    stack_d = [depth]
    while stack_id:
        cur = stack_id.pop()
        d = stack_d.pop()
        if dag.loose_bvar_range(cur) <= d:
            continue
        t = _s32(nodes[cur * 3]) & DAG_TAG_MASK
        if t == DAG_BVAR:
            bid = _s32(nodes[cur * 3 + 1])
            if d <= bid < d + limit:
                return True
        elif t == DAG_APP:
            stack_id.append(_s32(nodes[cur * 3 + 1]))
            stack_d.append(d)
            stack_id.append(_s32(nodes[cur * 3 + 2]))
            stack_d.append(d)
        elif t == DAG_LAM or t == DAG_FORALL:
            stack_id.append(_s32(nodes[cur * 3 + 1]))
            stack_d.append(d)
            stack_id.append(_s32(nodes[cur * 3 + 2]))
            stack_d.append(d + 1)
        elif t == DAG_LET:
            pidx = _s32(nodes[cur * 3 + 2])
            lpairs = dag.let_pairs
            stack_id.append(_s32(nodes[cur * 3 + 1]))
            stack_d.append(d)
            stack_id.append(_s32(lpairs[pidx << 1]))
            stack_d.append(d)
            stack_id.append(_s32(lpairs[(pidx << 1) + 1]))
            stack_d.append(d + 1)
        elif t == DAG_PROJ:
            stack_id.append(_s32(nodes[cur * 3 + 1]))
            stack_d.append(d)
    return False


def major_induct_name_dag(rec, dag, rec_type_id):
    """`FlatDAG` counterpart of `Recursor.major_induct_name`."""
    nodes = dag.nodes
    n = (
        rec.num_params
        + rec.num_motives
        + rec.num_minors
        + rec.num_indices
    )
    cur = rec_type_id
    k = 0
    while k < n:
        if (_s32(nodes[cur * 3]) & DAG_TAG_MASK) != DAG_FORALL:
            return None
        cur = _s32(nodes[cur * 3 + 2])
        k += 1
    if (_s32(nodes[cur * 3]) & DAG_TAG_MASK) != DAG_FORALL:
        return None
    dom = _s32(nodes[cur * 3 + 1])
    while (_s32(nodes[dom * 3]) & DAG_TAG_MASK) == DAG_APP:
        dom = _s32(nodes[dom * 3 + 1])
    if (_s32(nodes[dom * 3]) & DAG_TAG_MASK) != DAG_CONST:
        return None
    return dag.names[_s32(nodes[dom * 3 + 1])]


# ---- Structure projection field-type cache ---------------------------------

@dont_inline
def init_proj_cache(ind, struct_decl, ctor_decl, dag=None):
    """Cache the sole constructor, pre-stripped field domain types, and
    result sort (after peeling ``num_params`` syntactic binders) on ``ind``
    for fast projection type inference."""
    ind._proj_ctor = ctor_decl
    np = ind.num_params
    rsort = None
    if ind.num_indices == 0:
        if struct_decl.type is not None:
            rcur = struct_decl.type
            k = 0
            while k < np:
                if not isinstance(rcur, ForAll):
                    rcur = None
                    break
                rcur = rcur.body
                k += 1
            if isinstance(rcur, Sort):
                rsort = rcur
        elif struct_decl.type_id >= 0 and dag is not None:
            nodes = dag.nodes
            rcur_id = struct_decl.type_id
            k = 0
            while k < np:
                if (_s32(nodes[rcur_id * 3]) & DAG_TAG_MASK) != DAG_FORALL:
                    rcur_id = -1
                    break
                rcur_id = _s32(nodes[rcur_id * 3 + 2])
                k += 1
            if rcur_id >= 0 and (_s32(nodes[rcur_id * 3]) & DAG_TAG_MASK) == DAG_SORT:
                rsort = dag.levels[_s32(nodes[rcur_id * 3 + 1])].sort()
    ind._proj_result_sort = rsort
    if ctor_decl.type is None and ctor_decl.type_id >= 0 and dag is not None:
        nodes = dag.nodes
        cur_id = ctor_decl.type_id
        ok = True
        k = 0
        while k < np:
            if (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) != DAG_FORALL:
                ok = False
                break
            cur_id = _s32(nodes[cur_id * 3 + 2])
            k += 1
        field_ids = []
        uses = []
        if ok:
            fi = 0
            while (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                ft_id = _s32(nodes[cur_id * 3 + 1])
                field_ids.append(ft_id)
                uses.append(_dag_has_bvar_lt(dag, ft_id, fi, 0))
                cur_id = _s32(nodes[cur_id * 3 + 2])
                fi += 1
        ind._proj_field_ids = field_ids
        ind._proj_fields = None
        ind._proj_field_uses_earlier = uses
        return
    cur = ctor_decl.type
    ok = True
    k = 0
    while k < np:
        if not isinstance(cur, ForAll):
            ok = False
            break
        cur = cur.body
        k += 1
    fields = []
    uses = []
    if ok:
        fi = 0
        while isinstance(cur, ForAll):
            ft = cur.type
            fields.append(ft)
            uses.append(expr_has_bvar_lt(ft, fi, 0))
            cur = cur.body
            fi += 1
    ind._proj_fields = fields
    ind._proj_field_ids = None
    ind._proj_field_uses_earlier = uses
