"""
Static prop-argument bitmask analysis (`init_prop_mask`, `_PROP_MASK_DONE`,
`PropMaskStore`) used by `rpylean._kernel` and `rpylean._scalar` to skip
proof-irrelevant arguments.
"""

from rpython.rlib.objectmodel import dont_inline

from rpylean._env._ctor_body import simple_proj
from rpylean._env._lookup import find_decl
from rpylean._rlib.rraw import s32 as _s32
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
)
from rpylean.objects import (
    Definition,
    LEVEL_ZERO,
    LevelParam,
    LevelZero,
)


# ---- Static prop-argument bitmask analysis ---------------------------------

#: Bit 62 marks a computed prop-argument bitmask; bits `0..61` indicate that
#: argument `k` of a declaration's type lives in `Prop`.
_PROP_MASK_DONE = 1 << 62

_PM_SORT_UNKNOWN = 0
_PM_SORT_PROP = 1
_PM_SORT_NON_PROP = 2
_PM_SORT_LEVEL = 3


class PropMaskStore(object):
    """Per-`Environment` table of level-dependent `_PropMaskPlan`s indexed by
    `(-_prop_mask) - 2` (so `Declaration` avoids carrying an extra GC pointer
    slot for the ~95% of declarations whose prop mask is level-independent),
    plus lazily allocated scratch arrays for non-reentrant `init_prop_mask`."""

    _attrs_ = ['plans', '_binder_arity', '_binder_sort', '_binder_lvl']

    def __init__(self):
        self.plans = None
        self._binder_arity = None
        self._binder_sort = None
        self._binder_lvl = None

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


def _pm_unwrap_id_wrapper_dag(eidx, declarations, dag):
    """Unwrap transparent identity wrappers such as `outParam A`,
    `semiOutParam A`, `optParam A v`, and `autoParam A t` on `FlatDAG`."""
    nodes = dag.nodes
    depth = 0
    while (_s32(nodes[eidx * 3]) & DAG_TAG_MASK) == DAG_APP and depth < 4:
        fn_id = _s32(nodes[eidx * 3 + 1])
        fn_tag = _s32(nodes[fn_id * 3]) & DAG_TAG_MASK
        if fn_tag == DAG_CONST:
            hd = find_decl(declarations, dag.get_name(_s32(nodes[fn_id * 3 + 1])))
            if hd is not None:
                kind = hd.kind
                if isinstance(kind, Definition) and simple_proj(kind, dag) == (1 << 10):
                    eidx = _s32(nodes[eidx * 3 + 2])
                    depth += 1
                    continue
        elif fn_tag == DAG_APP:
            fn2_id = _s32(nodes[fn_id * 3 + 1])
            if (_s32(nodes[fn2_id * 3]) & DAG_TAG_MASK) == DAG_CONST:
                hd = find_decl(declarations, dag.get_name(_s32(nodes[fn2_id * 3 + 1])))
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
    if kind.value_id < 0 or dag is None:
        return False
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
            dag.get_name(_s32(nodes[vhead_id * 3 + 1])),
            vnargs + (nargs - m), declarations, depth - 1, False, dag,
        )
    # Handle `Set`-like aliases (`def Set (α : Type u) := α → Prop`) whose
    # sole unfolded binder domain is guaranteed non-Prop and ends in a Sort.
    if (allow_set_alias and nargs == m and vtag == DAG_FORALL
            and (_s32(nodes[_s32(nodes[val_id * 3 + 2]) * 3]) & DAG_TAG_MASK) == DAG_SORT):
        vdom_id = _s32(nodes[val_id * 3 + 1])
        if (_s32(nodes[vdom_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
            pidx = m - 1 - _s32(nodes[vdom_id * 3 + 1])
            if 0 <= pidx < m and hd.type_id >= 0:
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


def _pm_tail_has_no_prop_args_dag(cur_id, declarations, depth, dag):
    """Whether ``cur_id`` (the trailing return type after all syntactic
    `ForAll`s) cannot WHNF to a `ForAll` with any `Prop`-typed argument."""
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
        dag.get_name(_s32(nodes[head_id * 3 + 1])),
        nargs, declarations, depth, True, dag,
    )


@dont_inline
def init_prop_mask(decl, store):
    """Statically analyze `decl.type_id` on `FlatDAG` once to cache which
    argument positions (0..61) live in `Prop`, avoiding `ExprArena`
    instantiation and type inference in `KernelChecker._compute_prop_mask`."""
    declarations = store.declarations
    dag = store.dag
    prop_masks = store.prop_masks
    if decl.type_id < 0 or dag is None or prop_masks is None:
        return -1
    nodes = dag.nodes
    cur_id = decl.type_id
    mask = 0
    cond_bits = None
    cond_pidxs = None
    cond_lvls = None
    binder_arity = prop_masks._binder_arity
    if binder_arity is None:
        binder_arity = [0] * 62
        binder_sort = [0] * 62
        binder_lvl = [None] * 62
        prop_masks._binder_arity = binder_arity
        prop_masks._binder_sort = binder_sort
        prop_masks._binder_lvl = binder_lvl
    else:
        binder_sort = prop_masks._binder_sort
        binder_lvl = prop_masks._binder_lvl
        assert binder_sort is not None and binder_lvl is not None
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
                hname = dag.get_name(_s32(nodes[head_id * 3 + 1]))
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
    idx = prop_masks.add(
        _PropMaskPlan(base, cond_bits, cond_pidxs, cond_lvls),
    )
    dm = -(idx + 2)
    decl._prop_mask = dm
    return dm
