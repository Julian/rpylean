"""
Simple projection/argument-picker encoding (`simple_proj`) and static
projection-chain field rule analysis (`_ProjFieldRule`,
`compute_proj_field_rule_dag`) on `FlatDAG`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._lookup import find_decl
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_LAM,
    DAG_PROJ,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
)
from rpylean._rlib.rraw import s32 as _s32
from rpylean.objects import Definition


@always_inline
def _dag_const_nlevels(dag, nid, hdr):
    sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
    if sub == 0:
        return 0
    if sub == 1:
        return 1
    return _s32(dag.level_ids[_s32(dag.nodes[nid * 3 + 2])])


def _dag_const_decl(dag, declarations, nid):
    """If `FlatDAG` node ``nid`` is a `DAG_CONST` whose declaration exists and
    matches its universe-level arity, return that `Declaration`; else None."""
    nodes = dag.nodes
    hdr = _s32(nodes[nid * 3])
    if (hdr & DAG_TAG_MASK) != DAG_CONST:
        return None
    decl = find_decl(declarations, dag.get_name(_s32(nodes[nid * 3 + 1])))
    if decl is None or _dag_const_nlevels(dag, nid, hdr) != len(decl.levels):
        return None
    return decl


# ---- Simple projection / argument-picker encoding --------------------------

def simple_proj_dag(kind, dag):
    """Read-only inspection of `kind.value_id` on `FlatDAG` (never mutates
    `kind._cache`). Returns ``(encoded, struct_name)`` where ``encoded`` is
    ``(m << 10) | bid`` for an argument-picker, ``(1 << 30) | (fidx << 20) |
    (m << 10) | bid`` for a projection wrapper, or ``-1``."""
    if kind.value_id >= 0 and dag is not None:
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
                    return (m << 10) | bid, None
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
                        return v, dag.get_name(_s32(ppairs[pidx << 1]))
    return -1, None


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
    v, sname = simple_proj_dag(kind, dag)
    c.simple_proj = v
    if sname is not None:
        c.simple_proj_name = sname
    return v


# ---- Static projection-chain field rule analysis ---------------------------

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


def _peel_proj_chain_dag(store, nid, allow_eta_short, max_depth, init_cb):
    """Walk `FlatDAG` node ``nid`` outside-in peeling `Proj` nodes and
    saturated (or `DFunLike.coe`-style) projection-wrapper applications.

    Returns `(end_id, eta_short, names_innermost, indices_innermost)` where
    `names_innermost` / `indices_innermost` are empty on failure."""
    declarations = store.declarations
    dag = store.dag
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
            names_rev.append(dag.get_name(_s32(ppairs[pidx << 1])))
            indices_rev.append(_s32(ppairs[(pidx << 1) + 1]))
            cur = _s32(nodes[cbase + 1])
            continue
        if ctag == DAG_APP:
            rev_args = []
            node = cur
            while (_s32(nodes[node * 3]) & DAG_TAG_MASK) == DAG_APP:
                rev_args.append(_s32(nodes[node * 3 + 2]))
                node = _s32(nodes[node * 3 + 1])
            g_decl = _dag_const_decl(dag, declarations, node)
            if g_decl is None:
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
                h_decl = _dag_const_decl(dag, declarations, in_node)
                if h_decl is None:
                    break
                h_kind = h_decl.kind
                if not isinstance(h_kind, Definition):
                    break
                h_c = h_kind._cache
                h_cb = h_c.ctor_body if h_c is not None else None
                if h_cb is None:
                    h_cb = init_cb(h_kind, store)
                if (h_cb.m < 0
                        or h_cb.delegate_decl is not None
                        or h_cb.nlets > 0
                        or in_na < h_cb.m):
                    break
                sub = h_cb.proj_field_rule(fidx, store, max_depth - 1)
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


@dont_inline
def compute_proj_field_rule_dag(cb, fidx, store, max_depth, init_cb):
    """Compute a `_ProjFieldRule` for direct `_CtorBody` ``cb``'s field
    ``fidx`` on `FlatDAG`, or return ``None``."""
    dag = store.dag
    idx = cb.num_params + fidx
    arg_ids = cb.arg_ids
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
            store, cur, k == 0, max_depth, init_cb,
        )
        if len(names) > 0:
            if eta_short:
                return _ProjFieldRule(1, -1, 0, 1, names, indices)
            if (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[end_id * 3 + 1])
                if k == 0 and 0 <= bid < cb.m:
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
                store, base_id, False, max_depth, init_cb,
            )
            if (len(names) > 0 and not eta_short
                    and (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR):
                bid = _s32(nodes[end_id * 3 + 1])
                if k <= bid < k + cb.m:
                    return _ProjFieldRule(
                        k, bid - k, -1, 0, names, indices,
                    )
        elif stripped == k - 1 and stripped > 0:
            end_id, eta_short, names, indices = _peel_proj_chain_dag(
                store, base_id, False, max_depth, init_cb,
            )
            if (len(names) > 0 and not eta_short
                    and (_s32(nodes[end_id * 3]) & DAG_TAG_MASK) == DAG_BVAR
                    and _s32(nodes[end_id * 3 + 1]) == stripped):
                return _ProjFieldRule(k, -1, 0, 1, names, indices)
    return None
