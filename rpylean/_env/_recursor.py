"""
Recursor rule simple-minor detection (`simple_minor`), fused cases/recursor
wrapper analysis (`init_cases_body`, `_CasesBody`), `major_induct_name_dag`,
and structure projection field-type cache (`init_proj_cache`).
"""

from rpython.rlib.objectmodel import dont_inline

from rpylean._env._ctor_body import _dag_has_bvar_lt
from rpylean._env._lookup import find_decl
from rpylean._rlib.rraw import s32 as _s32
from rpylean.objects import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_SORT,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
    App,
    BVar,
    Const,
    Definition,
    ForAll,
    Lambda,
    Recursor,
    Sort,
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
