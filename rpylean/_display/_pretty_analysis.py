"""
Pure `FlatDAG` semantic analysis helpers for `rpylean._display._pretty`:
bound-variable occurrence checks, shifted syntactic equality, declaration
DAG-id resolution, and `Prop`-type / quantifier classification.
"""

from rpylean.objects import (
    LEVEL_ZERO,
    Definition,
    FlatDAG,
    syntactic_eq,
)

_TAG_BVAR = FlatDAG.TAG_BVAR
_TAG_SORT = FlatDAG.TAG_SORT
_TAG_CONST = FlatDAG.TAG_CONST
_TAG_APP = FlatDAG.TAG_APP
_TAG_LAM = FlatDAG.TAG_LAM
_TAG_FORALL = FlatDAG.TAG_FORALL
_TAG_LET = FlatDAG.TAG_LET
_TAG_PROJ = FlatDAG.TAG_PROJ
_TAG_LIT = FlatDAG.TAG_LIT
_TAG_FVAR = FlatDAG.TAG_FVAR


def dag_has_bvar_lt(dag, nid, k, depth=0):
    """Whether `FlatDAG` node ``nid`` contains a bound variable referring to
    indices ``[depth, depth + k)``."""
    return dag.has_bvar_lt(nid, k, depth)


def _uses_bvar0(dag, nid, depth):
    """Whether ``BVar(depth)`` occurs free in `FlatDAG` node ``nid``."""
    return dag.has_bvar_lt(nid, 1, depth)


def _levels_syntactic_eq(lvls_a, lvls_b):
    if len(lvls_a) != len(lvls_b):
        return False
    for i in range(len(lvls_a)):
        if not syntactic_eq(lvls_a[i], lvls_b[i]):
            return False
    return True


def _dag_shifted_syntactic_eq(dag, e1, shift, e2, depth):
    """Whether ``e1`` (with free BVars >= ``depth`` shifted up by ``shift``)
    is syntactically equal to ``e2`` in ``dag``."""
    if shift == 0 and e1 == e2:
        return True
    stack = [(e1, e2, depth)]
    seen = None
    steps = 0
    while stack:
        a, b, d = stack.pop()
        if a == b and (shift == 0 or dag.loose_bvar_range(a) <= d):
            continue
        ta = dag.tag(a)
        tb = dag.tag(b)
        if ta != tb:
            return False
        if ta == _TAG_BVAR:
            ba = dag.node_a(a)
            aid = ba + shift if (shift != 0 and ba >= d) else ba
            if aid != dag.node_a(b):
                return False
            continue
        if ta == _TAG_SORT:
            if not syntactic_eq(dag.node_sort_level(a), dag.node_sort_level(b)):
                return False
            continue
        if ta == _TAG_CONST:
            if (not dag.node_const_name(a).syntactic_eq(dag.node_const_name(b))
                    or not _levels_syntactic_eq(
                        dag.node_const_levels(a), dag.node_const_levels(b),
                    )):
                return False
            continue
        if ta == _TAG_LIT:
            if not syntactic_eq(dag.node_lit(a), dag.node_lit(b)):
                return False
            continue
        if ta == _TAG_FVAR:
            if not syntactic_eq(dag.node_fvar(a), dag.node_fvar(b)):
                return False
            continue
        steps += 1
        if steps > 16:
            if seen is None:
                seen = {}
            key = (a, b, d)
            if key in seen:
                continue
            if len(seen) >= 4096:
                return False
            seen[key] = True
        if ta == _TAG_APP:
            stack.append((dag.node_b(a), dag.node_b(b), d))
            stack.append((dag.node_a(a), dag.node_a(b), d))
        elif ta == _TAG_LAM or ta == _TAG_FORALL:
            if (dag.node_sub(a) != dag.node_sub(b)
                    or not dag.binder_name(a).syntactic_eq(
                        dag.binder_name(b),
                    )):
                return False
            stack.append((dag.node_b(a), dag.node_b(b), d + 1))
            stack.append((dag.node_a(a), dag.node_a(b), d))
        elif ta == _TAG_LET:
            if not dag.binder_name(a).syntactic_eq(dag.binder_name(b)):
                return False
            stack.append((dag.node_let_body(a), dag.node_let_body(b), d + 1))
            stack.append((dag.node_let_value(a), dag.node_let_value(b), d))
            stack.append((dag.node_a(a), dag.node_a(b), d))
        elif ta == _TAG_PROJ:
            if (not dag.node_proj_struct_name(a).syntactic_eq(
                        dag.node_proj_struct_name(b),
                    )
                    or dag.node_proj_field_index(a) != dag.node_proj_field_index(b)):
                return False
            stack.append((dag.node_a(a), dag.node_a(b), d))
    return True


def _resolve_dag_id(dag, owns_dag, expr, nid):
    if owns_dag:
        if expr is not None:
            return dag.intern_expr(expr, allow_fvar=True)
        return -1
    return nid


def _decl_type_id(dag, owns_dag, decl):
    return _resolve_dag_id(dag, owns_dag, decl.type, decl.type_id)


def _decl_value_id(dag, owns_dag, decl):
    return _resolve_dag_id(
        dag, owns_dag, decl.kind.get_value(), decl.kind.get_value_id(),
    )


def _decl_delta_target_id(dag, owns_dag, decl):
    kind = decl.kind
    if isinstance(kind, Definition):
        return _resolve_dag_id(dag, owns_dag, kind.value, kind.value_id)
    return -1


class _PropEnv(object):
    """Linked environment frame mapping BVar 0 -> `(nid, expr_env, lparams, llevels, is_value)`
    for allocation-free `_is_prop_type` checks without AST-copying
    `instantiate`.

    When ``is_value`` is False, ``nid`` is the *type* of the bound variable;
    when True, ``nid`` is the *value* substituted for it.
    """

    _attrs_ = ['nid', 'expr_env', 'lparams', 'llevels', 'is_value', 'prev']
    _immutable_fields_ = ['nid', 'expr_env', 'lparams', 'llevels', 'is_value', 'prev']

    def __init__(self, nid, expr_env, lparams, llevels, is_value, prev):
        self.nid = nid
        self.expr_env = expr_env
        self.lparams = lparams
        self.llevels = llevels
        self.is_value = is_value
        self.prev = prev


def _prop_env_from_binders(bvar_env):
    env = None
    if bvar_env is not None:
        for slot in bvar_env:
            env = _PropEnv(slot.type_nid, env, None, None, False, env)
    return env


def _const_level_subst(decl, const_levels, enclosing_params, enclosing_levels):
    if decl.levels and len(const_levels) == len(decl.levels):
        if enclosing_params is None:
            return decl.levels, const_levels
        assert enclosing_levels is not None
        n = len(const_levels)
        out = [LEVEL_ZERO] * n
        for i in range(n):
            out[i] = const_levels[i].subst_levels_lists(
                enclosing_params, enclosing_levels,
            )
        return decl.levels, out
    return None, None


def _peel_prop_binders(dag, nid, args, env, lparams, llevels, expected_tag):
    out_env = None
    j = len(args) - 1
    while j >= 0:
        if dag.tag(nid) != expected_tag:
            return -1, None
        out_env = _PropEnv(args[j], env, lparams, llevels, True, out_env)
        nid = dag.node_b(nid)
        j -= 1
    return nid, out_env


def _is_prop_type(dag, owns_dag, nid, constants, init_env):
    """Whether `FlatDAG` node ``nid`` has type ``Prop`` (``Sort 0``)."""
    # Stack items are `(current_nid, env, lparams, llevels, checking_type)`:
    #   checking_type=False -> test whether `current` has type `Prop`
    #   checking_type=True  -> test whether `current` reduces to `Sort 0`
    stack = [(nid, init_env, None, None, False)]
    steps = 0
    while stack and steps < 256:
        steps += 1
        current, env, lparams, llevels, checking_type = stack.pop()
        if current < 0:
            continue
        tag = dag.tag(current)
        if tag == _TAG_SORT:
            if checking_type:
                lvl = dag.node_sort_level(current)
                if lparams is not None:
                    assert llevels is not None
                    lvl = lvl.subst_levels_lists(lparams, llevels)
                if lvl.eq(LEVEL_ZERO):
                    return True
        elif tag == _TAG_FVAR:
            if not checking_type:
                ftid = dag.node_fvar_type_id(current)
                if ftid > 0:
                    stack.append((ftid, None, None, None, True))
        elif tag == _TAG_BVAR:
            bid = dag.node_a(current)
            cur_env = env
            while bid > 0 and cur_env is not None:
                cur_env = cur_env.prev
                bid -= 1
            if cur_env is not None:
                if cur_env.is_value:
                    stack.append((
                        cur_env.nid, cur_env.expr_env,
                        cur_env.lparams, cur_env.llevels, checking_type,
                    ))
                elif not checking_type:
                    stack.append((
                        cur_env.nid, cur_env.expr_env,
                        cur_env.lparams, cur_env.llevels, True,
                    ))
        elif tag == _TAG_FORALL:
            if not checking_type:
                # imax(sort_of(A), sort_of(B)) = 0 whenever sort_of(B) = 0,
                # so ∀ (x : A), B is Prop iff B is Prop.
                next_env = _PropEnv(
                    dag.node_a(current), env, lparams, llevels, False, env,
                )
                stack.append((dag.node_b(current), next_env, lparams, llevels, False))
        elif tag == _TAG_CONST:
            decl = constants.get(dag.node_const_name(current), None)
            if decl is not None:
                target_id = (
                    _decl_delta_target_id(dag, owns_dag, decl)
                    if checking_type
                    else _decl_type_id(dag, owns_dag, decl)
                )
                if target_id >= 0:
                    new_lp, new_ll = _const_level_subst(
                        decl, dag.node_const_levels(current), lparams, llevels,
                    )
                    stack.append((target_id, None, new_lp, new_ll, True))
        elif tag == _TAG_APP:
            head, args = dag.unapp_ids(current)
            if dag.tag(head) != _TAG_CONST:
                continue
            decl = constants.get(dag.node_const_name(head), None)
            if decl is None:
                continue
            head_lvls = dag.node_const_levels(head)
            val_id = _decl_delta_target_id(dag, owns_dag, decl)
            if val_id >= 0:
                body_id, val_env = _peel_prop_binders(
                    dag, val_id, args, env, lparams, llevels, _TAG_LAM,
                )
                if body_id >= 0:
                    new_lp, new_ll = _const_level_subst(
                        decl, head_lvls, lparams, llevels,
                    )
                    stack.append((body_id, val_env, new_lp, new_ll, checking_type))
                    continue
            if not checking_type:
                dt_id = _decl_type_id(dag, owns_dag, decl)
                if dt_id >= 0:
                    body_id, dt_env = _peel_prop_binders(
                        dag, dt_id, args, env, lparams, llevels, _TAG_FORALL,
                    )
                    if body_id >= 0:
                        new_lp, new_ll = _const_level_subst(
                            decl, head_lvls, lparams, llevels,
                        )
                        stack.append((body_id, dt_env, new_lp, new_ll, True))
    return False


def _forall_is_quantifier(dag, owns_dag, fa_nid, constants, prop_env):
    """Whether ``fa_nid`` (a `DAG_FORALL`) renders as a ``∀`` quantifier rather
    than an arrow, returning ``(is_forall, body_prop_env)``."""
    ty_nid = dag.node_a(fa_nid)
    body_nid = dag.node_b(fa_nid)
    body_env = _PropEnv(ty_nid, prop_env, None, None, False, prop_env)
    rhs_is_prop = _is_prop_type(dag, owns_dag, body_nid, constants, body_env)
    if not rhs_is_prop:
        return False, body_env
    if _uses_bvar0(dag, body_nid, 0):
        return True, body_env
    return not _is_prop_type(dag, owns_dag, ty_nid, constants, prop_env), body_env
