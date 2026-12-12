"""
Pretty-printing of Lean names, binders, expressions, and declarations
directly over `FlatDAG` using `rpylean._display._format` and a local
bound-variable stack (no AST-copying `instantiate` walks on printed terms).
"""

from rpython.rlib.objectmodel import not_rpython

from rpylean._display import _format
from rpylean._display._format import _RENDER_BUDGET
from rpylean._display._tokens import (
    BINDER_NAME,
    DECL_NAME,
    FORMAT_PLAIN,
    KEYWORD,
    LEVEL,
    LITERAL,
    MESSAGE,
    NO_SPAN,
    OPERATOR,
    PLAIN,
    PUNCT,
    SORT,
)
from rpylean.objects import (
    Binder,
    DeclKindVisitor,
    Declaration,
    Expr,
    FVar,
    FlatDAG,
    Inductive,
    LEVEL_ZERO,
    Name,
    name_dict,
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

_BINDER_DEFAULT = 0
_BINDER_INSTANCE = 2
_BINDER_LEFT = ["(", "{", "[", "\xe2\xa6\x83"]
_BINDER_RIGHT = [")", "}", "]", "\xe2\xa6\x84"]


class _BinderSlot(object):
    """Lightweight bound-variable frame for formatting `FlatDAG` binders."""

    _attrs_ = ['name', 'style', 'type_nid', 'node_id', 'fvar_id']
    _immutable_fields_ = ['name', 'style', 'type_nid', 'node_id', 'fvar_id']

    def __init__(self, name, style, type_nid, node_id, fvar_id=-1):
        self.name = name
        self.style = style
        self.type_nid = type_nid
        self.node_id = node_id
        self.fvar_id = fvar_id


class _Marker(object):
    """
    Tracks the sub-expression or binder whose rendered span should be reported.

    Hash-consing means the same interned sub-expression can appear at
    many syntactic positions, so we wrap only the first one seen in
    source order -- the caret then lands where a reader would look for
    it. The base class is the no-op marker (shared singleton `_NO_MARK`).
    """

    _attrs_ = []

    def try_claim_node(self, dag, nid, bvar_env):
        return False

    def try_claim_binder(self, node_id):
        return False


class _NodeMarker(_Marker):
    """Matches an interned `FlatDAG` node or binder by node index."""

    _attrs_ = ['mark_nid', 'mark_binder_nid', 'found']

    def __init__(self, mark_nid, mark_binder_nid):
        self.mark_nid = mark_nid
        self.mark_binder_nid = mark_binder_nid
        self.found = False

    def matches_node(self, dag, nid, bvar_env):
        return self.mark_nid >= 0 and nid == self.mark_nid

    def try_claim_node(self, dag, nid, bvar_env):
        if not self.found and self.matches_node(dag, nid, bvar_env):
            self.found = True
            return True
        return False

    def try_claim_binder(self, node_id):
        if (not self.found
                and self.mark_binder_nid >= 0
                and node_id == self.mark_binder_nid):
            self.found = True
            return True
        return False


class _FVarMarker(_NodeMarker):
    """Matches an `FVar` by node id, fvar id, or bound-variable scope slot."""

    _attrs_ = ['fvar_id']

    def __init__(self, mark_nid, fvar_id):
        _NodeMarker.__init__(self, mark_nid, -1)
        self.fvar_id = fvar_id

    def matches_node(self, dag, nid, bvar_env):
        if self.mark_nid >= 0 and nid == self.mark_nid:
            return True
        tag = dag.node_tag(nid)
        if tag == _TAG_FVAR:
            return dag.node_fvar(nid).id == self.fvar_id
        if tag == _TAG_BVAR and bvar_env is not None:
            bid = dag.node_a(nid)
            if 0 <= bid < len(bvar_env):
                slot = bvar_env[len(bvar_env) - 1 - bid]
                return slot.fvar_id == self.fvar_id
        return False


#: Shared marker for the common no-mark case.
_NO_MARK = _Marker()


def _marker_from_dag(dag, mark):
    if mark is None:
        return _NO_MARK
    if isinstance(mark, FVar):
        return _FVarMarker(dag.lookup_interned_expr(mark), mark.id)
    if isinstance(mark, Expr):
        return _NodeMarker(dag.lookup_interned_expr(mark), -1)
    if isinstance(mark, Binder):
        return _NodeMarker(-1, dag.get_intern_mark_binder_nid())
    return _NO_MARK


def _tokens_from_format(fmt, span_holder):
    """
    Render ``fmt`` to a flat token list, recording any marked span.

    ``span_holder``, when given, is a one-element list whose slot is set to
    the ``(start, end)`` token-index range covered by the marked
    sub-expression (see :class:`_Marker`).
    """
    tokens, span = _format.render(fmt, _format.RENDER_WIDTH.width)
    if span_holder is not None and span != NO_SPAN and span_holder[0] == NO_SPAN:
        span_holder[0] = span
    return tokens


def _spend_budget_placeholder():
    budget = _RENDER_BUDGET
    if budget.remaining == 0:
        return _format.NIL
    if budget.remaining > 0:
        budget.remaining -= 1
        if budget.remaining == 0:
            return _format.text(MESSAGE, " …⟨diagnostic truncated⟩")
    return None


def _parens(inner):
    return _format.concat([
        _format.text(PUNCT, "("),
        inner,
        _format.text(PUNCT, ")"),
    ])


#: Parenthesization contexts bitmask for `_prec_of`.
_P_PROJ = 1
_P_ARROW_LHS = 2
_P_APP_HEAD = 4
_P_APP_LAST = 8
_P_APP_MID = 16


def _prec_of(dag, nid):
    """Parenthesization bitmask for `FlatDAG` node ``nid``."""
    tag = dag.node_tag(nid)
    if tag == _TAG_APP:
        return _P_PROJ | _P_APP_LAST | _P_APP_MID
    if tag == _TAG_FORALL:
        return _P_ARROW_LHS | _P_APP_LAST | _P_APP_MID
    if tag == _TAG_LAM:
        return _P_APP_HEAD | _P_APP_MID
    return 0


def _sort_level_str(level):
    """Pretty format a universe `Level` as a `Sort`/`Type`/`Prop` string."""
    text, balance = level.pretty_parts()
    if balance == 0:
        if not text:
            return "Prop"
        prefix = "Sort"
    else:
        prefix, balance = "Type", balance - 1
    if not text:
        if balance == 0:
            return "Type"
        return "%s %s" % (prefix, balance)
    if balance == 0:
        return "%s %s" % (prefix, text)
    return "%s (%s + %s)" % (prefix, text, balance)


def name_with_levels(name, levels):
    pretty = name.str()
    if not levels:
        return pretty
    strs = []
    for level in levels:
        each = level.str()
        strs.append(each if each else "0")
    return "%s.{%s}" % (pretty, ", ".join(strs))


def name_with_levels_format(name, levels):
    """A ``Format`` for a declaration name with optional universe levels."""
    result = _format.text(DECL_NAME, name.user_name().str())
    if levels:
        result = _format.append(result, _format.text(PUNCT, ".{"))
        for i, level in enumerate(levels):
            if i > 0:
                result = _format.append(result, _format.text(PUNCT, ", "))
            each = level.str()
            result = _format.append(
                result, _format.text(LEVEL, each if each else "0"),
            )
        result = _format.append(result, _format.text(PUNCT, "}"))
    return result


def format_name(name):
    """A ``Format`` for ``name`` (displaying the user-facing prefix)."""
    return _format.text(DECL_NAME, name.user_name().str())


def _dag_has_bvar_lt_iter(dag, nid, k, depth):
    stack = [(nid, depth)]
    seen = None
    steps = 0
    while stack:
        cur, d = stack.pop()
        if dag.node_lbr(cur) <= d:
            continue
        if d > 256:
            return True
        tag = dag.node_tag(cur)
        if tag == _TAG_BVAR:
            bid = dag.node_a(cur)
            if d <= bid < d + k:
                return True
            continue
        steps += 1
        if steps > 8:
            if seen is None:
                seen = {}
            key = (cur, d)
            if key in seen:
                continue
            if len(seen) >= 8192:
                return True
            seen[key] = True
        if tag == _TAG_APP:
            stack.append((dag.node_b(cur), d))
            stack.append((dag.node_a(cur), d))
        elif tag == _TAG_LAM or tag == _TAG_FORALL:
            stack.append((dag.node_b(cur), d + 1))
            stack.append((dag.node_a(cur), d))
        elif tag == _TAG_LET:
            stack.append((dag.node_let_body(cur), d + 1))
            stack.append((dag.node_let_value(cur), d))
            stack.append((dag.node_a(cur), d))
        elif tag == _TAG_PROJ:
            stack.append((dag.node_a(cur), d))
    return False


def dag_has_bvar_lt(dag, nid, k, depth):
    """Whether `FlatDAG` node ``nid`` contains a bound variable referring to
    indices ``[depth, depth + k)``."""
    if k <= 0 or dag.node_lbr(nid) <= depth:
        return False
    while dag.node_tag(nid) == _TAG_PROJ:
        nid = dag.node_a(nid)
        if dag.node_lbr(nid) <= depth:
            return False
    tag = dag.node_tag(nid)
    if tag == _TAG_BVAR:
        bid = dag.node_a(nid)
        return depth <= bid < depth + k
    if tag == _TAG_APP:
        fn = dag.node_a(nid)
        arg = dag.node_b(nid)
        if dag.node_lbr(fn) <= depth:
            if dag.node_tag(arg) == _TAG_BVAR:
                bid = dag.node_a(arg)
                return depth <= bid < depth + k
        elif dag.node_lbr(arg) <= depth:
            if dag.node_tag(fn) == _TAG_BVAR:
                bid = dag.node_a(fn)
                return depth <= bid < depth + k
    return _dag_has_bvar_lt_iter(dag, nid, k, depth)


def _uses_bvar0(dag, nid, depth):
    """Whether ``BVar(depth)`` occurs free in `FlatDAG` node ``nid``."""
    return dag_has_bvar_lt(dag, nid, 1, depth)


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
        if a == b and (shift == 0 or dag.node_lbr(a) <= d):
            continue
        ta = dag.node_tag(a)
        tb = dag.node_tag(b)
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
                    or not dag.node_binder_name(a).syntactic_eq(
                        dag.node_binder_name(b),
                    )):
                return False
            stack.append((dag.node_b(a), dag.node_b(b), d + 1))
            stack.append((dag.node_a(a), dag.node_a(b), d))
        elif ta == _TAG_LET:
            if not dag.node_binder_name(a).syntactic_eq(dag.node_binder_name(b)):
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


@not_rpython
def expr_has_bvar_lt(e, k, depth):
    """Test helper: whether AST ``e`` contains a BVar in ``[depth, depth + k)``."""
    tmp = FlatDAG.new_interning(64)
    try:
        nid = tmp.intern_expr(e, allow_fvar=True)
        return dag_has_bvar_lt(tmp, nid, k, depth)
    finally:
        tmp.free()


@not_rpython
def _shifted_syntactic_eq(e1, shift, e2, depth):
    """Test helper: shifted syntactic equality on AST `Expr`s."""
    tmp = FlatDAG.new_interning(64)
    tmp.enable_binder_names()
    try:
        n1 = tmp.intern_expr(e1, allow_fvar=True)
        n2 = tmp.intern_expr(e2, allow_fvar=True)
        return _dag_shifted_syntactic_eq(tmp, n1, shift, n2, depth)
    finally:
        tmp.free()


def _decl_type_id(dag, owns_dag, decl):
    if owns_dag:
        if decl.type is not None:
            return dag.intern_expr(decl.type, allow_fvar=True)
        return -1
    return decl.type_id


def _decl_delta_target_id(dag, owns_dag, decl):
    if owns_dag:
        val = decl.kind.get_delta_reduce_target()
        if val is not None:
            return dag.intern_expr(val, allow_fvar=True)
        return -1
    return decl.kind.get_delta_reduce_target_id()


def _decl_value_id(dag, owns_dag, decl):
    if owns_dag:
        val = decl.kind.get_value()
        if val is not None:
            return dag.intern_expr(val, allow_fvar=True)
        return -1
    return decl.kind.get_value_id()


class _PropEnv(object):
    """Linked environment frame mapping BVar 0 -> `(nid, expr_env, expr_lsubst, is_value)`
    for allocation-free `_is_prop_type` checks without AST-copying
    `instantiate`.

    When ``is_value`` is False, ``nid`` is the *type* of the bound variable;
    when True, ``nid`` is the *value* substituted for it.
    """

    _attrs_ = ['nid', 'expr_env', 'expr_lsubst', 'is_value', 'prev']
    _immutable_fields_ = ['nid', 'expr_env', 'expr_lsubst', 'is_value', 'prev']

    def __init__(self, nid, expr_env, expr_lsubst, is_value, prev):
        self.nid = nid
        self.expr_env = expr_env
        self.expr_lsubst = expr_lsubst
        self.is_value = is_value
        self.prev = prev


def _prop_env_from_binders(bvar_env):
    env = None
    if bvar_env is not None:
        for slot in bvar_env:
            env = _PropEnv(slot.type_nid, env, None, False, env)
    return env


def _const_level_subst(decl, const_levels, enclosing_lsubst):
    if decl.levels and len(const_levels) == len(decl.levels):
        substs = {}
        for k in range(len(decl.levels)):
            lv = const_levels[k]
            if enclosing_lsubst is not None:
                lv = lv.subst_levels(enclosing_lsubst)
            substs[decl.levels[k]] = lv
        return substs
    return None


def _peel_prop_binders(dag, nid, args, env, lsubst, expected_tag):
    out_env = None
    j = len(args) - 1
    while j >= 0:
        if dag.node_tag(nid) != expected_tag:
            return -1, None
        out_env = _PropEnv(args[j], env, lsubst, True, out_env)
        nid = dag.node_b(nid)
        j -= 1
    return nid, out_env


def _is_prop_type(dag, owns_dag, nid, constants, init_env):
    """Whether `FlatDAG` node ``nid`` has type ``Prop`` (``Sort 0``)."""
    # Stack items are `(current_nid, env, lsubst, checking_type)`:
    #   checking_type=False -> test whether `current` has type `Prop`
    #   checking_type=True  -> test whether `current` reduces to `Sort 0`
    stack = [(nid, init_env, None, False)]
    steps = 0
    while stack and steps < 256:
        steps += 1
        current, env, lsubst, checking_type = stack.pop()
        if current < 0:
            continue
        tag = dag.node_tag(current)
        if tag == _TAG_SORT:
            if checking_type:
                lvl = dag.node_sort_level(current)
                if lsubst is not None:
                    lvl = lvl.subst_levels(lsubst)
                if lvl.eq(LEVEL_ZERO):
                    return True
        elif tag == _TAG_FVAR:
            if not checking_type:
                ftid = dag.node_fvar_type_id(current)
                if ftid > 0:
                    stack.append((ftid, None, None, True))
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
                        cur_env.expr_lsubst, checking_type,
                    ))
                elif not checking_type:
                    stack.append((
                        cur_env.nid, cur_env.expr_env,
                        cur_env.expr_lsubst, True,
                    ))
        elif tag == _TAG_FORALL:
            if not checking_type:
                # imax(sort_of(A), sort_of(B)) = 0 whenever sort_of(B) = 0,
                # so ∀ (x : A), B is Prop iff B is Prop.
                next_env = _PropEnv(dag.node_a(current), env, lsubst, False, env)
                stack.append((dag.node_b(current), next_env, lsubst, False))
        elif tag == _TAG_CONST:
            decl = constants.get(dag.node_const_name(current), None)
            if decl is not None:
                if checking_type:
                    val_id = _decl_delta_target_id(dag, owns_dag, decl)
                    if val_id >= 0:
                        new_ls = _const_level_subst(
                            decl, dag.node_const_levels(current), lsubst,
                        )
                        stack.append((val_id, None, new_ls, True))
                else:
                    dt_id = _decl_type_id(dag, owns_dag, decl)
                    if dt_id >= 0:
                        new_ls = _const_level_subst(
                            decl, dag.node_const_levels(current), lsubst,
                        )
                        stack.append((dt_id, None, new_ls, True))
        elif tag == _TAG_APP:
            head, args = dag.unapp_ids(current)
            if dag.node_tag(head) != _TAG_CONST:
                continue
            decl = constants.get(dag.node_const_name(head), None)
            if decl is None:
                continue
            head_lvls = dag.node_const_levels(head)
            val_id = _decl_delta_target_id(dag, owns_dag, decl)
            if val_id >= 0:
                body_id, val_env = _peel_prop_binders(
                    dag, val_id, args, env, lsubst, _TAG_LAM,
                )
                if body_id >= 0:
                    new_ls = _const_level_subst(decl, head_lvls, lsubst)
                    stack.append((body_id, val_env, new_ls, checking_type))
                    continue
            if not checking_type:
                dt_id = _decl_type_id(dag, owns_dag, decl)
                if dt_id >= 0:
                    body_id, dt_env = _peel_prop_binders(
                        dag, dt_id, args, env, lsubst, _TAG_FORALL,
                    )
                    if body_id >= 0:
                        new_ls = _const_level_subst(decl, head_lvls, lsubst)
                        stack.append((body_id, dt_env, new_ls, True))
    return False


def _forall_is_quantifier(dag, owns_dag, fa_nid, constants, prop_env):
    """Whether ``fa_nid`` (a `DAG_FORALL`) renders as a ``∀`` quantifier rather
    than an arrow, returning ``(is_forall, body_prop_env)``."""
    ty_nid = dag.node_a(fa_nid)
    body_nid = dag.node_b(fa_nid)
    body_env = _PropEnv(ty_nid, prop_env, None, False, prop_env)
    rhs_is_prop = _is_prop_type(dag, owns_dag, body_nid, constants, body_env)
    if not rhs_is_prop:
        return False, body_env
    if _uses_bvar0(dag, body_nid, 0):
        return True, body_env
    return not _is_prop_type(dag, owns_dag, ty_nid, constants, prop_env), body_env


def _binder_group_format(group):
    last_style = group[-1].style
    if last_style == _BINDER_DEFAULT:
        parts = []
        for i, slot in enumerate(group):
            if i > 0:
                parts.append(_format.LINE)
            parts.append(
                _format.text(BINDER_NAME, slot.name.user_name().str()),
            )
        return _format.concat(parts)
    parts = [_format.text(PUNCT, _BINDER_LEFT[last_style])]
    for i, slot in enumerate(group):
        if i > 0:
            parts.append(_format.text(PLAIN, " "))
        parts.append(_format.text(BINDER_NAME, slot.name.user_name().str()))
    parts.append(_format.text(PUNCT, _BINDER_RIGHT[last_style]))
    return _format.concat(parts)


def _app_explicit_mask(dag, decl_type_nid, args):
    """Determine which arguments in ``args`` (stored reversed) correspond to
    explicit (`default`) binders of ``decl_type_nid`` without AST-copying."""
    n = len(args)
    mask = []
    # Bound-arg stack: maps BVar(0) -> arg (closest bound first) when a
    # polymorphic return type reduces directly to an earlier argument.
    bound = []
    cur = decl_type_nid
    for j in range(n - 1, -1, -1):
        if dag.node_tag(cur) == _TAG_BVAR:
            bid = dag.node_a(cur)
            if 0 <= bid < len(bound):
                cur = bound[len(bound) - 1 - bid]
                bound = []
        if dag.node_tag(cur) == _TAG_FORALL:
            mask.append(dag.node_sub(cur) == _BINDER_DEFAULT)
            bound.append(args[j])
            cur = dag.node_b(cur)
        else:
            mask.append(True)
    for m in mask:
        if not m:
            return mask
    return None


def _proj_field_name(dag, owns_dag, decl, field_index):
    kind = decl.kind
    if not isinstance(kind, Inductive) or len(kind.constructors) != 1:
        return None
    ctor_tid = _decl_type_id(dag, owns_dag, kind.constructors[0])
    if ctor_tid < 0:
        return None
    target = kind.num_params + field_index
    cur = ctor_tid
    i = 0
    while dag.node_tag(cur) == _TAG_FORALL:
        if i == target:
            return dag.node_binder_name(cur).user_name().str()
        i += 1
        cur = dag.node_b(cur)
    return None


class _ExprFormatter(object):
    """Stateful formatter over `FlatDAG` node indices."""

    _attrs_ = ['dag', 'owns_dag', 'constants', 'marker', 'bvar_env']

    def __init__(self, dag, owns_dag, constants, marker, bvar_env):
        self.dag = dag
        self.owns_dag = owns_dag
        self.constants = constants
        self.marker = marker
        self.bvar_env = bvar_env

    def _slot_for(self, nid):
        dag = self.dag
        return _BinderSlot(
            dag.node_binder_name(nid),
            dag.node_sub(nid),
            dag.node_a(nid),
            nid,
            dag.node_binder_fvar_id(nid),
        )

    def format_one(self, nid):
        dag = self.dag
        tag = dag.node_tag(nid)
        if tag == _TAG_APP:
            return self._format_app(nid)
        if tag == _TAG_CONST:
            return name_with_levels_format(dag.node_const_name(nid), [])
        if tag == _TAG_BVAR:
            bid = dag.node_a(nid)
            bvar_env = self.bvar_env
            env_len = 0 if bvar_env is None else len(bvar_env)
            if 0 <= bid < env_len:
                slot = bvar_env[env_len - 1 - bid]
                return _format.text(BINDER_NAME, slot.name.user_name().str())
            return _format.text(BINDER_NAME, "#%d" % (bid - env_len))
        if tag == _TAG_FVAR:
            return _format.text(BINDER_NAME, dag.node_fvar(nid).str())
        if tag == _TAG_FORALL:
            return self._format_forall(nid)
        if tag == _TAG_LAM:
            return self._format_lambda(nid)
        if tag == _TAG_SORT:
            return _format.text(SORT, _sort_level_str(dag.node_sort_level(nid)))
        if tag == _TAG_LET:
            return self._format_let(nid)
        if tag == _TAG_PROJ:
            return self._format_proj(nid)
        if tag == _TAG_LIT:
            return _format.text(LITERAL, dag.node_lit(nid).str())
        return _format.NIL

    def format_binder_slot(self, slot):
        return _format.concat([
            _format.text(PUNCT, _BINDER_LEFT[slot.style]),
            _format.text(BINDER_NAME, slot.name.user_name().str()),
            _format.text(PUNCT, " : "),
            self.sub_expr(slot.type_nid),
            _format.text(PUNCT, _BINDER_RIGHT[slot.style]),
        ])

    def sub_expr(self, nid):
        trunc = _spend_budget_placeholder()
        if trunc is not None:
            return trunc
        if self.marker.try_claim_node(self.dag, nid, self.bvar_env):
            return _format.tag(_format.MARK_TAG, self.format_one(nid))
        return self.format_one(nid)

    def sub_binder_slot(self, slot):
        trunc = _spend_budget_placeholder()
        if trunc is not None:
            return trunc
        if self.marker.try_claim_binder(slot.node_id):
            return _format.tag(_format.MARK_TAG, self.format_binder_slot(slot))
        return self.format_binder_slot(slot)

    def _ensure_bvar_env(self):
        env = self.bvar_env
        if env is None:
            env = []
            self.bvar_env = env
        return env

    def _forall_binder_group_docs(self, binders, bvar_env):
        """
        A list of ``Format``s, one per ``∀`` binder group, grouped as Lean
        groups them: runs of adjacent binders with the same binder kind
        (brackets) and an equivalent type collapse into one ``(a b c : T)``.
        Pushes each binder onto ``bvar_env`` after formatting its group's type
        so ``bvar_env`` always reflects the exact enclosing scope.
        """
        dag = self.dag
        docs = []
        i = 0
        n = len(binders)
        while i < n:
            b = binders[i]
            bstyle = b.style
            j = i + 1
            while (j < n
                   and binders[j].style == bstyle
                   and _dag_shifted_syntactic_eq(
                       dag, b.type_nid, j - i, binders[j].type_nid, 0,
                   )):
                j += 1
            inner = []
            for k in range(i, j):
                if inner:
                    inner.append(_format.LINE)
                inner.append(
                    _format.text(BINDER_NAME, binders[k].name.user_name().str()),
                )
            inner.append(_format.text(PUNCT, " :"))
            inner.append(_format.LINE)
            inner.append(self.sub_expr(b.type_nid))
            docs.append(_format.concat([
                _format.text(PUNCT, _BINDER_LEFT[bstyle]),
                _format.fill(_format.nest(2, _format.concat(inner))),
                _format.text(PUNCT, _BINDER_RIGHT[bstyle]),
            ]))
            for k in range(i, j):
                bvar_env.append(binders[k])
            i = j
        return docs

    def _format_lambda_parts(self, lam_nid):
        dag = self.dag
        bvar_env = self._ensure_bvar_env()
        base_len = len(bvar_env)
        binders = []
        binder_used = []
        current = lam_nid
        while dag.node_tag(current) == _TAG_LAM:
            binders.append(self._slot_for(current))
            body_nid = dag.node_b(current)
            binder_used.append(_uses_bvar0(dag, body_nid, 0))
            current = body_nid

        binder_docs = []
        current_group, last_style = [], binders[0].style
        for i, slot in enumerate(binders):
            bstyle = slot.style
            if bstyle == _BINDER_INSTANCE:
                if current_group:
                    binder_docs.append(_binder_group_format(current_group))
                    current_group = []
                if binder_used[i]:
                    binder_docs.append(self.sub_binder_slot(slot))
                else:
                    binder_docs.append(_format.concat([
                        _format.text(PUNCT, "["),
                        self.sub_expr(slot.type_nid),
                        _format.text(PUNCT, "]"),
                    ]))
                last_style = -1
            elif bstyle != last_style and current_group:
                binder_docs.append(_binder_group_format(current_group))
                current_group, last_style = [slot], bstyle
            else:
                current_group.append(slot)
                last_style = bstyle
            bvar_env.append(slot)
        if current_group:
            binder_docs.append(_binder_group_format(current_group))

        binder_doc = _format.NIL
        for i, doc in enumerate(binder_docs):
            if i > 0:
                binder_doc = _format.append(binder_doc, _format.LINE)
            binder_doc = _format.append(binder_doc, doc)

        body_fmt = self.sub_expr(current)
        del bvar_env[base_len:]
        return binder_doc, body_fmt

    def format_lambda_splice(self, lam_nid):
        binder_doc, body_fmt = self._format_lambda_parts(lam_nid)
        return _format.concat([
            _format.text(KEYWORD, "fun"),
            _format.text(PLAIN, " "),
            _format.fill(_format.nest(2, binder_doc)),
            _format.text(OPERATOR, " ↦"),
            _format.LINE,
            body_fmt,
        ])

    def _format_app(self, nid):
        dag = self.dag
        current, args = dag.unapp_ids(nid)
        explicit_mask = None
        head_fmt = None
        if dag.node_tag(current) == _TAG_CONST:
            cname = dag.node_const_name(current)
            decl = self.constants.get(cname, None)
            if decl is not None:
                dt_id = _decl_type_id(dag, self.owns_dag, decl)
                if dt_id >= 0:
                    explicit_mask = _app_explicit_mask(dag, dt_id, args)
                    if explicit_mask is not None:
                        head_fmt = _format.text(DECL_NAME, cname.str())
                        if self.marker.try_claim_node(dag, current, self.bvar_env):
                            head_fmt = _format.tag(_format.MARK_TAG, head_fmt)

        if head_fmt is None:
            wrap_fn = (_prec_of(dag, current) & _P_APP_HEAD) != 0
            inner = self.sub_expr(current)
            head_fmt = _parens(inner) if wrap_fn else inner

        parts = [head_fmt]
        n = len(args)
        for idx in range(n - 1, -1, -1):
            arg = args[idx]
            if explicit_mask is not None:
                mask_idx = n - 1 - idx
                if not explicit_mask[mask_idx]:
                    continue
            if idx == 0 and dag.node_tag(arg) == _TAG_LAM:
                claimed = self.marker.try_claim_node(dag, arg, self.bvar_env)
                lam_fmt = self.format_lambda_splice(arg)
                if claimed:
                    lam_fmt = _format.tag(_format.MARK_TAG, lam_fmt)
                parts.append(_format.append(_format.LINE, lam_fmt))
                continue
            paren_bit = _P_APP_LAST if idx == 0 else _P_APP_MID
            needs_parens = (_prec_of(dag, arg) & paren_bit) != 0
            arg_fmt = self.sub_expr(arg)
            if needs_parens:
                arg_fmt = _parens(arg_fmt)
            parts.append(_format.append(_format.LINE, arg_fmt))

        return _format.fill(_format.nest(2, _format.concat(parts)))

    def _format_forall(self, nid):
        dag = self.dag
        bvar_env = self._ensure_bvar_env()
        prop_env = _prop_env_from_binders(bvar_env)
        is_forall, next_prop_env = _forall_is_quantifier(
            dag, self.owns_dag, nid, self.constants, prop_env,
        )
        if is_forall:
            base_len = len(bvar_env)
            binders = [self._slot_for(nid)]
            cur = dag.node_b(nid)
            cur_prop_env = next_prop_env
            while dag.node_tag(cur) == _TAG_FORALL:
                next_is_forall, cur_prop_env = _forall_is_quantifier(
                    dag, self.owns_dag, cur, self.constants, cur_prop_env,
                )
                if not next_is_forall:
                    break
                binders.append(self._slot_for(cur))
                cur = dag.node_b(cur)
            parts = [_format.text(KEYWORD, "∀")]
            for group_doc in self._forall_binder_group_docs(binders, bvar_env):
                parts.append(_format.LINE)
                parts.append(group_doc)
            parts.append(_format.text(PUNCT, ","))
            parts.append(_format.LINE)
            parts.append(self.sub_expr(cur))
            del bvar_env[base_len:]
            return _format.fill(_format.nest(2, _format.concat(parts)))

        ty_nid = dag.node_a(nid)
        body_nid = dag.node_b(nid)
        style = dag.node_sub(nid)
        bname = dag.node_binder_name(nid)
        slot = self._slot_for(nid)
        used = _uses_bvar0(dag, body_nid, 0)
        if style == _BINDER_DEFAULT and not used:
            wrap = (_prec_of(dag, ty_nid) & _P_ARROW_LHS) != 0
            inner = self.sub_expr(ty_nid)
            lhs = _parens(inner) if wrap else inner
        elif style == _BINDER_INSTANCE and not used and bname.has_macro_scopes():
            lhs = _format.concat([
                _format.text(PUNCT, "["),
                self.sub_expr(ty_nid),
                _format.text(PUNCT, "]"),
            ])
        else:
            lhs = self.sub_binder_slot(slot)
        head = _format.concat([lhs, _format.text(OPERATOR, " →")])
        bvar_env.append(slot)
        body_fmt = self.sub_expr(body_nid)
        bvar_env.pop()
        return _format.group(_format.concat([
            head,
            _format.nest(2, _format.append(_format.LINE, body_fmt)),
        ]))

    def _format_lambda(self, nid):
        binder_doc, body_fmt = self._format_lambda_parts(nid)
        return _format.concat([
            _format.text(KEYWORD, "fun"),
            _format.text(PLAIN, " "),
            _format.fill(_format.nest(4, binder_doc)),
            _format.text(OPERATOR, " ↦"),
            _format.group(_format.nest(2, _format.append(_format.LINE, body_fmt))),
        ])

    def _format_let(self, nid):
        dag = self.dag
        bvar_env = self._ensure_bvar_env()
        val_fmt = self.sub_expr(dag.node_let_value(nid))
        bname = dag.node_binder_name(nid)
        bvar_env.append(_BinderSlot(bname, _BINDER_DEFAULT, dag.node_a(nid), -1))
        body_fmt = self.sub_expr(dag.node_let_body(nid))
        bvar_env.pop()
        return _format.concat([
            _format.text(KEYWORD, "let"),
            _format.text(PLAIN, " "),
            _format.text(BINDER_NAME, bname.user_name().str()),
            _format.text(OPERATOR, " :="),
            _format.group(_format.nest(2, _format.append(_format.LINE, val_fmt))),
            _format.text(PLAIN, "\n"),
            body_fmt,
        ])

    def _format_proj(self, nid):
        dag = self.dag
        struct_nid = dag.node_a(nid)
        mark_whole = self.marker.try_claim_node(dag, struct_nid, self.bvar_env)
        sname = dag.node_proj_struct_name(nid)
        fidx = dag.node_proj_field_index(nid)
        decl = self.constants.get(sname, None)
        field_name = None
        if decl is not None:
            field_name = _proj_field_name(dag, self.owns_dag, decl, fidx)
        if field_name is None:
            field_name = "%d" % fidx
        needs_parens = (_prec_of(dag, struct_nid) & _P_PROJ) != 0
        inner = self.sub_expr(struct_nid)
        result = _format.concat([
            _parens(inner) if needs_parens else inner,
            _format.text(PUNCT, "."),
            _format.text(DECL_NAME, field_name),
        ])
        if mark_whole:
            result = _format.tag(_format.MARK_TAG, result)
        return result


class _DeclFormatter(DeclKindVisitor):
    """Double-dispatch formatter over `DeclarationKind` subclasses."""

    _attrs_ = ['decl', 'fmt', 'result']

    def __init__(self, decl, dag, owns_dag, constants, marker):
        self.decl = decl
        self.fmt = _ExprFormatter(dag, owns_dag, constants, marker, None)
        self.result = _format.NIL

    def _type_id(self, decl):
        return _decl_type_id(self.fmt.dag, self.fmt.owns_dag, decl)

    def _value_id(self, decl):
        return _decl_value_id(self.fmt.dag, self.fmt.owns_dag, decl)

    def _signature(self, keyword):
        decl = self.decl
        return _format.concat([
            _format.text(KEYWORD, keyword),
            _format.text(PLAIN, " "),
            name_with_levels_format(decl.name, decl.levels),
            _format.text(PUNCT, " : "),
            self.fmt.sub_expr(self._type_id(decl)),
        ])

    def _with_value(self, keyword, val_nid):
        return _format.concat([
            self._signature(keyword),
            _format.text(OPERATOR, " :="),
            _format.nest(2, _format.append(
                _format.text(PLAIN, "\n"),
                self.fmt.sub_expr(val_nid),
            )),
        ])

    def _optional_value(self, keyword, val_nid):
        if val_nid < 0:
            return self._signature(keyword)
        return self._with_value(keyword, val_nid)

    def _constructor_format(self, ctor_decl, inductive):
        constructor_name = ctor_decl.name
        if constructor_name.parent.syntactic_eq(inductive.name):
            short = constructor_name.part_str()
        else:
            short = constructor_name.str()
        parts = [_format.text(PUNCT, "| "), _format.text(DECL_NAME, short)]
        dag = self.fmt.dag
        ctor_tid = self._type_id(ctor_decl)
        is_plain_ind = False
        if (ctor_tid >= 0
                and dag.node_tag(ctor_tid) == _TAG_CONST
                and dag.node_sub(ctor_tid) == 0):
            cname = dag.node_const_name(ctor_tid)
            for each in inductive.all:
                if cname.syntactic_eq(each):
                    is_plain_ind = True
                    break
        if not is_plain_ind:
            parts.append(_format.text(PUNCT, " : "))
            parts.append(self.fmt.sub_expr(ctor_tid))
        return _format.concat(parts)

    def visit_definition(self, kind):
        self.result = self._with_value("def", self._value_id(self.decl))

    def visit_theorem(self, kind):
        self.result = self._optional_value("theorem", self._value_id(self.decl))

    def visit_opaque(self, kind):
        self.result = self._optional_value("def", self._value_id(self.decl))

    def visit_axiom(self, kind):
        self.result = self._signature("axiom")

    def visit_quotient(self, kind):
        self.result = self._signature("axiom")

    def visit_inductive(self, kind):
        parts = [self._signature("inductive")]
        for each in kind.constructors:
            parts.append(_format.text(PLAIN, "\n"))
            parts.append(self._constructor_format(each, kind))
        self.result = _format.concat(parts)

    def visit_constructor(self, kind):
        self.result = self._signature("constructor")

    def visit_recursor(self, kind):
        self.result = self._signature("recursor")


def _intern_decl_for_pretty(tmp, decl, mark_binder):
    if decl.type is not None:
        tmp.intern_expr(decl.type, allow_fvar=True, mark_binder=mark_binder)
    val = decl.kind.get_value()
    if val is not None:
        tmp.intern_expr(val, allow_fvar=True, mark_binder=mark_binder)
    kind = decl.kind
    if isinstance(kind, Inductive):
        for ctor in kind.constructors:
            if ctor.type is not None:
                tmp.intern_expr(
                    ctor.type, allow_fvar=True, mark_binder=mark_binder,
                )


def _can_format_decl_directly(decl, dag, mark):
    if dag is None or mark is not None or decl.type_id < 0:
        return False
    kind = decl.kind
    if isinstance(kind, Inductive):
        for ctor in kind.constructors:
            if ctor.type_id < 0:
                return False
    return True


def format_decl(decl, constants, marker, dag, owns_dag):
    """Build a ``Format`` document for any `Declaration`."""
    formatter = _DeclFormatter(decl, dag, owns_dag, constants, marker)
    decl.kind.accept(formatter)
    return formatter.result


_EMPTY_CONSTANTS = name_dict()


def name_tokens(name, constants=None, mark=None, span_holder=None):
    return _tokens_from_format(format_name(name), span_holder)


def binder_tokens(binder, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    tmp = FlatDAG.new_interning(64)
    tmp.enable_binder_names()
    try:
        mark_binder = mark if isinstance(mark, Binder) else None
        ty_nid = tmp.intern_expr(
            binder.type, allow_fvar=True, mark_binder=mark_binder,
        )
        marker = _NO_MARK if mark is binder else _marker_from_dag(tmp, mark)
        fmt = _ExprFormatter(tmp, True, constants, marker, None)
        slot = _BinderSlot(
            binder.name, binder.style(), ty_nid, -1, binder.fvar_id(),
        )
        doc = fmt.format_binder_slot(slot)
        if mark is binder:
            doc = _format.tag(_format.MARK_TAG, doc)
        return _tokens_from_format(doc, span_holder)
    finally:
        tmp.free()


def expr_tokens(expr, constants=None, mark=None, span_holder=None, dag=None, nid=-1):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    if dag is not None and nid >= 0 and mark is None:
        fmt = _ExprFormatter(dag, False, constants, _NO_MARK, None)
        return _tokens_from_format(fmt.sub_expr(nid), span_holder)
    tmp = FlatDAG.new_interning(64)
    tmp.enable_binder_names()
    try:
        mark_binder = mark if isinstance(mark, Binder) else None
        root_nid = tmp.intern_expr(
            expr, allow_fvar=True, mark_binder=mark_binder,
        )
        marker = _marker_from_dag(tmp, mark)
        fmt = _ExprFormatter(tmp, True, constants, marker, None)
        return _tokens_from_format(fmt.sub_expr(root_nid), span_holder)
    finally:
        tmp.free()


def decl_tokens(decl, constants=None, mark=None, span_holder=None, dag=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    if _can_format_decl_directly(decl, dag, mark):
        return _tokens_from_format(
            format_decl(decl, constants, _NO_MARK, dag, False), span_holder,
        )
    tmp = FlatDAG.new_interning(64)
    tmp.enable_binder_names()
    try:
        mark_binder = mark if isinstance(mark, Binder) else None
        _intern_decl_for_pretty(tmp, decl, mark_binder)
        marker = _marker_from_dag(tmp, mark)
        return _tokens_from_format(
            format_decl(decl, constants, marker, tmp, True), span_holder,
        )
    finally:
        tmp.free()


@not_rpython
def tokens(obj, constants=None, mark=None, span_holder=None, dag=None):
    """Generic entry point for tests / interactive callers."""
    if isinstance(obj, Expr):
        return expr_tokens(obj, constants, mark=mark, span_holder=span_holder, dag=dag)
    if isinstance(obj, Declaration):
        return decl_tokens(obj, constants, mark=mark, span_holder=span_holder, dag=dag)
    if isinstance(obj, Name):
        return name_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Binder):
        return binder_tokens(obj, constants, mark=mark, span_holder=span_holder)
    raise TypeError("cannot render %r" % (obj,))


@not_rpython
def pretty(obj, constants=None, width=None, dag=None):
    """Render a `Name`, `Binder`, `Expr`, or `Declaration` as a plain string."""
    if width is not None:
        with _format.using_width(width):
            return FORMAT_PLAIN(tokens(obj, constants, dag=dag))
    return FORMAT_PLAIN(tokens(obj, constants, dag=dag))
