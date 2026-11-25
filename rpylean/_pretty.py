"""
Pretty-printing of Lean names, binders, expressions, and declarations
using `rpylean._format` and a local bound-variable stack (no AST-copying
`instantiate` walks on printed terms).
"""

from rpylean import _format
from rpylean._format import _RENDER_BUDGET
from rpylean._tokens import (
    BINDER_NAME,
    DECL_NAME,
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
    Name,
    W_App,
    W_Axiom,
    W_BVar,
    W_Const,
    W_Constructor,
    W_Declaration,
    W_Definition,
    W_Expr,
    W_FVar,
    W_ForAll,
    W_FunBase,
    W_Inductive,
    W_LEVEL_ZERO,
    W_Lambda,
    W_Let,
    W_LitNat,
    W_LitStr,
    W_Opaque,
    W_Proj,
    W_Quotient,
    W_Recursor,
    W_Sort,
    W_Theorem,
    syntactic_eq,
)


class _Marker(object):
    """
    Tracks the sub-expression whose rendered span should be reported.

    ``mark`` is the expression (by identity, or for a free variable by
    binding position) to locate when building a ``Format``; ``found``
    records whether the (first) occurrence has been wrapped already.
    Hash-consing means the same interned sub-expression can appear at
    many syntactic positions, so we wrap only the first one seen in
    source order -- the caret then lands where a reader would look for
    it.  A ``mark`` of ``None`` matches nothing.
    """

    _attrs_ = ['mark', 'found']

    def __init__(self, mark):
        self.mark = mark
        self.found = False

    def matches(self, expr):
        mark = self.mark
        if mark is expr:
            return True
        if isinstance(mark, W_FVar) and isinstance(expr, W_FVar):
            return mark.id == expr.id
        return False

    def matches_in_env(self, expr, bvar_env):
        if self.matches(expr):
            return True
        mark = self.mark
        if (isinstance(mark, W_FVar)
                and isinstance(expr, W_BVar)
                and bvar_env is not None
                and expr.id < len(bvar_env)):
            binder = bvar_env[len(bvar_env) - 1 - expr.id]
            return mark.id == (binder._pos_style >> 2)
        return False


#: Shared marker for the common no-mark case (its ``found`` is never set,
#: since a ``None`` mark matches nothing).
_NO_MARK = _Marker(None)


def _marker_for(mark):
    if mark is None:
        return _NO_MARK
    return _Marker(mark)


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


def _spend_budget():
    budget = _RENDER_BUDGET
    if budget.remaining == 0:
        return 0
    if budget.remaining > 0:
        budget.remaining -= 1
        if budget.remaining == 0:
            return -1
    return 1


def _sub_expr(marker, expr, constants, bvar_env):
    """Build the ``Format`` for child expression ``expr``, threading budget,
    diagnostic span marker, and local bound-variable environment."""
    status = _spend_budget()
    if status == 0:
        return _format.NIL
    if status < 0:
        return _format.text(MESSAGE, " …⟨diagnostic truncated⟩")
    if marker.mark is not None and not marker.found:
        if marker.matches_in_env(expr, bvar_env):
            marker.found = True
            return _format.tag(
                _format.MARK_TAG,
                format_expr(expr, constants, marker, bvar_env),
            )
    return format_expr(expr, constants, marker, bvar_env)


def _sub_binder(marker, binder, constants, bvar_env):
    status = _spend_budget()
    if status == 0:
        return _format.NIL
    if status < 0:
        return _format.text(MESSAGE, " …⟨diagnostic truncated⟩")
    if marker.mark is not None and not marker.found and marker.matches(binder):
        marker.found = True
        return _format.tag(
            _format.MARK_TAG,
            format_binder(binder, constants, marker, bvar_env),
        )
    return format_binder(binder, constants, marker, bvar_env)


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


def format_binder(binder, constants, marker, bvar_env=None):
    return _format.concat([
        _format.text(PUNCT, binder.left_bracket()),
        _format.text(BINDER_NAME, binder.name.user_name().str()),
        _format.text(PUNCT, " : "),
        _sub_expr(marker, binder.type, constants, bvar_env),
        _format.text(PUNCT, binder.right_bracket()),
    ])


def _uses_bvar0(expr, depth):
    """Whether ``BVar(depth)`` occurs free in ``expr``."""
    if expr.loose_bvar_range() <= depth:
        return False
    if depth > 256:
        return True
    if isinstance(expr, W_BVar):
        return expr.id == depth
    if isinstance(expr, W_App):
        return _uses_bvar0(expr.fn, depth) or _uses_bvar0(expr.arg, depth)
    if isinstance(expr, W_FunBase):
        return (
            _uses_bvar0(expr.type, depth)
            or _uses_bvar0(expr.body, depth + 1)
        )
    if isinstance(expr, W_Let):
        return (
            _uses_bvar0(expr.type, depth)
            or _uses_bvar0(expr.value, depth)
            or _uses_bvar0(expr.body, depth + 1)
        )
    if isinstance(expr, W_Proj):
        return _uses_bvar0(expr.struct_expr, depth)
    return False


def _shifted_syntactic_eq(e1, shift, e2, depth):
    """Whether ``e1`` (with free BVars >= ``depth`` shifted up by ``shift``)
    is syntactically equal to ``e2``."""
    if shift == 0 or (e1.loose_bvar_range() <= depth and e2.loose_bvar_range() <= depth):
        return syntactic_eq(e1, e2)
    if e1.__class__ is not e2.__class__:
        return False
    if isinstance(e1, W_BVar):
        assert isinstance(e2, W_BVar)
        eid = e1.id + shift if e1.id >= depth else e1.id
        return eid == e2.id
    if isinstance(e1, W_App):
        assert isinstance(e2, W_App)
        return (
            _shifted_syntactic_eq(e1.fn, shift, e2.fn, depth)
            and _shifted_syntactic_eq(e1.arg, shift, e2.arg, depth)
        )
    if isinstance(e1, W_FunBase):
        assert isinstance(e2, W_FunBase)
        return (
            e1.binder_style() == e2.binder_style()
            and syntactic_eq(e1.name, e2.name)
            and _shifted_syntactic_eq(e1.type, shift, e2.type, depth)
            and _shifted_syntactic_eq(e1.body, shift, e2.body, depth + 1)
        )
    if isinstance(e1, W_Let):
        assert isinstance(e2, W_Let)
        return (
            syntactic_eq(e1.name, e2.name)
            and _shifted_syntactic_eq(e1.type, shift, e2.type, depth)
            and _shifted_syntactic_eq(e1.value, shift, e2.value, depth)
            and _shifted_syntactic_eq(e1.body, shift, e2.body, depth + 1)
        )
    if isinstance(e1, W_Proj):
        assert isinstance(e2, W_Proj)
        return (
            e1.struct_name.syntactic_eq(e2.struct_name)
            and e1.field_index == e2.field_index
            and _shifted_syntactic_eq(e1.struct_expr, shift, e2.struct_expr, depth)
        )
    return syntactic_eq(e1, e2)


class _PropEnv(object):
    """Linked environment frame mapping BVar 0 -> `(expr, parent_env)` for
    allocation-free `_is_prop_type` checks without AST-copying `instantiate`."""

    _attrs_ = ['expr', 'expr_env', 'prev']
    _immutable_fields_ = ['expr', 'expr_env', 'prev']

    def __init__(self, expr, expr_env, prev):
        self.expr = expr
        self.expr_env = expr_env
        self.prev = prev


def _prop_env_from_binders(bvar_env):
    env = None
    if bvar_env is not None:
        for b in bvar_env:
            env = _PropEnv(b.type, env, env)
    return env


def _is_prop_type(expr, constants, init_env):
    stack = [(expr, init_env)]
    steps = 0
    while stack and steps < 256:
        steps += 1
        current, env = stack.pop()
        if isinstance(current, W_Sort):
            if current.level.eq(W_LEVEL_ZERO):
                return True
        elif isinstance(current, W_FVar):
            stack.append((current.binder.type, None))
        elif isinstance(current, W_BVar):
            bid = current.id
            cur_env = env
            while bid > 0 and cur_env is not None:
                cur_env = cur_env.prev
                bid -= 1
            if cur_env is not None:
                stack.append((cur_env.expr, cur_env.expr_env))
        elif isinstance(current, W_ForAll):
            # imax(sort_of(A), sort_of(B)) = 0 whenever sort_of(B) = 0,
            # so ∀ (x : A), B is Prop iff B is Prop.
            next_env = _PropEnv(current.type, env, env)
            stack.append((current.body, next_env))
        elif isinstance(current, W_Const):
            decl = constants.get(current.name, None)
            if decl is not None:
                stack.append((decl.type, None))
        elif isinstance(current, W_App):
            head, args = current.unapp()
            if isinstance(head, W_Const):
                decl = constants.get(head.name, None)
                if decl is not None:
                    val = decl.w_kind.get_delta_reduce_target()
                    if val is not None:
                        if decl.levels and len(head.levels) == len(decl.levels):
                            substs = {}
                            for k in range(len(decl.levels)):
                                substs[decl.levels[k]] = head.levels[k]
                            val = val.subst_levels(substs)
                        val_env = None
                        j = len(args) - 1
                        while j >= 0 and isinstance(val, W_Lambda):
                            val_env = _PropEnv(args[j], env, val_env)
                            val = val.body
                            j -= 1
                        stack.append((val, val_env))
                    else:
                        decl_type = decl.type
                        dt_env = None
                        j = len(args) - 1
                        while j >= 0 and isinstance(decl_type, W_ForAll):
                            dt_env = _PropEnv(args[j], env, dt_env)
                            decl_type = decl_type.body
                            j -= 1
                        stack.append((decl_type, dt_env))
    return False


def _forall_is_quantifier(fa, constants, prop_env):
    """Whether ``fa`` (a ``W_ForAll``) renders as a ``∀`` quantifier rather
    than an arrow, returning ``(is_forall, body_prop_env)``."""
    body_env = _PropEnv(fa.type, prop_env, prop_env)
    rhs_is_prop = _is_prop_type(fa.body, constants, body_env)
    if not rhs_is_prop:
        return False, body_env
    if _uses_bvar0(fa.body, 0):
        return True, body_env
    return not _is_prop_type(fa.type, constants, prop_env), body_env


def _binder_group_format(group):
    if group[-1].is_default():
        parts = []
        for i, binder in enumerate(group):
            if i > 0:
                parts.append(_format.LINE)
            parts.append(
                _format.text(BINDER_NAME, binder.name.user_name().str()),
            )
        return _format.concat(parts)
    parts = [_format.text(PUNCT, group[-1].left_bracket())]
    for i, binder in enumerate(group):
        if i > 0:
            parts.append(_format.text(PLAIN, " "))
        parts.append(_format.text(BINDER_NAME, binder.name.user_name().str()))
    parts.append(_format.text(PUNCT, group[-1].right_bracket()))
    return _format.concat(parts)


def _forall_binder_group_docs(binders, constants, marker, bvar_env):
    """
    A list of ``Format``s, one per ``∀`` binder group, grouped as Lean
    groups them: runs of adjacent binders with the same binder kind
    (brackets) and an equivalent type collapse into one ``(a b c : T)``.
    Pushes each binder onto ``bvar_env`` after formatting its group's type
    so ``bvar_env`` always reflects the exact enclosing scope.
    """
    docs = []
    i = 0
    n = len(binders)
    while i < n:
        b = binders[i]
        bstyle = b.style()
        j = i + 1
        while (j < n
               and binders[j].style() == bstyle
               and _shifted_syntactic_eq(b.type, j - i, binders[j].type, 0)):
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
        inner.append(_sub_expr(marker, b.type, constants, bvar_env))
        docs.append(_format.concat([
            _format.text(PUNCT, b.left_bracket()),
            _format.fill(_format.nest(2, _format.concat(inner))),
            _format.text(PUNCT, b.right_bracket()),
        ]))
        for k in range(i, j):
            bvar_env.append(binders[k])
        i = j
    return docs


def _format_forall(fa, constants, marker, bvar_env):
    if bvar_env is None:
        bvar_env = []
    prop_env = _prop_env_from_binders(bvar_env)
    is_forall, next_prop_env = _forall_is_quantifier(fa, constants, prop_env)
    if is_forall:
        base_len = len(bvar_env)
        binders = [fa.get_binder()]
        cur = fa.body
        cur_prop_env = next_prop_env
        while isinstance(cur, W_ForAll):
            next_is_forall, cur_prop_env = _forall_is_quantifier(
                cur, constants, cur_prop_env,
            )
            if not next_is_forall:
                break
            binders.append(cur.get_binder())
            cur = cur.body
        body = cur
        parts = [_format.text(KEYWORD, "∀")]
        for group_doc in _forall_binder_group_docs(
            binders, constants, marker, bvar_env,
        ):
            parts.append(_format.LINE)
            parts.append(group_doc)
        parts.append(_format.text(PUNCT, ","))
        parts.append(_format.LINE)
        parts.append(_sub_expr(marker, body, constants, bvar_env))
        del bvar_env[base_len:]
        return _format.fill(_format.nest(2, _format.concat(parts)))

    used = _uses_bvar0(fa.body, 0)
    if fa.is_default_binder() and not used:
        wrap = isinstance(fa.type, W_ForAll)
        inner = _sub_expr(marker, fa.type, constants, bvar_env)
        if wrap:
            lhs = _format.concat([
                _format.text(PUNCT, "("),
                inner,
                _format.text(PUNCT, ")"),
            ])
        else:
            lhs = inner
    elif fa.is_instance_binder() and not used and fa.name.has_macro_scopes():
        lhs = _format.concat([
            _format.text(PUNCT, "["),
            _sub_expr(marker, fa.type, constants, bvar_env),
            _format.text(PUNCT, "]"),
        ])
    else:
        lhs = _sub_binder(marker, fa.get_binder(), constants, bvar_env)
    head = _format.concat([lhs, _format.text(OPERATOR, " →")])
    bvar_env.append(fa.get_binder())
    body_fmt = _sub_expr(marker, fa.body, constants, bvar_env)
    bvar_env.pop()
    return _format.group(_format.concat([
        head,
        _format.nest(2, _format.append(_format.LINE, body_fmt)),
    ]))


def _format_lambda_parts(lam, constants, marker, bvar_env):
    if bvar_env is None:
        bvar_env = []
    base_len = len(bvar_env)
    binders = []
    binder_used = []
    current = lam
    while isinstance(current, W_Lambda):
        binders.append(current.get_binder())
        binder_used.append(_uses_bvar0(current.body, 0))
        current = current.body

    binder_docs = []
    current_group, last_style = [], binders[0].style()
    for i, binder in enumerate(binders):
        bstyle = binder.style()
        if binder.is_instance():
            if current_group:
                binder_docs.append(_binder_group_format(current_group))
                current_group = []
            if binder_used[i]:
                binder_docs.append(
                    format_binder(binder, constants, marker, bvar_env),
                )
            else:
                binder_docs.append(_format.concat([
                    _format.text(PUNCT, "["),
                    _sub_expr(marker, binder.type, constants, bvar_env),
                    _format.text(PUNCT, "]"),
                ]))
            last_style = -1
        elif bstyle != last_style and current_group:
            binder_docs.append(_binder_group_format(current_group))
            current_group, last_style = [binder], bstyle
        else:
            current_group.append(binder)
            last_style = bstyle
        bvar_env.append(binder)
    if current_group:
        binder_docs.append(_binder_group_format(current_group))

    binder_doc = _format.NIL
    for i, doc in enumerate(binder_docs):
        if i > 0:
            binder_doc = _format.append(binder_doc, _format.LINE)
        binder_doc = _format.append(binder_doc, doc)

    body_fmt = _sub_expr(marker, current, constants, bvar_env)
    del bvar_env[base_len:]
    return binder_doc, body_fmt


def _format_lambda(lam, constants, marker, bvar_env):
    binder_doc, body_fmt = _format_lambda_parts(
        lam, constants, marker, bvar_env,
    )
    return _format.concat([
        _format.text(KEYWORD, "fun"),
        _format.text(PLAIN, " "),
        _format.fill(_format.nest(4, binder_doc)),
        _format.text(OPERATOR, " ↦"),
        _format.group(_format.nest(2, _format.append(_format.LINE, body_fmt))),
    ])


def _format_lambda_splice(lam, constants, marker, bvar_env):
    binder_doc, body_fmt = _format_lambda_parts(
        lam, constants, marker, bvar_env,
    )
    return _format.concat([
        _format.text(KEYWORD, "fun"),
        _format.text(PLAIN, " "),
        _format.fill(_format.nest(2, binder_doc)),
        _format.text(OPERATOR, " ↦"),
        _format.LINE,
        body_fmt,
    ])


def _format_let(expr, constants, marker, bvar_env):
    if bvar_env is None:
        bvar_env = []
    val_fmt = _sub_expr(marker, expr.value, constants, bvar_env)
    bvar_env.append(expr.name.binder(type=expr.type))
    body_fmt = _sub_expr(marker, expr.body, constants, bvar_env)
    bvar_env.pop()
    return _format.concat([
        _format.text(KEYWORD, "let"),
        _format.text(PLAIN, " "),
        _format.text(BINDER_NAME, expr.name.str()),
        _format.text(OPERATOR, " :="),
        _format.group(_format.nest(2, _format.append(_format.LINE, val_fmt))),
        _format.text(PLAIN, "\n"),
        body_fmt,
    ])


def _format_proj(expr, constants, marker, bvar_env):
    mark_whole = (
        marker.mark is not None
        and not marker.found
        and marker.matches_in_env(expr.struct_expr, bvar_env)
    )
    decl = constants.get(expr.struct_name, None)
    field_name = None
    if decl is not None:
        field_name = decl.w_kind.field_name(expr.field_index)
    if field_name is None:
        field_name = "%d" % expr.field_index
    needs_parens = isinstance(expr.struct_expr, W_App)
    if mark_whole:
        marker.found = True
        inner = _sub_expr(_NO_MARK, expr.struct_expr, constants, bvar_env)
    else:
        inner = _sub_expr(marker, expr.struct_expr, constants, bvar_env)
    parts = []
    if needs_parens:
        parts.append(_format.text(PUNCT, "("))
    parts.append(inner)
    if needs_parens:
        parts.append(_format.text(PUNCT, ")"))
    parts.append(_format.text(PUNCT, "."))
    parts.append(_format.text(DECL_NAME, field_name))
    result = _format.concat(parts)
    if mark_whole:
        result = _format.tag(_format.MARK_TAG, result)
    return result


def _app_explicit_mask(decl_type, args):
    """Determine which arguments in ``args`` (stored reversed) correspond to
    explicit (`default`) binders of ``decl_type`` without AST-copying."""
    n = len(args)
    mask = []
    # Bound-arg stack: maps BVar(0) -> arg (closest bound first) when a
    # polymorphic return type reduces directly to an earlier argument.
    bound = []
    cur = decl_type
    for j in range(n - 1, -1, -1):
        if isinstance(cur, W_BVar) and cur.id < len(bound):
            cur = bound[len(bound) - 1 - cur.id]
            bound = []
        if isinstance(cur, W_ForAll):
            mask.append(cur.is_default_binder())
            bound.append(args[j])
            cur = cur.body
        else:
            mask.append(True)
    for m in mask:
        if not m:
            return mask
    return None


def _format_app(expr, constants, marker, bvar_env):
    current, args = expr.unapp()
    explicit_mask = None
    head_fmt = None
    if isinstance(current, W_Const):
        decl = constants.get(current.name, None)
        if decl is not None:
            explicit_mask = _app_explicit_mask(decl.type, args)
            if explicit_mask is not None:
                head_fmt = _format.text(DECL_NAME, current.name.str())

    if head_fmt is None:
        wrap_fn = isinstance(current, W_Lambda)
        inner = _sub_expr(marker, current, constants, bvar_env)
        if wrap_fn:
            head_fmt = _format.concat([
                _format.text(PUNCT, "("),
                inner,
                _format.text(PUNCT, ")"),
            ])
        else:
            head_fmt = inner

    parts = [head_fmt]
    n = len(args)
    for idx in range(n - 1, -1, -1):
        arg = args[idx]
        if explicit_mask is not None:
            mask_idx = n - 1 - idx
            if not explicit_mask[mask_idx]:
                continue
        if idx == 0 and isinstance(arg, W_Lambda):
            parts.append(_format.append(
                _format.LINE,
                _format_lambda_splice(arg, constants, marker, bvar_env),
            ))
            continue
        needs_parens = (
            (idx == 0 and (isinstance(arg, W_App) or isinstance(arg, W_ForAll)))
            or (idx > 0 and (isinstance(arg, W_FunBase) or isinstance(arg, W_App)))
        )
        arg_fmt = _sub_expr(marker, arg, constants, bvar_env)
        if needs_parens:
            arg_fmt = _format.concat([
                _format.text(PUNCT, "("),
                arg_fmt,
                _format.text(PUNCT, ")"),
            ])
        parts.append(_format.append(_format.LINE, arg_fmt))

    return _format.fill(_format.nest(2, _format.concat(parts)))


def format_expr(expr, constants, marker, bvar_env=None):
    """Build a ``Format`` document for any `W_Expr`."""
    if isinstance(expr, W_App):
        return _format_app(expr, constants, marker, bvar_env)
    if isinstance(expr, W_Const):
        return name_with_levels_format(expr.name, [])
    if isinstance(expr, W_BVar):
        env_len = 0 if bvar_env is None else len(bvar_env)
        if expr.id < env_len:
            b = bvar_env[env_len - 1 - expr.id]
            return _format.text(BINDER_NAME, b.name.user_name().str())
        return _format.text(BINDER_NAME, "#%d" % (expr.id - env_len))
    if isinstance(expr, W_FVar):
        return _format.text(BINDER_NAME, expr.str())
    if isinstance(expr, W_ForAll):
        return _format_forall(expr, constants, marker, bvar_env)
    if isinstance(expr, W_Lambda):
        return _format_lambda(expr, constants, marker, bvar_env)
    if isinstance(expr, W_Sort):
        return _format.text(SORT, expr.str())
    if isinstance(expr, W_Let):
        return _format_let(expr, constants, marker, bvar_env)
    if isinstance(expr, W_Proj):
        return _format_proj(expr, constants, marker, bvar_env)
    if isinstance(expr, W_LitNat):
        return _format.text(LITERAL, expr.str())
    if isinstance(expr, W_LitStr):
        return _format.text(LITERAL, expr.str())
    return _format.text(PLAIN, expr.str())


def _decl_signature_format(keyword, name, levels, type, constants, marker):
    return _format.concat([
        _format.text(KEYWORD, keyword),
        _format.text(PLAIN, " "),
        name_with_levels_format(name, levels),
        _format.text(PUNCT, " : "),
        _sub_expr(marker, type, constants, None),
    ])


def _decl_with_value_format(keyword, name, levels, type, value, constants, marker):
    head = _format.concat([
        _format.text(KEYWORD, keyword),
        _format.text(PLAIN, " "),
        name_with_levels_format(name, levels),
        _format.text(PUNCT, " : "),
        _sub_expr(marker, type, constants, None),
        _format.text(OPERATOR, " :="),
    ])
    return _format.concat([
        head,
        _format.nest(2, _format.append(
            _format.text(PLAIN, "\n"),
            _sub_expr(marker, value, constants, None),
        )),
    ])


def _constructor_format(ctor_decl, inductive, constants, marker):
    constructor_name = ctor_decl.name
    if constructor_name.parent.syntactic_eq(inductive.name):
        short = constructor_name._part_str()
    else:
        short = constructor_name.str()
    parts = [_format.text(PUNCT, "| "), _format.text(DECL_NAME, short)]
    is_plain_ind = False
    for each in inductive.all:
        if syntactic_eq(ctor_decl.type, each.const()):
            is_plain_ind = True
            break
    if not is_plain_ind:
        parts.append(_format.text(PUNCT, " : "))
        parts.append(_sub_expr(marker, ctor_decl.type, constants, None))
    return _format.concat(parts)


def format_decl(decl, constants, marker):
    """Build a ``Format`` document for any `W_Declaration`."""
    wk = decl.w_kind
    if isinstance(wk, W_Definition):
        return _decl_with_value_format(
            "def", decl.name, decl.levels, decl.type, wk.value,
            constants, marker,
        )
    if isinstance(wk, W_Theorem):
        value = wk.value
        assert value is not None
        return _decl_with_value_format(
            "theorem", decl.name, decl.levels, decl.type, value,
            constants, marker,
        )
    if isinstance(wk, W_Opaque):
        value = wk.value
        assert value is not None
        return _decl_with_value_format(
            "def", decl.name, decl.levels, decl.type, value,
            constants, marker,
        )
    if isinstance(wk, W_Axiom) or isinstance(wk, W_Quotient):
        return _decl_signature_format(
            "axiom", decl.name, decl.levels, decl.type, constants, marker,
        )
    if isinstance(wk, W_Inductive):
        parts = [_decl_signature_format(
            "inductive", decl.name, decl.levels, decl.type, constants, marker,
        )]
        for each in wk.constructors:
            parts.append(_format.text(PLAIN, "\n"))
            parts.append(_constructor_format(each, wk, constants, marker))
        return _format.concat(parts)
    if isinstance(wk, W_Constructor):
        return _decl_signature_format(
            "constructor", decl.name, decl.levels, decl.type, constants, marker,
        )
    if isinstance(wk, W_Recursor):
        return _decl_signature_format(
            "recursor", decl.name, decl.levels, decl.type, constants, marker,
        )
    return _decl_signature_format(
        "axiom", decl.name, decl.levels, decl.type, constants, marker,
    )


def name_tokens(name, constants=None, mark=None, span_holder=None):
    return _tokens_from_format(format_name(name), span_holder)


def binder_tokens(binder, constants, mark=None, span_holder=None):
    return _tokens_from_format(
        format_binder(binder, constants, _marker_for(mark)), span_holder,
    )


def expr_tokens(expr, constants, mark=None, span_holder=None):
    return _tokens_from_format(
        format_expr(expr, constants, _marker_for(mark)), span_holder,
    )


def decl_tokens(decl, constants, mark=None, span_holder=None):
    return _tokens_from_format(
        format_decl(decl, constants, _marker_for(mark)), span_holder,
    )


def tokens(obj, constants, mark=None, span_holder=None):
    """Generic entry point for tests / interactive callers."""
    if isinstance(obj, W_Expr):
        return expr_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, W_Declaration):
        return decl_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Name):
        return name_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Binder):
        return binder_tokens(obj, constants, mark=mark, span_holder=span_holder)
    raise TypeError("cannot render %r" % (obj,))
