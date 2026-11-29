"""
Pretty-printing of Lean names, binders, expressions, and declarations
using `rpylean._display._format` and a local bound-variable stack (no AST-copying
`instantiate` walks on printed terms).
"""

from rpython.rlib.objectmodel import not_rpython, r_dict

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
    Name,
    App,
    Axiom,
    BVar,
    Const,
    Constructor,
    Declaration,
    Definition,
    Expr,
    FVar,
    ForAll,
    FunBase,
    Inductive,
    LEVEL_ZERO,
    Lambda,
    Let,
    LitNat,
    LitStr,
    Opaque,
    Proj,
    Quotient,
    Recursor,
    Sort,
    Theorem,
    expr_has_bvar_lt,
    name_dict,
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
        if isinstance(mark, FVar) and isinstance(expr, FVar):
            return mark.id == expr.id
        return False

    def matches_in_env(self, expr, bvar_env):
        if self.matches(expr):
            return True
        mark = self.mark
        if (isinstance(mark, FVar)
                and isinstance(expr, BVar)
                and bvar_env is not None
                and 0 <= expr.id < len(bvar_env)):
            binder = bvar_env[len(bvar_env) - 1 - expr.id]
            return mark.id == binder.fvar_id()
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
    return expr_has_bvar_lt(expr, 1, depth)


def _shifted_eq_key_eq(a, b):
    return a[0] is b[0] and a[1] is b[1] and a[2] == b[2]


def _shifted_eq_key_hash(k):
    return (k[0].hash() * 1000003) ^ (k[1].hash() * 31) ^ k[2]


def _shifted_syntactic_eq(e1, shift, e2, depth):
    """Whether ``e1`` (with free BVars >= ``depth`` shifted up by ``shift``)
    is syntactically equal to ``e2``."""
    if shift == 0:
        return syntactic_eq(e1, e2)
    stack = [(e1, e2, depth)]
    seen = None
    steps = 0
    while stack:
        a, b, d = stack.pop()
        if a.loose_bvar_range() <= d and b.loose_bvar_range() <= d:
            if not syntactic_eq(a, b):
                return False
            continue
        if a.__class__ is not b.__class__:
            return False
        if isinstance(a, BVar):
            assert isinstance(b, BVar)
            aid = a.id + shift if a.id >= d else a.id
            if aid != b.id:
                return False
            continue
        steps += 1
        if steps > 16:
            if seen is None:
                seen = r_dict(_shifted_eq_key_eq, _shifted_eq_key_hash)
            key = (a, b, d)
            if key in seen:
                continue
            if len(seen) >= 4096:
                return False
            seen[key] = True
        if isinstance(a, App):
            assert isinstance(b, App)
            stack.append((a.arg, b.arg, d))
            stack.append((a.fn, b.fn, d))
        elif isinstance(a, FunBase):
            assert isinstance(b, FunBase)
            if (a.binder_style() != b.binder_style()
                    or not syntactic_eq(a.name, b.name)):
                return False
            stack.append((a.body, b.body, d + 1))
            stack.append((a.type, b.type, d))
        elif isinstance(a, Let):
            assert isinstance(b, Let)
            if not syntactic_eq(a.name, b.name):
                return False
            stack.append((a.body, b.body, d + 1))
            stack.append((a.value, b.value, d))
            stack.append((a.type, b.type, d))
        elif isinstance(a, Proj):
            assert isinstance(b, Proj)
            if (not a.struct_name.syntactic_eq(b.struct_name)
                    or a.field_index != b.field_index):
                return False
            stack.append((a.struct_expr, b.struct_expr, d))
        else:
            if not syntactic_eq(a, b):
                return False
    return True


class _PropEnv(object):
    """Linked environment frame mapping BVar 0 -> `(expr, expr_env, is_value)`
    for allocation-free `_is_prop_type` checks without AST-copying
    `instantiate`.

    When ``is_value`` is False, ``expr`` is the *type* of the bound variable;
    when True, ``expr`` is the *value* substituted for it.
    """

    _attrs_ = ['expr', 'expr_env', 'is_value', 'prev']
    _immutable_fields_ = ['expr', 'expr_env', 'is_value', 'prev']

    def __init__(self, expr, expr_env, is_value, prev):
        self.expr = expr
        self.expr_env = expr_env
        self.is_value = is_value
        self.prev = prev


def _prop_env_from_binders(bvar_env):
    env = None
    if bvar_env is not None:
        for b in bvar_env:
            env = _PropEnv(b.type, env, False, env)
    return env


def _subst_const_levels(expr, decl, const):
    if decl.levels and len(const.levels) == len(decl.levels):
        substs = {}
        for k in range(len(decl.levels)):
            substs[decl.levels[k]] = const.levels[k]
        return expr.subst_levels(substs)
    return expr


def _is_prop_type(expr, constants, init_env):
    """Whether ``expr`` has type ``Prop`` (``Sort 0``)."""
    # Stack items are `(current, env, checking_type)`:
    #   checking_type=False -> test whether `current` has type `Prop`
    #   checking_type=True  -> test whether `current` reduces to `Sort 0`
    stack = [(expr, init_env, False)]
    steps = 0
    while stack and steps < 256:
        steps += 1
        current, env, checking_type = stack.pop()
        if isinstance(current, Sort):
            if checking_type and current.level.eq(LEVEL_ZERO):
                return True
        elif isinstance(current, FVar):
            if not checking_type:
                stack.append((current.binder.type, None, True))
        elif isinstance(current, BVar):
            bid = current.id
            cur_env = env
            while bid > 0 and cur_env is not None:
                cur_env = cur_env.prev
                bid -= 1
            if cur_env is not None:
                if cur_env.is_value:
                    stack.append((cur_env.expr, cur_env.expr_env, checking_type))
                elif not checking_type:
                    stack.append((cur_env.expr, cur_env.expr_env, True))
        elif isinstance(current, ForAll):
            if not checking_type:
                # imax(sort_of(A), sort_of(B)) = 0 whenever sort_of(B) = 0,
                # so ∀ (x : A), B is Prop iff B is Prop.
                next_env = _PropEnv(current.type, env, False, env)
                stack.append((current.body, next_env, False))
        elif isinstance(current, Const):
            decl = constants.get(current.name, None)
            if decl is not None:
                if checking_type:
                    val = decl.kind.get_delta_reduce_target()
                    if val is not None:
                        val = _subst_const_levels(val, decl, current)
                        stack.append((val, None, True))
                else:
                    decl_type = _subst_const_levels(decl.type, decl, current)
                    stack.append((decl_type, None, True))
        elif isinstance(current, App):
            head, args = current.unapp()
            if isinstance(head, Const):
                decl = constants.get(head.name, None)
                if decl is not None:
                    val = decl.kind.get_delta_reduce_target()
                    unfolded = False
                    if val is not None:
                        val = _subst_const_levels(val, decl, head)
                        val_env = None
                        j = len(args) - 1
                        while j >= 0 and isinstance(val, Lambda):
                            val_env = _PropEnv(args[j], env, True, val_env)
                            val = val.body
                            j -= 1
                        if j < 0:
                            stack.append((val, val_env, checking_type))
                            unfolded = True
                    if not unfolded and not checking_type:
                        decl_type = _subst_const_levels(decl.type, decl, head)
                        dt_env = None
                        j = len(args) - 1
                        while j >= 0 and isinstance(decl_type, ForAll):
                            dt_env = _PropEnv(args[j], env, True, dt_env)
                            decl_type = decl_type.body
                            j -= 1
                        if j < 0:
                            stack.append((decl_type, dt_env, True))
    return False


def _forall_is_quantifier(fa, constants, prop_env):
    """Whether ``fa`` (a ``ForAll``) renders as a ``∀`` quantifier rather
    than an arrow, returning ``(is_forall, body_prop_env)``."""
    body_env = _PropEnv(fa.type, prop_env, False, prop_env)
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
        while isinstance(cur, ForAll):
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
        wrap = isinstance(fa.type, ForAll)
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
    while isinstance(current, Lambda):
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
                    _sub_binder(marker, binder, constants, bvar_env),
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
        _format.text(BINDER_NAME, expr.name.user_name().str()),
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
        field_name = decl.kind.field_name(expr.field_index)
    if field_name is None:
        field_name = "%d" % expr.field_index
    needs_parens = isinstance(expr.struct_expr, App)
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
        if isinstance(cur, BVar) and 0 <= cur.id < len(bound):
            cur = bound[len(bound) - 1 - cur.id]
            bound = []
        if isinstance(cur, ForAll):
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
    if isinstance(current, Const):
        decl = constants.get(current.name, None)
        if decl is not None:
            explicit_mask = _app_explicit_mask(decl.type, args)
            if explicit_mask is not None:
                head_fmt = _format.text(DECL_NAME, current.name.str())
                if (marker.mark is not None
                        and not marker.found
                        and marker.matches_in_env(current, bvar_env)):
                    marker.found = True
                    head_fmt = _format.tag(_format.MARK_TAG, head_fmt)

    if head_fmt is None:
        wrap_fn = isinstance(current, Lambda)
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
        if idx == 0 and isinstance(arg, Lambda):
            if (marker.mark is not None
                    and not marker.found
                    and marker.matches_in_env(arg, bvar_env)):
                marker.found = True
                lam_fmt = _format.tag(
                    _format.MARK_TAG,
                    _format_lambda_splice(arg, constants, marker, bvar_env),
                )
            else:
                lam_fmt = _format_lambda_splice(arg, constants, marker, bvar_env)
            parts.append(_format.append(_format.LINE, lam_fmt))
            continue
        needs_parens = (
            (idx == 0 and (isinstance(arg, App) or isinstance(arg, ForAll)))
            or (idx > 0 and (isinstance(arg, FunBase) or isinstance(arg, App)))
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
    """Build a ``Format`` document for any `Expr`."""
    if isinstance(expr, App):
        return _format_app(expr, constants, marker, bvar_env)
    if isinstance(expr, Const):
        return name_with_levels_format(expr.name, [])
    if isinstance(expr, BVar):
        env_len = 0 if bvar_env is None else len(bvar_env)
        if 0 <= expr.id < env_len:
            b = bvar_env[env_len - 1 - expr.id]
            return _format.text(BINDER_NAME, b.name.user_name().str())
        return _format.text(BINDER_NAME, "#%d" % (expr.id - env_len))
    if isinstance(expr, FVar):
        return _format.text(BINDER_NAME, expr.str())
    if isinstance(expr, ForAll):
        return _format_forall(expr, constants, marker, bvar_env)
    if isinstance(expr, Lambda):
        return _format_lambda(expr, constants, marker, bvar_env)
    if isinstance(expr, Sort):
        return _format.text(SORT, expr.str())
    if isinstance(expr, Let):
        return _format_let(expr, constants, marker, bvar_env)
    if isinstance(expr, Proj):
        return _format_proj(expr, constants, marker, bvar_env)
    if isinstance(expr, LitNat):
        return _format.text(LITERAL, expr.str())
    if isinstance(expr, LitStr):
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
        short = constructor_name.part_str()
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
    """Build a ``Format`` document for any `Declaration`."""
    kind = decl.kind
    if isinstance(kind, Definition):
        return _decl_with_value_format(
            "def", decl.name, decl.levels, decl.type, kind.value,
            constants, marker,
        )
    if isinstance(kind, Theorem):
        value = kind.value
        if value is None:
            return _decl_signature_format(
                "theorem", decl.name, decl.levels, decl.type, constants, marker,
            )
        return _decl_with_value_format(
            "theorem", decl.name, decl.levels, decl.type, value,
            constants, marker,
        )
    if isinstance(kind, Opaque):
        value = kind.value
        if value is None:
            return _decl_signature_format(
                "def", decl.name, decl.levels, decl.type, constants, marker,
            )
        return _decl_with_value_format(
            "def", decl.name, decl.levels, decl.type, value,
            constants, marker,
        )
    if isinstance(kind, Axiom) or isinstance(kind, Quotient):
        return _decl_signature_format(
            "axiom", decl.name, decl.levels, decl.type, constants, marker,
        )
    if isinstance(kind, Inductive):
        parts = [_decl_signature_format(
            "inductive", decl.name, decl.levels, decl.type, constants, marker,
        )]
        for each in kind.constructors:
            parts.append(_format.text(PLAIN, "\n"))
            parts.append(_constructor_format(each, kind, constants, marker))
        return _format.concat(parts)
    if isinstance(kind, Constructor):
        return _decl_signature_format(
            "constructor", decl.name, decl.levels, decl.type, constants, marker,
        )
    if isinstance(kind, Recursor):
        return _decl_signature_format(
            "recursor", decl.name, decl.levels, decl.type, constants, marker,
        )
    return _decl_signature_format(
        "axiom", decl.name, decl.levels, decl.type, constants, marker,
    )


_EMPTY_CONSTANTS = name_dict()


def name_tokens(name, constants=None, mark=None, span_holder=None):
    return _tokens_from_format(format_name(name), span_holder)


def binder_tokens(binder, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    return _tokens_from_format(
        _sub_binder(_marker_for(mark), binder, constants, None), span_holder,
    )


def expr_tokens(expr, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    return _tokens_from_format(
        _sub_expr(_marker_for(mark), expr, constants, None), span_holder,
    )


def decl_tokens(decl, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    return _tokens_from_format(
        format_decl(decl, constants, _marker_for(mark)), span_holder,
    )


@not_rpython
def tokens(obj, constants=None, mark=None, span_holder=None):
    """Generic entry point for tests / interactive callers."""
    if isinstance(obj, Expr):
        return expr_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Declaration):
        return decl_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Name):
        return name_tokens(obj, constants, mark=mark, span_holder=span_holder)
    if isinstance(obj, Binder):
        return binder_tokens(obj, constants, mark=mark, span_holder=span_holder)
    raise TypeError("cannot render %r" % (obj,))


@not_rpython
def pretty(obj, constants=None, width=None):
    """Render a `Name`, `Binder`, `Expr`, or `Declaration` as a plain string."""
    if width is not None:
        with _format.using_width(width):
            return FORMAT_PLAIN(tokens(obj, constants))
    return FORMAT_PLAIN(tokens(obj, constants))
