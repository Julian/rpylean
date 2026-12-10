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
    App,
    BVar,
    Binder,
    Const,
    DeclKindVisitor,
    Declaration,
    Expr,
    ExprVisitor,
    ExprWalker,
    FVar,
    FunBase,
    LEVEL_ZERO,
    Let,
    Name,
    Proj,
    name_dict,
    syntactic_eq,
)


class _Marker(object):
    """
    Tracks the sub-expression or binder whose rendered span should be reported.

    Hash-consing means the same interned sub-expression can appear at
    many syntactic positions, so we wrap only the first one seen in
    source order -- the caret then lands where a reader would look for
    it. The base class is the no-op marker (shared singleton `_NO_MARK`).
    """

    _attrs_ = []

    def matches_expr(self, expr, bvar_env):
        return False

    def matches_binder(self, binder):
        return False

    def try_claim_expr(self, expr, bvar_env):
        return False

    def try_claim_binder(self, binder):
        return False


class _ItemMarker(_Marker):
    """Matches any `Expr` or `Binder` by object identity."""

    _attrs_ = ['mark', 'found']

    def __init__(self, mark):
        self.mark = mark
        self.found = False

    def matches_expr(self, expr, bvar_env):
        return self.mark is expr

    def matches_binder(self, binder):
        return self.mark is binder

    def try_claim_expr(self, expr, bvar_env):
        if not self.found and self.matches_expr(expr, bvar_env):
            self.found = True
            return True
        return False

    def try_claim_binder(self, binder):
        if not self.found and self.matches_binder(binder):
            self.found = True
            return True
        return False


class _FVarMarker(_ItemMarker):
    """Matches an `FVar` by identity, fvar id, or bound-variable scope slot."""

    _attrs_ = ['fvar_id']

    def __init__(self, fvar):
        _ItemMarker.__init__(self, fvar)
        self.fvar_id = fvar.id

    def matches_expr(self, expr, bvar_env):
        if self.mark is expr:
            return True
        if isinstance(expr, FVar):
            return expr.id == self.fvar_id
        if (isinstance(expr, BVar)
                and bvar_env is not None
                and 0 <= expr.id < len(bvar_env)):
            binder = bvar_env[len(bvar_env) - 1 - expr.id]
            return binder.fvar_id() == self.fvar_id
        return False


#: Shared marker for the common no-mark case.
_NO_MARK = _Marker()


def _marker_for(mark):
    if mark is None:
        return _NO_MARK
    if isinstance(mark, FVar):
        return _FVarMarker(mark)
    return _ItemMarker(mark)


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


def _parens(inner):
    return _format.concat([
        _format.text(PUNCT, "("),
        inner,
        _format.text(PUNCT, ")"),
    ])


#: Parenthesization contexts bitmask for `_PrecQuery`.
_P_PROJ = 1
_P_ARROW_LHS = 2
_P_APP_HEAD = 4
_P_APP_LAST = 8
_P_APP_MID = 16


class _PrecQuery(ExprWalker):
    """Zero-allocation parenthesization table over `Expr` subclasses."""

    _attrs_ = ['mask']

    def __init__(self):
        self.mask = 0

    def of(self, expr):
        self.mask = 0
        expr.accept(self)
        return self.mask

    def visit_app(self, expr):
        self.mask = _P_PROJ | _P_APP_LAST | _P_APP_MID

    def visit_forall(self, expr):
        self.mask = _P_ARROW_LHS | _P_APP_LAST | _P_APP_MID

    def visit_lambda(self, expr):
        self.mask = _P_APP_HEAD | _P_APP_MID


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


def _bvar_key_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _bvar_key_hash(k):
    return k[0].hash() ^ (k[1] * 1000003)


def _expr_has_bvar_lt_iter(e, k, depth):
    stack = [(e, depth)]
    seen = None
    steps = 0
    while stack:
        cur, d = stack.pop()
        if cur.loose_bvar_range() <= d:
            continue
        if d > 256:
            return True
        if isinstance(cur, BVar):
            if d <= cur.id < d + k:
                return True
            continue
        steps += 1
        if steps > 8:
            if seen is None:
                seen = r_dict(_bvar_key_eq, _bvar_key_hash)
            key = (cur, d)
            if key in seen:
                continue
            if len(seen) >= 8192:
                return True
            seen[key] = True
        if isinstance(cur, App):
            stack.append((cur.arg, d))
            stack.append((cur.fn, d))
        elif isinstance(cur, FunBase):
            stack.append((cur.body, d + 1))
            stack.append((cur.type, d))
        elif isinstance(cur, Let):
            stack.append((cur.body, d + 1))
            stack.append((cur.value, d))
            stack.append((cur.type, d))
        elif isinstance(cur, Proj):
            stack.append((cur.struct_expr, d))
    return False


def expr_has_bvar_lt(e, k, depth):
    """Whether ``e`` contains a bound variable referring to indices
    ``[depth, depth + k)``."""
    if k <= 0 or e.loose_bvar_range() <= depth:
        return False
    while isinstance(e, Proj):
        e = e.struct_expr
        if e.loose_bvar_range() <= depth:
            return False
    if isinstance(e, BVar):
        return depth <= e.id < depth + k
    if isinstance(e, App):
        fn = e.fn
        arg = e.arg
        if fn.loose_bvar_range() <= depth:
            if isinstance(arg, BVar):
                return depth <= arg.id < depth + k
        elif arg.loose_bvar_range() <= depth:
            if isinstance(fn, BVar):
                return depth <= fn.id < depth + k
    return _expr_has_bvar_lt_iter(e, k, depth)


def _uses_bvar0(expr, depth):
    """Whether ``BVar(depth)`` occurs free in ``expr``."""
    return expr_has_bvar_lt(expr, 1, depth)


def _shifted_eq_key_eq(a, b):
    return a[0] is b[0] and a[1] is b[1] and a[2] == b[2]


def _shifted_eq_key_hash(k):
    return (k[0].hash() * 1000003) ^ (k[1].hash() * 31) ^ k[2]


class _ShiftedEqStep(ExprWalker):
    """Push matching children for one compound node pair in `_shifted_syntactic_eq`."""

    _attrs_ = ['stack', 'other', 'd', 'ok']

    def __init__(self, stack):
        self.stack = stack
        self.other = None
        self.d = 0
        self.ok = True

    def _fallback(self, expr):
        other = self.other
        assert other is not None
        self.ok = syntactic_eq(expr, other)

    def visit_fvar(self, expr):
        self._fallback(expr)

    def visit_sort(self, expr):
        self._fallback(expr)

    def visit_const(self, expr):
        self._fallback(expr)

    def visit_lit_nat(self, expr):
        self._fallback(expr)

    def visit_lit_str(self, expr):
        self._fallback(expr)

    def visit_app(self, expr):
        other = self.other
        assert isinstance(other, App)
        d = self.d
        self.stack.append((expr.arg, other.arg, d))
        self.stack.append((expr.fn, other.fn, d))
        self.ok = True

    def visit_fun(self, expr):
        other = self.other
        assert isinstance(other, FunBase)
        if (expr.binder_style() != other.binder_style()
                or not syntactic_eq(expr.name, other.name)):
            self.ok = False
            return
        d = self.d
        self.stack.append((expr.body, other.body, d + 1))
        self.stack.append((expr.type, other.type, d))
        self.ok = True

    def visit_let(self, expr):
        other = self.other
        assert isinstance(other, Let)
        if not syntactic_eq(expr.name, other.name):
            self.ok = False
            return
        d = self.d
        self.stack.append((expr.body, other.body, d + 1))
        self.stack.append((expr.value, other.value, d))
        self.stack.append((expr.type, other.type, d))
        self.ok = True

    def visit_proj(self, expr):
        other = self.other
        assert isinstance(other, Proj)
        if (not expr.struct_name.syntactic_eq(other.struct_name)
                or expr.field_index != other.field_index):
            self.ok = False
            return
        self.stack.append((expr.struct_expr, other.struct_expr, self.d))
        self.ok = True


def _shifted_syntactic_eq(e1, shift, e2, depth):
    """Whether ``e1`` (with free BVars >= ``depth`` shifted up by ``shift``)
    is syntactically equal to ``e2``."""
    if shift == 0:
        return syntactic_eq(e1, e2)
    stack = [(e1, e2, depth)]
    step = _ShiftedEqStep(stack)
    seen = None
    steps = 0
    while stack:
        a, b, d = stack.pop()
        if a.loose_bvar_range() <= d and b.loose_bvar_range() <= d:
            if not syntactic_eq(a, b):
                return False
            continue
        if a.__class__ is not b.__class__ and not a._same_kind_cross(b):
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
        step.other = b
        step.d = d
        a.accept(step)
        if not step.ok:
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


class _IsPropStep(ExprWalker):
    _attrs_ = ['constants', 'stack', 'env', 'checking_type', 'found']

    def __init__(self, constants, stack):
        self.constants = constants
        self.stack = stack
        self.env = None
        self.checking_type = False
        self.found = False

    def visit_sort(self, expr):
        if self.checking_type and expr.level.eq(LEVEL_ZERO):
            self.found = True

    def visit_fvar(self, expr):
        if not self.checking_type:
            self.stack.append((expr.binder.type, None, True))

    def visit_bvar(self, expr):
        bid = expr.id
        cur_env = self.env
        while bid > 0 and cur_env is not None:
            cur_env = cur_env.prev
            bid -= 1
        if cur_env is not None:
            if cur_env.is_value:
                self.stack.append(
                    (cur_env.expr, cur_env.expr_env, self.checking_type),
                )
            elif not self.checking_type:
                self.stack.append((cur_env.expr, cur_env.expr_env, True))

    def visit_forall(self, expr):
        if not self.checking_type:
            # imax(sort_of(A), sort_of(B)) = 0 whenever sort_of(B) = 0,
            # so ∀ (x : A), B is Prop iff B is Prop.
            next_env = _PropEnv(expr.type, self.env, False, self.env)
            self.stack.append((expr.body, next_env, False))

    def visit_const(self, expr):
        decl = self.constants.get(expr.name, None)
        if decl is not None:
            if self.checking_type:
                val = decl.kind.get_delta_reduce_target()
                if val is not None:
                    val = _subst_const_levels(val, decl, expr)
                    self.stack.append((val, None, True))
            elif decl.type is not None:
                decl_type = _subst_const_levels(decl.type, decl, expr)
                self.stack.append((decl_type, None, True))

    def visit_app(self, expr):
        head, args = expr.unapp()
        if not isinstance(head, Const):
            return
        decl = self.constants.get(head.name, None)
        if decl is None:
            return
        env = self.env
        checking_type = self.checking_type
        val = decl.kind.get_delta_reduce_target()
        unfolded = False
        if val is not None:
            val = _subst_const_levels(val, decl, head)
            val_env = None
            j = len(args) - 1
            while j >= 0:
                lam = val.as_lambda()
                if lam is None:
                    break
                val_env = _PropEnv(args[j], env, True, val_env)
                val = lam.body
                j -= 1
            if j < 0:
                self.stack.append((val, val_env, checking_type))
                unfolded = True
        if not unfolded and not checking_type and decl.type is not None:
            decl_type = _subst_const_levels(decl.type, decl, head)
            dt_env = None
            j = len(args) - 1
            while j >= 0:
                fa = decl_type.as_forall()
                if fa is None:
                    break
                dt_env = _PropEnv(args[j], env, True, dt_env)
                decl_type = fa.body
                j -= 1
            if j < 0:
                self.stack.append((decl_type, dt_env, True))


def _is_prop_type(expr, constants, init_env):
    """Whether ``expr`` has type ``Prop`` (``Sort 0``)."""
    # Stack items are `(current, env, checking_type)`:
    #   checking_type=False -> test whether `current` has type `Prop`
    #   checking_type=True  -> test whether `current` reduces to `Sort 0`
    stack = [(expr, init_env, False)]
    step = _IsPropStep(constants, stack)
    steps = 0
    while stack and steps < 256:
        steps += 1
        current, env, checking_type = stack.pop()
        step.env = env
        step.checking_type = checking_type
        current.accept(step)
        if step.found:
            return True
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
        fa = cur.as_forall()
        if fa is not None:
            mask.append(fa.is_default_binder())
            bound.append(args[j])
            cur = fa.body
        else:
            mask.append(True)
    for m in mask:
        if not m:
            return mask
    return None


class _ExprFormatter(ExprVisitor):
    """Stateful double-dispatch formatter over `Expr` subclasses."""

    _attrs_ = ['constants', 'marker', 'bvar_env', 'result', '_prec']

    def __init__(self, constants, marker, bvar_env):
        self.constants = constants
        self.marker = marker
        self.bvar_env = bvar_env
        self.result = _format.NIL
        self._prec = _PrecQuery()

    def format_one(self, expr):
        expr.accept(self)
        return self.result

    def format_binder(self, binder):
        return _format.concat([
            _format.text(PUNCT, binder.left_bracket()),
            _format.text(BINDER_NAME, binder.name.user_name().str()),
            _format.text(PUNCT, " : "),
            self.sub_expr(binder.type),
            _format.text(PUNCT, binder.right_bracket()),
        ])

    def sub_expr(self, expr):
        status = _spend_budget()
        if status == 0:
            return _format.NIL
        if status < 0:
            return _format.text(MESSAGE, " …⟨diagnostic truncated⟩")
        if self.marker.try_claim_expr(expr, self.bvar_env):
            return _format.tag(_format.MARK_TAG, self.format_one(expr))
        return self.format_one(expr)

    def sub_binder(self, binder):
        status = _spend_budget()
        if status == 0:
            return _format.NIL
        if status < 0:
            return _format.text(MESSAGE, " …⟨diagnostic truncated⟩")
        if self.marker.try_claim_binder(binder):
            return _format.tag(_format.MARK_TAG, self.format_binder(binder))
        return self.format_binder(binder)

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
            inner.append(self.sub_expr(b.type))
            docs.append(_format.concat([
                _format.text(PUNCT, b.left_bracket()),
                _format.fill(_format.nest(2, _format.concat(inner))),
                _format.text(PUNCT, b.right_bracket()),
            ]))
            for k in range(i, j):
                bvar_env.append(binders[k])
            i = j
        return docs

    def _format_lambda_parts(self, lam):
        bvar_env = self._ensure_bvar_env()
        base_len = len(bvar_env)
        binders = []
        binder_used = []
        current = lam
        lam_cur = lam
        while lam_cur is not None:
            binders.append(lam_cur.get_binder())
            binder_used.append(_uses_bvar0(lam_cur.body, 0))
            current = lam_cur.body
            lam_cur = current.as_lambda()

        binder_docs = []
        current_group, last_style = [], binders[0].style()
        for i, binder in enumerate(binders):
            bstyle = binder.style()
            if binder.is_instance():
                if current_group:
                    binder_docs.append(_binder_group_format(current_group))
                    current_group = []
                if binder_used[i]:
                    binder_docs.append(self.sub_binder(binder))
                else:
                    binder_docs.append(_format.concat([
                        _format.text(PUNCT, "["),
                        self.sub_expr(binder.type),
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

        body_fmt = self.sub_expr(current)
        del bvar_env[base_len:]
        return binder_doc, body_fmt

    def format_lambda_splice(self, lam):
        binder_doc, body_fmt = self._format_lambda_parts(lam)
        return _format.concat([
            _format.text(KEYWORD, "fun"),
            _format.text(PLAIN, " "),
            _format.fill(_format.nest(2, binder_doc)),
            _format.text(OPERATOR, " ↦"),
            _format.LINE,
            body_fmt,
        ])

    def visit_app(self, expr):
        current, args = expr.unapp()
        explicit_mask = None
        head_fmt = None
        if isinstance(current, Const):
            decl = self.constants.get(current.name, None)
            if decl is not None and decl.type is not None:
                explicit_mask = _app_explicit_mask(decl.type, args)
                if explicit_mask is not None:
                    head_fmt = _format.text(DECL_NAME, current.name.str())
                    if self.marker.try_claim_expr(current, self.bvar_env):
                        head_fmt = _format.tag(_format.MARK_TAG, head_fmt)

        if head_fmt is None:
            wrap_fn = (self._prec.of(current) & _P_APP_HEAD) != 0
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
            if idx == 0:
                lam = arg.as_lambda()
                if lam is not None:
                    claimed = self.marker.try_claim_expr(lam, self.bvar_env)
                    lam_fmt = self.format_lambda_splice(lam)
                    if claimed:
                        lam_fmt = _format.tag(_format.MARK_TAG, lam_fmt)
                    parts.append(_format.append(_format.LINE, lam_fmt))
                    continue
            paren_bit = _P_APP_LAST if idx == 0 else _P_APP_MID
            needs_parens = (self._prec.of(arg) & paren_bit) != 0
            arg_fmt = self.sub_expr(arg)
            if needs_parens:
                arg_fmt = _parens(arg_fmt)
            parts.append(_format.append(_format.LINE, arg_fmt))

        self.result = _format.fill(_format.nest(2, _format.concat(parts)))

    def visit_const(self, expr):
        self.result = name_with_levels_format(expr.name, [])

    def visit_bvar(self, expr):
        bvar_env = self.bvar_env
        env_len = 0 if bvar_env is None else len(bvar_env)
        if 0 <= expr.id < env_len:
            b = bvar_env[env_len - 1 - expr.id]
            self.result = _format.text(BINDER_NAME, b.name.user_name().str())
            return
        self.result = _format.text(BINDER_NAME, "#%d" % (expr.id - env_len))

    def visit_fvar(self, expr):
        self.result = _format.text(BINDER_NAME, expr.str())

    def visit_forall(self, expr):
        bvar_env = self._ensure_bvar_env()
        prop_env = _prop_env_from_binders(bvar_env)
        is_forall, next_prop_env = _forall_is_quantifier(
            expr, self.constants, prop_env,
        )
        if is_forall:
            base_len = len(bvar_env)
            binders = [expr.get_binder()]
            cur = expr.body
            cur_prop_env = next_prop_env
            fa_cur = cur.as_forall()
            while fa_cur is not None:
                next_is_forall, cur_prop_env = _forall_is_quantifier(
                    fa_cur, self.constants, cur_prop_env,
                )
                if not next_is_forall:
                    break
                binders.append(fa_cur.get_binder())
                cur = fa_cur.body
                fa_cur = cur.as_forall()
            parts = [_format.text(KEYWORD, "∀")]
            for group_doc in self._forall_binder_group_docs(binders, bvar_env):
                parts.append(_format.LINE)
                parts.append(group_doc)
            parts.append(_format.text(PUNCT, ","))
            parts.append(_format.LINE)
            parts.append(self.sub_expr(cur))
            del bvar_env[base_len:]
            self.result = _format.fill(_format.nest(2, _format.concat(parts)))
            return

        used = _uses_bvar0(expr.body, 0)
        if expr.is_default_binder() and not used:
            wrap = (self._prec.of(expr.type) & _P_ARROW_LHS) != 0
            inner = self.sub_expr(expr.type)
            lhs = _parens(inner) if wrap else inner
        elif expr.is_instance_binder() and not used and expr.name.has_macro_scopes():
            lhs = _format.concat([
                _format.text(PUNCT, "["),
                self.sub_expr(expr.type),
                _format.text(PUNCT, "]"),
            ])
        else:
            lhs = self.sub_binder(expr.get_binder())
        head = _format.concat([lhs, _format.text(OPERATOR, " →")])
        bvar_env.append(expr.get_binder())
        body_fmt = self.sub_expr(expr.body)
        bvar_env.pop()
        self.result = _format.group(_format.concat([
            head,
            _format.nest(2, _format.append(_format.LINE, body_fmt)),
        ]))

    def visit_lambda(self, expr):
        binder_doc, body_fmt = self._format_lambda_parts(expr)
        self.result = _format.concat([
            _format.text(KEYWORD, "fun"),
            _format.text(PLAIN, " "),
            _format.fill(_format.nest(4, binder_doc)),
            _format.text(OPERATOR, " ↦"),
            _format.group(_format.nest(2, _format.append(_format.LINE, body_fmt))),
        ])

    def visit_sort(self, expr):
        self.result = _format.text(SORT, expr.str())

    def visit_let(self, expr):
        bvar_env = self._ensure_bvar_env()
        val_fmt = self.sub_expr(expr.value)
        bvar_env.append(expr.name.binder(type=expr.type))
        body_fmt = self.sub_expr(expr.body)
        bvar_env.pop()
        self.result = _format.concat([
            _format.text(KEYWORD, "let"),
            _format.text(PLAIN, " "),
            _format.text(BINDER_NAME, expr.name.user_name().str()),
            _format.text(OPERATOR, " :="),
            _format.group(_format.nest(2, _format.append(_format.LINE, val_fmt))),
            _format.text(PLAIN, "\n"),
            body_fmt,
        ])

    def visit_proj(self, expr):
        mark_whole = self.marker.try_claim_expr(expr.struct_expr, self.bvar_env)
        decl = self.constants.get(expr.struct_name, None)
        field_name = None
        if decl is not None:
            field_name = decl.kind.field_name(expr.field_index)
        if field_name is None:
            field_name = "%d" % expr.field_index
        needs_parens = (self._prec.of(expr.struct_expr) & _P_PROJ) != 0
        inner = self.sub_expr(expr.struct_expr)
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
        self.result = result

    def visit_lit_nat(self, expr):
        self.result = _format.text(LITERAL, expr.str())

    def visit_lit_str(self, expr):
        self.result = _format.text(LITERAL, expr.str())


def format_binder(binder, constants, marker, bvar_env=None):
    return _ExprFormatter(constants, marker, bvar_env).format_binder(binder)


def format_expr(expr, constants, marker, bvar_env=None):
    """Build a ``Format`` document for any `Expr`."""
    return _ExprFormatter(constants, marker, bvar_env).format_one(expr)


class _DeclFormatter(DeclKindVisitor):
    """Double-dispatch formatter over `DeclarationKind` subclasses."""

    _attrs_ = ['decl', 'fmt', 'result']

    def __init__(self, decl, constants, marker):
        self.decl = decl
        self.fmt = _ExprFormatter(constants, marker, None)
        self.result = _format.NIL

    def _signature(self, keyword):
        decl = self.decl
        return _format.concat([
            _format.text(KEYWORD, keyword),
            _format.text(PLAIN, " "),
            name_with_levels_format(decl.name, decl.levels),
            _format.text(PUNCT, " : "),
            self.fmt.sub_expr(decl.type),
        ])

    def _with_value(self, keyword, value):
        decl = self.decl
        head = _format.concat([
            _format.text(KEYWORD, keyword),
            _format.text(PLAIN, " "),
            name_with_levels_format(decl.name, decl.levels),
            _format.text(PUNCT, " : "),
            self.fmt.sub_expr(decl.type),
            _format.text(OPERATOR, " :="),
        ])
        return _format.concat([
            head,
            _format.nest(2, _format.append(
                _format.text(PLAIN, "\n"),
                self.fmt.sub_expr(value),
            )),
        ])

    def _optional_value(self, keyword, value):
        if value is None:
            return self._signature(keyword)
        return self._with_value(keyword, value)

    def _constructor_format(self, ctor_decl, inductive):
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
            parts.append(self.fmt.sub_expr(ctor_decl.type))
        return _format.concat(parts)

    def visit_definition(self, kind):
        self.result = self._with_value("def", kind.value)

    def visit_theorem(self, kind):
        self.result = self._optional_value("theorem", kind.value)

    def visit_opaque(self, kind):
        self.result = self._optional_value("def", kind.value)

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


def format_decl(decl, constants, marker):
    """Build a ``Format`` document for any `Declaration`."""
    formatter = _DeclFormatter(decl, constants, marker)
    decl.kind.accept(formatter)
    return formatter.result


_EMPTY_CONSTANTS = name_dict()


def name_tokens(name, constants=None, mark=None, span_holder=None):
    return _tokens_from_format(format_name(name), span_holder)


def binder_tokens(binder, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    fmt = _ExprFormatter(constants, _marker_for(mark), None)
    return _tokens_from_format(fmt.sub_binder(binder), span_holder)


def expr_tokens(expr, constants=None, mark=None, span_holder=None):
    if constants is None:
        constants = _EMPTY_CONSTANTS
    fmt = _ExprFormatter(constants, _marker_for(mark), None)
    return _tokens_from_format(fmt.sub_expr(expr), span_holder)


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
