"""
Pretty-printing of Lean names, binders, expressions, and declarations
directly over `FlatDAG` using `rpylean._display._format` and a local
bound-variable stack (no AST-copying `instantiate` walks on printed terms).
"""

from rpython.rlib.objectmodel import not_rpython

from rpylean._display import _format
from rpylean._display._format import _RENDER_BUDGET
from rpylean._display._pretty_analysis import (
    _dag_shifted_syntactic_eq,
    _decl_type_id,
    _decl_value_id,
    _forall_is_quantifier,
    _prop_env_from_binders,
    _uses_bvar0,
)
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
    Name,
    Sort,
    name_dict,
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
    it. `_NO_MARK` is a shared pre-claimed marker (`found=True`) that
    short-circuits immediately.
    """

    _attrs_ = ['mark_nid', 'mark_binder_nid', 'fvar_id', 'found']

    def __init__(self, mark_nid, mark_binder_nid, fvar_id, found=False):
        self.mark_nid = mark_nid
        self.mark_binder_nid = mark_binder_nid
        self.fvar_id = fvar_id
        self.found = found

    def try_claim_node(self, dag, nid, bvar_env):
        if self.found:
            return False
        matched = self.mark_nid >= 0 and nid == self.mark_nid
        if not matched and self.fvar_id >= 0:
            tag = dag.tag(nid)
            if tag == _TAG_FVAR:
                matched = dag.node_fvar(nid).id == self.fvar_id
            elif tag == _TAG_BVAR and bvar_env is not None:
                bid = dag.node_a(nid)
                if 0 <= bid < len(bvar_env):
                    slot = bvar_env[len(bvar_env) - 1 - bid]
                    matched = slot.fvar_id == self.fvar_id
        if matched:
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


#: Shared pre-claimed marker for the common no-mark case.
_NO_MARK = _Marker(-1, -1, -1, found=True)


def _marker_from_dag(dag, mark):
    if mark is None:
        return _NO_MARK
    if isinstance(mark, FVar):
        return _Marker(dag.lookup_interned_expr(mark), -1, mark.id)
    if isinstance(mark, Expr):
        return _Marker(dag.lookup_interned_expr(mark), -1, -1)
    if isinstance(mark, Binder):
        return _Marker(-1, dag.get_intern_mark_binder_nid(), -1)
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
    tag = dag.tag(nid)
    if tag == _TAG_APP:
        return _P_PROJ | _P_APP_LAST | _P_APP_MID
    if tag == _TAG_FORALL:
        return _P_ARROW_LHS | _P_APP_LAST | _P_APP_MID
    if tag == _TAG_LAM:
        return _P_APP_HEAD | _P_APP_MID
    return 0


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
        if dag.tag(cur) == _TAG_BVAR:
            bid = dag.node_a(cur)
            if 0 <= bid < len(bound):
                cur = bound[len(bound) - 1 - bid]
                bound = []
        if dag.tag(cur) == _TAG_FORALL:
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
    while dag.tag(cur) == _TAG_FORALL:
        if i == target:
            return dag.binder_name(cur).user_name().str()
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
            dag.binder_name(nid),
            dag.node_sub(nid),
            dag.node_a(nid),
            nid,
            dag.node_binder_fvar_id(nid),
        )

    def format_one(self, nid):
        dag = self.dag
        tag = dag.tag(nid)
        if tag == _TAG_APP:
            return self._format_app(nid)
        if tag == _TAG_CONST:
            return format_name(dag.node_const_name(nid))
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
            return _format.text(SORT, Sort.format_level(dag.node_sort_level(nid)))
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
            return _format.tag(self.format_one(nid))
        return self.format_one(nid)

    def sub_binder_slot(self, slot):
        trunc = _spend_budget_placeholder()
        if trunc is not None:
            return trunc
        if self.marker.try_claim_binder(slot.node_id):
            return _format.tag(self.format_binder_slot(slot))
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

    def _format_lambda(self, lam_nid, splice=False):
        dag = self.dag
        bvar_env = self._ensure_bvar_env()
        base_len = len(bvar_env)
        binders = []
        binder_used = []
        current = lam_nid
        while dag.tag(current) == _TAG_LAM:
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
        body_tail = _format.append(_format.LINE, body_fmt)
        if not splice:
            body_tail = _format.group(_format.nest(2, body_tail))
        return _format.concat([
            _format.text(KEYWORD, "fun"),
            _format.text(PLAIN, " "),
            _format.fill(_format.nest(2 if splice else 4, binder_doc)),
            _format.text(OPERATOR, " ↦"),
            body_tail,
        ])

    def _format_app(self, nid):
        dag = self.dag
        current, args = dag.unapp_ids(nid)
        explicit_mask = None
        head_fmt = None
        if dag.tag(current) == _TAG_CONST:
            cname = dag.node_const_name(current)
            decl = self.constants.get(cname, None)
            if decl is not None:
                dt_id = _decl_type_id(dag, self.owns_dag, decl)
                if dt_id >= 0:
                    explicit_mask = _app_explicit_mask(dag, dt_id, args)
                    if explicit_mask is not None:
                        head_fmt = _format.text(DECL_NAME, cname.str())
                        if self.marker.try_claim_node(dag, current, self.bvar_env):
                            head_fmt = _format.tag(head_fmt)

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
            if idx == 0 and dag.tag(arg) == _TAG_LAM:
                claimed = self.marker.try_claim_node(dag, arg, self.bvar_env)
                lam_fmt = self._format_lambda(arg, splice=True)
                if claimed:
                    lam_fmt = _format.tag(lam_fmt)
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
            while dag.tag(cur) == _TAG_FORALL:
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

        slot = self._slot_for(nid)
        ty_nid = slot.type_nid
        body_nid = dag.node_b(nid)
        style = slot.style
        bname = slot.name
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

    def _format_let(self, nid):
        dag = self.dag
        bvar_env = self._ensure_bvar_env()
        val_fmt = self.sub_expr(dag.node_let_value(nid))
        bname = dag.binder_name(nid)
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
            result = _format.tag(result)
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
                and dag.tag(ctor_tid) == _TAG_CONST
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
    ctors = decl.kind.get_constructors()
    if ctors is not None:
        for ctor in ctors:
            if ctor.type is not None:
                tmp.intern_expr(
                    ctor.type, allow_fvar=True, mark_binder=mark_binder,
                )


def _can_format_decl_directly(decl, dag, mark):
    if dag is None or mark is not None or decl.type_id < 0:
        return False
    if decl.kind.get_value_id() < 0 and decl.kind.get_value() is not None:
        return False
    ctors = decl.kind.get_constructors()
    if ctors is not None:
        for ctor in ctors:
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
            doc = _format.tag(doc)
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
