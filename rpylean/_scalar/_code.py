"""
AST and `ExprArena` -> `CodeNode` compiler (`CodeCache`) for rpylean's
JIT-traced scalar VM (`rpylean._scalar._vm`).
"""

from rpython.rlib import jit
from rpython.rlib.objectmodel import r_dict
from rpython.rlib.rarithmetic import LONG_BIT

from rpylean._env._analyses import (
    _pm_decl_ret_sort,
    init_prop_mask,
)
from rpylean._env._lookup import find_decl
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_LAM,
    DAG_LET,
    DAG_LIT,
    DAG_PROJ,
    DAG_SUB_MASK,
    DAG_SUB_SHIFT,
    DAG_TAG_MASK,
    FlatDAG,
)
from rpylean._objects._ir import (
    KIND_APP,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    is_leaf,
)
from rpylean._scalar._nodes import (  # noqa: F401
    CTOR_BOOL_FALSE,
    CTOR_BOOL_TRUE,
    CTOR_NAT_SUCC,
    CTOR_NAT_ZERO,
    CTOR_NORMAL,
    CTOR_QUOT_MK,
    TAG_APP,
    TAG_BVAR,
    TAG_FULL_CTOR,
    TAG_LAM,
    TAG_LET,
    TAG_PROJ,
    TAG_REC,
    TAG_THUNK,
    CApp,
    CBVar,
    CCtor,
    CDef,
    CFullCtor,
    CLam,
    CLet,
    CProj,
    CRec,
    CThunk,
    CVal,
    Thunk,
    VClosure,
    VCtor1,
    VCtor2,
    VCtorN,
    VLitStr,
    VSmallNat,
    _BVAR_OVERFLOW_BIT,
    _C_ATOM,
    _C_OPAQUE,
    _C_QUOT_LIFT,
    _EvalBail,
    _V_ATOM,
    _mk_bvar,
    lookup_env,
    mk_const_nat_from_bigint,
    mk_const_small_nat,
)
from rpylean._objects._exprs import (
    _CHAR_CONST,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
    _canonical_const,
)
from rpylean._rlib.rraw import s32 as _s32
from rpylean._rlib.rutf8 import decode_codepoints
from rpylean.objects import (
    BOOL_FALSE,
    BOOL_TRUE,
    LEVEL_ZERO,
    NAT_OP_NONE as OP_NONE,
    NAT_ZERO,
    BVar,
    Const,
    Constructor,
    DeclKindWalker,
    Definition,
    Inductive,
    LitNat,
    LitStr,
    Name,
    Quotient,
    nat_op_id,
    syntactic_eq,
)

_LIST_CONS_0 = Name.from_str("List.cons").const([LEVEL_ZERO])
_LIST_NIL_0 = Name.from_str("List.nil").const([LEVEL_ZERO])
_CHAR_OF_NAT_CONST = Name.from_str("Char.ofNat").const()
_STRING_OF_LIST_CONST = Name.from_str("String.ofList").const()


# ---- CodeCache (persistent per Environment) ------------------------------

def _const_eq(a, b):
    return syntactic_eq(a, b)


def _const_hash(a):
    return a.hash()


def _code_has_rec(root):
    stack = [root]
    visited = {}
    while stack:
        n = stack.pop()
        if n is None or n in visited:
            continue
        visited[n] = None
        tag = n.tag
        if tag == TAG_REC:
            return True
        if tag == TAG_APP:
            assert isinstance(n, CApp)
            stack.append(n.fn)
            for a in n.args:
                stack.append(a)
        elif tag == TAG_LAM:
            assert isinstance(n, CLam)
            stack.append(n.body)
        elif tag == TAG_LET:
            assert isinstance(n, CLet)
            stack.append(n.val_code)
            stack.append(n.body)
        elif tag == TAG_PROJ:
            assert isinstance(n, CProj)
            stack.append(n.struct_code)
        elif tag == TAG_FULL_CTOR:
            assert isinstance(n, CFullCtor)
            for a in n.field_codes:
                stack.append(a)
        elif tag == TAG_THUNK:
            assert isinstance(n, CThunk)
            stack.append(n.thunk.code)
    return False


def _rewrite_skip(node, d, is_swap):
    bm = node._bvar_mask
    if (bm & _BVAR_OVERFLOW_BIT) != 0:
        return False
    if d >= 61:
        return True
    if is_swap:
        if d == 60:
            return (bm & (1 << 60)) == 0
        return (bm & (3 << d)) == 0
    return (bm >> d) == 0


def _rewrite_bvars(root, is_swap):
    """Iteratively rewrite free de Bruijn indices in a `CodeNode` DAG:
    - `is_swap=False`: shift down by 1 every free `BVar(idx)` with `idx > d`
      (assumes `BVar(d)` does not occur free).
    - `is_swap=True`: swap free `BVar(d)` and `BVar(d + 1)`.
    """
    if _rewrite_skip(root, 0, is_swap):
        return root
    memos = [{}]
    stack_n = [root]
    stack_d = [0]
    stack_st = [0]
    while stack_n:
        n = stack_n.pop()
        d = stack_d.pop()
        st = stack_st.pop()
        while d >= len(memos):
            memos.append({})
        memo = memos[d]
        if n in memo:
            continue
        if _rewrite_skip(n, d, is_swap):
            memo[n] = n
            continue
        tag = n.tag
        if st == 0:
            if tag == TAG_BVAR:
                assert isinstance(n, CBVar)
                idx = n.idx
                if is_swap:
                    if idx == d:
                        memo[n] = _mk_bvar(d + 1)
                    elif idx == d + 1:
                        memo[n] = _mk_bvar(d)
                    else:
                        memo[n] = n
                else:
                    memo[n] = _mk_bvar(idx - 1) if idx > d else n
            elif tag == TAG_LAM:
                assert isinstance(n, CLam)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.body)
                stack_d.append(d + 1)
                stack_st.append(0)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.fn)
                stack_d.append(d)
                stack_st.append(0)
                for a in n.args:
                    stack_n.append(a)
                    stack_d.append(d)
                    stack_st.append(0)
            elif tag == TAG_LET:
                assert isinstance(n, CLet)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.val_code)
                stack_d.append(d)
                stack_st.append(0)
                stack_n.append(n.body)
                stack_d.append(d + 1)
                stack_st.append(0)
            elif tag == TAG_PROJ:
                assert isinstance(n, CProj)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                stack_n.append(n.struct_code)
                stack_d.append(d)
                stack_st.append(0)
            elif tag == TAG_FULL_CTOR:
                assert isinstance(n, CFullCtor)
                stack_n.append(n)
                stack_d.append(d)
                stack_st.append(1)
                for f in n.field_codes:
                    stack_n.append(f)
                    stack_d.append(d)
                    stack_st.append(0)
            else:
                memo[n] = n
        else:
            if tag == TAG_LAM:
                assert isinstance(n, CLam)
                nb = memos[d + 1][n.body]
                memo[n] = n if nb is n.body else CLam(nb)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                nfn = memo[n.fn]
                changed = nfn is not n.fn
                old_args = n.args
                m = len(old_args)
                new_args = [None] * m
                i = 0
                while i < m:
                    na = memo[old_args[i]]
                    if na is not old_args[i]:
                        changed = True
                    new_args[i] = na
                    i += 1
                memo[n] = CApp(nfn, new_args) if changed else n
            elif tag == TAG_LET:
                assert isinstance(n, CLet)
                nv = memo[n.val_code]
                nb = memos[d + 1][n.body]
                memo[n] = (
                    n if (nv is n.val_code and nb is n.body) else CLet(nv, nb)
                )
            elif tag == TAG_PROJ:
                assert isinstance(n, CProj)
                ns = memo[n.struct_code]
                memo[n] = (
                    n if ns is n.struct_code
                    else CProj(ns, n.struct_id, n.field_idx)
                )
            elif tag == TAG_FULL_CTOR:
                assert isinstance(n, CFullCtor)
                old_fc = n.field_codes
                m = len(old_fc)
                new_fc = [None] * m
                changed = False
                i = 0
                while i < m:
                    nf = memo[old_fc[i]]
                    if nf is not old_fc[i]:
                        changed = True
                    new_fc[i] = nf
                    i += 1
                memo[n] = (
                    CFullCtor(n.ctor_node, new_fc) if changed else n
                )
            else:
                memo[n] = n
    return memos[0][root]


def _mk_lam(body):
    """Construct `CLam(body)`, floating non-trivial `CLet` bindings that do
    not depend on `BVar(0)` outside the lambda (full laziness)."""
    floated = None
    cur = body
    while isinstance(cur, CLet) and cur.uses_val:
        vc = cur.val_code
        vtag = vc.tag
        if ((vtag == TAG_APP or vtag == TAG_LET or vtag == TAG_PROJ)
                and (vc._bvar_mask & (1 | _BVAR_OVERFLOW_BIT)) == 0):
            if floated is None:
                floated = []
            floated.append(_rewrite_bvars(vc, False))
            cur = _rewrite_bvars(cur.body, True)
        else:
            break
    res = CLam(cur)
    if floated is not None:
        i = len(floated) - 1
        while i >= 0:
            res = CLet(floated[i], res)
            i -= 1
    return res


def _compile_full_ctor(fn_node, cargs, fields_closed):
    nf = fn_node.num_fields
    if nf == 0:
        return CVal(fn_node.zero_field_val)
    np = fn_node.num_params
    pmask = fn_node.prop_field_mask
    field_codes = [None] * nf
    for i in range(nf):
        if i < 61 and (pmask & (1 << i)) != 0:
            field_codes[i] = _C_ATOM
        else:
            field_codes[i] = cargs[np + i]
    if fields_closed:
        if fn_node.tag_kind == CTOR_NAT_SUCC and nf == 1:
            fc0 = field_codes[0]
            if isinstance(fc0, CVal):
                v0 = fc0.val
                if isinstance(v0, VSmallNat) and v0.n < (1 << (LONG_BIT - 4)):
                    return CVal(mk_const_small_nat(v0.n + 1))
        slots = [None] * nf
        for i in range(nf):
            slots[i] = field_codes[i].as_closed_slot()
        if nf == 1:
            return CVal(VCtor1(fn_node, slots[0]))
        if nf == 2:
            return CVal(VCtor2(fn_node, slots[0], slots[1]))
        return CVal(VCtorN(fn_node, slots))
    return CFullCtor(fn_node, field_codes)


def _wrap_closed(node, is_closed):
    if is_closed:
        return CThunk(Thunk(node, None))
    return node


class _ConstCompiler(DeclKindWalker):
    """Compile a `Declaration` into its `CodeNode` by dispatching on `DeclarationKind`."""

    _attrs_ = ['cache', 'const', 'decl', 'result']

    def __init__(self, cache):
        self.cache = cache
        self.const = None
        self.decl = None
        self.result = None

    def compile(self, const, decl):
        self.const = const
        self.decl = decl
        self.result = None
        decl.kind.accept(self)
        res = self.result
        if res is None:
            res = _C_OPAQUE
            self.cache._consts[const] = res
        return res

    def visit_quotient(self, kind):
        const = self.const
        name = const.name
        cache = self.cache
        if kind.kind == Quotient.KIND_LIFT and name.syntactic_eq(_QUOT_LIFT_NAME):
            if len(const.levels) != 2:
                raise _EvalBail()
            cache._consts[const] = _C_QUOT_LIFT
            self.result = _C_QUOT_LIFT
            return
        if kind.kind == Quotient.KIND_CTOR and name.syntactic_eq(_QUOT_MK_NAME):
            if len(const.levels) != 1:
                raise _EvalBail()
            node = CCtor(
                cidx=0,
                ctor_id=cache._intern_id(cache._ctor_ids, name),
                induct_id=cache._intern_id(cache._induct_ids, name),
                num_params=2,
                num_fields=1,
                tag_kind=CTOR_QUOT_MK,
            )
            cache._consts[const] = node
            self.result = node
            return

    def visit_constructor(self, kind):
        const = self.const
        decl = self.decl
        name = const.name
        cache = self.cache
        tag_kind = CTOR_NORMAL
        if kind.num_params == 0 and not decl.levels:
            if kind.num_fields == 0:
                if name.syntactic_eq(BOOL_TRUE.name):
                    tag_kind = CTOR_BOOL_TRUE
                elif name.syntactic_eq(BOOL_FALSE.name):
                    tag_kind = CTOR_BOOL_FALSE
                elif name.syntactic_eq(NAT_ZERO.name):
                    tag_kind = CTOR_NAT_ZERO
            elif kind.num_fields == 1 and name.syntactic_eq(_NAT_SUCC_NAME):
                tag_kind = CTOR_NAT_SUCC
        prop_field_mask = (
            cache._ctor_prop_field_mask(decl, kind, const)
            if tag_kind == CTOR_NORMAL else 0
        )
        node = CCtor(
            cidx=kind.cidx,
            ctor_id=cache._intern_id(cache._ctor_ids, name),
            induct_id=cache._intern_id(cache._induct_ids, kind.induct),
            num_params=kind.num_params,
            num_fields=kind.num_fields,
            tag_kind=tag_kind,
            prop_field_mask=prop_field_mask,
        )
        cache._consts[const] = node
        self.result = node

    def visit_recursor(self, kind):
        const = self.const
        decl = self.decl
        name = const.name
        cache = self.cache
        level_subst = None
        if decl.levels:
            level_subst = {}
            for i in range(len(decl.levels)):
                level_subst[decl.levels[i]] = const.levels[i]
        nrules = len(kind.rules)
        rules_rhs = [None] * nrules
        rules_nfields = [0] * nrules
        rules_ctor_ids = [0] * nrules
        rules_is_rec = [False] * nrules
        ind_id = cache._intern_id(cache._induct_ids, kind.all[0]) if kind.all else -1
        is_simple = len(kind.all) == 1
        for i in range(nrules):
            r = kind.rules[i]
            cdecl = find_decl(cache.declarations, r.ctor_name)
            if cdecl is None:
                is_simple = False
            else:
                ckind = cdecl.kind
                if not isinstance(ckind, Constructor):
                    is_simple = False
                elif (ckind.cidx != i
                        or cache._intern_id(cache._induct_ids, ckind.induct) != ind_id):
                    is_simple = False
            rules_ctor_ids[i] = cache._intern_id(cache._ctor_ids, r.ctor_name)
            rules_nfields[i] = r.num_fields
        keep = kind.num_params + kind.num_motives + kind.num_minors
        is_nat_rec = (
            name.syntactic_eq(_NAT_REC_NAME)
            and keep == 3
            and kind.num_indices == 0
            and len(decl.levels) == 1
            and nrules == 2
            and kind.rules[0].ctor_name.syntactic_eq(NAT_ZERO.name)
            and kind.rules[0].num_fields == 0
            and kind.rules[1].ctor_name.syntactic_eq(_NAT_SUCC_NAME)
            and kind.rules[1].num_fields == 1
        )
        node = CRec(
            name_str=name.str(),
            induct_id=ind_id,
            skip=keep + kind.num_indices,
            keep=keep,
            is_nat_rec=is_nat_rec,
            is_simple_cidx=is_simple,
            rules_rhs=rules_rhs,
            rules_nfields=rules_nfields,
            rules_ctor_ids=rules_ctor_ids,
            rules_is_rec=rules_is_rec,
        )
        # Register before compiling rule RHSs because recursive recursors
        # (Nat.rec, List.rec, ...) reference themselves inside their rules.
        # Track all recursors inserted during this top-level compile so an
        # abort rolls back any mutually-referencing half-built nodes too.
        is_root = cache._rec_compiling_depth == 0
        cache._rec_compiling_depth += 1
        cache._consts[const] = node
        cache._rec_inserted.append(const)
        try:
            dag = cache.store.dag
            for i in range(nrules):
                r = kind.rules[i]
                if dag is not None and r.rhs_id >= 0:
                    rhs_node = cache.compile_dag(dag, r.rhs_id, level_subst)
                elif r.rhs is not None:
                    rhs_node = cache.compile_expr(r.rhs, level_subst)
                else:
                    raise _EvalBail()
                rules_rhs[i] = rhs_node
                rules_is_rec[i] = _code_has_rec(rhs_node)
        except:
            cache._rec_compiling_depth -= 1
            if is_root:
                for key in cache._rec_inserted:
                    if key in cache._consts:
                        del cache._consts[key]
                del cache._rec_inserted[:]
            raise
        cache._rec_compiling_depth -= 1
        if is_root:
            del cache._rec_inserted[:]
        self.result = node

    def visit_definition(self, kind):
        const = self.const
        decl = self.decl
        if kind.has_delta_reduce_target():
            op_id = nat_op_id(const.name) if not decl.levels else OP_NONE
            node = CDef(const, decl, op_id)
            self.cache._consts[const] = node
            self.result = node


class CodeCache(object):
    """Persistent immutable `CodeNode` compiler attached to an `Environment`."""

    _attrs_ = [
        'store', 'declarations', 'prop_masks', '_consts', '_induct_ids', '_ctor_ids', '_str_vals',
        'v_true', 'v_false',
        '_ch_stack_h', '_ch_stack_st', '_ch_rev_args', '_ch_memo',
        '_rec_compiling_depth', '_rec_inserted', '_const_compiler',
    ]
    _immutable_fields_ = [
        'store', 'declarations', 'prop_masks', 'v_true?', 'v_false?', '_const_compiler',
    ]

    def __init__(self, store):
        self.store = store
        self.declarations = store.declarations
        self.prop_masks = store.prop_masks
        self._consts = r_dict(_const_eq, _const_hash)
        self._induct_ids = {}
        self._ctor_ids = {}
        self._str_vals = {}
        self.v_true = None
        self.v_false = None
        self._ch_stack_h = []
        self._ch_stack_st = []
        self._ch_rev_args = []
        self._ch_memo = {}
        self._rec_compiling_depth = 0
        self._rec_inserted = []
        self._const_compiler = _ConstCompiler(self)

    def litstr_val(self, lit):
        val = self._str_vals.get(lit.val, None)
        if val is None:
            val = VLitStr(lit)
            self._str_vals[lit.val] = val
        return val

    def refresh_bools(self):
        if self.v_true is None:
            sv = self.const_node(BOOL_TRUE).get_singleton_val()
            if sv is not None:
                self.v_true = sv
        if self.v_false is None:
            sv = self.const_node(BOOL_FALSE).get_singleton_val()
            if sv is not None:
                self.v_false = sv

    def _intern_id(self, table, name):
        idx = table.get(name, -1)
        if idx >= 0:
            return idx
        idx = len(table)
        table[name] = idx
        return idx

    def _ctor_prop_field_mask(self, decl, kind, const):
        """Bitmask of `Prop`-typed fields on a constructor of a non-`Prop`
        inductive (erased to `_V_ATOM` so unforced proof thunks inside `Type`
        values like `Decidable`/`Fin`/`Subtype` cannot pin environments)."""
        nf = kind.num_fields
        if nf <= 0:
            return 0
        ind_decl = find_decl(self.declarations, kind.induct)
        if (ind_decl is None
                or not isinstance(ind_decl.kind, Inductive)
                or len(ind_decl.levels) != len(const.levels)):
            return 0
        m, rlvl = _pm_decl_ret_sort(ind_decl, self.store.dag)
        if m < 0 or rlvl is None:
            return 0
        ind_lvl = (
            rlvl.subst_levels_lists(ind_decl.levels, const.levels)
            if ind_decl.levels else rlvl
        )
        if not ind_lvl.is_not_zero():
            return 0
        dm = decl._prop_mask
        if dm == 0:
            if self.prop_masks is None:
                return 0
            dm = init_prop_mask(decl, self.store)
        pmask = 0
        if dm > 0:
            pmask = dm
        elif dm <= -2:
            if self.prop_masks is None:
                return 0
            pmask = self.prop_masks.get((-dm) - 2).eval(
                decl.levels, const.levels,
            )
        if pmask == 0:
            return 0
        np = kind.num_params
        fmask = 0
        fi = 0
        while fi < nf and fi < 61:
            arg_pos = np + fi
            if arg_pos < 62 and (pmask & (1 << arg_pos)) != 0:
                fmask |= (1 << fi)
            fi += 1
        return fmask

    @jit.dont_look_inside
    def const_node(self, const):
        const = _canonical_const(const)
        node = self._consts.get(const, None)
        if node is not None:
            return node
        name = const.name
        decl = find_decl(self.declarations, name)
        if decl is None:
            # Don't cache absent declarations: streaming parse may declare them later.
            return _C_OPAQUE
        if decl.is_unsafe() or len(decl.levels) != len(const.levels):
            raise _EvalBail()
        return self._const_compiler.compile(const, decl)

    # Pin stack checks onto cold constant compilation so `break_cycles_v`
    # never inserts a stack check into `eval_whnf` / `portal` via `DeclKindVisitor`.
    const_node.insert_stack_check_here = True

    def _compile_leaf(self, e):
        cls = e.__class__
        if cls is BVar:
            assert isinstance(e, BVar)
            return _mk_bvar(e.id)
        if cls is LitNat:
            assert isinstance(e, LitNat)
            return CVal(mk_const_nat_from_bigint(e.val))
        if cls is LitStr:
            assert isinstance(e, LitStr)
            return CVal(self.litstr_val(e))
        if cls is Const:
            assert isinstance(e, Const)
            node = self.const_node(e)
            sv = node.get_singleton_val()
            if sv is not None:
                return CVal(sv)
            return node
        return _C_ATOM

    @jit.dont_look_inside
    def ensure_def_body(self, def_node):
        if def_node.is_compiled:
            return def_node.body
        decl = def_node.decl
        const = def_node.const
        kind = decl.kind
        assert isinstance(kind, Definition)
        level_subst = None
        if decl.levels:
            if len(decl.levels) != len(const.levels):
                raise _EvalBail()
            level_subst = {}
            for i in range(len(decl.levels)):
                level_subst[decl.levels[i]] = const.levels[i]
        dag = self.store.dag
        if dag is not None and kind.value_id >= 0:
            body = self.compile_dag(dag, kind.value_id, level_subst)
        else:
            target = kind.get_delta_reduce_target(dag)
            assert target is not None
            body = self.compile_expr(target, level_subst)
        def_node.body = body
        def_node.is_compiled = True
        return body

    def compile_litstr(self, lit):
        """Compile a `LitStr` to `String.ofList (List.cons (Char.ofNat c) ...)`
        directly as `CodeNode`s without materializing an `Expr` AST."""
        char_node = self.const_node(_CHAR_CONST)
        nil_node = self.const_node(_LIST_NIL_0)
        cons_node = self.const_node(_LIST_CONS_0)
        char_of_nat = self.const_node(_CHAR_OF_NAT_CONST)
        str_of_list = self.const_node(_STRING_OF_LIST_CONST)
        if isinstance(nil_node, CCtor) and nil_node.total_arity == 1:
            lst = _compile_full_ctor(nil_node, [char_node], True)
        else:
            lst = CApp(nil_node, [char_node])
        codepoints = decode_codepoints(lit.val)
        for i in range(len(codepoints) - 1, -1, -1):
            ch = CApp(char_of_nat, [CVal(mk_const_small_nat(codepoints[i]))])
            if isinstance(cons_node, CCtor) and cons_node.total_arity == 3:
                lst = _compile_full_ctor(cons_node, [char_node, ch, lst], True)
            else:
                lst = CApp(cons_node, [char_node, ch, lst])
        return CApp(str_of_list, [lst])

    @jit.dont_look_inside
    def compile_expr(self, expr, level_subst):
        """Compile an `Expr` AST by interning into a temporary `FlatDAG`."""
        dag = FlatDAG.new_interning(64)
        try:
            nid = dag.intern_expr(expr)
            if nid < 0:
                raise _EvalBail()
            return self.compile_dag(dag, nid, level_subst)
        finally:
            dag.free()

    def _compile_dag_leaf(self, dag, nid, hdr, level_subst):
        tag = hdr & DAG_TAG_MASK
        nodes = dag.nodes
        if tag == DAG_BVAR:
            return _mk_bvar(_s32(nodes[nid * 3 + 1]))
        if tag == DAG_LIT:
            lit = dag.lits[_s32(nodes[nid * 3 + 1])]
            if isinstance(lit, LitNat):
                return CVal(mk_const_nat_from_bigint(lit.val))
            if isinstance(lit, LitStr):
                return CVal(self.litstr_val(lit))
            return _C_ATOM
        if tag == DAG_CONST:
            name = dag.get_name(_s32(nodes[nid * 3 + 1]))
            sub = (hdr >> DAG_SUB_SHIFT) & DAG_SUB_MASK
            if sub == 0:
                lvls = []
            elif sub == 1:
                l0 = dag.levels[_s32(nodes[nid * 3 + 2])]
                if level_subst is not None and l0.has_param:
                    l0 = l0.subst_levels(level_subst)
                lvls = [l0]
            else:
                start = _s32(nodes[nid * 3 + 2])
                lids = dag.level_ids
                nl = _s32(lids[start])
                lvls = [None] * nl
                for i in range(nl):
                    lv = dag.levels[_s32(lids[start + 1 + i])]
                    if level_subst is not None and lv.has_param:
                        lv = lv.subst_levels(level_subst)
                    lvls[i] = lv
            node = self.const_node(_canonical_const(name.const(lvls)))
            sv = node.get_singleton_val()
            if sv is not None:
                return CVal(sv)
            return node
        return _C_ATOM

    @jit.dont_look_inside
    def compile_dag(self, dag, root_id, level_subst):
        """Iteratively compile a `FlatDAG` subgraph into immutable `CodeNode`s."""
        nodes = dag.nodes
        lpairs = dag.let_pairs
        ppairs = dag.proj_pairs
        memo = {}
        stack_id = [root_id]
        stack_st = [0]
        while stack_id:
            nid = stack_id.pop()
            st = stack_st.pop()
            if nid in memo:
                continue
            hdr = _s32(nodes[nid * 3])
            tag = hdr & DAG_TAG_MASK
            if st == 0:
                if tag == DAG_APP:
                    cur = nid
                    rev_args = []
                    while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_APP:
                        rev_args.append(_s32(nodes[cur * 3 + 2]))
                        cur = _s32(nodes[cur * 3 + 1])
                    stack_id.append(nid)
                    stack_st.append(1)
                    if cur not in memo:
                        stack_id.append(cur)
                        stack_st.append(0)
                    for aid in rev_args:
                        if aid not in memo:
                            stack_id.append(aid)
                            stack_st.append(0)
                elif tag == DAG_LAM:
                    bid = _s32(nodes[nid * 3 + 2])
                    stack_id.append(nid)
                    stack_st.append(1)
                    if bid not in memo:
                        stack_id.append(bid)
                        stack_st.append(0)
                elif tag == DAG_LET:
                    pidx = _s32(nodes[nid * 3 + 2])
                    vid = _s32(lpairs[pidx << 1])
                    bid = _s32(lpairs[(pidx << 1) + 1])
                    stack_id.append(nid)
                    stack_st.append(1)
                    if vid not in memo:
                        stack_id.append(vid)
                        stack_st.append(0)
                    if bid not in memo:
                        stack_id.append(bid)
                        stack_st.append(0)
                elif tag == DAG_PROJ:
                    sid_node = _s32(nodes[nid * 3 + 1])
                    stack_id.append(nid)
                    stack_st.append(1)
                    if sid_node not in memo:
                        stack_id.append(sid_node)
                        stack_st.append(0)
                else:
                    memo[nid] = self._compile_dag_leaf(dag, nid, hdr, level_subst)
            else:
                closed = dag.loose_bvar_range(nid) == 0
                if tag == DAG_APP:
                    cur = nid
                    rev_args = []
                    while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_APP:
                        rev_args.append(_s32(nodes[cur * 3 + 2]))
                        cur = _s32(nodes[cur * 3 + 1])
                    fn_node = memo[cur]
                    n = len(rev_args)
                    cargs = [None] * n
                    for i in range(n):
                        cargs[i] = memo[rev_args[n - 1 - i]]
                    if isinstance(fn_node, CCtor) and n == fn_node.total_arity:
                        fields_closed = True
                        np = fn_node.num_params
                        pmask = fn_node.prop_field_mask
                        for i in range(np, n):
                            fi = i - np
                            if fi < 61 and (pmask & (1 << fi)) != 0:
                                continue
                            if dag.loose_bvar_range(rev_args[n - 1 - i]) != 0:
                                fields_closed = False
                                break
                        memo[nid] = _compile_full_ctor(
                            fn_node, cargs, fields_closed,
                        )
                    else:
                        memo[nid] = _wrap_closed(CApp(fn_node, cargs), closed)
                elif tag == DAG_LAM:
                    memo[nid] = _mk_lam(memo[_s32(nodes[nid * 3 + 2])])
                elif tag == DAG_LET:
                    pidx = _s32(nodes[nid * 3 + 2])
                    node = CLet(
                        memo[_s32(lpairs[pidx << 1])],
                        memo[_s32(lpairs[(pidx << 1) + 1])],
                    )
                    memo[nid] = _wrap_closed(node, closed)
                elif tag == DAG_PROJ:
                    pidx = _s32(nodes[nid * 3 + 2])
                    fidx = _s32(ppairs[(pidx << 1) + 1])
                    if fidx < 0:
                        raise _EvalBail()
                    sname = dag.get_name(_s32(ppairs[pidx << 1]))
                    sid = self._intern_id(self._induct_ids, sname)
                    node = CProj(memo[_s32(nodes[nid * 3 + 1])], sid, fidx)
                    memo[nid] = _wrap_closed(node, closed)
        return memo[root_id]

    @jit.dont_look_inside
    def compile_expr_id(self, arena, root_id):
        """Iteratively compile an `ExprArena` `ExprId` DAG into `CodeNode`s."""
        memo = self._ch_memo
        stack_h = self._ch_stack_h
        stack_st = self._ch_stack_st
        rev_args = self._ch_rev_args
        stack_h.append(root_id)
        stack_st.append(0)
        try:
            while stack_h:
                h = stack_h.pop()
                st = stack_st.pop()
                if h in memo:
                    continue
                if st == 0:
                    if is_leaf(h):
                        memo[h] = self._compile_leaf(arena.leaf(h))
                        continue
                    kind = arena.kind(h)
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while arena.kind(cur) == KIND_APP:
                            rev_args.append(arena.field_b(cur))
                            cur = arena.field_a(cur)
                        stack_h.append(h)
                        stack_st.append(1)
                        if cur not in memo:
                            stack_h.append(cur)
                            stack_st.append(0)
                        for a in rev_args:
                            if a not in memo:
                                stack_h.append(a)
                                stack_st.append(0)
                    elif kind == KIND_LAMBDA:
                        body = arena.field_b(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if body not in memo:
                            stack_h.append(body)
                            stack_st.append(0)
                    elif kind == KIND_LET:
                        pair = arena.field_b(h)
                        val_h = arena.field_a(pair)
                        body_h = arena.field_b(pair)
                        stack_h.append(h)
                        stack_st.append(1)
                        if val_h not in memo:
                            stack_h.append(val_h)
                            stack_st.append(0)
                        if body_h not in memo:
                            stack_h.append(body_h)
                            stack_st.append(0)
                    elif kind == KIND_PROJ:
                        s_h = arena.field_a(h)
                        stack_h.append(h)
                        stack_st.append(1)
                        if s_h not in memo:
                            stack_h.append(s_h)
                            stack_st.append(0)
                    else:
                        memo[h] = _C_ATOM
                else:
                    kind = arena.kind(h)
                    closed = (
                        h != root_id
                        and arena.loose_bvar_range(h) == 0
                        and not arena.has_fvar(h)
                    )
                    if kind == KIND_APP:
                        cur = h
                        del rev_args[:]
                        while arena.kind(cur) == KIND_APP:
                            rev_args.append(arena.field_b(cur))
                            cur = arena.field_a(cur)
                        fn_node = memo[cur]
                        n = len(rev_args)
                        cargs = [None] * n
                        for i in range(n):
                            cargs[i] = memo[rev_args[n - 1 - i]]
                        if isinstance(fn_node, CCtor) and n == fn_node.total_arity:
                            fields_closed = True
                            np = fn_node.num_params
                            pmask = fn_node.prop_field_mask
                            for i in range(np, n):
                                fi = i - np
                                if fi < 61 and (pmask & (1 << fi)) != 0:
                                    continue
                                ah = rev_args[n - 1 - i]
                                if (arena.loose_bvar_range(ah) != 0
                                        or arena.has_fvar(ah)):
                                    fields_closed = False
                                    break
                            memo[h] = _compile_full_ctor(
                                fn_node, cargs, fields_closed,
                            )
                        else:
                            memo[h] = _wrap_closed(CApp(fn_node, cargs), closed)
                    elif kind == KIND_LAMBDA:
                        memo[h] = _mk_lam(memo[arena.field_b(h)])
                    elif kind == KIND_LET:
                        pair = arena.field_b(h)
                        node = CLet(
                            memo[arena.field_a(pair)], memo[arena.field_b(pair)],
                        )
                        memo[h] = _wrap_closed(node, closed)
                    elif kind == KIND_PROJ:
                        fidx = arena.proj_index(h)
                        if fidx < 0:
                            raise _EvalBail()
                        sid = self._intern_id(self._induct_ids, arena.name_of(h))
                        node = CProj(memo[arena.field_a(h)], sid, fidx)
                        memo[h] = _wrap_closed(node, closed)
            return memo[root_id]
        finally:
            if len(memo) > 2048:
                self._ch_memo = {}
            else:
                memo.clear()
            del stack_h[:]
            del stack_st[:]
            del rev_args[:]
