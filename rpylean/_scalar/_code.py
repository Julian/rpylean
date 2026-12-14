"""
AST and `ExprArena` -> `CodeNode` compiler (`CodeCache`) for rpylean's
JIT-traced scalar VM (`rpylean._scalar._vm`).
"""

from rpython.rlib import jit
from rpython.rlib.objectmodel import always_inline, r_dict, specialize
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
    KIND_APPS,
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
    SAFETY_SAFE,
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


_CK_OTHER = 0
_CK_APP = 1
_CK_LAM = 2
_CK_LET = 3
_CK_PROJ = 4

_DAG_TO_CK = [_CK_OTHER] * 16
_DAG_TO_CK[DAG_APP] = _CK_APP
_DAG_TO_CK[DAG_LAM] = _CK_LAM
_DAG_TO_CK[DAG_LET] = _CK_LET
_DAG_TO_CK[DAG_PROJ] = _CK_PROJ

_KIND_TO_CK = [_CK_OTHER] * 8
_KIND_TO_CK[KIND_APP] = _CK_APP
_KIND_TO_CK[KIND_APPS] = _CK_APP
_KIND_TO_CK[KIND_LAMBDA] = _CK_LAM
_KIND_TO_CK[KIND_LET] = _CK_LET
_KIND_TO_CK[KIND_PROJ] = _CK_PROJ


@always_inline
def _push_unseen(stack_id, stack_st, memo, nid):
    if nid not in memo:
        stack_id.append(nid)
        stack_st.append(0)


@always_inline
def _dag_unapp(dag, nid):
    nodes = dag.nodes
    cur = nid
    rev_args = []
    while (_s32(nodes[cur * 3]) & DAG_TAG_MASK) == DAG_APP:
        rev_args.append(_s32(nodes[cur * 3 + 2]))
        cur = _s32(nodes[cur * 3 + 1])
    return cur, rev_args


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
                if (not isinstance(ckind, Constructor)
                        or ckind.cidx != i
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
        '_ch_stack_h', '_ch_stack_st', '_ch_memo',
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
        if len(decl.levels) != len(const.levels):
            raise _EvalBail()
        if decl.safety != SAFETY_SAFE:
            self._consts[const] = _C_OPAQUE
            return _C_OPAQUE
        return self._const_compiler.compile(const, decl)

    # Pin stack checks onto cold constant compilation so `break_cycles_v`
    # never inserts a stack check into `eval_whnf` / `portal` via `DeclKindVisitor`.
    const_node.insert_stack_check_here = True

    def _lower_const(self, const):
        node = self.const_node(const)
        sv = node.get_singleton_val()
        if sv is not None:
            return CVal(sv)
        return node

    def _lower_lit(self, lit):
        cls = lit.__class__
        if cls is LitNat:
            assert isinstance(lit, LitNat)
            return CVal(mk_const_nat_from_bigint(lit.val))
        if cls is LitStr:
            assert isinstance(lit, LitStr)
            return CVal(self.litstr_val(lit))
        return _C_ATOM

    @specialize.arg(1)
    def _lower_app(self, from_dag, dag, arena, fn_node, rev_args, memo, closed):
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
                aid = rev_args[n - 1 - i]
                if from_dag:
                    is_open = dag.loose_bvar_range(aid) != 0
                else:
                    is_open = (
                        arena.loose_bvar_range(aid) != 0
                        or arena.has_fvar(aid)
                    )
                if is_open:
                    fields_closed = False
                    break
            return _compile_full_ctor(fn_node, cargs, fields_closed)
        return _wrap_closed(CApp(fn_node, cargs), closed)

    def _lower_proj(self, struct_c, sname, fidx, closed):
        if fidx < 0:
            raise _EvalBail()
        sid = self._intern_id(self._induct_ids, sname)
        return _wrap_closed(CProj(struct_c, sid, fidx), closed)

    def _compile_leaf(self, e):
        cls = e.__class__
        if cls is BVar:
            assert isinstance(e, BVar)
            return _mk_bvar(e.id)
        if cls is Const:
            assert isinstance(e, Const)
            return self._lower_const(e)
        return self._lower_lit(e)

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

    def _compile_dag_leaf(self, dag, nid, level_subst):
        nodes = dag.nodes
        hdr = _s32(nodes[nid * 3])
        tag = hdr & DAG_TAG_MASK
        if tag == DAG_BVAR:
            return _mk_bvar(_s32(nodes[nid * 3 + 1]))
        if tag == DAG_LIT:
            return self._lower_lit(dag.lits[_s32(nodes[nid * 3 + 1])])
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
            return self._lower_const(name.const(lvls))
        return _C_ATOM

    @specialize.arg(1)
    def _compile_worklist(
        self, from_dag, root_id, dag, arena, level_subst,
        memo, stack_id, stack_st,
    ):
        while stack_id:
            nid = stack_id.pop()
            st = stack_st.pop()
            if nid in memo:
                continue
            if from_dag:
                ck = _DAG_TO_CK[_s32(dag.nodes[nid * 3]) & DAG_TAG_MASK]
            else:
                if st == 0 and is_leaf(nid):
                    memo[nid] = self._compile_leaf(arena.leaf(nid))
                    continue
                ck = _KIND_TO_CK[arena.kind(nid)]
            if ck == _CK_OTHER:
                memo[nid] = (
                    self._compile_dag_leaf(dag, nid, level_subst)
                    if from_dag else _C_ATOM
                )
                continue
            if st == 0:
                stack_id.append(nid)
                stack_st.append(1)
                closed = False
            elif from_dag:
                closed = dag.loose_bvar_range(nid) == 0
            else:
                closed = (
                    nid != root_id
                    and arena.loose_bvar_range(nid) == 0
                    and not arena.has_fvar(nid)
                )
            if ck == _CK_APP:
                cur, rev_args = (
                    _dag_unapp(dag, nid) if from_dag else arena.unapp(nid)
                )
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, cur)
                    for aid in rev_args:
                        _push_unseen(stack_id, stack_st, memo, aid)
                else:
                    memo[nid] = self._lower_app(
                        from_dag, dag, arena, memo[cur], rev_args, memo, closed,
                    )
            elif ck == _CK_LAM:
                bid = (
                    _s32(dag.nodes[nid * 3 + 2])
                    if from_dag else arena.field_b(nid)
                )
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, bid)
                else:
                    memo[nid] = _mk_lam(memo[bid])
            elif ck == _CK_LET:
                if from_dag:
                    pidx = _s32(dag.nodes[nid * 3 + 2])
                    vid = _s32(dag.let_pairs[pidx << 1])
                    bid = _s32(dag.let_pairs[(pidx << 1) + 1])
                else:
                    pair = arena.field_b(nid)
                    vid = arena.field_a(pair)
                    bid = arena.field_b(pair)
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, vid)
                    _push_unseen(stack_id, stack_st, memo, bid)
                else:
                    memo[nid] = _wrap_closed(
                        CLet(memo[vid], memo[bid]), closed,
                    )
            elif ck == _CK_PROJ:
                sid_node = (
                    _s32(dag.nodes[nid * 3 + 1])
                    if from_dag else arena.field_a(nid)
                )
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, sid_node)
                else:
                    if from_dag:
                        pidx = _s32(dag.nodes[nid * 3 + 2])
                        fidx = _s32(dag.proj_pairs[(pidx << 1) + 1])
                        sname = dag.get_name(_s32(dag.proj_pairs[pidx << 1]))
                    else:
                        fidx = arena.proj_index(nid)
                        sname = arena.name_of(nid)
                    memo[nid] = self._lower_proj(
                        memo[sid_node], sname, fidx, closed,
                    )
        return memo[root_id]

    @jit.dont_look_inside
    def compile_dag(self, dag, root_id, level_subst):
        """Iteratively compile a `FlatDAG` subgraph into immutable `CodeNode`s."""
        return self._compile_worklist(
            True, root_id, dag, None, level_subst, {}, [root_id], [0],
        )

    @jit.dont_look_inside
    def compile_expr_id(self, arena, root_id):
        """Iteratively compile an `ExprArena` `ExprId` DAG into `CodeNode`s."""
        memo = self._ch_memo
        stack_h = self._ch_stack_h
        stack_st = self._ch_stack_st
        stack_h.append(root_id)
        stack_st.append(0)
        try:
            return self._compile_worklist(
                False, root_id, None, arena, None, memo, stack_h, stack_st,
            )
        finally:
            if len(memo) > 2048:
                self._ch_memo = {}
            else:
                memo.clear()
            del stack_h[:]
            del stack_st[:]
