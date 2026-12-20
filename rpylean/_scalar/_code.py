"""
`FlatDAG` and `ExprArena` -> `CodeNode` compiler (`CodeCache`) for rpylean's
JIT-traced scalar VM (`rpylean._scalar._vm`).
"""

from rpython.rlib import jit
from rpython.rlib.objectmodel import always_inline, r_dict, specialize
from rpython.rlib.rarithmetic import LONG_BIT

from rpylean._env._analyses import (
    _pm_decl_ret_sort,
    init_prop_mask,
    major_induct_decl,
)
from rpylean._env._lookup import find_decl
from rpylean._objects._dag import (
    DAG_APP,
    DAG_BVAR,
    DAG_CONST,
    DAG_FORALL,
    DAG_LAM,
    DAG_LET,
    DAG_LIT,
    DAG_PROJ,
    DAG_SORT,
    FlatDAG,
)
from rpylean._objects._exprs import (
    _BYTE_ARRAY_GET_NAME,
    _BYTE_ARRAY_SIZE_NAME,
    _EQ_NAME,
    _EQ_REC_NAME,
    _EQ_REFL_NAME,
    _NAT_REC_NAME,
    _NAT_SUCC_NAME,
    _QUOT_LIFT_NAME,
    _QUOT_MK_NAME,
    _QUOT_REC_NAME,
    _canonical_const,
    _mk_litbytearray,
)
from rpylean._objects._ir import (
    KIND_APP,
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PROJ,
    is_leaf,
)
from rpylean._scalar._analysis import (
    _is_cbvar_idx,
    _peel_capp,
    _peel_clams,
    _try_extract_brec_on,
)
from rpylean._scalar._nodes import (
    _BVAR_OVERFLOW_BIT,
    _C_ATOM,
    _C_OPAQUE,
    _C_QUOT_LIFT,
    CTOR_BOOL_FALSE,
    CTOR_BOOL_TRUE,
    CTOR_NAT_SUCC,
    CTOR_NAT_ZERO,
    CTOR_NORMAL,
    CTOR_QUOT_MK,
    FIN_DIRECT,
    FIN_NEVER,
    FIN_POLY,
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
    CInduct,
    CLam,
    CLet,
    CProj,
    CRec,
    CRecPlan,
    CThunk,
    CVal,
    Thunk,
    VClosedAtom,
    VCtor1,
    VCtor2,
    VCtorN,
    VLitByteArray,
    VLitStr,
    VSmallNat,
    _bvar_uses_zero,
    _EvalBail,
    _mk_bvar,
    mk_nat_from_bigint,
    mk_small_nat,
)
from rpylean.objects import (
    BOOL_FALSE,
    BOOL_TRUE,
    BYTE_ARRAY,
    LEVEL_ZERO,
    NAT_OP_NONE as OP_NONE,
    NAT_ZERO,
    SAFETY_SAFE,
    STRING,
    BVar,
    Const,
    Constructor,
    DeclKindWalker,
    Definition,
    Inductive,
    LevelParam,
    LitByteArray,
    LitNat,
    LitStr,
    Name,
    Quotient,
    Sort,
    name_dict,
    nat_op_id,
    syntactic_eq,
)

_ARRAY_MK_0 = Name.from_str("Array.mk").const([LEVEL_ZERO])
_LIST_CONS_0 = Name.from_str("List.cons").const([LEVEL_ZERO])
_LIST_NIL_0 = Name.from_str("List.nil").const([LEVEL_ZERO])
_UINT8_CONST = Name.simple("UInt8").const()
_UINT8_OF_NAT_CONST = Name.from_str("UInt8.ofNat").const()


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


def _push_rw(stack_n, stack_d, stack_st, node, depth, st):
    stack_n.append(node)
    stack_d.append(depth)
    stack_st.append(st)


def _rewrite_code_list(old_list, memo):
    m = len(old_list)
    new_list = [None] * m
    changed = False
    i = 0
    while i < m:
        nf = memo[old_list[i]]
        if nf is not old_list[i]:
            changed = True
        new_list[i] = nf
        i += 1
    return new_list, changed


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
                _push_rw(stack_n, stack_d, stack_st, n, d, 1)
                _push_rw(stack_n, stack_d, stack_st, n.body, d + 1, 0)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                _push_rw(stack_n, stack_d, stack_st, n, d, 1)
                _push_rw(stack_n, stack_d, stack_st, n.fn, d, 0)
                for a in n.args:
                    _push_rw(stack_n, stack_d, stack_st, a, d, 0)
            elif tag == TAG_LET:
                assert isinstance(n, CLet)
                _push_rw(stack_n, stack_d, stack_st, n, d, 1)
                _push_rw(stack_n, stack_d, stack_st, n.val_code, d, 0)
                _push_rw(stack_n, stack_d, stack_st, n.body, d + 1, 0)
            elif tag == TAG_PROJ:
                assert isinstance(n, CProj)
                _push_rw(stack_n, stack_d, stack_st, n, d, 1)
                _push_rw(stack_n, stack_d, stack_st, n.struct_code, d, 0)
            elif tag == TAG_FULL_CTOR:
                assert isinstance(n, CFullCtor)
                _push_rw(stack_n, stack_d, stack_st, n, d, 1)
                for f in n.field_codes:
                    _push_rw(stack_n, stack_d, stack_st, f, d, 0)
            else:
                memo[n] = n
        else:
            if tag == TAG_LAM:
                assert isinstance(n, CLam)
                nb = memos[d + 1][n.body]
                if nb is n.body:
                    memo[n] = n
                else:
                    fk = (
                        FIN_DIRECT if n.memo_fin
                        else (FIN_POLY if n.memo_eligible else FIN_NEVER)
                    )
                    memo[n] = CLam(nb, fk)
            elif tag == TAG_APP:
                assert isinstance(n, CApp)
                nfn = memo[n.fn]
                new_args, changed = _rewrite_code_list(n.args, memo)
                memo[n] = CApp(nfn, new_args) if (changed or nfn is not n.fn) else n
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
                new_fc, changed = _rewrite_code_list(n.field_codes, memo)
                memo[n] = (
                    CFullCtor(n.ctor_node, new_fc) if changed else n
                )
            else:
                memo[n] = n
    return memos[0][root]


def _mk_lam(body, fin_kind=FIN_NEVER):
    """Construct `CLam(body, fin_kind)`, floating non-trivial `CLet` bindings
    that do not depend on `BVar(0)` outside the lambda (full laziness)."""
    floated = None
    cur = body
    while isinstance(cur, CLet) and cur.uses_val:
        vc = cur.val_code
        vtag = vc.tag
        if ((vtag == TAG_APP or vtag == TAG_LET or vtag == TAG_PROJ)
                and not _bvar_uses_zero(vc._bvar_mask)):
            if floated is None:
                floated = []
            floated.append(_rewrite_bvars(vc, False))
            cur = _rewrite_bvars(cur.body, True)
        else:
            break
    res = CLam(cur, fin_kind)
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
                    return CVal(mk_small_nat(v0.n + 1))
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


def _level_subst_lists(decl, const):
    if not decl.levels:
        return None, None
    if len(decl.levels) != len(const.levels):
        raise _EvalBail()
    return decl.levels, const.levels


@always_inline
def _push_unseen(stack_id, stack_st, memo, nid):
    if nid not in memo:
        stack_id.append(nid)
        stack_st.append(0)


def _is_eq_refl_type_dag(dag, n0, lvl_name):
    if dag.tag(n0) != DAG_FORALL:
        return False
    d0 = dag.node_a(n0)
    if dag.tag(d0) != DAG_SORT:
        return False
    s0 = dag.node_sort_level(d0)
    if not (isinstance(s0, LevelParam) and s0.name.syntactic_eq(lvl_name)):
        return False
    n1 = dag.node_b(n0)
    if dag.tag(n1) != DAG_FORALL:
        return False
    d1 = dag.node_a(n1)
    if not (dag.tag(d1) == DAG_BVAR and dag.node_a(d1) == 0):
        return False
    n2 = dag.node_b(n1)
    head_id, rev_args = dag.unapp_ids(n2)
    if len(rev_args) != 3 or dag.tag(head_id) != DAG_CONST:
        return False
    if not dag.node_const_name(head_id).syntactic_eq(_EQ_NAME):
        return False
    lvls = dag.node_const_levels(head_id)
    if len(lvls) != 1:
        return False
    lv0 = lvls[0]
    if not (isinstance(lv0, LevelParam) and lv0.name.syntactic_eq(lvl_name)):
        return False
    return (
        dag.tag(rev_args[2]) == DAG_BVAR and dag.node_a(rev_args[2]) == 1
        and dag.tag(rev_args[1]) == DAG_BVAR and dag.node_a(rev_args[1]) == 0
        and dag.tag(rev_args[0]) == DAG_BVAR and dag.node_a(rev_args[0]) == 0
    )


def _is_eq_refl_type(dag, cdecl):
    """Verify `Eq.refl` has exact type `∀ {α : Sort u} (a : α), Eq.{u} α a a`."""
    if len(cdecl.levels) != 1:
        return False
    lvl_name = cdecl.levels[0]
    if dag is not None and cdecl.type_id >= 0:
        return _is_eq_refl_type_dag(dag, cdecl.type_id, lvl_name)
    ty = cdecl.type
    if ty is None:
        return False
    tmp = FlatDAG.new_interning(16)
    try:
        nid = tmp.intern_expr(ty)
        return nid >= 0 and _is_eq_refl_type_dag(tmp, nid, lvl_name)
    finally:
        tmp.free()


def _is_4lam_bvar0_dag(dag, cur):
    for _ in range(4):
        if dag.tag(cur) != DAG_LAM:
            return False
        cur = dag.node_b(cur)
    return dag.tag(cur) == DAG_BVAR and dag.node_a(cur) == 0


def _is_4lam_bvar0(dag, rhs_id, rhs):
    """Verify an `Eq.rec` rule RHS is `fun α a motive refl => refl`."""
    if dag is not None and rhs_id >= 0:
        return _is_4lam_bvar0_dag(dag, rhs_id)
    if rhs is None:
        return False
    tmp = FlatDAG.new_interning(16)
    try:
        nid = tmp.intern_expr(rhs)
        return nid >= 0 and _is_4lam_bvar0_dag(tmp, nid)
    finally:
        tmp.free()


def _extract_canonical_rec_rule(rec_node, rhs_node, keep, skip, nfields):
    """Recognize standard Lean recursor rules of the form:
        fun p_0 ... p_{keep-1} f_0 ... f_{nfields-1} =>
            p_{minor} arg_0 ... arg_{m-1}
    where each `arg_k` is either a constructor field `f_j` (`e = j >= 0`) or,
    when `skip == keep` (no indices), a direct recursive call
    `rec_node p_0 ... p_{keep-1} f_j` (`e = -(j + 1) < 0`).
    Returns a `CRecPlan` or `None` (falling back to `_bind_rec_rule`).
    """
    total = keep + nfields
    body = _peel_clams(rhs_node, total)
    if body is None:
        return None
    if isinstance(body, CBVar):
        idx = body.idx
        if nfields <= idx < total:
            return CRecPlan(total - 1 - idx, [])
        return None
    if not isinstance(body, CApp):
        return None
    fn = body.fn
    if not isinstance(fn, CBVar):
        return None
    fn_idx = fn.idx
    if not (nfields <= fn_idx < total):
        return None
    minor_idx = total - 1 - fn_idx
    cargs = body.args
    m = len(cargs)
    entries = [0] * m
    for k in range(m):
        a = cargs[k]
        if isinstance(a, CBVar):
            a_idx = a.idx
            if 0 <= a_idx < nfields:
                entries[k] = nfields - 1 - a_idx
            else:
                return None
        elif (skip == keep
                and isinstance(a, CApp)
                and a.fn is rec_node
                and len(a.args) == keep + 1):
            rargs = a.args
            ok = True
            for j in range(keep):
                if not _is_cbvar_idx(rargs[j], total - 1 - j):
                    ok = False
                    break
            if not ok:
                return None
            maj = rargs[keep]
            if not isinstance(maj, CBVar):
                return None
            m_idx = maj.idx
            if not (0 <= m_idx < nfields):
                return None
            entries[k] = -(nfields - 1 - m_idx) - 1
        else:
            return None
    return CRecPlan(minor_idx, entries)


def _is_standard_quot_rec_body(cache, body):
    """Verify `Quot.rec` is Lean 4's standard definition via `Eq.ndrecOn`,
    `Eq.ndrec`, verified K-like `Eq.rec`, `PSigma.{fst,snd,mk}`, `Quot.lift`,
    and `Quot.indep` (eliminating into a non-`Prop` motive), so reducing
    `Quot.rec α r motive f h (Quot.mk _ _ a)` to `f a` matches kernel WHNF."""
    inner = _peel_capp(_peel_clams(body, 6), 6)
    if inner is None:
        return False
    c_ndrec_on = inner.fn
    if not isinstance(c_ndrec_on, CDef):
        return False
    qargs = inner.args
    if not _is_cbvar_idx(qargs[3], 0):
        return False
    a_app = _peel_capp(qargs[1], 3)
    m_app = _peel_capp(qargs[5], 3)
    if a_app is None or m_app is None:
        return False
    c_fst = a_app.fn
    c_snd = m_app.fn
    if not (isinstance(c_fst, CDef) and isinstance(c_snd, CDef)):
        return False
    fst_lift = _peel_capp(a_app.args[2], 6)
    snd_lift = _peel_capp(m_app.args[2], 6)
    if (fst_lift is None or fst_lift.fn is not _C_QUOT_LIFT
            or not _is_cbvar_idx(fst_lift.args[5], 0)):
        return False
    if (snd_lift is None or snd_lift.fn is not _C_QUOT_LIFT
            or not _is_cbvar_idx(snd_lift.args[5], 0)):
        return False
    indep1 = _peel_capp(fst_lift.args[3], 4)
    indep2 = _peel_capp(snd_lift.args[3], 4)
    if indep1 is None or indep2 is None:
        return False
    c_indep = indep1.fn
    if (not isinstance(c_indep, CDef)
            or indep2.fn is not c_indep
            or not _is_cbvar_idx(indep1.args[3], 2)
            or not _is_cbvar_idx(indep2.args[3], 2)):
        return False

    # Verify `Eq.ndrecOn` -> `Eq.ndrec` -> verified K-like `Eq.rec`.
    nb = _peel_capp(_peel_clams(cache.ensure_def_body(c_ndrec_on), 6), 6)
    if nb is None:
        return False
    c_ndrec = nb.fn
    if not isinstance(c_ndrec, CDef):
        return False
    nargs = nb.args
    if not (_is_cbvar_idx(nargs[1], 4) and _is_cbvar_idx(nargs[3], 0)
            and _is_cbvar_idx(nargs[4], 2) and _is_cbvar_idx(nargs[5], 1)):
        return False
    eb = _peel_capp(_peel_clams(cache.ensure_def_body(c_ndrec), 6), 6)
    if eb is None:
        return False
    c_eq_rec = eb.fn
    if not (isinstance(c_eq_rec, CRec) and c_eq_rec.is_eq_rec):
        return False
    eargs = eb.args
    if not (_is_cbvar_idx(eargs[1], 4) and _is_cbvar_idx(eargs[3], 2)
            and _is_cbvar_idx(eargs[4], 1) and _is_cbvar_idx(eargs[5], 0)):
        return False

    # Verify `PSigma.fst` / `PSigma.snd` project fields 0 and 1 of the same struct.
    fb = _peel_clams(cache.ensure_def_body(c_fst), 3)
    if not (isinstance(fb, CProj) and _is_cbvar_idx(fb.struct_code, 0)
            and fb.field_idx == 0):
        return False
    sb = _peel_clams(cache.ensure_def_body(c_snd), 3)
    if not (isinstance(sb, CProj) and _is_cbvar_idx(sb.struct_code, 0)
            and sb.field_idx == 1 and sb.struct_id == fb.struct_id):
        return False

    # Verify `Quot.indep` constructs `PSigma.mk (Quot.mk a) (f a)` with intact fields.
    ib = _peel_clams(cache.ensure_def_body(c_indep), 5)
    if not isinstance(ib, CFullCtor):
        return False
    psigma_mk = ib.ctor_node
    if (psigma_mk.induct_id != fb.struct_id
            or psigma_mk.num_fields != 2
            or (psigma_mk.prop_field_mask & 3) != 0
            or len(ib.field_codes) != 2):
        return False
    fc0 = ib.field_codes[0]
    if not (isinstance(fc0, CFullCtor)
            and fc0.ctor_node.tag_kind == CTOR_QUOT_MK
            and len(fc0.field_codes) == 1
            and _is_cbvar_idx(fc0.field_codes[0], 0)):
        return False
    fc1 = _peel_capp(ib.field_codes[1], 1)
    return (
        fc1 is not None
        and _is_cbvar_idx(fc1.fn, 1)
        and _is_cbvar_idx(fc1.args[0], 0)
    )


class _ConstCompiler(DeclKindWalker):
    """Compile a `Declaration` into its `CodeNode` by dispatching on `DeclarationKind`."""

    _attrs_ = ['cache', 'const', 'decl', 'result']

    def __init__(self, cache):
        self.cache = cache
        self.const = None
        self.decl = None
        self.result = None

    def compile(self, const, decl):
        prev_const = self.const
        prev_decl = self.decl
        prev_result = self.result
        self.const = const
        self.decl = decl
        self.result = None
        try:
            decl.kind.accept(self)
            res = self.result
        finally:
            self.const = prev_const
            self.decl = prev_decl
            self.result = prev_result
        if res is None:
            res = _C_OPAQUE
        self.cache._consts[const] = res
        return res

    def visit_quotient(self, kind):
        const = self.const
        name = const.name
        cache = self.cache
        if kind.kind == Quotient.KIND_TYPE:
            self.result = CInduct(name.str())
            return
        if kind.kind == Quotient.KIND_LIFT and name.syntactic_eq(_QUOT_LIFT_NAME):
            if len(const.levels) != 2:
                raise _EvalBail()
            self.result = _C_QUOT_LIFT
            return
        if kind.kind == Quotient.KIND_CTOR and name.syntactic_eq(_QUOT_MK_NAME):
            if len(const.levels) != 1:
                raise _EvalBail()
            self.result = CCtor(
                cidx=0,
                ctor_id=cache._intern_id(cache._ctor_ids, name),
                induct_id=cache._intern_id(cache._induct_ids, name),
                num_params=2,
                num_fields=1,
                tag_kind=CTOR_QUOT_MK,
            )
            return

    def visit_inductive(self, kind):
        self.result = CInduct(self.const.name.str())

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
        self.result = CCtor(
            cidx=kind.cidx,
            ctor_id=cache._intern_id(cache._ctor_ids, name),
            induct_id=cache._intern_id(cache._induct_ids, kind.induct),
            num_params=kind.num_params,
            num_fields=kind.num_fields,
            tag_kind=tag_kind,
            prop_field_mask=prop_field_mask,
        )

    def visit_recursor(self, kind):
        nrules = len(kind.rules)
        if nrules == 0:
            self.result = _C_OPAQUE
            return
        const = self.const
        decl = self.decl
        name = const.name
        cache = self.cache
        lparams, llevels = _level_subst_lists(decl, const)
        rules_rhs = [None] * nrules
        rules_nfields = [0] * nrules
        rules_ctor_ids = [0] * nrules
        rules_is_rec = [False] * nrules
        rules_plans = [None] * nrules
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
        is_eq_rec = False
        if (bool(kind.k)
                and name.syntactic_eq(_EQ_REC_NAME)
                and kind.num_params == 2
                and kind.num_motives == 1
                and kind.num_minors == 1
                and kind.num_indices == 1
                and len(decl.levels) == 2
                and len(kind.all) == 1
                and kind.all[0].syntactic_eq(_EQ_NAME)
                and nrules == 1
                and kind.rules[0].ctor_name.syntactic_eq(_EQ_REFL_NAME)
                and kind.rules[0].num_fields == 0):
            ind_decl = find_decl(cache.declarations, _EQ_NAME)
            refl_decl = find_decl(cache.declarations, _EQ_REFL_NAME)
            dag = cache.store.dag
            if (ind_decl is not None
                    and ind_decl.safety == SAFETY_SAFE
                    and len(ind_decl.levels) == 1
                    and refl_decl is not None
                    and refl_decl.safety == SAFETY_SAFE):
                ikind = ind_decl.kind
                rkind = refl_decl.kind
                if (isinstance(ikind, Inductive)
                        and ikind.num_params == 2
                        and ikind.num_indices == 1
                        and ikind.is_k
                        and len(ikind.ctor_names) == 1
                        and ikind.ctor_names[0].syntactic_eq(_EQ_REFL_NAME)
                        and isinstance(rkind, Constructor)
                        and rkind.induct.syntactic_eq(_EQ_NAME)
                        and rkind.num_params == 2
                        and rkind.num_fields == 0
                        and _is_eq_refl_type(dag, refl_decl)
                        and _is_4lam_bvar0(dag, kind.rules[0].rhs_id, kind.rules[0].rhs)):
                    is_eq_rec = True
        if not is_eq_rec:
            maj_decl = major_induct_decl(
                kind, decl, cache.declarations, cache.store.dag,
            )
            if maj_decl is None and kind.all:
                maj_decl = find_decl(cache.declarations, kind.all[0])
            if maj_decl is not None:
                maj_ind = maj_decl.kind
                if isinstance(maj_ind, Inductive) and (maj_ind.has_eta or maj_ind.is_k):
                    _, rlvl = _pm_decl_ret_sort(maj_decl, cache.store.dag)
                    if rlvl is None:
                        self.result = _C_OPAQUE
                        return
                    n_ind = len(maj_decl.levels)
                    n_rec = len(const.levels)
                    if n_ind > 0 and n_rec >= n_ind:
                        start = n_rec - n_ind
                        assert start >= 0
                        ind_lvl = rlvl.subst_levels_lists(
                            maj_decl.levels,
                            const.levels[start:],
                        )
                    else:
                        ind_lvl = rlvl
                    if not ind_lvl.is_not_zero():
                        self.result = _C_OPAQUE
                        return
        skip = keep + kind.num_indices
        node = CRec(
            name_str=name.str(),
            induct_id=ind_id,
            skip=skip,
            keep=keep,
            is_nat_rec=is_nat_rec,
            is_simple_cidx=is_simple,
            rules_rhs=rules_rhs,
            rules_nfields=rules_nfields,
            rules_ctor_ids=rules_ctor_ids,
            rules_is_rec=rules_is_rec,
            rules_plans=rules_plans,
            is_eq_rec=is_eq_rec,
        )
        # Register before compiling rule RHSs because recursive recursors
        # (Nat.rec, List.rec, ...) reference themselves inside their rules.
        # Save `rec_mark` so an abort rolls back this recursor and any nested
        # recursors it inserted — even if an outer caller (such as `Quot.rec`
        # probing in `visit_definition`) swallows `_EvalBail`.
        is_root = cache._rec_compiling_depth == 0
        rec_mark = len(cache._rec_inserted)
        cache._rec_compiling_depth += 1
        cache._consts[const] = node
        cache._rec_inserted.append(const)
        try:
            dag = cache.store.dag
            for i in range(nrules):
                r = kind.rules[i]
                rhs_node = cache._compile_dag_or_expr(
                    dag, r.rhs_id, r.rhs, lparams, llevels,
                )
                rules_rhs[i] = rhs_node
                rules_is_rec[i] = _code_has_rec(rhs_node)
                if not is_nat_rec and not is_eq_rec:
                    rules_plans[i] = _extract_canonical_rec_rule(
                        node, rhs_node, keep, skip, r.num_fields,
                    )
        except:
            cache._rec_compiling_depth -= 1
            j = len(cache._rec_inserted) - 1
            while j >= rec_mark:
                key = cache._rec_inserted[j]
                if key in cache._consts:
                    del cache._consts[key]
                j -= 1
            del cache._rec_inserted[rec_mark:]
            raise
        cache._rec_compiling_depth -= 1
        if is_root:
            del cache._rec_inserted[:]
        self.result = node

    def visit_definition(self, kind):
        const = self.const
        decl = self.decl
        cache = self.cache
        if kind.has_delta_reduce_target():
            if (not decl.levels
                    and (const.name.syntactic_eq(_BYTE_ARRAY_GET_NAME)
                         or const.name.syntactic_eq(_BYTE_ARRAY_SIZE_NAME))):
                self.result = _C_OPAQUE
                return
            op_id = nat_op_id(const.name) if not decl.levels else OP_NONE
            def_node = CDef(const, decl, op_id)
            if (op_id == OP_NONE
                    and const.name.syntactic_eq(_QUOT_REC_NAME)
                    and len(decl.levels) == 2
                    and len(const.levels) == 2):
                cache._consts[const] = def_node
                is_std = False
                try:
                    body = cache.ensure_def_body(def_node)
                    is_std = _is_standard_quot_rec_body(cache, body)
                except _EvalBail:
                    is_std = False
                self.result = _C_QUOT_LIFT if is_std else def_node
                return
            self.result = def_node


class CodeCache(object):
    """Persistent immutable `CodeNode` compiler attached to an `Environment`."""

    _attrs_ = [
        'store', 'declarations', 'prop_masks', '_consts', '_induct_ids', '_ctor_ids',
        'string_id', 'byte_array_id', '_str_vals', '_ba_vals',
        '_type_fin_memo', 'v_true', 'v_false',
        '_ch_stack_h', '_ch_stack_st', '_ch_memo',
        '_rec_compiling_depth', '_rec_inserted', '_const_compiler',
    ]
    _immutable_fields_ = [
        'store', 'declarations', 'prop_masks', 'string_id', 'byte_array_id',
        'v_true?', 'v_false?', '_const_compiler',
    ]

    def __init__(self, store):
        self.store = store
        self.declarations = store.declarations
        self.prop_masks = store.prop_masks
        self._consts = r_dict(_const_eq, _const_hash)
        self._induct_ids = name_dict()
        self._ctor_ids = name_dict()
        self.string_id = self._intern_id(self._induct_ids, STRING.name)
        self.byte_array_id = self._intern_id(self._induct_ids, BYTE_ARRAY.name)
        self._str_vals = {}
        self._ba_vals = {}
        self._type_fin_memo = name_dict()
        self.v_true = None
        self.v_false = None
        self._ch_stack_h = []
        self._ch_stack_st = []
        self._ch_memo = {}
        self._rec_compiling_depth = 0
        self._rec_inserted = []
        self._const_compiler = _ConstCompiler(self)

    def litbytearray_val(self, lit):
        val = self._ba_vals.get(lit.val, None)
        if val is None:
            val = VLitByteArray(lit)
            self._ba_vals[lit.val] = val
        return val

    def litstr_val(self, lit):
        val = self._str_vals.get(lit.val, None)
        if val is None:
            ba = self.litbytearray_val(_mk_litbytearray(lit.val))
            val = VLitStr(lit, ba)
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

    def _const_type_fin_kind(self, name):
        """Classify a binder type head `name`:
        - `FIN_NEVER`: rigid `Inductive` that can never produce `Fin`-like `VCtor2`.
        - `FIN_DIRECT`: rigid `Inductive` with a 2-field `prop_field_mask == 2` ctor.
        - `FIN_POLY`: alias, `Quot`, polymorphic, or unclassified (runtime probe)."""
        cached = self._type_fin_memo.get(name, -1)
        if cached >= 0:
            return cached
        decl = find_decl(self.declarations, name)
        if decl is None:
            return FIN_POLY
        kind = decl.kind
        if isinstance(kind, Inductive):
            m, rlvl = _pm_decl_ret_sort(decl, self.store.dag)
            if m >= 0 and rlvl is not None and not rlvl.has_param and not rlvl.is_not_zero():
                # `Prop`-valued inductives (e.g. `Exists`) always have `prop_field_mask == 0`.
                self._type_fin_memo[name] = FIN_NEVER
                return FIN_NEVER
            res = FIN_NEVER
            for cname in kind.ctor_names:
                cdecl = find_decl(self.declarations, cname)
                if cdecl is None:
                    return FIN_POLY
                ckind = cdecl.kind
                if not isinstance(ckind, Constructor):
                    return FIN_POLY
                if ckind.num_fields == 2:
                    dm = cdecl._prop_mask
                    if dm == 0:
                        if self.prop_masks is None:
                            res = FIN_POLY
                            continue
                        dm = init_prop_mask(cdecl, self.store)
                    if dm > 0:
                        np = ckind.num_params
                        pos1 = np + 1
                        if pos1 < 62 and (dm & (1 << pos1)) != 0 and (dm & (1 << np)) == 0:
                            res = FIN_DIRECT
                            break
                    elif dm == -1 and cdecl._prop_mask == 0:
                        # Transient (`store.dag is None` or `type_id < 0`): don't cache.
                        return FIN_POLY
                    else:
                        # Unclassified (`dm == -1`, may be upgraded by WHNF `_compute_prop_mask`)
                        # or level-dependent (`dm <= -2`, e.g. `PSigma`): runtime probe.
                        res = FIN_POLY
            self._type_fin_memo[name] = res
            return res
        # Definition (type alias), Quotient (`Quot.lift` eliminates into types), etc.
        self._type_fin_memo[name] = FIN_POLY
        return FIN_POLY

    @specialize.arg(1)
    def _type_fin_kind(self, from_dag, dag, arena, tid):
        """Conservative static classification of lambda binder type `tid`."""
        if from_dag:
            while dag.tag(tid) == DAG_APP:
                tid = dag.node_a(tid)
            t = dag.tag(tid)
            if t == DAG_SORT or t == DAG_FORALL:
                return FIN_NEVER
            if t == DAG_CONST:
                return self._const_type_fin_kind(dag.node_const_name(tid))
            return FIN_POLY
        tid = arena.head(tid)
        if is_leaf(tid):
            leaf = arena.leaf(tid)
            cls = leaf.__class__
            if cls is Sort:
                return FIN_NEVER
            if cls is Const:
                assert isinstance(leaf, Const)
                return self._const_type_fin_kind(leaf.name)
            return FIN_POLY
        return FIN_NEVER if arena.kind(tid) == KIND_FORALL else FIN_POLY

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
            return CVal(mk_nat_from_bigint(lit.val))
        if cls is LitStr:
            assert isinstance(lit, LitStr)
            return CVal(self.litstr_val(lit))
        if cls is LitByteArray:
            assert isinstance(lit, LitByteArray)
            return CVal(self.litbytearray_val(lit))
        if cls is Sort:
            return CVal(VClosedAtom())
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

    def _compile_dag_or_expr(self, dag, nid, expr, lparams, llevels):
        if dag is not None and nid >= 0:
            return self.compile_dag(dag, nid, lparams, llevels)
        if expr is not None:
            return self.compile_expr(expr, lparams, llevels)
        raise _EvalBail()

    @jit.dont_look_inside
    def ensure_def_body(self, def_node):
        if def_node.is_compiled:
            return def_node.body
        decl = def_node.decl
        const = def_node.const
        kind = decl.kind
        assert isinstance(kind, Definition)
        lparams, llevels = _level_subst_lists(decl, const)
        body = self._compile_dag_or_expr(
            self.store.dag, kind.value_id, kind.value, lparams, llevels,
        )
        if def_node.name_str.endswith(".brecOn"):
            brec = _try_extract_brec_on(self, def_node, body)
            if brec is not None:
                body = brec
        def_node.body = body
        def_node.is_compiled = True
        return body

    def compile_litbytearray_data(self, lit):
        """Compile field 0 (`ByteArray.data`) of a `LitByteArray` to
        `Array.mk.{0} UInt8 (List.cons.{0} UInt8 (UInt8.ofNat b) ...)`
        directly as `CodeNode`s without materializing an `Expr` AST."""
        uint8_node = self.const_node(_UINT8_CONST)
        nil_node = self.const_node(_LIST_NIL_0)
        cons_node = self.const_node(_LIST_CONS_0)
        of_nat_node = self.const_node(_UINT8_OF_NAT_CONST)
        array_mk_node = self.const_node(_ARRAY_MK_0)
        if (array_mk_node is _C_OPAQUE
                or nil_node is _C_OPAQUE
                or cons_node is _C_OPAQUE
                or of_nat_node is _C_OPAQUE):
            raise _EvalBail()
        if isinstance(nil_node, CCtor) and nil_node.total_arity == 1:
            lst = _compile_full_ctor(nil_node, [uint8_node], True)
        else:
            lst = CApp(nil_node, [uint8_node])
        cons_ctor = (
            cons_node
            if (isinstance(cons_node, CCtor) and cons_node.total_arity == 3)
            else None
        )
        bs = lit.val
        for i in range(len(bs) - 1, -1, -1):
            byte_node = CApp(of_nat_node, [CVal(mk_small_nat(ord(bs[i])))])
            if cons_ctor is not None:
                lst = _compile_full_ctor(cons_ctor, [uint8_node, byte_node, lst], True)
            else:
                lst = CApp(cons_node, [uint8_node, byte_node, lst])
        if isinstance(array_mk_node, CCtor) and array_mk_node.total_arity == 2:
            return _compile_full_ctor(array_mk_node, [uint8_node, lst], True)
        return CApp(array_mk_node, [uint8_node, lst])

    @jit.dont_look_inside
    def compile_expr(self, expr, lparams=None, llevels=None):
        """Compile an `Expr` AST by interning into a temporary `FlatDAG`."""
        dag = FlatDAG.new_interning(64)
        try:
            nid = dag.intern_expr(expr)
            if nid < 0:
                raise _EvalBail()
            return self.compile_dag(dag, nid, lparams, llevels)
        finally:
            dag.free()

    def _compile_dag_leaf(self, dag, nid, lparams, llevels):
        tag = dag.tag(nid)
        if tag == DAG_BVAR:
            return _mk_bvar(dag.node_a(nid))
        if tag == DAG_LIT:
            return self._lower_lit(dag.node_lit(nid))
        if tag == DAG_CONST:
            name = dag.node_const_name(nid)
            lvls = dag.node_const_levels(nid)
            if lparams is not None and lvls:
                assert llevels is not None
                for i in range(len(lvls)):
                    lv = lvls[i]
                    if lv.has_param:
                        lvls[i] = lv.subst_levels_lists(lparams, llevels)
            return self._lower_const(name.const(lvls))
        if tag == DAG_SORT or (tag == DAG_FORALL and dag.loose_bvar_range(nid) == 0):
            return CVal(VClosedAtom())
        return _C_ATOM

    @specialize.arg(1)
    def _compile_worklist(
        self, from_dag, root_id, dag, arena, lparams, llevels,
        memo, stack_id, stack_st, wrap_root=False,
    ):
        while stack_id:
            nid = stack_id.pop()
            st = stack_st.pop()
            if nid in memo:
                continue
            if from_dag:
                ck = _DAG_TO_CK[dag.tag(nid)]
            else:
                if st == 0 and is_leaf(nid):
                    memo[nid] = self._compile_leaf(arena.leaf(nid))
                    continue
                ck = _KIND_TO_CK[arena.kind(nid)]
            if ck == _CK_OTHER:
                if from_dag:
                    memo[nid] = self._compile_dag_leaf(
                        dag, nid, lparams, llevels,
                    )
                elif arena.loose_bvar_range(nid) == 0 and not arena.has_fvar(nid):
                    memo[nid] = CVal(VClosedAtom())
                else:
                    memo[nid] = _C_ATOM
                continue
            if st == 0:
                stack_id.append(nid)
                stack_st.append(1)
                closed = False
            elif from_dag:
                closed = dag.loose_bvar_range(nid) == 0
            else:
                closed = (
                    (wrap_root or nid != root_id)
                    and arena.loose_bvar_range(nid) == 0
                    and not arena.has_fvar(nid)
                )
            if ck == _CK_APP:
                cur, rev_args = (
                    dag.unapp_ids(nid) if from_dag else arena.unapp(nid)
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
                bid = dag.node_b(nid) if from_dag else arena.field_b(nid)
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, bid)
                else:
                    tid = dag.node_a(nid) if from_dag else arena.field_a(nid)
                    fin_kind = self._type_fin_kind(from_dag, dag, arena, tid)
                    memo[nid] = _mk_lam(memo[bid], fin_kind)
            elif ck == _CK_LET:
                if from_dag:
                    vid = dag.node_let_value(nid)
                    bid = dag.node_let_body(nid)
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
                sid_node = dag.node_a(nid) if from_dag else arena.field_a(nid)
                if st == 0:
                    _push_unseen(stack_id, stack_st, memo, sid_node)
                else:
                    if from_dag:
                        fidx = dag.node_proj_field_index(nid)
                        sname = dag.node_proj_struct_name(nid)
                    else:
                        fidx = arena.proj_index(nid)
                        sname = arena.name_of(nid)
                    memo[nid] = self._lower_proj(
                        memo[sid_node], sname, fidx, closed,
                    )
        return memo[root_id]

    @jit.dont_look_inside
    def compile_dag(self, dag, root_id, lparams=None, llevels=None):
        """Iteratively compile a `FlatDAG` subgraph into immutable `CodeNode`s."""
        return self._compile_worklist(
            True, root_id, dag, None, lparams, llevels, {}, [root_id], [0],
        )

    @jit.dont_look_inside
    def compile_expr_id(self, arena, root_id, memo=None):
        """Iteratively compile an `ExprArena` `ExprId` DAG into `CodeNode`s.
        When a persistent per-session `memo` dict is provided, already-compiled
        `ExprId`s are reused directly so repeated scalar evaluations within one
        declaration share `CLam` identities and compiled JIT loops."""
        persistent = memo is not None
        if persistent:
            cached = memo.get(root_id, None)
            if cached is not None:
                return cached
            if len(memo) > 2048:
                memo.clear()
        else:
            memo = self._ch_memo
        stack_h = self._ch_stack_h
        stack_st = self._ch_stack_st
        stack_h.append(root_id)
        stack_st.append(0)
        try:
            return self._compile_worklist(
                False, root_id, None, arena, None, None,
                memo, stack_h, stack_st, persistent,
            )
        finally:
            if not persistent:
                if len(memo) > 2048:
                    self._ch_memo = {}
                else:
                    memo.clear()
            del stack_h[:]
            del stack_st[:]
