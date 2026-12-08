"""
Application type inference and checking mixin for `KernelChecker`.
"""

from rpython.rlib.objectmodel import dont_inline

from rpylean._env._lookup import get_decl
from rpylean.exceptions import NotAFunction
from rpylean._objects._dag import (
    DAG_BVAR,
    DAG_FORALL,
    DAG_LBR_SHIFT,
    DAG_TAG_MASK,
)
from rpylean.objects import Const

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    _CHECKED_PERM,
    _KIND_MASK,
    _LEAF_INFER_PROMOTE,
    _LEAF_INFER_SEEN,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)


class _InferAppMixin(object):
    """Application type inference and checking over `ExprArena` handles."""

    @dont_inline
    def _def_eq_argcheck_traced(self, domain, arg_type, head, arg_idx):
        tracer = self.tracer
        tracer.begin_argcheck()
        ok = self.def_eq(domain, arg_type)
        tracer.end_argcheck(self._head_label(head), arg_idx)
        return ok


    @dont_inline
    def _raise_not_a_function(self, fn, fn_type):
        raise NotAFunction(
            self.declarations, self.export_expr(fn),
            inferred_type=self.export_expr(fn_type),
        )

    @dont_inline
    def _finish_app_rem(self, fn_type, mark, plen,
                        expected, exp_start, exp_n):
        arena = self.arena
        if is_leaf(fn_type):
            bid = (_s32(arena.leaf_meta[leaf_index(fn_type)]) >> 1) - 1
            return arena.spine_arg(mark + bid) if bid < plen else arena.bvar(bid - plen)
        if expected != 0 and not self.def_eq_hooked:
            if exp_n == 0:
                if (not is_leaf(expected)
                        and arena.inst_eq_buf(fn_type, mark, plen, expected)):
                    return expected
            elif arena.inst_eq_inst_buf(
                    fn_type, mark, plen, expected, exp_start, exp_n):
                return 0
        if plen == 1:
            return arena.instantiate(fn_type, arena.spine_arg(mark), 0)
        return arena.instantiate_multi_buf(fn_type, mark, plen, 0)

    def _infer_app(self, h, check, expected=0, exp_start=0, exp_n=0):
        arena = self.arena
        fn = arena.field_a(h)
        if arena.kind(fn) != KIND_APP:
            arg = arena.field_b(h)
            if is_leaf(fn):
                j = leaf_index(fn)
                fn_type = _s32(arena.leaf_infer[j])
                if fn_type == 0 or fn_type >= _LEAF_INFER_SEEN:
                    if not check:
                        return self._infer_app1_only_leaf(fn, j, arg)
                    if fn_type < _LEAF_INFER_PROMOTE and not self.def_eq_hooked:
                        e = arena.leaves[j]
                        if isinstance(e, Const):
                            arena.leaf_infer[j] = _u32(
                                _LEAF_INFER_SEEN if fn_type == 0 else fn_type + 1,
                            )
                            return self._infer_app1_const_ast(
                                fn, e, arg, expected, exp_start, exp_n,
                            )
                    fn_type = self._infer_leaf(fn, True)
                elif check:
                    cg = _s32(arena.leaf_checked[j])
                    if cg < self.check_gen:
                        fn_type = self._check_leaf(fn, fn_type)
                    elif cg != _CHECKED_PERM:
                        self._saw_nonperm = True
            else:
                fn_type = self.infer(fn, check)
            if arena.kind(fn_type) != KIND_FORALL:
                fn_type = self.whnf(fn_type)
                if arena.kind(fn_type) != KIND_FORALL:
                    self._raise_not_a_function(fn, fn_type)
            if check:
                domain = arena.field_a(fn_type)
                arg_type = self.infer_expected(arg, domain)
                if self.tracer.recording:
                    ok = self._def_eq_argcheck_traced(domain, arg_type, fn, 0)
                else:
                    ok = self.def_eq(domain, arg_type)
                if not ok:
                    self._raise_type_mismatch(arg, domain, arg_type)
            body = arena.field_b(fn_type)
            if arena.loose_bvar_range(body) == 0:
                return body
            if is_leaf(body):
                bid = (_s32(arena.leaf_meta[leaf_index(body)]) >> 1) - 1
                return arg if bid == 0 else arena.bvar(bid - 1)
            if expected != 0 and not self.def_eq_hooked:
                if exp_n == 0:
                    if not is_leaf(expected):
                        sm = arena._spine_top
                        arena.spine_push(arg)
                        ok_exp = arena.inst_eq_buf(body, sm, 1, expected)
                        arena.unapp_pop(sm)
                        if ok_exp:
                            return expected
                else:
                    sm = arena._spine_top
                    arena.spine_push(arg)
                    ok_exp = arena.inst_eq_inst_buf(
                        body, sm, 1, expected, exp_start, exp_n,
                    )
                    arena.unapp_pop(sm)
                    if ok_exp:
                        return 0
            return arena.instantiate(body, arg, 0)
        mark = arena._spine_top
        head = arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            if not check:
                if is_leaf(head):
                    j = leaf_index(head)
                    fn_type = _s32(arena.leaf_infer[j])
                    if fn_type == 0 or fn_type >= _LEAF_INFER_SEEN:
                        return self._infer_app_only_leaf_buf(head, j, mark, n)
                    return self._infer_app_only_buf(head, mark, n, fn_type, n)
                fn_type = self.infer(head, False)
                return self._infer_app_only_buf(head, mark, n, fn_type, n)
            if is_leaf(head):
                j = leaf_index(head)
                fn_type = _s32(arena.leaf_infer[j])
                if fn_type == 0 or fn_type >= _LEAF_INFER_SEEN:
                    if fn_type < _LEAF_INFER_PROMOTE and not self.def_eq_hooked:
                        e = arena.leaves[j]
                        if isinstance(e, Const):
                            arena.leaf_infer[j] = _u32(
                                _LEAF_INFER_SEEN if fn_type == 0 else fn_type + 1,
                            )
                            return self._infer_app_const_ast_buf(
                                head, e, mark, n, expected, exp_start, exp_n,
                            )
                    fn_type = self._infer_leaf(head, True)
                else:
                    cg = _s32(arena.leaf_checked[j])
                    if cg < self.check_gen:
                        fn_type = self._check_leaf(head, fn_type)
                    elif cg != _CHECKED_PERM:
                        self._saw_nonperm = True
            else:
                fn_type = self.infer(head, True)
            fn_type = self._infer_app_rem_buf(head, mark, n, n - 1, 0, fn_type)
            plen = self._rem_plen
            if plen > 0:
                if is_leaf(fn_type):
                    bid = (_s32(arena.leaf_meta[leaf_index(fn_type)]) >> 1) - 1
                    return arena.spine_arg(mark + bid) if bid < plen else arena.bvar(bid - plen)
                if expected != 0 and not self.def_eq_hooked:
                    if exp_n == 0:
                        if (not is_leaf(expected)
                                and arena.inst_eq_buf(fn_type, mark, plen, expected)):
                            return expected
                    elif arena.inst_eq_inst_buf(
                            fn_type, mark, plen, expected, exp_start, exp_n):
                        return 0
                if plen == 1:
                    return arena.instantiate(fn_type, arena.spine_arg(mark), 0)
                return arena.instantiate_multi_buf(fn_type, mark, plen, 0)
            return fn_type
        finally:
            arena.unapp_pop(mark)

    @dont_inline
    def _infer_app_rem_whnf(self, head, mark, n, i, plen, fn_type):
        arena = self.arena
        if plen > 0:
            if plen == 1:
                fn_type = arena.instantiate(
                    fn_type, arena.spine_arg(mark + i + 1), 0,
                )
            else:
                fn_type = arena.instantiate_multi_buf(
                    fn_type, mark + i + 1, plen, 0,
                )
        fn_type = self.whnf(fn_type)
        if arena.kind(fn_type) != KIND_FORALL:
            self._not_a_function_buf(head, mark, n, i, fn_type)
        return fn_type

    def _infer_app_rem_buf(self, head, mark, n, start_i, plen, fn_type):
        """Check arguments ``start_i .. 0`` of ``head`` (sitting at
        `_spine_buf[mark:mark+n]`) against the imported type handle ``fn_type``
        with ``plen`` pending substitutions. Writes final ``plen`` to
        ``self._rem_plen`` and returns the un-instantiated codomain ``fn_type``
        (keeping arguments at 7 registers with zero stack-arg spills)."""
        arena = self.arena
        i = start_i
        while i >= 0:
            arg = arena.spine_arg(mark + i)
            if arena.kind(fn_type) != KIND_FORALL:
                fn_type = self._infer_app_rem_whnf(
                    head, mark, n, i, plen, fn_type,
                )
                plen = 0
            domain = arena.field_a(fn_type)
            if plen == 0 or arena.loose_bvar_range(domain) == 0:
                arg_type = self.infer_expected(arg, domain)
            elif is_leaf(domain):
                bid = (_s32(arena.leaf_meta[leaf_index(domain)]) >> 1) - 1
                if bid < plen:
                    domain = arena.spine_arg(mark + i + 1 + bid)
                else:
                    domain = arena.bvar(bid - plen)
                arg_type = self.infer_expected(arg, domain)
            else:
                if not self.def_eq_hooked and not is_leaf(arg):
                    ak = _s32(arena.recs[rec_index(arg) << 2]) & _KIND_MASK
                    if ak == KIND_APP:
                        arg_type = self._infer_app_expected_pat(
                            arg, domain, mark + i + 1, plen,
                        )
                    elif ak == KIND_LAMBDA and arena.kind(domain) == KIND_FORALL:
                        arg_type = self._infer_lambda_expected_pat(
                            arg, domain, mark + i + 1, plen,
                        )
                    elif ak == KIND_LET:
                        arg_type = self._infer_let_expected_pat(
                            arg, domain, mark + i + 1, plen,
                        )
                    else:
                        arg_type = self.infer(arg, True)
                    if arg_type == 0:
                        fn_type = arena.field_b(fn_type)
                        if arena.loose_bvar_range(fn_type) == 0:
                            plen = 0
                        else:
                            plen += 1
                        i -= 1
                        continue
                else:
                    arg_type = self.infer(arg, True)
                if (not is_leaf(arg_type)
                        and not self.def_eq_hooked
                        and arena.inst_eq_buf(domain, mark + i + 1, plen, arg_type)):
                    fn_type = arena.field_b(fn_type)
                    if arena.loose_bvar_range(fn_type) == 0:
                        plen = 0
                    else:
                        plen += 1
                    i -= 1
                    continue
                if plen == 1:
                    domain = arena.instantiate(
                        domain, arena.spine_arg(mark + i + 1), 0,
                    )
                else:
                    domain = arena.instantiate_multi_buf(
                        domain, mark + i + 1, plen, 0,
                    )
            if self.tracer.recording:
                ok = self._def_eq_argcheck_traced(domain, arg_type, head, n - 1 - i)
            else:
                ok = self.def_eq(domain, arg_type)
            if not ok:
                self._raise_type_mismatch(arg, domain, arg_type)
            fn_type = arena.field_b(fn_type)
            if arena.loose_bvar_range(fn_type) == 0:
                plen = 0
            else:
                plen += 1
            i -= 1
        self._rem_plen = plen
        return fn_type

    @dont_inline
    def _infer_app1_const_ast_nonforall(self, fn, j, e, decl, arg):
        arena = self.arena
        tracer = self.tracer
        if decl.type is not None:
            fn_type = arena.import_const_expr(e, decl, decl.type)
        else:
            dag = self.env.dag
            assert dag is not None
            fn_type = arena.import_const_dag(e, decl, dag, decl.type_id)
        arena.leaf_infer[j] = _u32(fn_type)
        fn_type = self.whnf(fn_type)
        if arena.kind(fn_type) != KIND_FORALL:
            self._raise_not_a_function(fn, fn_type)
        domain = arena.field_a(fn_type)
        arg_type = self.infer_expected(arg, domain)
        tracing = tracer.recording
        if tracing:
            tracer.begin_argcheck()
        ok = self.def_eq(domain, arg_type)
        if tracing:
            tracer.end_argcheck(self._head_label(fn), 0)
        if not ok:
            self._raise_type_mismatch(arg, domain, arg_type)
        body = arena.field_b(fn_type)
        if arena.loose_bvar_range(body) == 0:
            return body
        if is_leaf(body):
            bid = (_s32(arena.leaf_meta[leaf_index(body)]) >> 1) - 1
            return arg if bid == 0 else arena.bvar(bid - 1)
        return arena.instantiate(body, arg, 0)

    @dont_inline
    def _infer_app1_const_ast(self, fn, e, arg, expected, exp_start, exp_n):
        """Check 1-arg application ``fn arg`` directly on ``decl.type`` AST
        when ``fn`` is an unimported `Const` leaf (``leaf_infer[j] == 0``),
        avoiding importing unused binder domains and `KIND_FORALL` records."""
        arena = self.arena
        j = leaf_index(fn)
        decl = self._leaf_decl(fn, e)
        if decl is None:
            decl = get_decl(self.declarations, e.name)
        cg = _s32(arena.leaf_checked[j])
        if cg < self.check_gen:
            self._check_const_leaf(j, e, decl)
        elif cg != _CHECKED_PERM:
            self._saw_nonperm = True
        dt = decl.type
        if dt is None:
            dag = self.env.dag
            assert dag is not None
            tid = decl.type_id
            if dag.tag(tid) == DAG_FORALL:
                return self._infer_app1_const_dag(
                    fn, e, decl, dag, tid, arg, expected, exp_start, exp_n,
                )
        return self._infer_app1_const_ast_nonforall(fn, j, e, decl, arg)

    @dont_inline
    def _infer_app1_const_dag(self, fn, e, decl, dag, tid, arg,
                              expected, exp_start, exp_n):
        """Check 1-arg application ``fn arg`` directly on `FlatDAG` ``decl.type_id``."""
        arena = self.arena
        nodes = dag.nodes
        params = decl.levels
        clevels = e.levels
        tbase = tid * 3
        dom_id = _s32(nodes[tbase + 1])
        body_id = _s32(nodes[tbase + 2])
        matched = False
        if (not is_leaf(arg)
                and (_s32(arena.recs[rec_index(arg) << 2]) & _KIND_MASK) == KIND_LAMBDA
                and (_s32(nodes[dom_id * 3]) & DAG_TAG_MASK) == DAG_FORALL):
            arg_type = self._infer_lambda_expected_dag(
                arg, e, decl, dag, dom_id, 0, 0,
            )
            if (arg_type == 0
                    or arena.dag_inst_eq_buf(dag, dom_id, params, clevels, 0, 0, arg_type)):
                matched = True
            else:
                domain = arena.import_const_dag(e, decl, dag, dom_id)
        else:
            arg_type = self.infer(arg, True)
            if arena.dag_inst_eq_buf(dag, dom_id, params, clevels, 0, 0, arg_type):
                matched = True
            else:
                domain = arena.import_const_dag(e, decl, dag, dom_id)
        if not matched:
            if self.tracer.recording:
                ok = self._def_eq_argcheck_traced(domain, arg_type, fn, 0)
            else:
                ok = self.def_eq(domain, arg_type)
            if not ok:
                self._raise_type_mismatch(arg, domain, arg_type)
        bhdr = _s32(nodes[body_id * 3])
        if (bhdr >> DAG_LBR_SHIFT) == 0:
            if expected != 0 and exp_n == 0:
                if arena.dag_inst_eq_buf(dag, body_id, params, clevels, 0, 0, expected):
                    return expected
            return arena.import_const_dag(e, decl, dag, body_id)
        if (bhdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[body_id * 3 + 1])
            return arg if bid == 0 else arena.bvar(bid - 1)
        sm = arena._spine_top
        arena.spine_push(arg)
        try:
            if expected != 0 and exp_n == 0:
                if arena.dag_inst_eq_buf(dag, body_id, params, clevels, sm, 1, expected):
                    return expected
            return arena.import_const_dag_subst_buf(e, decl, dag, body_id, sm, 1)
        finally:
            arena.unapp_pop(sm)

    @dont_inline
    def _infer_app_const_dag_buf(self, head, e, decl, dag, cur_id, mark, n,
                                 expected, exp_start, exp_n):
        """Check multi-arg application ``head args`` directly on `FlatDAG`
        ``decl.type_id``, verifying binder domains structurally via
        `dag_inst_eq_buf` without importing `KIND_FORALL` records."""
        arena = self.arena
        nodes = dag.nodes
        params = decl.levels
        clevels = e.levels
        plen = 0
        i = n - 1
        while i >= 0:
            cbase = cur_id * 3
            chdr = _s32(nodes[cbase])
            if (chdr & DAG_TAG_MASK) != DAG_FORALL:
                fn_type = arena.import_const_dag(e, decl, dag, cur_id)
                fn_type = self._infer_app_rem_buf(
                    head, mark, n, i, plen, fn_type,
                )
                rem_plen = self._rem_plen
                if rem_plen == 0:
                    return fn_type
                return self._finish_app_rem(
                    fn_type, mark, rem_plen, expected, exp_start, exp_n,
                )
            arg = arena.spine_arg(mark + i)
            dom_id = _s32(nodes[cbase + 1])
            dom_hdr = _s32(nodes[dom_id * 3])
            if plen > 0 and (dom_hdr & DAG_TAG_MASK) == DAG_BVAR:
                bid = _s32(nodes[dom_id * 3 + 1])
                if bid < plen:
                    domain = arena.spine_arg(mark + i + 1 + bid)
                else:
                    domain = arena.bvar(bid - plen)
                arg_type = self.infer_expected(arg, domain)
            elif (not is_leaf(arg)
                    and (_s32(arena.recs[rec_index(arg) << 2]) & _KIND_MASK) == KIND_LAMBDA
                    and (dom_hdr & DAG_TAG_MASK) == DAG_FORALL):
                dom_n = 0 if (plen == 0 or (dom_hdr >> DAG_LBR_SHIFT) == 0) else plen
                arg_type = self._infer_lambda_expected_dag(
                    arg, e, decl, dag, dom_id, mark + i + 1, dom_n,
                )
                if (arg_type == 0
                        or arena.dag_inst_eq_buf(
                            dag, dom_id, params, clevels, mark + i + 1, dom_n,
                            arg_type)):
                    cur_id = _s32(nodes[cbase + 2])
                    if (_s32(nodes[cur_id * 3]) >> DAG_LBR_SHIFT) == 0:
                        plen = 0
                    else:
                        plen += 1
                    i -= 1
                    continue
                if dom_n == 0:
                    domain = arena.import_const_dag(e, decl, dag, dom_id)
                else:
                    domain = arena.import_const_dag_subst_buf(
                        e, decl, dag, dom_id, mark + i + 1, dom_n,
                    )
            else:
                dom_n = 0 if (plen == 0 or (dom_hdr >> DAG_LBR_SHIFT) == 0) else plen
                arg_type = self.infer(arg, True)
                if arena.dag_inst_eq_buf(
                        dag, dom_id, params, clevels, mark + i + 1, dom_n, arg_type):
                    cur_id = _s32(nodes[cbase + 2])
                    if (_s32(nodes[cur_id * 3]) >> DAG_LBR_SHIFT) == 0:
                        plen = 0
                    else:
                        plen += 1
                    i -= 1
                    continue
                if dom_n == 0:
                    domain = arena.import_const_dag(e, decl, dag, dom_id)
                else:
                    domain = arena.import_const_dag_subst_buf(
                        e, decl, dag, dom_id, mark + i + 1, dom_n,
                    )
            if self.tracer.recording:
                ok = self._def_eq_argcheck_traced(domain, arg_type, head, n - 1 - i)
            else:
                ok = self.def_eq(domain, arg_type)
            if not ok:
                self._raise_type_mismatch(arg, domain, arg_type)
            cur_id = _s32(nodes[cbase + 2])
            if (_s32(nodes[cur_id * 3]) >> DAG_LBR_SHIFT) == 0:
                plen = 0
            else:
                plen += 1
            i -= 1
        chdr = _s32(nodes[cur_id * 3])
        if plen > 0 and (chdr & DAG_TAG_MASK) == DAG_BVAR:
            bid = _s32(nodes[cur_id * 3 + 1])
            return arena.spine_arg(mark + bid) if bid < plen else arena.bvar(bid - plen)
        if expected != 0 and exp_n == 0:
            if arena.dag_inst_eq_buf(dag, cur_id, params, clevels, mark, plen, expected):
                return expected
        if plen > 0:
            return arena.import_const_dag_subst_buf(e, decl, dag, cur_id, mark, plen)
        return arena.import_const_dag(e, decl, dag, cur_id)

    @dont_inline
    def _infer_app_const_ast_buf(self, head, e, mark, n,
                                 expected, exp_start, exp_n):
        """Check multi-arg application ``head args`` (at `_spine_buf[mark:mark+n]`)
        when ``head`` is an unimported `Const` leaf (``leaf_infer[j] == 0``),
        dispatching `FlatDAG` `ForAll` types to `_infer_app_const_dag_buf`."""
        arena = self.arena
        j = leaf_index(head)
        decl = self._leaf_decl(head, e)
        if decl is None:
            decl = get_decl(self.declarations, e.name)
        cg = _s32(arena.leaf_checked[j])
        if cg < self.check_gen:
            self._check_const_leaf(j, e, decl)
        elif cg != _CHECKED_PERM:
            self._saw_nonperm = True
        cur = decl.type
        if cur is None:
            dag = self.env.dag
            assert dag is not None
            tid = decl.type_id
            if dag.tag(tid) == DAG_FORALL:
                return self._infer_app_const_dag_buf(
                    head, e, decl, dag, tid, mark, n,
                    expected, exp_start, exp_n,
                )
            fn_type = arena.import_const_dag(e, decl, dag, tid)
        else:
            fn_type = arena.import_const_expr(e, decl, cur)
        arena.leaf_infer[j] = _u32(fn_type)
        fn_type = self._infer_app_rem_buf(head, mark, n, n - 1, 0, fn_type)
        rem_plen = self._rem_plen
        if rem_plen == 0:
            return fn_type
        return self._finish_app_rem(
            fn_type, mark, rem_plen, expected, exp_start, exp_n,
        )

    @dont_inline
    def _infer_app1_only_leaf(self, fn, j, arg):
        """Infer the type of ``fn arg`` in ``check=False`` mode when ``fn`` is
        a leaf with ``leaf_infer[j] == 0``. Peels a leading ``ForAll`` on
        ``decl.type`` before importing so its unused domain is never imported."""
        arena = self.arena
        e = arena.leaves[j]
        if isinstance(e, Const):
            decl = self._leaf_decl(fn, e)
            if decl is None:
                decl = get_decl(self.declarations, e.name)
            dag = self.env.dag
            if decl.type_id >= 0 and dag is not None:
                tid = decl.type_id
                if dag.tag(tid) == DAG_FORALL:
                    nodes = dag.nodes
                    cur_id = _s32(nodes[tid * 3 + 2])
                    chdr = _s32(nodes[cur_id * 3])
                    if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[cur_id * 3 + 1])
                        return arg if bid == 0 else arena.bvar(bid - 1)
                    if (chdr >> DAG_LBR_SHIFT) == 0:
                        return arena.import_const_dag(e, decl, dag, cur_id)
                    sm = arena._spine_top
                    arena.spine_push(arg)
                    try:
                        return arena.import_const_dag_subst_buf(
                            e, decl, dag, cur_id, sm, 1,
                        )
                    finally:
                        arena.unapp_pop(sm)
        fn_type = self._infer_leaf(fn, False)
        if arena.kind(fn_type) != KIND_FORALL:
            fn_type = self.whnf(fn_type)
            if arena.kind(fn_type) != KIND_FORALL:
                self._raise_not_a_function(fn, fn_type)
        body = arena.field_b(fn_type)
        if arena.loose_bvar_range(body) == 0:
            return body
        if is_leaf(body):
            bid = (_s32(arena.leaf_meta[leaf_index(body)]) >> 1) - 1
            return arg if bid == 0 else arena.bvar(bid - 1)
        return arena.instantiate(body, arg, 0)

    @dont_inline
    def _infer_app_only_leaf_buf(self, head, j, mark, n):
        """Infer the type of ``head args`` (with ``args`` at
        `_spine_buf[mark:mark+n]`) in ``check=False`` mode when ``head`` is a
        leaf with ``leaf_infer[j] == 0``. Strips up to ``n`` leading
        ``ForAll`` binders on ``decl.type`` before importing so unused binder
        domains are never imported into the arena."""
        arena = self.arena
        e = arena.leaves[j]
        if isinstance(e, Const):
            decl = self._leaf_decl(head, e)
            if decl is None:
                decl = get_decl(self.declarations, e.name)
            dag = self.env.dag
            if decl.type_id >= 0 and dag is not None:
                nodes = dag.nodes
                cur_id = decl.type_id
                k = 0
                while k < n and (_s32(nodes[cur_id * 3]) & DAG_TAG_MASK) == DAG_FORALL:
                    cur_id = _s32(nodes[cur_id * 3 + 2])
                    k += 1
                if k > 0:
                    chdr = _s32(nodes[cur_id * 3])
                    if k == n:
                        if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                            bid = _s32(nodes[cur_id * 3 + 1])
                            return (
                                arena.spine_arg(mark + bid)
                                if bid < n
                                else arena.bvar(bid - n)
                            )
                        return arena.import_const_dag_subst_buf(
                            e, decl, dag, cur_id, mark, n,
                        )
                    rem = n - k
                    if (chdr & DAG_TAG_MASK) == DAG_BVAR:
                        bid = _s32(nodes[cur_id * 3 + 1])
                        fn_type = (
                            arena.spine_arg(mark + rem + bid)
                            if bid < k
                            else arena.bvar(bid - k)
                        )
                    else:
                        fn_type = arena.import_const_dag_subst_buf(
                            e, decl, dag, cur_id, mark + rem, k,
                        )
                    return self._infer_app_only_buf(head, mark, n, fn_type, rem)
        fn_type = self._infer_leaf(head, False)
        return self._infer_app_only_buf(head, mark, n, fn_type, n)

    def _infer_app_only_buf(self, head, mark, n, fn_type, rem):
        """
        The type of ``head args`` (with ``args`` at `_spine_buf[mark:mark+n]`)
        given ``head``'s type after stripping the first ``n - rem`` arguments,
        trusting the arguments.
        """
        arena = self.arena
        plen = 0
        i = rem - 1
        while i >= 0:
            if arena.kind(fn_type) != KIND_FORALL:
                if plen > 0:
                    if plen == 1:
                        fn_type = arena.instantiate(
                            fn_type, arena.spine_arg(mark + i + 1), 0,
                        )
                    else:
                        fn_type = arena.instantiate_multi_buf(
                            fn_type, mark + i + 1, plen, 0,
                        )
                    plen = 0
                fn_type = self.whnf(fn_type)
                if arena.kind(fn_type) != KIND_FORALL:
                    self._not_a_function_buf(head, mark, n, i, fn_type)
            fn_type = arena.field_b(fn_type)
            if arena.loose_bvar_range(fn_type) == 0:
                plen = 0
            else:
                plen += 1
            i -= 1
        if plen > 0:
            if is_leaf(fn_type):
                bid = (_s32(arena.leaf_meta[leaf_index(fn_type)]) >> 1) - 1
                return arena.spine_arg(mark + bid) if bid < plen else arena.bvar(bid - plen)
            if plen == 1:
                fn_type = arena.instantiate(fn_type, arena.spine_arg(mark), 0)
            else:
                fn_type = arena.instantiate_multi_buf(fn_type, mark, plen, 0)
        return fn_type

    def _not_a_function_buf(self, head, mark, n, i, fn_type):
        arena = self.arena
        spine = head
        j = n - 1
        while j > i:
            spine = arena.cons_app(spine, arena.spine_arg(mark + j))
            j -= 1
        raise NotAFunction(
            self.declarations, self.export_expr(spine),
            inferred_type=self.export_expr(fn_type),
        )

    def _not_a_function(self, head, args, i, fn_type):
        arena = self.arena
        spine = head
        j = len(args) - 1
        while j > i:
            spine = arena.cons_app(spine, args[j])
            j -= 1
        raise NotAFunction(
            self.declarations, self.export_expr(spine),
            inferred_type=self.export_expr(fn_type),
        )
