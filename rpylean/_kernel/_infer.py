"""
Core closed/open/application/binder/projection type inference mixin for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean._env._analyses import init_proj_cache
from rpylean._env._lookup import _decl_visible, find_decl, get_decl
from rpylean.exceptions import (
    InvalidProjection,
    LooseBoundVariable,
    NotAFunction,
    NotASort,
    TypeMismatch,
)
from rpylean.objects import (
    DAG_BVAR,
    DAG_FORALL,
    DAG_LBR_SHIFT,
    DAG_TAG_MASK,
    SAFETY_SAFE,
    BVar,
    Const,
    FVar,
    ForAll,
    Inductive,
    LEVEL_ZERO,
    LitNat,
    LitStr,
    NAT,
    STRING,
    Sort,
)

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    MEMO_SLOTS,
    M_CHECKED_GEN,
    M_INFER,
    _CHECKED_PERM,
    _KIND_MASK,
    _LEAF_INFER_PROMOTE,
    _LEAF_INFER_SEEN,
    _LF_FVAR_OPEN,
    _OPEN_RECORDS,
    _s32,
    _subst_level_fast,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)


class _InferMixin(object):
    """Type inference and checking over handles and open contexts."""

    # ---- inference -------------------------------------------------------

    def fvar_for(self, h):
        """The canonical free variable opening the binder record ``h``,
        whose domain is closed."""
        return self.fvar_for_domain(h, self.arena.field_a(h))

    def fvar_for_domain(self, h, domain):
        """Non-scoped lookup/creation of the canonical FVar for ``(h, domain)``."""
        fv = self._open_fvar(h, domain)
        self._close_fvar(fv)
        return fv

    def _open_fvar(self, h, domain):
        """
        Return the canonical free variable opening binder record ``h``
        with substituted domain ``domain``, and mark it active
        (`_LF_FVAR_OPEN`) until the matching `_close_fvar` / `_close_fvars`.

        If the cached FVar is already actively open on an enclosing call
        frame, allocate a fresh uncached FVar to prevent variable capture.
        """
        arena = self.arena
        key = self._pair_key(h, domain)
        if key != 0:
            fv = self._fvars.get(key, 0)
            if fv != 0:
                j = leaf_index(fv)
                hk = _s32(arena.leaf_head_kind[j])
                if (hk & _LF_FVAR_OPEN) == 0:
                    arena.leaf_checked[j] = _u32(self.check_gen)
                    arena.leaf_head_kind[j] = _u32(hk | _LF_FVAR_OPEN)
                    return fv
                fv = self._fresh_fvar(h, domain)
                j = leaf_index(fv)
                arena.leaf_head_kind[j] = _u32(
                    _s32(arena.leaf_head_kind[j]) | _LF_FVAR_OPEN
                )
                return fv
        if not arena.record_nodes:
            fv = arena._new_anon_fvar_leaf()
        else:
            binder = arena.binder_of(h)
            own = binder.fvar()
            if arena.has_fvar_leaf(own):
                fv = arena._new_fvar_leaf(FVar(binder))
            else:
                # The binder's own variable serves its first opening, so an
                # error in it is marked where whoever opens the binder
                # outside the machine (the printer, say) puts the variable.
                fv = arena._new_fvar_leaf(own)
        j = leaf_index(fv)
        arena.leaf_infer[j] = _u32(domain)
        arena.leaf_checked[j] = _u32(self.check_gen)
        arena.leaf_head_kind[j] = _u32(
            _s32(arena.leaf_head_kind[j]) | _LF_FVAR_OPEN
        )
        if key != 0:
            self._fvars.set(key, fv)
        return fv

    @always_inline
    def _close_fvar(self, fv):
        j = leaf_index(fv)
        self.arena.leaf_head_kind[j] = _u32(
            _s32(self.arena.leaf_head_kind[j]) & ~_LF_FVAR_OPEN
        )

    @always_inline
    def _close_fvars(self, fvars):
        hk = self.arena.leaf_head_kind
        i = len(fvars) - 1
        while i >= 0:
            j = leaf_index(fvars[i])
            hk[j] = _u32(_s32(hk[j]) & ~_LF_FVAR_OPEN)
            i -= 1

    def _fresh_fvar(self, h, domain):
        """Allocate a guaranteed-fresh free variable for binder ``h`` with
        domain ``domain`` without touching the reuse cache."""
        arena = self.arena
        if not arena.record_nodes:
            fv = arena._new_anon_fvar_leaf()
        else:
            fv = arena._new_fvar_leaf(FVar(arena.binder_of(h)))
        j = leaf_index(fv)
        arena.leaf_infer[j] = _u32(domain)
        arena.leaf_checked[j] = _u32(self.check_gen)
        return fv

    def _top_fvar(self, idx, fun_expr, domain):
        """Canonical free variable for top-level telescope position ``idx``
        with domain handle ``domain``. Reused across declarations in the same
        warm epoch so shared file-level `variable` prefixes share their
        checked domain, WHNF, infer, and def_eq memos."""
        key = self._pair_key(idx + 1, domain)
        if key != 0:
            fv = self._top_fvars.get(key, 0)
            if fv != 0:
                self.arena.leaf_checked[leaf_index(fv)] = _u32(self.check_gen)
                return fv
        arena = self.arena
        if not arena.record_nodes:
            fv = arena._new_anon_fvar_leaf()
        else:
            binder = fun_expr.get_binder()
            own = binder.fvar()
            if arena.has_fvar_leaf(own):
                fv = arena._new_fvar_leaf(FVar(binder))
            else:
                fv = arena._new_fvar_leaf(own)
        j = leaf_index(fv)
        arena.leaf_infer[j] = _u32(domain)
        arena.leaf_checked[j] = _u32(self.check_gen)
        if key != 0:
            self._top_fvars.set(key, fv)
        return fv

    def infer(self, h, check):
        """
        The type of ``h``. In ``check`` mode every application argument
        is checked against its domain, every binder type against being a
        sort, every let value against its type, and every constant
        against the declaration order and safety; otherwise the term is
        trusted to be well-typed and only the type is computed.
        """
        arena = self.arena
        if is_leaf(h):
            j = leaf_index(h)
            t = _s32(arena.leaf_infer[j])
            if 0 < t < _LEAF_INFER_SEEN:
                if check:
                    cg = _s32(arena.leaf_checked[j])
                    if cg < self.check_gen:
                        return self._check_leaf(h, t)
                    if cg != _CHECKED_PERM:
                        self._saw_nonperm = True
                return t
            return self._infer_leaf(h, check)
        ri = rec_index(h)
        mbase = ri * MEMO_SLOTS
        memos = arena.memos
        if check:
            cg = _s32(memos[mbase + M_CHECKED_GEN])
            if cg >= self.check_gen:
                if cg != _CHECKED_PERM:
                    self._saw_nonperm = True
                t = _s32(memos[mbase + M_INFER])
                if t != 0:
                    return t
                return self._infer_miss(h, ri, mbase, False)
        else:
            t = _s32(memos[mbase + M_INFER])
            if t != 0:
                return t
        return self._infer_miss(h, ri, mbase, check)

    @dont_inline
    def _infer_miss(self, h, ri, mbase, check):
        arena = self.arena
        kind = _s32(arena.recs[ri << 2]) & _KIND_MASK
        prev_np = self._saw_nonperm
        if check:
            self._saw_nonperm = False
        if kind == KIND_APP:
            t = self._infer_app(h, check)
        elif kind == KIND_LAMBDA:
            if (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                    and arena.is_heavy(h)):
                if check:
                    self._saw_nonperm = True
                t = self._infer_open_lambda(h, [], 0, check)
            else:
                t = self._infer_lambda(h, check)
        elif kind == KIND_FORALL:
            if (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                    and arena.is_heavy(h)):
                if check:
                    self._saw_nonperm = True
                t = self._infer_open_forall(h, [], 0, check)
            else:
                t = self._infer_forall(h, check)
        elif kind == KIND_LET:
            if (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                    and arena.is_heavy(h)):
                if check:
                    self._saw_nonperm = True
                t = self._infer_open_let(h, [], 0, check)
            else:
                t = self._infer_let(h, check)
        elif kind == KIND_PROJ:
            t = self._infer_proj(h, [], 0, check)
        else:
            raise RuntimeError("infer: internal pair record")
        arena.memos[mbase + M_INFER] = _u32(t)
        if check:
            child_np = self._saw_nonperm
            self._saw_nonperm = prev_np or child_np
            self._mark_checked_rec(ri, mbase, child_np)
        return t

    # Under the binders of a heavy term nothing is substituted into it:
    # its loose bound variables are read off a context instead,
    # innermost first, of what each stands for (the free variable
    # opening a binder, or a let's value). `chain` is the context as a
    # record chain, for keying what has been inferred under it. A
    # subterm is given its context's entries only where a type comes to
    # depend on it, or once it is light: substituting into a light term
    # is cheap, and what is inferred of the result is shared with its
    # every other occurrence, at whatever depth.

    def _push(self, ctx, chain, entry):
        """Extend the context innermost; the extended context's chain."""
        if ctx:
            chain = self.arena.cons(KIND_PAIR, entry, chain)
        else:
            chain = entry
        ctx.insert(0, entry)
        return chain

    def _pop(self, ctx, count):
        while count > 0:
            ctx.pop(0)
            count -= 1

    def _materialize(self, h, ctx, chain):
        """``h`` with the context substituted for its loose variables."""
        arena = self.arena
        if arena.loose_bvar_range(h) == 0:
            return h
        if len(ctx) == 1:
            return arena.instantiate(h, ctx[0], 0)
        return arena.instantiate_multi_ctx(h, ctx, chain)

    def _infer_open(self, h, ctx, chain, check):
        """The type of ``h`` with the context standing for its loose
        bound variables."""
        arena = self.arena
        if arena.loose_bvar_range(h) == 0:
            return self.infer(h, check)
        if is_leaf(h):
            return self.infer(
                ctx[(_s32(arena.leaf_meta[leaf_index(h)]) >> 1) - 1], check,
            )
        if not arena.is_heavy(h):
            return self.infer(self._materialize(h, ctx, chain), check)
        memo = self._open_memo
        t = memo.get(h, (chain << 1) | 1, 0)
        if t != 0:
            return t
        if not check:
            t = memo.get(h, chain << 1, 0)
            if t != 0:
                return t
        kind = arena.kind(h)
        if kind == KIND_APP:
            t = self._infer_open_app(h, ctx, chain, check)
        elif kind == KIND_LAMBDA:
            t = self._infer_open_lambda(h, ctx, chain, check)
        elif kind == KIND_FORALL:
            t = self._infer_open_forall(h, ctx, chain, check)
        elif kind == KIND_LET:
            t = self._infer_open_let(h, ctx, chain, check)
        elif kind == KIND_PROJ:
            t = self._infer_proj(h, ctx, chain, check)
        else:
            raise RuntimeError("infer: internal pair record")
        if check:
            memo.set(h, (chain << 1) | 1, t)
        else:
            memo.set(h, chain << 1, t)
        return t

    def _infer_open_app(self, h, ctx, chain, check):
        arena = self.arena
        tracer = self.tracer
        mark = arena._spine_top
        head = arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            fn_type = self._infer_open(head, ctx, chain, check)
            i = n - 1
            while i >= 0:
                arg = arena.spine_arg(mark + i)
                if arena.kind(fn_type) != KIND_FORALL:
                    fn_type_whnf = self.whnf(fn_type)
                    if arena.kind(fn_type_whnf) != KIND_FORALL:
                        closed = [
                            self._materialize(arena.spine_arg(mark + j), ctx, chain)
                            for j in range(n)
                        ]
                        self._not_a_function(
                            self._materialize(head, ctx, chain), closed, i,
                            fn_type_whnf,
                        )
                    fn_type = fn_type_whnf
                if check:
                    arg_type = self._infer_open(arg, ctx, chain, True)
                    domain = arena.field_a(fn_type)
                    tracing = tracer.recording
                    if tracing:
                        tracer.begin_argcheck()
                    ok = self.def_eq(domain, arg_type)
                    if tracing:
                        tracer.end_argcheck(self._head_label(head), n - 1 - i)
                    if not ok:
                        raise TypeMismatch(
                            self.declarations,
                            self.export_expr(self._materialize(arg, ctx, chain)),
                            self.export_expr(domain),
                            inferred_type=self.export_expr(arg_type),
                        )
                body = arena.field_b(fn_type)
                if arena.loose_bvar_range(body) > 0:
                    fn_type = arena.instantiate(
                        body, self._materialize(arg, ctx, chain), 0,
                    )
                else:
                    fn_type = body
                i -= 1
            return fn_type
        finally:
            arena.unapp_pop(mark)

    def _infer_open_lambda(self, h, ctx, chain, check):
        arena = self.arena
        records = []
        domains = []
        fvars = []
        e = h
        while arena.kind(e) == KIND_LAMBDA:
            domain = self._materialize(arena.field_a(e), ctx, chain)
            if check:
                self._ensure_sort(domain, True)
            fvar = self._open_fvar(e, domain)
            records.append(e)
            domains.append(domain)
            fvars.append(fvar)
            chain = self._push(ctx, chain, fvar)
            e = arena.field_b(e)
        r = self._cheap_beta(self._infer_open(e, ctx, chain, check))
        self._close_fvars(fvars)
        n = len(fvars)
        self._pop(ctx, n)
        # Close the telescope back up as a Pi: the body type over all
        # the variables, each domain over the variables before it.
        r = arena.bind_fvars(r, fvars, 0, n)
        i = n - 1
        while i >= 0:
            domain = arena.bind_fvars(domains[i], fvars, 0, i)
            r = arena.cons(KIND_FORALL, domain, r, arena.info(records[i]))
            i -= 1
        return r

    def _infer_open_forall(self, h, ctx, chain, check):
        arena = self.arena
        levels = []
        fvars = []
        e = h
        while arena.kind(e) == KIND_FORALL:
            domain = self._materialize(arena.field_a(e), ctx, chain)
            levels.append(self._ensure_sort(domain, check))
            fv = self._open_fvar(e, domain)
            fvars.append(fv)
            chain = self._push(ctx, chain, fv)
            e = arena.field_b(e)
        t = self._infer_open(e, ctx, chain, check)
        self._close_fvars(fvars)
        sort = arena.sort_leaf(self.whnf(t))
        if sort is None:
            raise NotASort(
                self.declarations,
                self.export_expr(self._materialize(e, ctx, chain)),
                inferred_type=self.export_expr(t),
            )
        self._pop(ctx, len(levels))
        level = sort.level
        i = len(levels) - 1
        while i >= 0:
            level = levels[i].imax(level)
            i -= 1
        return arena.leaf_for(level.sort())

    def _infer_open_let(self, h, ctx, chain, check):
        arena = self.arena
        pushed = 0
        while arena.kind(h) == KIND_LET:
            pair = arena.field_b(h)
            value = self._materialize(arena.field_a(pair), ctx, chain)
            if check:
                type_h = self._materialize(arena.field_a(h), ctx, chain)
                self._ensure_sort(type_h, True)
                value_type = self.infer(value, True)
                if not self.def_eq(value_type, type_h):
                    self._raise_type_mismatch(value, type_h, value_type)
            chain = self._push(ctx, chain, value)
            pushed += 1
            h = arena.field_b(pair)
        t = self._infer_open(h, ctx, chain, check)
        self._pop(ctx, pushed)
        return t

    @always_inline
    def _mark_checked_rec(self, ri, mbase, child_np):
        arena = self.arena
        memos = arena.memos
        if (not child_np
                and self._can_perm
                and (_s32(arena.recs[ri << 2]) >> 3) == 0):
            memos[mbase + M_CHECKED_GEN] = _u32(_CHECKED_PERM)
        else:
            memos[mbase + M_CHECKED_GEN] = _u32(self.check_gen)

    def _check_const_leaf(self, j, e, decl):
        self.check_reference(e, decl)
        if e.has_level_param():
            for lvl in e.levels:
                if lvl.has_param:
                    self.check_level(lvl)
            self.arena.leaf_checked[j] = _u32(self.check_gen)
            self._saw_nonperm = True
        elif (self._can_perm
                and decl.safety == SAFETY_SAFE
                and decl.index >= 0
                and decl.index < self.decl.index):
            self.arena.leaf_checked[j] = _u32(_CHECKED_PERM)
        else:
            self.arena.leaf_checked[j] = _u32(self.check_gen)
            self._saw_nonperm = True

    @dont_inline
    def _check_lit_leaf(self, j, type_h, const):
        decl = self._leaf_decl(type_h, const)
        if decl is None:
            if self.decl is None:
                self.arena.leaf_checked[j] = _u32(self.check_gen)
                self._saw_nonperm = True
                return
            decl = get_decl(self.declarations, const.name)
        self._check_const_leaf(j, const, decl)

    @dont_inline
    def _check_leaf(self, h, t):
        arena = self.arena
        j = leaf_index(h)
        e = arena.leaf(h)
        if isinstance(e, Const):
            decl = self._leaf_decl(h, e)
            if decl is None:
                decl = get_decl(self.declarations, e.name)
            self._check_const_leaf(j, e, decl)
        elif isinstance(e, Sort):
            if e.level.has_param:
                self.check_level(e.level)
                arena.leaf_checked[j] = _u32(self.check_gen)
                self._saw_nonperm = True
            else:
                arena.leaf_checked[j] = _u32(_CHECKED_PERM)
        elif isinstance(e, LitNat):
            self._check_lit_leaf(j, self.h_nat, NAT)
        elif isinstance(e, LitStr):
            self._check_lit_leaf(j, self.h_string, STRING)
        else:
            arena.leaf_checked[j] = _u32(self.check_gen)
            self._saw_nonperm = True
        return t

    @dont_inline
    def _infer_leaf(self, h, check):
        arena = self.arena
        j = leaf_index(h)
        e = arena.leaf(h)
        if isinstance(e, Const):
            decl = self._leaf_decl(h, e)
            if decl is None:
                decl = get_decl(self.declarations, e.name)
            if check:
                self._check_const_leaf(j, e, decl)
            if decl.type is not None:
                t = arena.import_const_expr(e, decl, decl.type)
            else:
                dag = self.env.dag
                assert dag is not None
                t = arena.import_const_dag(e, decl, dag, decl.type_id)
        elif isinstance(e, Sort):
            if check:
                if e.level.has_param:
                    self.check_level(e.level)
                    arena.leaf_checked[j] = _u32(self.check_gen)
                    self._saw_nonperm = True
                else:
                    arena.leaf_checked[j] = _u32(_CHECKED_PERM)
            t = arena.leaf_for(e.level.succ().sort())
        elif isinstance(e, LitNat):
            if check:
                self._check_lit_leaf(j, self.h_nat, NAT)
            t = self.h_nat
        elif isinstance(e, LitStr):
            if check:
                self._check_lit_leaf(j, self.h_string, STRING)
            t = self.h_string
        elif isinstance(e, FVar):
            t = arena.import_expr(e.binder.type)
            arena.leaf_checked[j] = _u32(self.check_gen)
            if check:
                self._saw_nonperm = True
        else:
            raise LooseBoundVariable((_s32(arena.leaf_meta[j]) >> 1) - 1)
        arena.leaf_infer[j] = _u32(t)
        return t

    def _ensure_sort(self, h, check):
        """The level of the sort ``h`` has as its type."""
        t = self.infer(h, check)
        t_whnf = self.whnf(t)
        sort = self.arena.sort_leaf(t_whnf)
        if sort is None:
            raise NotASort(
                self.declarations, self.export_expr(h), inferred_type=self.export_expr(t),
            )
        return sort.level

    @dont_inline
    def _def_eq_argcheck_traced(self, domain, arg_type, head, arg_idx):
        tracer = self.tracer
        tracer.begin_argcheck()
        ok = self.def_eq(domain, arg_type)
        tracer.end_argcheck(self._head_label(head), arg_idx)
        return ok

    @dont_inline
    def _raise_type_mismatch(self, term, expected, inferred):
        raise TypeMismatch(
            self.declarations, self.export_expr(term), self.export_expr(expected),
            inferred_type=self.export_expr(inferred),
        )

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
        if not isinstance(dt, ForAll):
            return self._infer_app1_const_ast_nonforall(fn, j, e, decl, arg)
        params = decl.levels
        clevels = e.levels
        dom_ast = dt.type
        matched = False
        if (not is_leaf(arg)
                and (_s32(arena.recs[rec_index(arg) << 2]) & _KIND_MASK) == KIND_LAMBDA
                and isinstance(dom_ast, ForAll)):
            arg_type = self._infer_lambda_expected_ast(
                arg, e, decl, dom_ast, 0, 0,
            )
            if (arg_type == 0
                    or arena.ast_inst_eq_buf(dom_ast, params, clevels, 0, 0, arg_type)):
                matched = True
            else:
                domain = arena.import_const_expr(e, decl, dom_ast)
        else:
            arg_type = self.infer(arg, True)
            if arena.ast_inst_eq_buf(dom_ast, params, clevels, 0, 0, arg_type):
                matched = True
            else:
                domain = arena.import_const_expr(e, decl, dom_ast)
        if not matched:
            if self.tracer.recording:
                ok = self._def_eq_argcheck_traced(domain, arg_type, fn, 0)
            else:
                ok = self.def_eq(domain, arg_type)
            if not ok:
                self._raise_type_mismatch(arg, domain, arg_type)
        body_ast = dt.body
        if body_ast.loose_bvar_range() == 0:
            if expected != 0:
                if exp_n == 0:
                    if arena.ast_inst_eq_buf(body_ast, params, clevels, 0, 0, expected):
                        return expected
                elif arena._ast_inst_eq_inst_packed(
                        body_ast, params, clevels, 0,
                        expected, (exp_start << 32) | exp_n):
                    return 0
            return arena.import_const_expr(e, decl, body_ast)
        if isinstance(body_ast, BVar):
            return arg if body_ast.id == 0 else arena.bvar(body_ast.id - 1)
        sm = arena._spine_top
        arena.spine_push(arg)
        try:
            if expected != 0:
                if exp_n == 0:
                    if arena.ast_inst_eq_buf(body_ast, params, clevels, sm, 1, expected):
                        return expected
                elif arena._ast_inst_eq_inst_packed(
                        body_ast, params, clevels, (sm << 32) | 1,
                        expected, (exp_start << 32) | exp_n):
                    return 0
            return arena.import_const_subst_buf(e, decl, body_ast, sm, 1)
        finally:
            arena.unapp_pop(sm)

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
        directly on ``decl.type`` AST when ``head`` is an unimported `Const`
        leaf (``leaf_infer[j] == 0``), verifying binder domains structurally via
        `ast_inst_eq_buf` so matched domains and `KIND_FORALL` records are never
        imported into `ExprArena`."""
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
            arena.leaf_infer[j] = _u32(fn_type)
            fn_type = self._infer_app_rem_buf(head, mark, n, n - 1, 0, fn_type)
            rem_plen = self._rem_plen
            if rem_plen == 0:
                return fn_type
            return self._finish_app_rem(
                fn_type, mark, rem_plen, expected, exp_start, exp_n,
            )
        if not isinstance(cur, ForAll):
            fn_type = arena.import_const_expr(e, decl, cur)
            arena.leaf_infer[j] = _u32(fn_type)
            fn_type = self._infer_app_rem_buf(head, mark, n, n - 1, 0, fn_type)
            rem_plen = self._rem_plen
            if rem_plen == 0:
                return fn_type
            return self._finish_app_rem(
                fn_type, mark, rem_plen, expected, exp_start, exp_n,
            )
        params = decl.levels
        clevels = e.levels
        plen = 0
        i = n - 1
        while i >= 0:
            if not isinstance(cur, ForAll):
                fn_type = arena.import_const_expr(e, decl, cur)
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
            dom_ast = cur.type
            if plen > 0 and isinstance(dom_ast, BVar):
                bid = dom_ast.id
                if bid < plen:
                    domain = arena.spine_arg(mark + i + 1 + bid)
                else:
                    domain = arena.bvar(bid - plen)
                arg_type = self.infer_expected(arg, domain)
            elif (not is_leaf(arg)
                    and (_s32(arena.recs[rec_index(arg) << 2]) & _KIND_MASK) == KIND_LAMBDA
                    and isinstance(dom_ast, ForAll)):
                dom_n = 0 if (plen == 0 or dom_ast.loose_bvar_range() == 0) else plen
                arg_type = self._infer_lambda_expected_ast(
                    arg, e, decl, dom_ast, mark + i + 1, dom_n,
                )
                if (arg_type == 0
                        or arena.ast_inst_eq_buf(
                            dom_ast, params, clevels, mark + i + 1, dom_n,
                            arg_type)):
                    cur = cur.body
                    if cur.loose_bvar_range() == 0:
                        plen = 0
                    else:
                        plen += 1
                    i -= 1
                    continue
                if dom_n == 0:
                    domain = arena.import_const_expr(e, decl, dom_ast)
                else:
                    domain = arena.import_const_subst_buf(
                        e, decl, dom_ast, mark + i + 1, dom_n,
                    )
            else:
                dom_n = 0 if (plen == 0 or dom_ast.loose_bvar_range() == 0) else plen
                arg_type = self.infer(arg, True)
                if arena.ast_inst_eq_buf(dom_ast, params, clevels, mark + i + 1, dom_n, arg_type):
                    cur = cur.body
                    if cur.loose_bvar_range() == 0:
                        plen = 0
                    else:
                        plen += 1
                    i -= 1
                    continue
                if dom_n == 0:
                    domain = arena.import_const_expr(e, decl, dom_ast)
                else:
                    domain = arena.import_const_subst_buf(
                        e, decl, dom_ast, mark + i + 1, dom_n,
                    )
            if self.tracer.recording:
                ok = self._def_eq_argcheck_traced(domain, arg_type, head, n - 1 - i)
            else:
                ok = self.def_eq(domain, arg_type)
            if not ok:
                self._raise_type_mismatch(arg, domain, arg_type)
            cur = cur.body
            if cur.loose_bvar_range() == 0:
                plen = 0
            else:
                plen += 1
            i -= 1
        if plen > 0 and isinstance(cur, BVar):
            bid = cur.id
            return arena.spine_arg(mark + bid) if bid < plen else arena.bvar(bid - plen)
        if expected != 0:
            if exp_n == 0:
                if arena.ast_inst_eq_buf(cur, params, clevels, mark, plen, expected):
                    return expected
            elif arena._ast_inst_eq_inst_packed(
                    cur, params, clevels, (mark << 32) | plen,
                    expected, (exp_start << 32) | exp_n):
                return 0
        if plen > 0:
            return arena.import_const_subst_buf(e, decl, cur, mark, plen)
        return arena.import_const_expr(e, decl, cur)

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
            dt = decl.type
            if dt is None:
                dag = self.env.dag
                assert dag is not None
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
            elif isinstance(dt, ForAll):
                cur = dt.body
                if isinstance(cur, BVar):
                    bid = cur.id
                    return arg if bid == 0 else arena.bvar(bid - 1)
                if cur.loose_bvar_range() == 0:
                    return arena.import_const_expr(e, decl, cur)
                sm = arena._spine_top
                arena.spine_push(arg)
                try:
                    return arena.import_const_subst_buf(e, decl, cur, sm, 1)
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
            cur = decl.type
            if cur is None:
                dag = self.env.dag
                assert dag is not None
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
            else:
                k = 0
                while k < n and isinstance(cur, ForAll):
                    cur = cur.body
                    k += 1
                if k > 0:
                    if k == n:
                        if isinstance(cur, BVar):
                            bid = cur.id
                            return (
                                arena.spine_arg(mark + bid)
                                if bid < n
                                else arena.bvar(bid - n)
                            )
                        return arena.import_const_subst_buf(e, decl, cur, mark, n)
                    rem = n - k
                    if isinstance(cur, BVar):
                        bid = cur.id
                        fn_type = (
                            arena.spine_arg(mark + rem + bid)
                            if bid < k
                            else arena.bvar(bid - k)
                        )
                    else:
                        fn_type = arena.import_const_subst_buf(e, decl, cur, mark + rem, k)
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

    def _infer_lambda(self, h, check):
        arena = self.arena
        body = arena.field_b(h)
        if arena.kind(body) != KIND_LAMBDA:
            domain = arena.field_a(h)
            if check:
                self._ensure_sort(domain, True)
            fvar = self._open_fvar(h, domain)
            if arena.loose_bvar_range(body) > 0:
                body = arena.instantiate(body, fvar, 0)
            r = self._cheap_beta(self.infer(body, check))
            self._close_fvar(fvar)
            r = arena.bind_fvar(r, fvar, 0)
            return arena.cons(KIND_FORALL, domain, r, arena.info(h))
        records = []
        fvars = []
        e = h
        while arena.kind(e) == KIND_LAMBDA:
            orig_d = arena.field_a(e)
            idx = len(fvars)
            if idx > 0 and arena.loose_bvar_range(orig_d) > 0:
                if is_leaf(orig_d):
                    bid = (_s32(arena.leaf_meta[leaf_index(orig_d)]) >> 1) - 1
                    domain = fvars[idx - 1 - bid] if bid < idx else arena.bvar(bid - idx)
                else:
                    domain = arena.instantiate_multi_rev(orig_d, fvars, idx, 0)
            else:
                domain = orig_d
            if check:
                self._ensure_sort(domain, True)
            fvar = self._open_fvar(e, domain)
            records.append(e)
            fvars.append(fvar)
            e = arena.field_b(e)
        n = len(fvars)
        body = arena.instantiate_multi_rev(e, fvars, n, 0)
        r = self._cheap_beta(self.infer(body, check))
        self._close_fvars(fvars)
        # Close the telescope back up as a Pi: `fvars` cannot collide with
        # active outer free variables (`_LF_FVAR_OPEN`), so each binder's
        # original domain is already closed over earlier binders.
        r = arena.bind_fvars(r, fvars, 0, n)
        i = n - 1
        while i >= 0:
            rec = records[i]
            r = arena.cons(KIND_FORALL, arena.field_a(rec), r, arena.info(rec))
            i -= 1
        return r

    def _infer_forall(self, h, check):
        arena = self.arena
        body = arena.field_b(h)
        if arena.kind(body) != KIND_FORALL:
            domain = arena.field_a(h)
            l1 = self._ensure_sort(domain, check)
            fvar = 0
            if arena.loose_bvar_range(body) > 0:
                fvar = self._open_fvar(h, domain)
                body = arena.instantiate(body, fvar, 0)
            l2 = self._ensure_sort(body, check)
            if fvar != 0:
                self._close_fvar(fvar)
            return arena.leaf_for(l1.imax(l2).sort())
        levels = []
        fvars = []
        e = h
        while arena.kind(e) == KIND_FORALL:
            orig_d = arena.field_a(e)
            nf = len(fvars)
            if nf > 0 and arena.loose_bvar_range(orig_d) > 0:
                if is_leaf(orig_d):
                    bid = (_s32(arena.leaf_meta[leaf_index(orig_d)]) >> 1) - 1
                    domain = fvars[nf - 1 - bid] if bid < nf else arena.bvar(bid - nf)
                else:
                    domain = arena.instantiate_multi_rev(orig_d, fvars, nf, 0)
            else:
                domain = orig_d
            levels.append(self._ensure_sort(domain, check))
            nxt = arena.field_b(e)
            if arena.loose_bvar_range(nxt) == 0:
                if nf > 0:
                    self._close_fvars(fvars)
                    fvars = []
            else:
                fvars.append(self._open_fvar(e, domain))
            e = nxt
        nf = len(fvars)
        if nf > 0 and arena.loose_bvar_range(e) > 0:
            e = arena.instantiate_multi_rev(e, fvars, nf, 0)
        level = self._ensure_sort(e, check)
        if nf > 0:
            self._close_fvars(fvars)
        i = len(levels) - 1
        while i >= 0:
            level = levels[i].imax(level)
            i -= 1
        return arena.leaf_for(level.sort())

    def _cheap_beta(self, h):
        """
        Beta-reduce a head lambda application only when that costs
        nothing: the lambda's body ignores its arguments, or is just
        one of them.
        """
        arena = self.arena
        if arena.kind(h) != KIND_APP:
            return h
        head = arena.head(h)
        if arena.kind(head) != KIND_LAMBDA:
            return h
        mark = arena._spine_top
        arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            i = 0
            fn = head
            while arena.kind(fn) == KIND_LAMBDA and i < n:
                i += 1
                fn = arena.field_b(fn)
            if arena.loose_bvar_range(fn) == 0:
                return arena.apply_buf_rev(fn, mark, n - 1 - i)
            idx = arena.bvar_id(fn)
            if idx >= 0 and idx < i:
                return arena.apply_buf_rev(
                    arena.spine_arg(mark + n - 1 - (i - 1 - idx)),
                    mark, n - 1 - i,
                )
            return h
        finally:
            arena.unapp_pop(mark)

    def _infer_let(self, h, check):
        arena = self.arena
        type_h = arena.field_a(h)
        pair = arena.field_b(h)
        value = arena.field_a(pair)
        body = arena.field_b(pair)
        if check:
            self._ensure_sort(type_h, True)
            value_type = self.infer_expected(value, type_h)
            if not self.def_eq(value_type, type_h):
                self._raise_type_mismatch(value, type_h, value_type)
        return self.infer(arena.instantiate(body, value, 0), check)

    @dont_inline
    def _raise_not_a_sort(self, expr_h, inferred_h):
        raise NotASort(
            self.declarations,
            self.export_expr(expr_h),
            inferred_type=self.export_expr(inferred_h),
        )

    @dont_inline
    def _raise_invalid_proj(self, code, h, ctx, chain,
                            extra1=0, extra2=0, other_name=None):
        arena = self.arena
        struct_name = arena.name_of(h)
        field_index = arena.proj_index(h)
        mat = self.export_expr(self._materialize(arena.field_a(h), ctx, chain))
        if code == 0:
            raise InvalidProjection.unknown_structure(
                struct_name, field_index, mat,
            )
        if code == 1:
            raise InvalidProjection.not_a_structure_type(
                struct_name, field_index, mat,
            )
        if code == 2:
            assert other_name is not None
            raise InvalidProjection.mismatched_structure(
                struct_name, field_index, other_name, mat,
            )
        if code == 3:
            raise InvalidProjection.not_an_inductive(
                struct_name, field_index, mat,
            )
        if code == 4:
            raise InvalidProjection.not_a_structure(
                struct_name, field_index, extra1, mat,
            )
        if code == 5:
            raise InvalidProjection.indexed_structure(
                struct_name, field_index, extra1, mat,
            )
        if code == 6:
            raise InvalidProjection.param_count_mismatch(
                struct_name, field_index, extra1, extra2, mat,
            )
        if code == 7:
            raise InvalidProjection.out_of_bounds(
                struct_name, field_index, extra1, mat,
            )
        raise InvalidProjection.non_prop_field(
            struct_name, field_index, mat,
        )

    def _infer_proj(self, h, ctx, chain, check):
        arena = self.arena
        struct = arena.field_a(h)
        field_index = arena.proj_index(h)
        struct_name = arena.name_of(h)
        struct_type = self.whnf(self._infer_open(struct, ctx, chain, check))
        tmark = arena._spine_top
        type_head = arena.unapp_push(struct_type)
        try:
            nt = arena._spine_top - tmark
            head_const = arena.const_leaf(type_head)
            if head_const is not None and head_const.is_named(struct_name):
                struct_decl = self._leaf_decl(type_head, head_const)
            else:
                struct_decl = find_decl(self.declarations, struct_name)
            if struct_decl is not None and not _decl_visible(self.decl, struct_decl):
                struct_decl = None
            if struct_decl is None:
                self._raise_invalid_proj(0, h, ctx, chain)
            if head_const is None:
                self._raise_invalid_proj(1, h, ctx, chain)
            if not head_const.is_named(struct_name):
                self._raise_invalid_proj(2, h, ctx, chain, 0, 0, head_const.name)
            if check and self.decl is not None and struct_decl.safety > self.decl.safety:
                self._raise_unsafe_reference(head_const, struct_decl)
            struct_kind = struct_decl.kind
            if not isinstance(struct_kind, Inductive):
                self._raise_invalid_proj(3, h, ctx, chain)
            if len(struct_kind.ctor_names) != 1:
                self._raise_invalid_proj(4, h, ctx, chain, len(struct_kind.ctor_names))
            if struct_kind.num_indices != 0:
                self._raise_invalid_proj(5, h, ctx, chain, struct_kind.num_indices)
            if nt != struct_kind.num_params:
                self._raise_invalid_proj(6, h, ctx, chain, struct_kind.num_params, nt)
            if field_index < 0:
                self._raise_invalid_proj(7, h, ctx, chain, 0)

            ctor_decl = struct_kind._proj_ctor
            if ctor_decl is None:
                ctor_decl = find_decl(self.declarations, struct_kind.ctor_names[0])
                if ctor_decl is None:
                    self._raise_invalid_proj(0, h, ctx, chain)
            if (not _decl_visible(self.decl, ctor_decl)
                    or (self.decl is not None and self.decl.group >= 0
                        and ctor_decl.group == self.decl.group
                        and self.stage_block is not None)):
                self._raise_invalid_proj(0, h, ctx, chain)
            if check and self.decl is not None and ctor_decl.safety > self.decl.safety:
                self._raise_unsafe_reference(ctor_decl.name.const(), ctor_decl)
            if struct_kind._proj_ctor is None:
                init_proj_cache(struct_kind, struct_decl, ctor_decl, self.env.dag)
            rsort = struct_kind._proj_result_sort
            if rsort is not None and len(head_const.levels) == len(struct_decl.levels):
                rlvl = rsort.level
                if rlvl.is_not_zero():
                    is_prop_type = False
                elif not rsort.has_level_param():
                    is_prop_type = rlvl.eq(LEVEL_ZERO)
                else:
                    is_prop_type = _subst_level_fast(
                        rlvl, struct_decl.levels, head_const.levels,
                    ).eq(LEVEL_ZERO)
            else:
                st_sort_h = self.whnf(self.infer(struct_type, False))
                ind_sort = arena.sort_leaf(st_sort_h)
                if ind_sort is None:
                    self._raise_not_a_sort(struct_type, st_sort_h)
                is_prop_type = ind_sort.level.eq(LEVEL_ZERO)
            field_ids = struct_kind._proj_field_ids
            if (not is_prop_type
                    and field_ids is not None
                    and nt == struct_kind.num_params
                    and 0 <= field_index < len(field_ids)
                    and len(head_const.levels) == len(ctor_decl.levels)):
                dag = self.env.dag
                assert dag is not None
                raw_ft_id = field_ids[field_index]
                meta = _s32(dag.nodes[raw_ft_id * 3])
                if (meta & DAG_TAG_MASK) == DAG_BVAR:
                    bid = _s32(dag.nodes[raw_ft_id * 3 + 1])
                    if bid >= field_index and bid - field_index < nt:
                        return arena.spine_arg(tmark + (bid - field_index))
                if (meta >> DAG_LBR_SHIFT) == 0:
                    return arena.import_const_dag(head_const, ctor_decl, dag, raw_ft_id)
                ft_h = arena.import_const_dag(head_const, ctor_decl, dag, raw_ft_id)
                if field_index == 0:
                    if nt == 0:
                        return ft_h
                    if nt == 1:
                        return arena.instantiate(ft_h, arena.spine_arg(tmark), 0)
                    return arena.instantiate_multi_buf(ft_h, tmark, nt, 0)
                uses = struct_kind._proj_field_uses_earlier
                assert uses is not None
                mat_struct = 0
                if uses[field_index]:
                    mat_struct = self._materialize(struct, ctx, chain)
                base = arena._spine_top
                j = field_index - 1
                while j >= 0:
                    if mat_struct != 0:
                        arena.spine_push(arena.proj(struct_name, j, mat_struct))
                    else:
                        arena.spine_push(self.h_prop)
                    j -= 1
                j = 0
                while j < nt:
                    arena.spine_push(arena.spine_arg(tmark + j))
                    j += 1
                return arena.instantiate_multi_buf(ft_h, base, field_index + nt, 0)
            fields = struct_kind._proj_fields
            if (not is_prop_type
                    and fields is not None
                    and nt == struct_kind.num_params
                    and 0 <= field_index < len(fields)
                    and len(head_const.levels) == len(ctor_decl.levels)):
                raw_ft = fields[field_index]
                if isinstance(raw_ft, BVar):
                    bid = raw_ft.id
                    if bid >= field_index and bid - field_index < nt:
                        return arena.spine_arg(tmark + (bid - field_index))
                if raw_ft.loose_bvar_range() == 0:
                    return arena.import_const_expr(head_const, ctor_decl, raw_ft)
                ft_h = arena.import_const_expr(head_const, ctor_decl, raw_ft)
                if field_index == 0:
                    if nt == 0:
                        return ft_h
                    if nt == 1:
                        return arena.instantiate(ft_h, arena.spine_arg(tmark), 0)
                    return arena.instantiate_multi_buf(ft_h, tmark, nt, 0)
                uses = struct_kind._proj_field_uses_earlier
                assert uses is not None
                mat_struct = 0
                if uses[field_index]:
                    mat_struct = self._materialize(struct, ctx, chain)
                base = arena._spine_top
                j = field_index - 1
                while j >= 0:
                    if mat_struct != 0:
                        arena.spine_push(arena.proj(struct_name, j, mat_struct))
                    else:
                        arena.spine_push(self.h_prop)
                    j -= 1
                j = 0
                while j < nt:
                    arena.spine_push(arena.spine_arg(tmark + j))
                    j += 1
                return arena.instantiate_multi_buf(ft_h, base, field_index + nt, 0)

            if ctor_decl.type is not None:
                ctor_type = arena.import_const_expr(
                    head_const, ctor_decl, ctor_decl.type,
                )
            else:
                dag = self.env.dag
                assert dag is not None
                ctor_type = arena.import_const_dag(
                    head_const, ctor_decl, dag, ctor_decl.type_id,
                )
            # Batch-instantiate leading type arguments left to right using `_spine_buf`.
            plen = 0
            i = nt - 1
            while i >= 0:
                if arena.kind(ctor_type) != KIND_FORALL:
                    if plen > 0:
                        if plen == 1:
                            ctor_type = arena.instantiate(
                                ctor_type, arena.spine_arg(tmark + i + 1), 0,
                            )
                        else:
                            ctor_type = arena.instantiate_multi_buf(
                                ctor_type, tmark + i + 1, plen, 0,
                            )
                        plen = 0
                    ctor_type = self.whnf(ctor_type)
                    if arena.kind(ctor_type) != KIND_FORALL:
                        self._raise_invalid_proj(7, h, ctx, chain, 0)
                ctor_type = arena.field_b(ctor_type)
                if arena.loose_bvar_range(ctor_type) == 0:
                    plen = 0
                else:
                    plen += 1
                i -= 1
            if plen > 0:
                if plen == 1:
                    ctor_type = arena.instantiate(ctor_type, arena.spine_arg(tmark), 0)
                else:
                    ctor_type = arena.instantiate_multi_buf(ctor_type, tmark, plen, 0)
        finally:
            arena.unapp_pop(tmark)
        mat_struct = 0
        for i in range(field_index):
            if arena.kind(ctor_type) != KIND_FORALL:
                ctor_type = self.whnf(ctor_type)
                if arena.kind(ctor_type) != KIND_FORALL:
                    self._raise_invalid_proj(7, h, ctx, chain, i)
            body = arena.field_b(ctor_type)
            if arena.loose_bvar_range(body) > 0:
                if is_prop_type:
                    if not self._is_prop(arena.field_a(ctor_type), check):
                        self._raise_invalid_proj(8, h, ctx, chain)
                if mat_struct == 0:
                    mat_struct = self._materialize(struct, ctx, chain)
                ctor_type = arena.instantiate(
                    body, arena.proj(struct_name, i, mat_struct), 0,
                )
            else:
                ctor_type = body
        if arena.kind(ctor_type) != KIND_FORALL:
            ctor_type = self.whnf(ctor_type)
            if arena.kind(ctor_type) != KIND_FORALL:
                self._raise_invalid_proj(7, h, ctx, chain, field_index)
        field_type = arena.field_a(ctor_type)
        if is_prop_type:
            if not self._is_prop(field_type, check):
                self._raise_invalid_proj(8, h, ctx, chain)
        return field_type

    def _is_prop(self, h, check):
        """Whether the type ``h`` lives in `Prop`."""
        sort = self.arena.sort_leaf(self.whnf(self.infer(h, check)))
        return sort is not None and sort.level.eq(LEVEL_ZERO)
