"""
Open-context type inference mixin for `KernelChecker`.

Mixed into `_InferMixin` via `import_from_mixin(_InferOpenMixin)` so heavy
terms (large binder/let telescopes) are inferred without eagerly substituting
under every binder: loose bound variables are read off an explicit
innermost-first context list `ctx` keyed by a record chain `chain`. A subterm
is materialized only where a type comes to depend on it or once it is light,
so closed/light subterms reuse `KernelChecker.infer` memos at every depth.
"""

from rpython.rlib.objectmodel import dont_inline

from rpylean._kernel._ll import (
    KIND_APPS,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    KIND_PAIR,
    KIND_PROJ,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
)


class _InferOpenMixin(object):
    """Heavy-term open-context inference over explicit substitution contexts."""

    def _push(self, ctx, chain, entry):
        """Extend the context innermost; return the extended context's chain."""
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
        if kind <= KIND_APPS:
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

    @dont_inline
    def _infer_open_not_a_function(self, head, mark, n, i, fn_type, ctx, chain):
        arena = self.arena
        cmark = arena._spine_top
        arena.ensure_spine_room(n)
        arena._spine_top = cmark + n
        try:
            j = i + 1
            while j < n:
                m = self._materialize(arena.spine_arg(mark + j), ctx, chain)
                arena._spine_buf[cmark + j] = _u32(m)
                j += 1
            mhead = self._materialize(head, ctx, chain)
            self._not_a_function_buf(mhead, cmark, n, i, fn_type)
        finally:
            arena.unapp_pop(cmark)

    def _check_open_arg_eq(
        self, arg, domain, arg_type, head, arg_idx, ctx, chain,
    ):
        if self.tracer.recording:
            ok = self._def_eq_argcheck_traced(domain, arg_type, head, arg_idx)
        else:
            ok = self.def_eq(domain, arg_type)
        if not ok:
            self._raise_type_mismatch(
                self._materialize(arg, ctx, chain), domain, arg_type,
            )

    def _infer_open_app(self, h, ctx, chain, check):
        arena = self.arena
        mark = arena._spine_top
        head = arena.unapp_push(h)
        try:
            n = arena._spine_top - mark
            fn_type = self._infer_open(head, ctx, chain, check)
            plen = 0
            i = n - 1
            while i >= 0:
                arg = arena.spine_arg(mark + i)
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
                    fn_type_whnf = self.whnf(fn_type)
                    if arena.kind(fn_type_whnf) != KIND_FORALL:
                        self._infer_open_not_a_function(
                            head, mark, n, i, fn_type_whnf, ctx, chain,
                        )
                    fn_type = fn_type_whnf
                if check:
                    arg_type = self._infer_open(arg, ctx, chain, True)
                    domain = arena.field_a(fn_type)
                    if plen == 0 or arena.loose_bvar_range(domain) == 0:
                        self._check_open_arg_eq(
                            arg, domain, arg_type, head, n - 1 - i, ctx, chain,
                        )
                    elif is_leaf(domain):
                        bid = (
                            (_s32(arena.leaf_meta[leaf_index(domain)]) >> 1) - 1
                        )
                        if bid < plen:
                            domain = arena.spine_arg(mark + i + 1 + bid)
                        else:
                            domain = arena.bvar(bid - plen)
                        self._check_open_arg_eq(
                            arg, domain, arg_type, head, n - 1 - i, ctx, chain,
                        )
                    elif not (
                            not is_leaf(arg_type)
                            and not self.def_eq_hooked
                            and arena.inst_eq_buf(
                                domain, mark + i + 1, plen, arg_type)):
                        if plen == 1:
                            domain = arena.instantiate(
                                domain, arena.spine_arg(mark + i + 1), 0,
                            )
                        else:
                            domain = arena.instantiate_multi_buf(
                                domain, mark + i + 1, plen, 0,
                            )
                        self._check_open_arg_eq(
                            arg, domain, arg_type, head, n - 1 - i, ctx, chain,
                        )
                body = arena.field_b(fn_type)
                if arena.loose_bvar_range(body) == 0:
                    plen = 0
                elif (plen > 0
                        and arena.loose_bvar_range(arg) > 0
                        and (not check or arena.is_heavy(arg))):
                    if plen == 1:
                        body = arena.instantiate(
                            body, arena.spine_arg(mark + i + 1), 1,
                        )
                    else:
                        body = arena.instantiate_multi_buf(
                            body, mark + i + 1, plen, 1,
                        )
                    plen = 0
                    if arena.loose_bvar_range(body) > 0:
                        mat_arg = self._materialize(arg, ctx, chain)
                        arena._spine_buf[mark + i] = _u32(mat_arg)
                        plen = 1
                else:
                    mat_arg = self._materialize(arg, ctx, chain)
                    arena._spine_buf[mark + i] = _u32(mat_arg)
                    plen += 1
                fn_type = body
                i -= 1
            if plen > 0:
                if is_leaf(fn_type):
                    bid = (
                        (_s32(arena.leaf_meta[leaf_index(fn_type)]) >> 1) - 1
                    )
                    return (
                        arena.spine_arg(mark + bid)
                        if bid < plen
                        else arena.bvar(bid - plen)
                    )
                if plen == 1:
                    return arena.instantiate(
                        fn_type, arena.spine_arg(mark), 0,
                    )
                return arena.instantiate_multi_buf(fn_type, mark, plen, 0)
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
            self._raise_not_a_sort(self._materialize(e, ctx, chain), t)
        self._pop(ctx, len(levels))
        level = sort.level
        i = len(levels) - 1
        while i >= 0:
            level = levels[i].imax(level)
            i -= 1
        return arena.sort_for(level)

    def _infer_open_let(self, h, ctx, chain, check):
        arena = self.arena
        pushed = 0
        while arena.kind(h) == KIND_LET:
            pair = arena.field_b(h)
            value = self._materialize(arena.field_a(pair), ctx, chain)
            if check:
                type_h = self._materialize(arena.field_a(h), ctx, chain)
                self._ensure_sort(type_h, True)
                value_type = self.infer_expected(value, type_h)
                if not self.def_eq(value_type, type_h):
                    self._raise_type_mismatch(value, type_h, value_type)
            chain = self._push(ctx, chain, value)
            pushed += 1
            h = arena.field_b(pair)
        t = self._infer_open(h, ctx, chain, check)
        self._pop(ctx, pushed)
        return t
