"""
Expected-type and pattern-guided lambda/app/let inference mixin and factory
for `KernelChecker`.
"""

from rpython.rlib.objectmodel import always_inline, dont_inline

from rpylean.exceptions import TypeMismatch
from rpylean.objects import BVar, ForAll

from rpylean._kernel._ll import (
    KIND_APP,
    KIND_FORALL,
    KIND_LAMBDA,
    KIND_LET,
    MEMO_SLOTS,
    M_CHECKED_GEN,
    M_INFER,
    _CHECKED_PERM,
    _KIND_MASK,
    _LEAF_INFER_SEEN,
    _OPEN_RECORDS,
    _TABLE_SLOT_MASK,
    _s32,
    _u32,
    is_leaf,
    leaf_index,
    rec_index,
)


class _InferPatMixin(object):
    """Expected-type / pattern-guided inference for `KernelChecker`."""

    def infer_expected(self, h, expected):
        """Like `infer(h, True)`, hinting that the result is expected to equal
        the closed handle ``expected`` so `_infer_app` can verify the return
        type structurally via `inst_eq_buf` without allocating records."""
        arena = self.arena
        if is_leaf(h):
            j = leaf_index(h)
            t = _s32(arena.leaf_infer[j])
            if 0 < t < _LEAF_INFER_SEEN:
                cg = _s32(arena.leaf_checked[j])
                if cg < self.check_gen:
                    return self._check_leaf(h, t)
                if cg != _CHECKED_PERM:
                    self._saw_nonperm = True
                return t
            return self._infer_leaf(h, True)
        ri = rec_index(h)
        mbase = ri * MEMO_SLOTS
        memos = arena.memos
        cg = _s32(memos[mbase + M_CHECKED_GEN])
        if cg >= self.check_gen:
            if cg != _CHECKED_PERM:
                self._saw_nonperm = True
            t = _s32(memos[mbase + M_INFER])
            if t != 0:
                return t
            return self._infer_miss(h, ri, mbase, False)
        if expected != 0 and not is_leaf(expected) and not self.def_eq_hooked:
            hk = _s32(arena.recs[ri << 2]) & _KIND_MASK
            if hk == KIND_APP:
                return self._infer_app_miss_expected(h, ri, mbase, expected)
            if hk == KIND_LET:
                if not (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                        and arena.is_heavy(h)):
                    return self._infer_let_miss_expected(h, ri, mbase, expected)
            elif hk == KIND_LAMBDA:
                if (arena.kind(expected) == KIND_FORALL
                        and arena.field_a(h) == arena.field_a(expected)
                        and arena.loose_bvar_range(expected) == 0
                        and not (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                                 and arena.is_heavy(h))):
                    return self._infer_lambda_miss_expected(h, ri, mbase, expected)
        return self._infer_miss(h, ri, mbase, True)

    @dont_inline
    def _infer_let_miss_expected(self, h, ri, mbase, expected):
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("infer")
        arena = self.arena
        prev_np = self._saw_nonperm
        self._saw_nonperm = False
        type_h = arena.field_a(h)
        pair = arena.field_b(h)
        value = arena.field_a(pair)
        body = arena.field_b(pair)
        self._ensure_sort(type_h, True)
        value_type = self.infer_expected(value, type_h)
        if not self.def_eq(value_type, type_h):
            raise TypeMismatch(
                self.declarations, self.export_expr(value), self.export_expr(type_h),
                inferred_type=self.export_expr(value_type),
            )
        if arena.loose_bvar_range(body) > 0:
            body = arena.instantiate(body, value, 0)
        t = self.infer_expected(body, expected)
        child_np = self._saw_nonperm
        self._saw_nonperm = prev_np or child_np
        if t != expected or not arena.has_fvar(expected):
            arena.memos[mbase + M_INFER] = _u32(t)
        self._mark_checked_rec(ri, mbase, child_np)
        return t

    @dont_inline
    def _infer_lambda_miss_expected(self, h, ri, mbase, expected):
        """Check `KIND_LAMBDA` ``h`` against matching `KIND_FORALL`
        ``expected`` jointly, skipping `bind_fvars` and Pi re-wrapping when
        the body's inferred type matches the opened codomain."""
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("infer")
        arena = self.arena
        prev_np = self._saw_nonperm
        self._saw_nonperm = False
        vbody = arena.field_b(h)
        tbody = arena.field_b(expected)
        if (arena.kind(vbody) != KIND_LAMBDA
                or arena.kind(tbody) != KIND_FORALL
                or arena.field_a(vbody) != arena.field_a(tbody)):
            domain = arena.field_a(h)
            self._ensure_sort(domain, True)
            vb_open = arena.loose_bvar_range(vbody) > 0
            tb_open = arena.loose_bvar_range(tbody) > 0
            fvar = 0
            if vb_open or tb_open:
                fvar = self._open_fvar(h, domain)
                if vb_open:
                    vbody = arena.instantiate(vbody, fvar, 0)
                if tb_open:
                    tbody = arena.instantiate(tbody, fvar, 0)
            r = self._cheap_beta(self.infer_expected(vbody, tbody))
            if r == tbody or self.def_eq(tbody, r):
                t = expected
            else:
                if fvar != 0:
                    r = arena.bind_fvar(r, fvar, 0)
                t = arena.cons(KIND_FORALL, domain, r, arena.info(h))
            if fvar != 0:
                self._close_fvar(fvar)
        else:
            records = []
            fvars = []
            vcur = h
            tcur = expected
            while (arena.kind(vcur) == KIND_LAMBDA
                   and arena.kind(tcur) == KIND_FORALL
                   and arena.field_a(vcur) == arena.field_a(tcur)):
                orig_d = arena.field_a(vcur)
                idx = len(fvars)
                if idx > 0 and arena.loose_bvar_range(orig_d) > 0:
                    if is_leaf(orig_d):
                        bid = (_s32(arena.leaf_meta[leaf_index(orig_d)]) >> 1) - 1
                        domain = fvars[idx - 1 - bid] if bid < idx else arena.bvar(bid - idx)
                    else:
                        domain = arena.instantiate_multi_rev(orig_d, fvars, idx, 0)
                else:
                    domain = orig_d
                self._ensure_sort(domain, True)
                fvar = self._open_fvar(vcur, domain)
                records.append(vcur)
                fvars.append(fvar)
                vcur = arena.field_b(vcur)
                tcur = arena.field_b(tcur)
            n = len(fvars)
            if arena.loose_bvar_range(vcur) > 0:
                vcur = arena.instantiate_multi_rev(vcur, fvars, n, 0)
            if arena.loose_bvar_range(tcur) > 0:
                tcur = arena.instantiate_multi_rev(tcur, fvars, n, 0)
            r = self._cheap_beta(self.infer_expected(vcur, tcur))
            if r == tcur or self.def_eq(tcur, r):
                t = expected
            else:
                r = arena.bind_fvars(r, fvars, 0, n)
                i = n - 1
                while i >= 0:
                    rec = records[i]
                    r = arena.cons(KIND_FORALL, arena.field_a(rec), r, arena.info(rec))
                    i -= 1
                t = r
            self._close_fvars(fvars)
        child_np = self._saw_nonperm
        self._saw_nonperm = prev_np or child_np
        if t != expected or not arena.has_fvar(expected):
            arena.memos[mbase + M_INFER] = _u32(t)
        self._mark_checked_rec(ri, mbase, child_np)
        return t

    @dont_inline
    def _infer_app_miss_expected(self, h, ri, mbase, expected):
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("infer")
        prev_np = self._saw_nonperm
        self._saw_nonperm = False
        t = self._infer_app(h, True, expected)
        child_np = self._saw_nonperm
        self._saw_nonperm = prev_np or child_np
        self.arena.memos[mbase + M_INFER] = _u32(t)
        self._mark_checked_rec(ri, mbase, child_np)
        return t

    @dont_inline
    def _infer_app_expected_pat(self, h, exp_pat, exp_start, exp_n):
        """Check `KIND_APP` record ``h`` expecting its return type to equal
        ``instantiate_multi_buf(exp_pat, exp_start, exp_n, 0)``.

        Returns 0 when ``h`` is verified well-typed and its return type matched
        structurally without materializing either side (marking `M_CHECKED_GEN`
        so a later shared visit computes `M_INFER` without re-checking args);
        otherwise returns the materialized type handle."""
        arena = self.arena
        ri = rec_index(h)
        mbase = ri * MEMO_SLOTS
        memos = arena.memos
        cg = _s32(memos[mbase + M_CHECKED_GEN])
        if cg >= self.check_gen:
            if cg != _CHECKED_PERM:
                self._saw_nonperm = True
            t = _s32(memos[mbase + M_INFER])
            if t != 0:
                return t
            return self._infer_miss(h, ri, mbase, False)
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("infer")
        prev_np = self._saw_nonperm
        self._saw_nonperm = False
        t = self._infer_app(h, True, exp_pat, exp_start, exp_n)
        child_np = self._saw_nonperm
        self._saw_nonperm = prev_np or child_np
        if t != 0:
            arena.memos[mbase + M_INFER] = _u32(t)
        self._mark_checked_rec(ri, mbase, child_np)
        return t

    @dont_inline
    def _infer_let_expected_pat(self, h, exp_pat, exp_start, exp_n):
        """Check `KIND_LET` record ``h`` expecting its type to match
        ``instantiate_multi_buf(exp_pat, exp_start, exp_n, 0)``.
        Returns 0 on verified match without materializing the expected type,
        else returns the materialized type handle."""
        arena = self.arena
        ri = rec_index(h)
        mbase = ri * MEMO_SLOTS
        memos = arena.memos
        cg = _s32(memos[mbase + M_CHECKED_GEN])
        if cg >= self.check_gen:
            if cg != _CHECKED_PERM:
                self._saw_nonperm = True
            t = _s32(memos[mbase + M_INFER])
            if t != 0:
                return t
            return self._infer_miss(h, ri, mbase, False)
        if (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                and arena.is_heavy(h)):
            return self._infer_miss(h, ri, mbase, True)
        tick = (self._stack_tick + 1) & 31
        self._stack_tick = tick
        if tick == 0:
            self._check_stack_slow("infer")
        prev_np = self._saw_nonperm
        self._saw_nonperm = False
        type_h = arena.field_a(h)
        pair = arena.field_b(h)
        value = arena.field_a(pair)
        body = arena.field_b(pair)
        self._ensure_sort(type_h, True)
        value_type = self.infer_expected(value, type_h)
        if not self.def_eq(value_type, type_h):
            raise TypeMismatch(
                self.declarations, self.export_expr(value), self.export_expr(type_h),
                inferred_type=self.export_expr(value_type),
            )
        if arena.loose_bvar_range(body) > 0:
            body = arena.instantiate(body, value, 0)
        if not is_leaf(body):
            bk = _s32(arena.recs[rec_index(body) << 2]) & _KIND_MASK
            if bk == KIND_APP:
                t = self._infer_app_expected_pat(body, exp_pat, exp_start, exp_n)
            elif bk == KIND_LAMBDA and arena.kind(exp_pat) == KIND_FORALL:
                t = self._infer_lambda_expected_pat(body, exp_pat, exp_start, exp_n)
            elif bk == KIND_LET:
                t = self._infer_let_expected_pat(body, exp_pat, exp_start, exp_n)
            else:
                t = self.infer(body, True)
        else:
            t = self.infer(body, True)
        child_np = self._saw_nonperm
        self._saw_nonperm = prev_np or child_np
        if t != 0:
            arena.memos[mbase + M_INFER] = _u32(t)
        self._mark_checked_rec(ri, mbase, child_np)
        return t


def _install_infer_lambda_expected(checker_cls):
    """Import-time factory installing `_infer_lambda_expected_pat` (`is_ast=False`)
    and `_infer_lambda_expected_ast` (`is_ast=True`) onto `KernelChecker`."""
    def _make(is_ast):
        def _body(self, h, exp_pat, const_e, decl, dom_ast,
                  params, clevels, exp_start, exp_n):
            arena = self.arena
            ri = rec_index(h)
            mbase = ri * MEMO_SLOTS
            memos = arena.memos
            cg = _s32(memos[mbase + M_CHECKED_GEN])
            if cg >= self.check_gen:
                if cg != _CHECKED_PERM:
                    self._saw_nonperm = True
                t = _s32(memos[mbase + M_INFER])
                if t != 0:
                    return t
                return self._infer_miss(h, ri, mbase, False)
            if (arena.nrecs - self._decl_start_recs >= _OPEN_RECORDS
                    and arena.is_heavy(h)):
                return self._infer_miss(h, ri, mbase, True)
            if is_ast:
                assert isinstance(dom_ast, ForAll)
                if not arena.ast_inst_eq_buf(
                        dom_ast.type, params, clevels, exp_start, exp_n,
                        arena.field_a(h)):
                    return self._infer_miss(h, ri, mbase, True)
            else:
                if not arena.inst_eq_buf(
                        arena.field_a(exp_pat), exp_start, exp_n,
                        arena.field_a(h)):
                    return self._infer_miss(h, ri, mbase, True)
            tick = (self._stack_tick + 1) & 31
            self._stack_tick = tick
            if tick == 0:
                self._check_stack_slow("infer")
            prev_np = self._saw_nonperm
            self._saw_nonperm = False
            vc = arena.field_b(h)
            tc = dom_ast.body if is_ast else arena.field_b(exp_pat)
            is_single_lam = (
                arena.kind(vc) != KIND_LAMBDA
                or (not isinstance(tc, ForAll) if is_ast else arena.kind(tc) != KIND_FORALL)
            )
            if is_single_lam:
                domain = arena.field_a(h)
                self._ensure_sort(domain, True)
                tc_closed = (tc.loose_bvar_range() == 0) if is_ast else (arena.loose_bvar_range(tc) == 0)
                tc_is_bvar = (tc.__class__ is BVar) if is_ast else is_leaf(tc)
                if is_ast and tc_closed:
                    fvar = 0
                    if arena.loose_bvar_range(vc) > 0:
                        fvar = self._open_fvar(h, domain)
                        vc = arena.instantiate(vc, fvar, 0)
                    exp_h = 0
                    if not tc.has_level_param():
                        if arena._cow_mode:
                            exp_h = arena._cached_id_cow(tc)
                        else:
                            tc_c = tc._cache
                            if (tc_c >> 32) == arena._arena_gen:
                                exp_h = tc_c & _TABLE_SLOT_MASK
                    if exp_h != 0:
                        r = self._cheap_beta(self.infer_expected(vc, exp_h))
                        matched = (r == exp_h or self.def_eq(exp_h, r))
                    else:
                        r = self._cheap_beta(self.infer(vc, True))
                        if arena.ast_inst_eq_buf(tc, params, clevels, 0, 0, r):
                            matched = True
                        else:
                            exp_body = arena.import_const_expr(const_e, decl, tc)
                            matched = (r == exp_body or self.def_eq(exp_body, r))
                elif (not is_ast and tc_closed) or tc_is_bvar:
                    vb_open = arena.loose_bvar_range(vc) > 0
                    if not is_ast and tc_closed:
                        exp_body = tc
                        tb_needs_fv = False
                    else:
                        if is_ast:
                            assert isinstance(tc, BVar)
                            bid = tc.id
                        else:
                            bid = (_s32(arena.leaf_meta[leaf_index(tc)]) >> 1) - 1
                        if bid == 0:
                            exp_body = 0
                            tb_needs_fv = True
                        else:
                            exp_body = (
                                arena.spine_arg(exp_start + bid - 1)
                                if bid - 1 < exp_n
                                else arena.bvar(bid - 1 - exp_n)
                            )
                            tb_needs_fv = False
                    fvar = 0
                    if vb_open or tb_needs_fv:
                        fvar = self._open_fvar(h, domain)
                        if vb_open:
                            vc = arena.instantiate(vc, fvar, 0)
                        if tb_needs_fv:
                            exp_body = fvar
                    r = self._cheap_beta(self.infer_expected(vc, exp_body))
                    matched = (r == exp_body or self.def_eq(exp_body, r))
                else:
                    smark = arena._spine_top
                    total = 1 + exp_n
                    arena.ensure_spine_room(total)
                    buf = arena._spine_buf
                    j = 0
                    while j < exp_n:
                        buf[smark + 1 + j] = buf[exp_start + j]
                        j += 1
                    fvar = self._open_fvar(h, domain)
                    buf[smark] = _u32(fvar)
                    arena._spine_top = smark + total
                    matched = False
                    r = 0
                    try:
                        if arena.loose_bvar_range(vc) > 0:
                            vc = arena.instantiate(vc, fvar, 0)
                        if is_ast:
                            r = self._cheap_beta(self.infer(vc, True))
                            if arena.ast_inst_eq_buf(
                                    tc, params, clevels, smark, total, r):
                                matched = True
                            else:
                                exp_body = arena.import_const_subst_buf(
                                    const_e, decl, tc, smark, total,
                                )
                                matched = (r == exp_body or self.def_eq(exp_body, r))
                        else:
                            if not is_leaf(vc):
                                vk = _s32(arena.recs[rec_index(vc) << 2]) & _KIND_MASK
                                if vk == KIND_APP:
                                    r = self._infer_app_expected_pat(vc, tc, smark, total)
                                elif vk == KIND_LET:
                                    r = self._infer_let_expected_pat(vc, tc, smark, total)
                                else:
                                    r = self.infer(vc, True)
                            else:
                                r = self.infer(vc, True)
                            if r == 0:
                                matched = True
                            else:
                                r = self._cheap_beta(r)
                                if arena.inst_eq_buf(tc, smark, total, r):
                                    matched = True
                                else:
                                    exp_body = arena.instantiate_multi_buf(tc, smark, total, 0)
                                    matched = self.def_eq(exp_body, r)
                    finally:
                        arena.unapp_pop(smark)
                if fvar != 0:
                    self._close_fvar(fvar)
                child_np = self._saw_nonperm
                self._saw_nonperm = prev_np or child_np
                if matched:
                    self._mark_checked_rec(ri, mbase, child_np)
                    return 0
                if fvar != 0:
                    r = arena.bind_fvar(r, fvar, 0)
                r = arena.cons(KIND_FORALL, domain, r, arena.info(h))
                arena.memos[mbase + M_INFER] = _u32(r)
                self._mark_checked_rec(ri, mbase, child_np)
                return r
            # Multi-binder telescope
            k = 2
            vc = arena.field_b(vc)
            tc = tc.body if is_ast else arena.field_b(tc)
            while (arena.kind(vc) == KIND_LAMBDA
                   and (isinstance(tc, ForAll) if is_ast else arena.kind(tc) == KIND_FORALL)):
                k += 1
                vc = arena.field_b(vc)
                tc = tc.body if is_ast else arena.field_b(tc)
            smark = arena._spine_top
            total = k + exp_n
            arena.ensure_spine_room(total)
            buf = arena._spine_buf
            j = 0
            while j < exp_n:
                buf[smark + k + j] = buf[exp_start + j]
                j += 1
            arena._spine_top = smark + total
            records = []
            fvars = []
            m = 0
            matched = False
            r = 0
            try:
                vcur = h
                tcur = dom_ast if is_ast else exp_pat
                while m < k:
                    if is_ast:
                        assert isinstance(tcur, ForAll)
                    orig_d = arena.field_a(vcur)
                    if m > 0 and arena.loose_bvar_range(orig_d) > 0:
                        if is_leaf(orig_d):
                            bid = (_s32(arena.leaf_meta[leaf_index(orig_d)]) >> 1) - 1
                            domain = fvars[m - 1 - bid] if bid < m else arena.bvar(bid - m)
                        else:
                            domain = arena.instantiate_multi_rev(orig_d, fvars, m, 0)
                    else:
                        domain = orig_d
                    if m > 0:
                        if is_ast:
                            if not arena.ast_inst_eq_buf(
                                    tcur.type, params, clevels,
                                    smark + k - m, m + exp_n, domain):
                                break
                        else:
                            if not arena.inst_eq_buf(
                                    arena.field_a(tcur), smark + k - m, m + exp_n, domain):
                                break
                    self._ensure_sort(domain, True)
                    fvar = self._open_fvar(vcur, domain)
                    records.append(vcur)
                    fvars.append(fvar)
                    m += 1
                    arena._spine_buf[smark + k - m] = _u32(fvar)
                    vcur = arena.field_b(vcur)
                    tcur = tcur.body if is_ast else arena.field_b(tcur)
                if arena.loose_bvar_range(vcur) > 0:
                    if m == 1:
                        vcur = arena.instantiate(vcur, fvars[0], 0)
                    else:
                        vcur = arena.instantiate_multi_rev(vcur, fvars, m, 0)
                cur_start = smark + k - m
                cur_n = m + exp_n
                tcur_closed = (tcur.loose_bvar_range() == 0) if is_ast else (arena.loose_bvar_range(tcur) == 0)
                tcur_is_bvar = (tcur.__class__ is BVar) if is_ast else is_leaf(tcur)
                if tcur_closed:
                    if is_ast:
                        exp_h = 0
                        if not tcur.has_level_param():
                            if arena._cow_mode:
                                exp_h = arena._cached_id_cow(tcur)
                            else:
                                tc_c = tcur._cache
                                if (tc_c >> 32) == arena._arena_gen:
                                    exp_h = tc_c & _TABLE_SLOT_MASK
                        if exp_h != 0:
                            r = self._cheap_beta(self.infer_expected(vcur, exp_h))
                            matched = (r == exp_h or self.def_eq(exp_h, r))
                        else:
                            r = self._cheap_beta(self.infer(vcur, True))
                            if arena.ast_inst_eq_buf(tcur, params, clevels, 0, 0, r):
                                matched = True
                            else:
                                exp_body = arena.import_const_expr(const_e, decl, tcur)
                                matched = (r == exp_body or self.def_eq(exp_body, r))
                    else:
                        r = self._cheap_beta(self.infer_expected(vcur, tcur))
                        matched = (r == tcur or self.def_eq(tcur, r))
                elif tcur_is_bvar:
                    if is_ast:
                        assert isinstance(tcur, BVar)
                        bid = tcur.id
                    else:
                        bid = (_s32(arena.leaf_meta[leaf_index(tcur)]) >> 1) - 1
                    exp_body = (
                        arena.spine_arg(cur_start + bid)
                        if bid < cur_n
                        else arena.bvar(bid - cur_n)
                    )
                    r = self._cheap_beta(self.infer_expected(vcur, exp_body))
                    matched = (r == exp_body or self.def_eq(exp_body, r))
                else:
                    if is_ast:
                        r = self._cheap_beta(self.infer(vcur, True))
                        if arena.ast_inst_eq_buf(
                                tcur, params, clevels, cur_start, cur_n, r):
                            matched = True
                        else:
                            exp_body = arena.import_const_subst_buf(
                                const_e, decl, tcur, cur_start, cur_n,
                            )
                            matched = (r == exp_body or self.def_eq(exp_body, r))
                    else:
                        if not is_leaf(vcur):
                            vk = _s32(arena.recs[rec_index(vcur) << 2]) & _KIND_MASK
                            if vk == KIND_APP:
                                r = self._infer_app_expected_pat(vcur, tcur, cur_start, cur_n)
                            elif vk == KIND_LET:
                                r = self._infer_let_expected_pat(vcur, tcur, cur_start, cur_n)
                            else:
                                r = self.infer(vcur, True)
                        else:
                            r = self.infer(vcur, True)
                        if r == 0:
                            matched = True
                        else:
                            r = self._cheap_beta(r)
                            if arena.inst_eq_buf(tcur, cur_start, cur_n, r):
                                matched = True
                            else:
                                exp_body = arena.instantiate_multi_buf(tcur, cur_start, cur_n, 0)
                                matched = self.def_eq(exp_body, r)
            finally:
                self._close_fvars(fvars)
                arena.unapp_pop(smark)
            child_np = self._saw_nonperm
            self._saw_nonperm = prev_np or child_np
            if matched:
                self._mark_checked_rec(ri, mbase, child_np)
                return 0
            r = arena.bind_fvars(r, fvars, 0, m)
            i = m - 1
            while i >= 0:
                rec = records[i]
                r = arena.cons(KIND_FORALL, arena.field_a(rec), r, arena.info(rec))
                i -= 1
            arena.memos[mbase + M_INFER] = _u32(r)
            self._mark_checked_rec(ri, mbase, child_np)
            return r

        _body = always_inline(_body)
        if not is_ast:
            @dont_inline
            def _infer_lambda_expected_pat(self, h, exp_pat, exp_start, exp_n):
                return _body(self, h, exp_pat, None, None, None, None, None, exp_start, exp_n)
            return _infer_lambda_expected_pat

        @dont_inline
        def _infer_lambda_expected_ast(self, h, const_e, decl, dom_ast,
                                       params, clevels, exp_start, exp_n):
            return _body(self, h, 0, const_e, decl, dom_ast, params, clevels, exp_start, exp_n)
        return _infer_lambda_expected_ast

    checker_cls._infer_lambda_expected_pat = _make(False)
    checker_cls._infer_lambda_expected_ast = _make(True)
