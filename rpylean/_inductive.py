"""
The recursors an inductive block gives rise to.

A recursor is not taken on an export's word: its type, its universe of
elimination, its rules and whether it admits K-like reduction all
follow from the inductive types and their constructors alone, and a
recursor which differs from what they determine can prove `False`.
This module constructs, from a block's types and constructors, the
recursors the block must have, for a declared recursor to be compared
against.

A nested occurrence of the block (`List T` within a constructor of
`T`) makes the applied container a further member of the block, with
the container's constructors, instantiated, as that member's
constructors. Members found this way get the recursors `T.rec_1`,
`T.rec_2`, … in order of discovery.
"""

from rpython.rlib.objectmodel import always_inline, r_dict

from rpylean._lookup import _decl_visible, find_decl, get_decl
from rpylean.exceptions import (
    UnknownDeclaration,
    ConstructorFieldCountMismatch,
    InvalidConstructorResult,
    InvalidInductive,
    InvalidRecursorRule,
    NonPositiveOccurrence,
    UniverseTooHigh,
)
from rpylean.objects import (
    Binder,
    Name,
    STAGE_ALL,
    STAGE_IND_ONLY,
    STAGE_PRE_BLOCK,
    App,
    BVar,
    Const,
    Constructor,
    Definition,
    ForAll,
    FVar,
    FunBase,
    Inductive,
    Lambda,
    Let,
    Proj,
    RecRule,
    Recursor,
    Sort,
    LEVEL_ZERO,
    _COW_FLAG,
    _mk_bvar,
    _mk_forall,
    _mk_lambda,
    _next_cache_gen,
    name_dict,
    syntactic_eq,
)


_OPT_PARAM = Name.simple("optParam")
_AUTO_PARAM = Name.simple("autoParam")
_OUT_PARAM = Name.simple("outParam")
_SEMI_OUT_PARAM = Name.simple("semiOutParam")


def _is_verified_type_annotation(head, arity, declarations, current):
    """True only when ``head`` names a visible, safe-enough transparent
    definition whose body is literally ``λ α, α`` (arity 1) or ``λ α _, α``
    (arity 2) at matching universe arity."""
    decl = find_decl(declarations, head.name)
    if decl is None or not _decl_visible(current, decl):
        return False
    if current is not None and decl.safety > current.safety:
        return False
    if len(head.levels) != len(decl.levels):
        return False
    dk = decl.kind
    if not isinstance(dk, Definition) or dk.get_delta_reduce_target() is None:
        return False
    v = dk.value
    if isinstance(v, Lambda):
        b1 = v.body
        if arity == 1:
            return isinstance(b1, BVar) and b1.id == 0
        if isinstance(b1, Lambda):
            b2 = b1.body
            return isinstance(b2, BVar) and b2.id == 1
    return False


def _consume_type_annotations(type, declarations, current):
    """``type`` without any verified `optParam`, `autoParam`, `outParam`,
    or `semiOutParam` identity wrapper at its head."""
    while isinstance(type, App):
        fn = type.fn
        if isinstance(fn, App):
            head = fn.fn
            if (isinstance(head, Const)
                    and (head.name.syntactic_eq(_OPT_PARAM)
                         or head.name.syntactic_eq(_AUTO_PARAM))
                    and _is_verified_type_annotation(
                        head, 2, declarations, current,
                    )):
                type = fn.arg
                continue
            return type
        if (isinstance(fn, Const)
                and (fn.name.syntactic_eq(_OUT_PARAM)
                     or fn.name.syntactic_eq(_SEMI_OUT_PARAM))
                and _is_verified_type_annotation(
                    fn, 1, declarations, current,
                )):
            type = type.arg
            continue
        return type
    return type


def _local_for(binder, declarations, current):
    """A free variable standing for what ``binder`` binds."""
    type = _consume_type_annotations(binder.type, declarations, current)
    if type is not binder.type:
        binder = binder.with_type(type)
    return binder.fvar()


def _names_eq(xs, ys):
    if len(xs) != len(ys):
        return False
    for i in range(len(xs)):
        if not xs[i].syntactic_eq(ys[i]):
            return False
    return True


def _local(name, type):
    return Binder.default(Name.simple(name), type).fvar()


def _expr_is(a, b):
    return a is b


def _expr_id_hash(a):
    return a.hash()


def _expr_depth_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _expr_depth_hash(a):
    return (a[0].hash() * 1000003) ^ a[1]


def _expr_pair_eq(a, b):
    return a[0] is b[0] and a[1] is b[1]


def _expr_pair_hash(a):
    return (a[0].hash() * 1000003) ^ a[1].hash()


class _DepthMemo(object):
    """Intrusive `Expr._cache` memo keyed by `(expr, depth)`: avoids `r_dict`,
    2-tuple keys, and GC identity-hash shadow allocations on the common
    single-depth path, falling back to `r_dict` only on multi-depth DAG
    collisions or cache-generation exhaustion."""

    _attrs_ = ['base_gen', 'gens', 'results', 'overflow']

    def __init__(self):
        self.base_gen = 0
        self.gens = []
        self.results = []
        self.overflow = None
        self.reset()

    def reset(self):
        g0 = 0 if _COW_FLAG.enabled else _next_cache_gen()
        self.base_gen = g0
        del self.gens[:]
        self.gens.append(g0)
        del self.results[:]
        self.overflow = None

    def gen(self, depth):
        if self.base_gen <= 0:
            return -1
        gens = self.gens
        while depth >= len(gens):
            gens.append(0)
        g = gens[depth]
        if g == 0:
            g = _next_cache_gen()
            gens[depth] = g
        return g

    def put_overflow(self, expr, depth, res):
        ov = self.overflow
        if ov is None:
            ov = self.overflow = r_dict(_expr_depth_eq, _expr_depth_hash)
        ov[(expr, depth)] = res

    @always_inline
    def get(self, expr, depth, dgen):
        if dgen > 0:
            c = expr._cache
            cg = c >> 32
            if cg == dgen:
                return self.results[c & 0xFFFFFFFF]
            if cg >= self.base_gen and self.overflow is not None:
                return self.overflow.get((expr, depth), None)
        elif self.overflow is not None:
            return self.overflow.get((expr, depth), None)
        return None

    @always_inline
    def put(self, expr, depth, dgen, res):
        if dgen > 0:
            cg = expr._cache >> 32
            if cg < self.base_gen:
                idx = len(self.results)
                self.results.append(res)
                expr._cache = (dgen << 32) | idx
            elif cg != dgen:
                self.put_overflow(expr, depth, res)
        else:
            self.put_overflow(expr, depth, res)


def _bind_fvars_prefix(expr, fvar_idx, limit, depth, dgen, memo):
    """DAG-memoized substitution of `fvars[0..limit-1]` with de Bruijn indices
    starting at ``depth`` (innermost `fvars[limit-1]` -> ``depth``)."""
    if limit <= 0 or not expr.has_fvar():
        return expr
    if isinstance(expr, FVar):
        k = fvar_idx.get(expr.id, -1)
        if 0 <= k < limit:
            return _mk_bvar(depth + limit - 1 - k)
        return expr
    cached = memo.get(expr, depth, dgen)
    if cached is not None:
        return cached
    if isinstance(expr, App):
        new_fn = _bind_fvars_prefix(expr.fn, fvar_idx, limit, depth, dgen, memo)
        new_arg = _bind_fvars_prefix(expr.arg, fvar_idx, limit, depth, dgen, memo)
        if new_fn is expr.fn and new_arg is expr.arg:
            res = expr
        else:
            res = new_fn.app(new_arg)
    elif isinstance(expr, FunBase):
        new_bt = _bind_fvars_prefix(expr.type, fvar_idx, limit, depth, dgen, memo)
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _bind_fvars_prefix(
            expr.body, fvar_idx, limit, ndepth, ndgen, memo,
        )
        if new_bt is expr.type and new_body is expr.body:
            res = expr
        else:
            res = expr._rebuild(new_bt, new_body)
    elif isinstance(expr, Let):
        new_type = _bind_fvars_prefix(expr.type, fvar_idx, limit, depth, dgen, memo)
        new_val = _bind_fvars_prefix(expr.value, fvar_idx, limit, depth, dgen, memo)
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _bind_fvars_prefix(
            expr.body, fvar_idx, limit, ndepth, ndgen, memo,
        )
        if (new_type is expr.type
                and new_val is expr.value
                and new_body is expr.body):
            res = expr
        else:
            res = expr.name.let(type=new_type, value=new_val, body=new_body)
    elif isinstance(expr, Proj):
        new_se = _bind_fvars_prefix(
            expr.struct_expr, fvar_idx, limit, depth, dgen, memo,
        )
        res = expr if new_se is expr.struct_expr else expr.with_expr(new_se)
    else:
        res = expr
    memo.put(expr, depth, dgen, res)
    return res


def _inst_multi_dag_rec(expr, vals, nvals, all_closed, depth, dgen, memo):
    if expr.loose_bvar_range() <= depth:
        return expr
    if isinstance(expr, BVar):
        rel = expr.id - depth
        if rel < nvals:
            sub = vals[nvals - 1 - rel]
            if depth > 0 and not all_closed and sub.loose_bvar_range() > 0:
                return sub.incr_free_bvars(depth, 0)
            return sub
        return _mk_bvar(expr.id - nvals)
    cached = memo.get(expr, depth, dgen)
    if cached is not None:
        return cached
    if isinstance(expr, App):
        new_fn = _inst_multi_dag_rec(
            expr.fn, vals, nvals, all_closed, depth, dgen, memo,
        )
        new_arg = _inst_multi_dag_rec(
            expr.arg, vals, nvals, all_closed, depth, dgen, memo,
        )
        if new_fn is expr.fn and new_arg is expr.arg:
            res = expr
        else:
            res = new_fn.app(new_arg)
    elif isinstance(expr, FunBase):
        new_bt = _inst_multi_dag_rec(
            expr.type, vals, nvals, all_closed, depth, dgen, memo,
        )
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _inst_multi_dag_rec(
            expr.body, vals, nvals, all_closed, ndepth, ndgen, memo,
        )
        if new_bt is expr.type and new_body is expr.body:
            res = expr
        else:
            res = expr._rebuild(new_bt, new_body)
    elif isinstance(expr, Let):
        new_type = _inst_multi_dag_rec(
            expr.type, vals, nvals, all_closed, depth, dgen, memo,
        )
        new_val = _inst_multi_dag_rec(
            expr.value, vals, nvals, all_closed, depth, dgen, memo,
        )
        ndepth = depth + 1
        ndgen = memo.gen(ndepth)
        new_body = _inst_multi_dag_rec(
            expr.body, vals, nvals, all_closed, ndepth, ndgen, memo,
        )
        if (new_type is expr.type
                and new_val is expr.value
                and new_body is expr.body):
            res = expr
        else:
            res = expr.name.let(type=new_type, value=new_val, body=new_body)
    elif isinstance(expr, Proj):
        new_se = _inst_multi_dag_rec(
            expr.struct_expr, vals, nvals, all_closed, depth, dgen, memo,
        )
        res = expr if new_se is expr.struct_expr else expr.with_expr(new_se)
    else:
        res = expr
    memo.put(expr, depth, dgen, res)
    return res


def _instantiate_multi_dag(expr, vals):
    """Simultaneously instantiate outer bound variables `BVar(n-1)..BVar(0)`
    with `vals[0..n-1]` (outermost first) in a single DAG pass."""
    nvals = len(vals)
    if nvals == 0 or expr.loose_bvar_range() == 0:
        return expr
    if isinstance(expr, BVar):
        if expr.id < nvals:
            return vals[nvals - 1 - expr.id]
        return _mk_bvar(expr.id - nvals)
    all_closed = True
    for v in vals:
        if v.loose_bvar_range() > 0:
            all_closed = False
            break
    memo = _DepthMemo()
    return _inst_multi_dag_rec(
        expr, vals, nvals, all_closed, 0, memo.base_gen, memo,
    )


def _instantiate_dag(expr, val):
    if expr.loose_bvar_range() == 0:
        return expr
    return _instantiate_multi_dag(expr, [val])


def _mk_binders(fvars, body, is_pi):
    n = len(fvars)
    if n == 0:
        return body
    fvar_idx = {}
    for i in range(n):
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        fvar_idx[fvar.id] = i
    memo = _DepthMemo()
    body = _bind_fvars_prefix(body, fvar_idx, n, 0, memo.base_gen, memo)
    i = n - 1
    while i >= 0:
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        binder = fvar.binder
        if i > 0 and binder.type.has_fvar():
            memo.reset()
            new_type = _bind_fvars_prefix(
                binder.type, fvar_idx, i, 0, memo.base_gen, memo,
            )
            if new_type is not binder.type:
                binder = binder.with_type(new_type)
        body = _mk_forall(binder, body) if is_pi else _mk_lambda(binder, body)
        i -= 1
    return body


def _mk_pi(fvars, body):
    return _mk_binders(fvars, body, True)


def _level_substs(decl_levels, member_levels):
    substs = {}
    for i in range(len(decl_levels)):
        substs[decl_levels[i]] = member_levels[i]
    return substs


def _mk_app(fn, args):
    for each in args:
        fn = fn.app(each)
    return fn


def _args_of(expr):
    """The head and (in order) the arguments of an application."""
    head, args = expr.unapp()
    args.reverse()
    return head, args


def _take(args, n):
    assert n >= 0
    return args[:n]


def _drop(args, n):
    assert n >= 0
    return args[n:]


def _levels_eq(levels, others):
    if len(levels) != len(others):
        return False
    for i in range(len(levels)):
        if not syntactic_eq(levels[i], others[i]):
            return False
    return True


class _AlphaMemo(object):
    """Intrusive `a._cache` memo for `alpha_eq`: stores each left node's first
    proven alpha-equal partner in a flat list, spilling to `r_dict` only if
    the same left node is paired with multiple distinct right nodes."""

    _attrs_ = ['gen', 'partners', 'overflow']

    def __init__(self):
        self.gen = 0 if _COW_FLAG.enabled else _next_cache_gen()
        self.partners = []
        self.overflow = None

    def put_overflow(self, a, b):
        ov = self.overflow
        if ov is None:
            ov = self.overflow = r_dict(_expr_pair_eq, _expr_pair_hash)
        ov[(a, b)] = True


def _alpha_eq_memo(a, b, memo):
    gen = memo.gen
    partners = memo.partners
    keys_a = None
    keys_b = None
    while True:
        if a is b:
            ok = True
            break
        if a.__class__ is not b.__class__:
            return False
        if gen > 0:
            c = a._cache
            if (c >> 32) == gen:
                if partners[c & 0xFFFFFFFF] is b:
                    ok = True
                    break
                if memo.overflow is not None and (a, b) in memo.overflow:
                    ok = True
                    break
        elif memo.overflow is not None and (a, b) in memo.overflow:
            ok = True
            break
        if keys_a is None:
            keys_a = [a]
            keys_b = [b]
        else:
            keys_a.append(a)
            keys_b.append(b)
        if isinstance(a, App):
            assert isinstance(b, App)
            if not _alpha_eq_memo(a.arg, b.arg, memo):
                return False
            a = a.fn
            b = b.fn
        elif isinstance(a, FunBase):
            assert isinstance(b, FunBase)
            if not _alpha_eq_memo(a.type, b.type, memo):
                return False
            a = a.body
            b = b.body
        elif isinstance(a, Let):
            assert isinstance(b, Let)
            if not _alpha_eq_memo(a.type, b.type, memo):
                return False
            if not _alpha_eq_memo(a.value, b.value, memo):
                return False
            a = a.body
            b = b.body
        elif isinstance(a, Proj):
            assert isinstance(b, Proj)
            if a.field_index != b.field_index:
                return False
            if not a.struct_name.syntactic_eq(b.struct_name):
                return False
            a = a.struct_expr
            b = b.struct_expr
        else:
            ok = syntactic_eq(a, b)
            break
    if ok and keys_a is not None:
        assert keys_b is not None
        i = 0
        nk = len(keys_a)
        while i < nk:
            ka = keys_a[i]
            kb = keys_b[i]
            if gen > 0:
                c = ka._cache
                if (c >> 32) != gen:
                    idx = len(partners)
                    partners.append(kb)
                    ka._cache = (gen << 32) | idx
                elif partners[c & 0xFFFFFFFF] is not kb:
                    memo.put_overflow(ka, kb)
            else:
                memo.put_overflow(ka, kb)
            i += 1
    return ok


def alpha_eq(a, b):
    """Whether two expressions differ at most in how binders are written."""
    if a is b:
        return True
    return _alpha_eq_memo(a, b, _AlphaMemo())


class _Member(object):
    """
    A type of the block: one being declared, applied to the block's
    parameters, or a container some member occurs nested within,
    applied to the arguments it occurs at.
    """

    _attrs_ = [
        'decl', 'kind', 'name', 'levels', 'args', 'rec_name',
        'ctors', 'indices', 'major', 'motive',
    ]

    def __init__(self, decl, levels, args, rec_name):
        kind = decl.kind
        assert isinstance(kind, Inductive)
        self.decl = decl
        self.kind = kind
        self.name = decl.name
        self.levels = levels
        self.args = args
        self.rec_name = rec_name
        self.ctors = []
        self.indices = []
        self.major = None
        self.motive = None

    def const(self):
        return self.name.const(self.levels)


class _Ctor(object):
    """A constructor of a member, its type instantiated at the member."""

    _attrs_ = [
        'decl', 'name', 'levels', 'type', 'fields',
        'rec_fields', 'rec_xs', 'rec_member', 'rec_indices',
        'result_indices',
    ]

    def __init__(self, decl, levels, type):
        self.decl = decl
        self.name = decl.name
        self.levels = levels
        self.type = type
        self.fields = []
        #: For each recursive field: the field, the variables its type
        #: quantifies over, and the member and indices it lands in.
        self.rec_fields = []
        self.rec_xs = []
        self.rec_member = []
        self.rec_indices = []
        self.result_indices = []


class RecursorSpec(object):
    """A recursor as its inductive block determines it."""

    _attrs_ = [
        'name', 'elim_name', 'type', 'rules', 'k',
        'num_params', 'num_indices', 'num_motives', 'num_minors',
    ]

    def __init__(self, name, elim_name, type, rules, k,
                 num_params, num_indices, num_motives, num_minors):
        self.name = name
        #: The universe parameter eliminated into, or None for a
        #: recursor which eliminates only into `Prop`.
        self.elim_name = elim_name
        self.type = type
        self.rules = rules
        self.k = k
        self.num_params = num_params
        self.num_indices = num_indices
        self.num_motives = num_motives
        self.num_minors = num_minors


_OCC_KNOWN = 1
_OCC_TRUE = 2
_UNIFORM_SEEN = 4
_NESTED_SEEN = 8


class _Block(object):
    _attrs_ = [
        'tc', 'env', 'first', 'first_kind', 'num_params', 'unsafe',
        'level_names', 'levels', 'params', 'members', 'num_declared',
        'result_level', 'elim_name', 'elim_level', '_occ_gen',
    ]

    def __init__(self, first, tc):
        self.tc = tc
        self.env = tc.env
        self.first = first
        kind = first.kind
        assert isinstance(kind, Inductive)
        self.first_kind = kind
        self.num_params = kind.num_params
        self.unsafe = first.is_unsafe()
        self.level_names = first.levels
        self.levels = [each.as_level_param() for each in first.levels]
        self.params = []
        self.members = []
        self.num_declared = 0
        self.result_level = LEVEL_ZERO
        self.elim_name = None
        self.elim_level = LEVEL_ZERO
        self._occ_gen = 0 if _COW_FLAG.enabled else _next_cache_gen()

    def fail(self, summary):
        return InvalidInductive(self.env.declarations, summary)

    # -- the block's members ------------------------------------------

    def is_declared_name(self, name):
        for i in range(self.num_declared):
            if self.members[i].name.syntactic_eq(name):
                return True
        return False

    def _has_occurrence_memo(self, expr, seen):
        if expr in seen:
            return False
        if isinstance(expr, Const):
            if self.is_declared_name(expr.name):
                return True
        elif isinstance(expr, App):
            if (self._has_occurrence_memo(expr.fn, seen)
                    or self._has_occurrence_memo(expr.arg, seen)):
                return True
        elif isinstance(expr, FunBase):
            if (self._has_occurrence_memo(expr.type, seen)
                    or self._has_occurrence_memo(expr.body, seen)):
                return True
        elif isinstance(expr, Let):
            if (self._has_occurrence_memo(expr.type, seen)
                    or self._has_occurrence_memo(expr.value, seen)
                    or self._has_occurrence_memo(expr.body, seen)):
                return True
        elif isinstance(expr, Proj):
            if self._has_occurrence_memo(expr.struct_expr, seen):
                return True
        seen[expr] = True
        return False

    def _has_occurrence_gen(self, expr, gen):
        c = expr._cache
        if (c >> 32) == gen and (c & _OCC_KNOWN) != 0:
            return (c & _OCC_TRUE) != 0
        found = False
        if isinstance(expr, Const):
            found = self.is_declared_name(expr.name)
        elif isinstance(expr, App):
            found = (
                self._has_occurrence_gen(expr.fn, gen)
                or self._has_occurrence_gen(expr.arg, gen)
            )
        elif isinstance(expr, FunBase):
            found = (
                self._has_occurrence_gen(expr.type, gen)
                or self._has_occurrence_gen(expr.body, gen)
            )
        elif isinstance(expr, Let):
            found = (
                self._has_occurrence_gen(expr.type, gen)
                or self._has_occurrence_gen(expr.value, gen)
                or self._has_occurrence_gen(expr.body, gen)
            )
        elif isinstance(expr, Proj):
            found = self._has_occurrence_gen(expr.struct_expr, gen)
        old = expr._cache
        bits = (old & (_UNIFORM_SEEN | _NESTED_SEEN)) if (old >> 32) == gen else 0
        expr._cache = (gen << 32) | bits | _OCC_KNOWN | (_OCC_TRUE if found else 0)
        return found

    def has_occurrence(self, expr):
        """Whether ``expr`` mentions a type being declared."""
        gen = self._occ_gen
        if gen > 0:
            return self._has_occurrence_gen(expr, gen)
        return self._has_occurrence_memo(expr, r_dict(_expr_is, _expr_id_hash))

    def collect_members(self):
        declarations = self.tc.declarations
        all = self.first_kind.all
        if not all or not all[0].syntactic_eq(self.first.name):
            raise self.fail("the block does not begin with its first type")
        for name in all:
            decl = get_decl(declarations, name)
            if not _decl_visible(self.first, decl):
                raise self.fail("%s is not declared" % name.str())
            kind = decl.kind
            if not isinstance(kind, Inductive):
                raise self.fail("%s is not an inductive type" % name.str())
            if decl.safety != self.first.safety:
                raise self.fail(
                    "the types of the block differ in safety",
                )
            if kind.num_params != self.num_params:
                raise self.fail(
                    "the types of the block differ in their number of "
                    "parameters",
                )
            if not _names_eq(kind.all, all):
                raise self.fail("the types of the block disagree on it")
            if not _names_eq(decl.levels, self.level_names):
                raise self.fail(
                    "the types of the block differ in universe parameters",
                )
            self.members.append(
                _Member(decl, self.levels, [], name.child("rec")),
            )
        self.num_declared = len(self.members)

        tc = self.tc
        tc.stage = STAGE_PRE_BLOCK
        prev_levels = tc.allowed_levels
        tc.allowed_levels = self.level_names
        try:
            for i in range(self.num_declared):
                decl_type = self.members[i].decl.type
                if self.first.group < 0 and self.has_occurrence(decl_type):
                    raise self.fail(
                        "the type of an inductive may not mention the "
                        "types being declared",
                    )
                err = tc.ensure_sort(decl_type)
                if err is not None:
                    raise err
        finally:
            tc.allowed_levels = prev_levels
            tc.stage = STAGE_ALL

        cur = self.first.type
        pending = []
        for _ in range(self.num_params):
            if not isinstance(cur, ForAll):
                if pending:
                    cur = _instantiate_multi_dag(cur, pending)
                    del pending[:]
                cur = cur.whnf(self.tc)
            if not isinstance(cur, ForAll):
                raise self.fail("the type has fewer binders than parameters")
            binder = cur.get_binder()
            if pending:
                btype = _instantiate_multi_dag(binder.type, pending)
                if btype is not binder.type:
                    binder = binder.with_type(btype)
            param = _local_for(binder, declarations, self.first)
            self.params.append(param)
            pending.append(param)
            cur = cur.body
        for i in range(self.num_declared):
            self.members[i].args = self.params

        qhead = 0
        while qhead < len(self.members):
            member = self.members[qhead]
            declared = qhead < self.num_declared
            substs = (
                None if declared
                else _level_substs(member.decl.levels, member.levels)
            )
            seen_ctors = name_dict()
            ctor_idx = 0
            for ctor_name in member.kind.ctor_names:
                if declared:
                    if ctor_name in seen_ctors:
                        raise self.fail(
                            "duplicate constructor %s" % ctor_name.str(),
                        )
                    seen_ctors[ctor_name] = True
                ctor_decl = get_decl(declarations, ctor_name)
                if declared and not _decl_visible(self.first, ctor_decl):
                    raise self.fail("%s is not declared" % ctor_name.str())
                ctor_kind = ctor_decl.kind
                if not isinstance(ctor_kind, Constructor):
                    raise self.fail(
                        "%s is not a constructor" % ctor_name.str(),
                    )
                if declared:
                    if ctor_decl.safety != self.first.safety:
                        raise self.fail(
                            "%s differs in safety from its inductive"
                            % ctor_name.str(),
                        )
                    if (
                        not ctor_kind.induct.is_anonymous()
                        and not ctor_kind.induct.syntactic_eq(member.name)
                    ):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl.type,
                        )
                    if ctor_kind.num_params != self.num_params:
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl.type,
                        )
                    if ctor_kind.cidx != ctor_idx:
                        raise self.fail(
                            "%s has constructor index %d, expected %d"
                            % (ctor_name.str(), ctor_kind.cidx, ctor_idx),
                        )
                    if not _names_eq(ctor_decl.levels, self.level_names):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor_decl.type,
                        )
                ctor_idx += 1
                type = ctor_decl.type
                if substs is not None:
                    type = type.subst_levels(substs)
                nargs = len(member.args)
                cur = type
                peeled = 0
                while peeled < nargs and isinstance(cur, ForAll):
                    cur = cur.body
                    peeled += 1
                if peeled == nargs:
                    type = (
                        _instantiate_multi_dag(cur, member.args)
                        if nargs > 0 else cur
                    )
                else:
                    type = (
                        _instantiate_multi_dag(cur, member.args[:peeled])
                        if peeled > 0 else cur
                    )
                    for idx_a in range(peeled, nargs):
                        if not isinstance(type, ForAll):
                            if declared:
                                raise InvalidConstructorResult(
                                    self.env.declarations, ctor_decl.type,
                                )
                            raise self.fail(
                                "%s has fewer binders than parameters"
                                % ctor_name.str(),
                            )
                        type = _instantiate_dag(type.body, member.args[idx_a])
                occ_gen = self._occ_gen
                if declared:
                    self.check_uniform_occurrences(
                        type, ctor_decl.type,
                        None if occ_gen > 0 else r_dict(_expr_is, _expr_id_hash),
                    )
                self.find_nested(
                    type,
                    None if occ_gen > 0 else r_dict(_expr_is, _expr_id_hash),
                )
                member.ctors.append(_Ctor(ctor_decl, member.levels, type))
            qhead += 1

    def _mark_seen(self, expr, bit, seen):
        if seen is None:
            gen = self._occ_gen
            c = expr._cache
            if (c >> 32) == gen:
                if (c & bit) != 0:
                    return True
                expr._cache = c | bit
            else:
                expr._cache = (gen << 32) | bit
            return False
        if expr in seen:
            return True
        seen[expr] = True
        return False

    def check_uniform_occurrences(self, expr, ctor_type, seen):
        """
        Every occurrence of a type being declared must be applied to
        the block's universe levels and parameters.
        """
        if self._mark_seen(expr, _UNIFORM_SEEN, seen):
            return
        if isinstance(expr, App) or isinstance(expr, Const):
            head, args = _args_of(expr)
            if isinstance(head, Const) and self.is_declared_name(head.name):
                ok = (
                    len(args) >= self.num_params
                    and _levels_eq(head.levels, self.levels)
                )
                if ok:
                    for i in range(self.num_params):
                        if args[i] is not self.params[i]:
                            ok = False
                            break
                if not ok:
                    raise InvalidConstructorResult(
                        self.env.declarations, ctor_type,
                    )
                for i in range(self.num_params, len(args)):
                    self.check_uniform_occurrences(args[i], ctor_type, seen)
                return
            if not isinstance(head, Const):
                self.check_uniform_occurrences(head, ctor_type, seen)
            for each in args:
                self.check_uniform_occurrences(each, ctor_type, seen)
        elif isinstance(expr, FunBase):
            self.check_uniform_occurrences(expr.type, ctor_type, seen)
            self.check_uniform_occurrences(expr.body, ctor_type, seen)
        elif isinstance(expr, Let):
            self.check_uniform_occurrences(expr.type, ctor_type, seen)
            self.check_uniform_occurrences(expr.value, ctor_type, seen)
            self.check_uniform_occurrences(expr.body, ctor_type, seen)
        elif isinstance(expr, Proj):
            self.check_uniform_occurrences(expr.struct_expr, ctor_type, seen)

    def find_nested(self, expr, seen):
        """Add a member for each container the block occurs nested in."""
        if self._mark_seen(expr, _NESTED_SEEN, seen):
            return
        if isinstance(expr, App):
            if self.add_if_nested(expr):
                return
            self.find_nested(expr.fn, seen)
            self.find_nested(expr.arg, seen)
        elif isinstance(expr, FunBase):
            self.find_nested(expr.type, seen)
            self.find_nested(expr.body, seen)
        elif isinstance(expr, Let):
            self.find_nested(expr.type, seen)
            self.find_nested(expr.value, seen)
            self.find_nested(expr.body, seen)
        elif isinstance(expr, Proj):
            self.find_nested(expr.struct_expr, seen)

    def add_if_nested(self, expr):
        head, args = _args_of(expr)
        if not isinstance(head, Const):
            return False
        if self.is_declared_name(head.name):
            return False
        decl = find_decl(self.tc.declarations, head.name)
        if decl is None:
            return False
        if self.first.index >= 0 and decl.index >= self.first.index:
            return False
        kind = decl.kind
        if not isinstance(kind, Inductive):
            return False
        num_params = kind.num_params
        if num_params > len(args):
            return False
        nested = False
        loose = False
        for i in range(num_params):
            if args[i].loose_bvar_range() > 0:
                loose = True
            if self.has_occurrence(args[i]):
                nested = True
        if not nested:
            return False
        if loose:
            raise self.fail(
                "the parameters %s is nested at mention local variables"
                % head.name.str(),
            )
        container_args = _take(args, num_params)
        if self.find_member(head, container_args) >= 0:
            return True
        if len(head.levels) != len(decl.levels):
            raise self.fail(
                "%s occurs at the wrong number of universe levels"
                % head.name.str(),
            )
        declarations = self.tc.declarations
        for name in kind.all:
            sibling = get_decl(declarations, name)
            if not isinstance(sibling.kind, Inductive):
                raise self.fail("%s is not an inductive type" % name.str())
            if len(sibling.levels) != len(head.levels):
                raise self.fail(
                    "%s occurs at the wrong number of universe levels"
                    % name.str(),
                )
            index = len(self.members) - self.num_declared + 1
            rec_name = self.first.name.child("rec_%d" % index)
            self.members.append(
                _Member(sibling, head.levels, container_args, rec_name),
            )
        return True

    def find_member(self, head, args):
        """The index of the member which is ``head`` applied to ``args``."""
        for i in range(len(self.members)):
            member = self.members[i]
            if not member.name.syntactic_eq(head.name):
                continue
            if not _levels_eq(member.levels, head.levels):
                continue
            if len(member.args) != len(args):
                continue
            same = True
            for j in range(len(args)):
                if not alpha_eq(member.args[j], args[j]):
                    same = False
                    break
            if same:
                return i
        return -1

    def valid_app(self, expr):
        """
        The index of the member ``expr`` is a full application of, its
        indices free of the types being declared, or -1.
        """
        head, args = _args_of(expr)
        if not isinstance(head, Const):
            return -1
        for i in range(len(self.members)):
            member = self.members[i]
            num_args = len(member.args)
            if len(args) != num_args + len(member.indices):
                continue
            if self.find_member(head, _take(args, num_args)) != i:
                continue
            for j in range(num_args, len(args)):
                if self.has_occurrence(args[j]):
                    return -1
            return i
        return -1

    # -- the types ----------------------------------------------------

    def check_types(self):
        for i in range(len(self.members)):
            member = self.members[i]
            type = member.decl.type
            if i >= self.num_declared:
                type = type.subst_levels(
                    _level_substs(member.decl.levels, member.levels),
                )
            cur = type
            pending = []
            for arg in member.args:
                if not isinstance(cur, ForAll):
                    if pending:
                        cur = _instantiate_multi_dag(cur, pending)
                        del pending[:]
                    cur = cur.whnf(self.tc)
                if not isinstance(cur, ForAll):
                    raise self.fail(
                        "%s has fewer binders than parameters"
                        % member.name.str(),
                    )
                if 0 < i < self.num_declared:
                    assert isinstance(arg, FVar)
                    dom = (
                        _instantiate_multi_dag(cur.type, pending)
                        if pending else cur.type
                    )
                    if not self.tc.def_eq(
                        _consume_type_annotations(
                            dom, self.tc.declarations, self.first,
                        ),
                        arg.binder.type,
                    ):
                        raise self.fail(
                            "the types of the block differ in parameter types",
                        )
                pending.append(arg)
                cur = cur.body
            type = _instantiate_multi_dag(cur, pending) if pending else cur
            type = type.whnf(self.tc)
            while isinstance(type, ForAll):
                index = _local_for(
                    type.get_binder(), self.tc.declarations, self.first,
                )
                member.indices.append(index)
                type = _instantiate_dag(type.body, index).whnf(self.tc)
            if not isinstance(type, Sort):
                raise self.fail(
                    "%s is not a family of types" % member.name.str(),
                )
            if len(member.indices) != member.kind.num_indices:
                raise self.fail(
                    "%s has %d indices, not %d" % (
                        member.name.str(),
                        len(member.indices),
                        member.kind.num_indices,
                    ),
                )
            if i == 0:
                self.result_level = type.level
            elif not type.level.eq(self.result_level):
                raise self.fail(
                    "the types of the block live in different universes",
                )
        actual_nested = len(self.members) - self.num_declared
        for i in range(self.num_declared):
            if self.members[i].kind.num_nested != actual_nested:
                raise self.fail(
                    "the block has %d nested occurrences, not %d" % (
                        actual_nested,
                        self.members[i].kind.num_nested,
                    ),
                )

    # -- the constructors ---------------------------------------------

    def check_constructors(self):
        tc = self.tc
        recursive = False
        for i in range(len(self.members)):
            member = self.members[i]
            declared = i < self.num_declared
            for ctor in member.ctors:
                ctor_kind = ctor.decl.kind
                assert isinstance(ctor_kind, Constructor)
                orig = ctor.decl.type
                if declared:
                    for _ in range(len(member.args)):
                        assert isinstance(orig, ForAll)
                        orig = orig.body
                cur = ctor.type
                fields = ctor.fields
                number = 0
                while isinstance(cur, ForAll):
                    number += 1
                    field_type = (
                        _instantiate_multi_dag(cur.type, fields)
                        if fields else cur.type
                    )
                    orig_field_type = field_type
                    if declared and isinstance(orig, ForAll):
                        orig_field_type = orig.type
                        orig = orig.body
                    binder = cur.get_binder()
                    if field_type is not binder.type:
                        binder = binder.with_type(field_type)
                    field = _local_for(
                        binder, self.tc.declarations, self.first,
                    )
                    fields.append(field)
                    if self.has_occurrence(field_type):
                        recursive = True
                        self.check_field(
                            ctor, field, field_type, orig_field_type,
                            number, declared,
                        )
                    cur = cur.body
                type = _instantiate_multi_dag(cur, fields) if fields else cur
                if declared and len(ctor.fields) != ctor_kind.num_fields:
                    raise ConstructorFieldCountMismatch(
                        self.env.declarations, ctor.decl.type,
                        declared=ctor_kind.num_fields,
                        actual=len(ctor.fields),
                    )
                if self.valid_app(type) != i:
                    if declared:
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor.decl.type,
                        )
                    raise self.fail(
                        "%s does not construct %s"
                        % (ctor.name.str(), member.name.str()),
                    )
                if declared:
                    tc.stage = STAGE_IND_ONLY
                    prev_levels = tc.allowed_levels
                    tc.allowed_levels = self.level_names
                    try:
                        err = tc.ensure_sort(ctor.decl.type)
                        if err is not None:
                            raise err
                        if not self.result_level.eq(LEVEL_ZERO):
                            for field in ctor.fields:
                                assert isinstance(field, FVar)
                                f_sort = tc.infer_sort(field.binder.type)
                                if f_sort is None:
                                    raise self.fail(
                                        "a field of %s is not a type"
                                        % ctor.name.str(),
                                    )
                                if not f_sort.level.leq(self.result_level):
                                    raise UniverseTooHigh(
                                        self.env.declarations, ctor.decl.type,
                                        field.binder.type,
                                        field_level=f_sort.level,
                                        inductive_level=self.result_level,
                                    )
                    finally:
                        tc.allowed_levels = prev_levels
                        tc.stage = STAGE_ALL
                _, args = _args_of(type)
                ctor.result_indices = _drop(args, len(member.args))
        for i in range(self.num_declared):
            if self.members[i].kind.is_recursive != recursive:
                raise self.fail(
                    "%s is wrong about whether it is recursive"
                    % self.members[i].name.str(),
                )

    def check_field(self, ctor, field, type, orig_field_type, number, declared):
        """
        A field mentioning the block must mention it strictly
        positively; a field which ends in a member is a recursive one.
        """
        tc = self.tc
        xs = []
        type = type.whnf(tc)
        while self.has_occurrence(type):
            if isinstance(type, ForAll):
                if self.has_occurrence(type.type) and not self.unsafe:
                    if declared:
                        raise NonPositiveOccurrence(
                            self.env.declarations, orig_field_type,
                            field_number=number,
                        )
                    raise self.fail(
                        "field #%d of %s has a non-positive occurrence of "
                        "the types being declared" % (number, ctor.name.str()),
                    )
                x = _local_for(
                    type.get_binder(), self.tc.declarations, self.first,
                )
                xs.append(x)
                type = _instantiate_dag(type.body, x).whnf(tc)
                continue
            index = self.valid_app(type)
            if index < 0:
                if self.unsafe:
                    return
                if declared:
                    head, _ = _args_of(type)
                    if (
                        isinstance(head, Const)
                        and self.is_declared_name(head.name)
                    ):
                        raise InvalidConstructorResult(
                            self.env.declarations, ctor.decl.type,
                        )
                    raise NonPositiveOccurrence(
                        self.env.declarations, orig_field_type,
                        field_number=number,
                    )
                raise self.fail(
                    "field #%d of %s has an invalid occurrence of the "
                    "types being declared" % (number, ctor.name.str()),
                )
            _, args = _args_of(type)
            ctor.rec_fields.append(field)
            ctor.rec_xs.append(xs)
            ctor.rec_member.append(index)
            ctor.rec_indices.append(
                _drop(args, len(self.members[index].args)),
            )
            return

    # -- the universe eliminated into ---------------------------------

    def elim_only_into_prop(self):
        if self.result_level.is_not_zero():
            return False
        if len(self.members) > 1:
            return True
        ctors = self.members[0].ctors
        if len(ctors) > 1:
            return True
        if len(ctors) == 0:
            return False
        ctor = ctors[0]
        tc = self.tc
        for field in ctor.fields:
            assert isinstance(field, FVar)
            sort = tc.infer_sort(field.binder.type)
            if sort is None:
                raise self.fail(
                    "a field of %s is not a type" % ctor.name.str(),
                )
            if sort.level.eq(LEVEL_ZERO):
                continue
            found = False
            for each in ctor.result_indices:
                if each is field:
                    found = True
                    break
            if not found:
                return True
        return False

    def init_elim_level(self):
        if self.elim_only_into_prop():
            return
        name = Name.simple("u")
        i = 1
        while self.is_level_name(name):
            name = Name.simple("u_%d" % i)
            i += 1
        self.elim_name = name
        self.elim_level = name.as_level_param()

    def is_level_name(self, name):
        for each in self.level_names:
            if each.syntactic_eq(name):
                return True
        return False

    def is_k_target(self):
        if len(self.members) != 1:
            return False
        if not self.result_level.eq(LEVEL_ZERO):
            return False
        ctors = self.members[0].ctors
        return len(ctors) == 1 and len(ctors[0].fields) == 0

    # -- the recursors ------------------------------------------------

    def recursors(self):
        members = self.members
        elim_sort = self.elim_level.sort()
        for i in range(len(members)):
            member = members[i]
            major_type = _mk_app(
                _mk_app(member.const(), member.args), member.indices,
            )
            member.major = _local("t", major_type)
            motive_type = _mk_pi(
                member.indices + [member.major], elim_sort,
            )
            member.motive = _local("motive", motive_type)

        motives = [each.motive for each in members]
        minors = []
        for member in members:
            for ctor in member.ctors:
                ihs = []
                for j in range(len(ctor.rec_fields)):
                    target = members[ctor.rec_member[j]]
                    xs = ctor.rec_xs[j]
                    ih_type = _mk_pi(xs, _mk_app(
                        target.motive, ctor.rec_indices[j],
                    ).app(_mk_app(ctor.rec_fields[j], xs)))
                    ihs.append(_local("ih", ih_type))
                built = _mk_app(
                    _mk_app(ctor.name.const(ctor.levels), member.args),
                    ctor.fields,
                )
                result = _mk_app(
                    member.motive, ctor.result_indices,
                ).app(built)
                minor_type = _mk_pi(ctor.fields + ihs, result)
                minors.append(_local("minor", minor_type))

        if self.elim_name is None:
            rec_levels = self.levels
        else:
            rec_levels = [self.elim_level] + self.levels

        specs = []
        minor_index = 0
        k = self.is_k_target()
        prefix_binders = self.params + motives + minors
        for member in members:
            type = _mk_app(member.motive, member.indices).app(member.major)
            type = _mk_pi(
                prefix_binders + member.indices + [member.major], type,
            )

            rules = []
            for ctor in member.ctors:
                ihs = []
                for j in range(len(ctor.rec_fields)):
                    target = members[ctor.rec_member[j]]
                    xs = ctor.rec_xs[j]
                    rec = target.rec_name.const(rec_levels)
                    rec = _mk_app(rec, self.params)
                    rec = _mk_app(rec, motives)
                    rec = _mk_app(rec, minors)
                    rec = _mk_app(rec, ctor.rec_indices[j])
                    rec = rec.app(_mk_app(ctor.rec_fields[j], xs))
                    ihs.append(_mk_binders(xs, rec, False))
                rhs = _mk_app(_mk_app(minors[minor_index], ctor.fields), ihs)
                rhs = _mk_binders(prefix_binders + ctor.fields, rhs, False)
                rules.append(RecRule(ctor.name, len(ctor.fields), rhs))
                minor_index += 1

            existing = find_decl(self.tc.declarations, member.rec_name)
            if existing is not None:
                ek = existing.kind
                if (not isinstance(ek, Recursor)
                        or not _names_eq(ek.all, self.first_kind.all)
                        or (self.first.group >= 0
                            and existing.group != self.first.group)):
                    raise self.fail(
                        "recursor name %s is already used by another "
                        "declaration" % member.rec_name.str(),
                    )
            specs.append(RecursorSpec(
                name=member.rec_name,
                elim_name=self.elim_name,
                type=type,
                rules=rules,
                k=k,
                num_params=self.num_params,
                num_indices=len(member.indices),
                num_motives=len(motives),
                num_minors=len(minors),
            ))
        return specs


def generate(first, tc):
    """
    The recursors of the block whose first type is the declaration
    ``first``, or a `InvalidInductive` raised if it can have none.
    """
    block = _Block(first, tc)
    block.collect_members()
    block.check_types()
    block.check_constructors()
    block.init_elim_level()
    return block.recursors()


def recursors_of(first, tc):
    """`generate`, remembering the last block checked in ``tc.env``."""
    env = tc.env
    if env._inductive_cache_first is not first:
        specs = generate(first, tc)
        env._inductive_cache_first = first
        env._inductive_cache_specs = specs
    return env._inductive_cache_specs


def check_inductive(kind, type, tc):
    """Type-check an `Inductive` declaration kind."""
    decls = tc.declarations
    if tc.decl is not None and not kind.name.syntactic_eq(tc.decl.name):
        return InvalidInductive(
            decls,
            "%s does not match its declaration name" % kind.name.str(),
        )
    if not kind.all:
        return InvalidInductive(decls, "inductive block is empty")
    in_block = False
    for name in kind.all:
        if name.syntactic_eq(kind.name):
            in_block = True
            break
    if not in_block:
        return InvalidInductive(
            decls,
            "%s is not listed in its own block" % kind.name.str(),
        )
    first = find_decl(decls, kind.all[0])
    if first is None or not _decl_visible(tc.decl, first):
        return InvalidInductive(
            decls,
            "%s is not declared" % kind.all[0].str(),
        )
    first_kind = first.kind
    if not isinstance(first_kind, Inductive):
        return InvalidInductive(
            decls,
            "%s is not an inductive type" % kind.all[0].str(),
        )
    if not _names_eq(first_kind.all, kind.all):
        return InvalidInductive(
            decls,
            "%s disagrees with its block" % kind.name.str(),
        )
    if tc.decl is not None and tc.decl.safety != first.safety:
        return InvalidInductive(
            decls,
            "%s differs in safety from its block" % kind.name.str(),
        )
    recursors_of(first, tc)
    return None


def check_constructor(kind, type, tc):
    """Type-check a `Constructor` declaration kind."""
    decls = tc.declarations
    ind_decl = find_decl(decls, kind.induct)
    if ind_decl is None or not _decl_visible(tc.decl, ind_decl):
        return InvalidConstructorResult(decls, type)
    ind_kind = ind_decl.kind
    if not isinstance(ind_kind, Inductive):
        return InvalidConstructorResult(decls, type)
    if not ind_kind.all:
        return InvalidInductive(decls, "inductive block is empty")
    first = find_decl(decls, ind_kind.all[0])
    if first is None or not _decl_visible(tc.decl, first):
        return InvalidConstructorResult(decls, type)
    first_kind = first.kind
    if not isinstance(first_kind, Inductive) or not _names_eq(first_kind.all, ind_kind.all):
        return InvalidConstructorResult(decls, type)
    for i in range(len(ind_kind.ctor_names)):
        if ind_kind.ctor_names[i].syntactic_eq(tc.decl.name):
            if kind.cidx != i:
                return InvalidInductive(
                    decls,
                    "%s has constructor index %d, expected %d"
                    % (tc.decl.name.str(), kind.cidx, i),
                )
            return None
    return InvalidConstructorResult(decls, type)


def check_recursor(kind, type, tc):
    """Type-check a `Recursor` declaration kind."""
    decls = tc.declarations
    if not kind.all:
        return InvalidRecursorRule(
            decls, "recursor targets no inductive types",
        )
    try:
        first = get_decl(decls, kind.all[0])
    except UnknownDeclaration:
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not declared"
            % kind.all[0].str(),
        )
    if not _decl_visible(tc.decl, first):
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not declared"
            % kind.all[0].str(),
        )
    first_kind = first.kind
    if not isinstance(first_kind, Inductive):
        return InvalidRecursorRule(
            decls,
            "recursor refers to %s which is not an inductive"
            % kind.all[0].str(),
        )
    if tc.decl.safety != first.safety:
        return InvalidRecursorRule(
            decls, "recursor and inductive differ in safety",
        )
    if not _names_eq(first_kind.all, kind.all):
        return InvalidRecursorRule(
            decls, "recursor and inductive disagree on their block",
        )

    specs = recursors_of(first, tc)
    spec = None
    for each in specs:
        if each.name.syntactic_eq(tc.decl.name):
            spec = each
            break
    if spec is None:
        return InvalidRecursorRule(
            decls,
            "recursor %s is not a name the kernel generates for %s"
            % (tc.decl.name.str(), kind.all[0].str()),
        )
    # Nested inductives generate auxiliary recursors (`T.rec_1`, ...) that
    # `T.rec`'s rules reference directly. Require every generated nested
    # recursor to be declared as a matching Recursor in the same block so a
    # later declaration cannot hijack `T.rec_1`.
    num_declared = len(first_kind.all)
    if len(specs) > num_declared:
        for i in range(num_declared, len(specs)):
            aux_name = specs[i].name
            aux = find_decl(decls, aux_name)
            if aux is None or not _decl_visible(tc.decl, aux):
                return InvalidRecursorRule(
                    decls,
                    "nested recursor %s is missing or invalid for %s"
                    % (aux_name.str(), kind.all[0].str()),
                )
            aux_kind = aux.kind
            if (not isinstance(aux_kind, Recursor)
                    or aux.safety != first.safety
                    or not _names_eq(aux_kind.all, first_kind.all)
                    or (first.group >= 0 and aux.group != first.group)):
                return InvalidRecursorRule(
                    decls,
                    "nested recursor %s is missing or invalid for %s"
                    % (aux_name.str(), kind.all[0].str()),
                )

    levels = tc.decl.levels
    expected_type = spec.type
    substs = None
    offset = 0
    if spec.elim_name is not None:
        offset = 1
        if len(levels) != len(first.levels) + 1:
            return InvalidRecursorRule(
                decls,
                "recursor does not take a universe to eliminate into",
            )
        elim = levels[0]
        for each in first.levels:
            if each.syntactic_eq(elim):
                return InvalidRecursorRule(
                    decls, "recursor repeats a universe parameter",
                )
        if not elim.syntactic_eq(spec.elim_name):
            substs = {spec.elim_name: elim.as_level_param()}
            expected_type = expected_type.subst_levels(substs)
    elif len(levels) != len(first.levels):
        return InvalidRecursorRule(
            decls, "recursor may only eliminate into Prop",
        )
    for i in range(len(first.levels)):
        if not levels[i + offset].syntactic_eq(first.levels[i]):
            return InvalidRecursorRule(
                decls,
                "recursor and inductive differ in universe parameters",
            )

    if (
        kind.num_params != spec.num_params
        or kind.num_indices != spec.num_indices
        or kind.num_motives != spec.num_motives
        or kind.num_minors != spec.num_minors
    ):
        return InvalidRecursorRule(
            decls,
            "recursor should have %d param(s), %d index(es), "
            "%d motive(s) and %d minor(s)" % (
                spec.num_params, spec.num_indices,
                spec.num_motives, spec.num_minors,
            ),
        )
    if kind.k != spec.k:
        return InvalidRecursorRule(
            decls, "recursor is wrong about supporting K-like reduction",
        )
    if not alpha_eq(type, expected_type):
        if tc.infer_sort(type) is None or not tc.def_eq(
            type, expected_type,
        ):
            return InvalidRecursorRule(
                decls,
                "recursor type is not the one its inductive gives rise to",
            )
    if len(kind.rules) != len(spec.rules):
        return InvalidRecursorRule(
            decls,
            "recursor has %d rule(s) but should have %d"
            % (len(kind.rules), len(spec.rules)),
        )
    for i in range(len(kind.rules)):
        rule = kind.rules[i]
        expected = spec.rules[i]
        if not rule.ctor_name.syntactic_eq(expected.ctor_name):
            return InvalidRecursorRule(
                decls,
                "rule #%d is for %s but should be for %s" % (
                    i + 1,
                    rule.ctor_name.str(),
                    expected.ctor_name.str(),
                ),
            )
        if rule.num_fields != expected.num_fields:
            return InvalidRecursorRule(
                decls,
                "rule for %s claims %d fields but the ctor has %d" % (
                    rule.ctor_name.str(),
                    rule.num_fields,
                    expected.num_fields,
                ),
            )
        rhs = expected.rhs
        if substs is not None:
            rhs = rhs.subst_levels(substs)
        if not alpha_eq(rule.rhs, rhs):
            rhs_type = rule.rhs.infer(tc)
            if not tc.def_eq(rhs_type, rhs.infer(tc)) or not tc.def_eq(
                rule.rhs, rhs,
            ):
                return InvalidRecursorRule(
                    decls,
                    "rule for %s is not the one its inductive gives "
                    "rise to" % rule.ctor_name.str(),
                )
    return None
