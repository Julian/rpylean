"""
Shared inductive/recursor DAG helpers, data structures (`_Member`, `_Ctor`,
`RecursorSpec`), and recursor synthesis mixin (`_RecursorGenMixin`).
"""

from rpython.rlib.objectmodel import r_dict, specialize

from rpylean._env._lookup import find_decl
from rpylean._objects._exprs import (
    _DepthMemo,
    _mk_binders,
    _mk_bvar,
)
from rpylean._objects._names import (
    _COW_FLAG,
    _next_cache_gen,
)
from rpylean.objects import (
    App,
    BVar,
    Binder,
    FVar,
    FunBase,
    Inductive,
    LEVEL_ZERO,
    Let,
    Name,
    Proj,
    RecRule,
    Recursor,
    forall_fvars,
    syntactic_eq,
)


@specialize.call_location()
def _names_eq(xs, ys):
    if len(xs) != len(ys):
        return False
    for i in range(len(xs)):
        if not xs[i].syntactic_eq(ys[i]):
            return False
    return True


def _local(name, type):
    return Binder.default(Name.simple(name), type).fvar()


def _expr_pair_eq(a, b):
    return a[0] is b[0] and a[1] is b[1]


def _expr_pair_hash(a):
    return (a[0].hash() * 1000003) ^ a[1].hash()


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


_mk_pi = forall_fvars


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


@specialize.call_location()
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
        if a.__class__ is not b.__class__ and not a._same_kind_cross(b):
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


def _decl_type(decl, dag):
    if decl.type is not None:
        return decl.type
    assert dag is not None and decl.type_id >= 0
    return dag.materialize(decl.type_id)


class _Member(object):
    """
    A type of the block: one being declared, applied to the block's
    parameters, or a container some member occurs nested within,
    applied to the arguments it occurs at.
    """

    _attrs_ = [
        'decl', 'decl_type', 'kind', 'name', 'levels', 'args', 'rec_name',
        'ctors', 'indices', 'major', 'motive',
    ]

    def __init__(self, decl, decl_type, levels, args, rec_name):
        kind = decl.kind
        assert isinstance(kind, Inductive)
        self.decl = decl
        self.decl_type = decl_type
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
        'decl', 'decl_type', 'name', 'levels', 'type', 'fields',
        'rec_fields', 'rec_xs', 'rec_member', 'rec_indices',
        'result_indices',
    ]

    def __init__(self, decl, decl_type, levels, type):
        self.decl = decl
        self.decl_type = decl_type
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

    def to_declaration(self, ind_decl):
        """Materialize this spec as a `Recursor` `Declaration` for ``ind_decl``."""
        kind = ind_decl.kind
        assert isinstance(kind, Inductive)
        if self.elim_name is not None:
            n = len(ind_decl.levels)
            levels = [Name.ANONYMOUS] * (n + 1)
            levels[0] = self.elim_name
            i = 0
            while i < n:
                levels[i + 1] = ind_decl.levels[i]
                i += 1
        else:
            levels = ind_decl.levels
        return self.name.recursor(
            type=self.type,
            rules=list(self.rules),
            num_motives=self.num_motives,
            num_params=self.num_params,
            num_indices=self.num_indices,
            num_minors=self.num_minors,
            k=self.k,
            all=list(kind.all),
            levels=levels,
            is_unsafe=ind_decl.is_unsafe(),
        )




class _RecursorGenMixin(object):
    """Recursor universe/K-target/rule synthesis methods mixed into `_Block`."""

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
        checker = self.checker
        for field in ctor.fields:
            assert isinstance(field, FVar)
            sort = checker.infer_sort_expr(field.binder.type)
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
            n_rl = len(self.levels)
            rec_levels = [LEVEL_ZERO] * (n_rl + 1)
            rec_levels[0] = self.elim_level
            i = 0
            while i < n_rl:
                rec_levels[i + 1] = self.levels[i]
                i += 1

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

            existing = find_decl(self.checker.declarations, member.rec_name)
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
