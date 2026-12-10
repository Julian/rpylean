"""
AST telescope and binder builders (`forall`, `fun`, `arrow`, `forall_fvars`,
`fun_fvars`, `Telescope`) for constructing Lean expressions in Python/RPython.
"""

from rpython.rlib.objectmodel import always_inline, not_rpython, r_dict

from rpylean._objects._exprs import (
    App,
    Binder,
    FVar,
    FunBase,
    Let,
    Proj,
    _mk_bvar,
    _mk_forall,
    _mk_lambda,
)
from rpylean._objects._names import (
    Name,
    _COW_FLAG,
    _next_cache_gen,
)


def _expr_depth_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _expr_depth_hash(a):
    return a[0].hash() ^ (a[1] * 1000003)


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


def _mk_binders(fvars, body, is_pi):
    n = len(fvars)
    if n == 0:
        return body
    fvar_idx = {}
    for i in range(n):
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        assert fvar.id not in fvar_idx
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


def forall_fvars(fvars, body):
    """Abstract ``fvars`` (a list of `FVar`s, outermost first) over ``body``
    as nested `ForAll` binders, turning matching free variables into de Bruijn
    indices."""
    return _mk_binders(fvars, body, True)


def fun_fvars(fvars, body):
    """Abstract ``fvars`` (a list of `FVar`s, outermost first) over ``body``
    as nested `Lambda` binders, turning matching free variables into de Bruijn
    indices."""
    return _mk_binders(fvars, body, False)


def _arrow(dom, cod):
    """Non-dependent function type ``dom → cod``, shifting free `BVar`s in
    ``cod`` by 1 for the anonymous binder."""
    return _mk_forall(Name.ANONYMOUS.binder(dom), cod.incr_free_bvars(1, 0))


@not_rpython
def arrow(dom, cod, *more):
    """Right-associative non-dependent function type ``dom → cod → ...``,
    shifting free `BVar`s in each codomain for its enclosing anonymous
    binder."""
    types = (dom, cod) + more
    result = types[-1]
    for i in range(len(types) - 2, -1, -1):
        result = _arrow(types[i], result)
    return result


class Telescope(object):
    """Build nested `ForAll` or `Lambda` expressions from a sequence of
    `Binder` and/or `FVar` items (outermost first).

    Any `FVar` item contributes its `binder` and abstracts occurrences of that
    free variable in later binder types and the body into de Bruijn indices.
    Plain `Binder` items bind without abstracting any free variable.
    """

    @not_rpython
    def __init__(self, *items):
        assert len(items) > 0
        self._items = list(items)

    @not_rpython
    def _build(self, body, is_pi):
        items = self._items
        n = len(items)
        fvar_idx = {}
        for i in range(n):
            item = items[i]
            if isinstance(item, FVar):
                if item.id in fvar_idx:
                    raise ValueError(
                        "duplicate FVar in telescope: %s"
                        % (item.binder.name.str(),),
                    )
                fvar_idx[item.id] = i
        if not fvar_idx:
            result = body
            for i in range(n - 1, -1, -1):
                binder = items[i]
                assert isinstance(binder, Binder)
                result = _mk_forall(binder, result) if is_pi else _mk_lambda(binder, result)
            return result
        memo = _DepthMemo()
        result = _bind_fvars_prefix(body, fvar_idx, n, 0, memo.base_gen, memo)
        for i in range(n - 1, -1, -1):
            item = items[i]
            binder = item.binder if isinstance(item, FVar) else item
            assert isinstance(binder, Binder)
            if i > 0 and binder.type.has_fvar():
                memo.reset()
                new_type = _bind_fvars_prefix(
                    binder.type, fvar_idx, i, 0, memo.base_gen, memo,
                )
                if new_type is not binder.type:
                    binder = binder.with_type(new_type)
            result = _mk_forall(binder, result) if is_pi else _mk_lambda(binder, result)
        return result

    @not_rpython
    def forall(self, body):
        return self._build(body, True)

    @not_rpython
    def fun(self, body):
        return self._build(body, False)


@not_rpython
def forall(*binders):
    """Curried `ForAll` builder: ``forall(a, b)(body)``."""
    return Telescope(*binders).forall


@not_rpython
def fun(*binders):
    """Curried `Lambda` builder: ``fun(a, b)(body)``."""
    return Telescope(*binders).fun
