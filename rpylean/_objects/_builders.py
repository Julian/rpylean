"""
AST telescope and binder builders (`forall`, `fun`, `arrow`, `forall_fvars`,
`fun_fvars`, `Telescope`) for constructing Lean expressions in Python/RPython.
"""

from rpython.rlib.objectmodel import not_rpython, r_dict

from rpylean._objects._exprs import (
    App,
    Binder,
    FVar,
    ForAll,
    FunBase,
    Lambda,
    Let,
    Proj,
    _mk_bvar,
)
from rpylean._objects._names import (
    Name,
)


def _expr_depth_eq(a, b):
    return a[0] is b[0] and a[1] == b[1]


def _expr_depth_hash(a):
    return a[0].hash() ^ (a[1] * 1000003)


def _bind_fvars_rec(expr, fvar_idx, limit, depth, memo):
    if not expr.has_fvar():
        return expr
    if isinstance(expr, FVar):
        k = fvar_idx.get(expr.id, -1)
        if 0 <= k < limit:
            return _mk_bvar(depth + limit - 1 - k)
        return expr
    key = (expr, depth)
    cached = memo.get(key, None)
    if cached is not None:
        return cached
    if isinstance(expr, App):
        new_fn = _bind_fvars_rec(expr.fn, fvar_idx, limit, depth, memo)
        new_arg = _bind_fvars_rec(expr.arg, fvar_idx, limit, depth, memo)
        res = (
            expr if (new_fn is expr.fn and new_arg is expr.arg)
            else new_fn.app(new_arg)
        )
    elif isinstance(expr, FunBase):
        new_bt = _bind_fvars_rec(expr.type, fvar_idx, limit, depth, memo)
        new_body = _bind_fvars_rec(expr.body, fvar_idx, limit, depth + 1, memo)
        res = (
            expr if (new_bt is expr.type and new_body is expr.body)
            else expr._rebuild(new_bt, new_body)
        )
    elif isinstance(expr, Let):
        new_type = _bind_fvars_rec(expr.type, fvar_idx, limit, depth, memo)
        new_val = _bind_fvars_rec(expr.value, fvar_idx, limit, depth, memo)
        new_body = _bind_fvars_rec(expr.body, fvar_idx, limit, depth + 1, memo)
        if (new_type is expr.type
                and new_val is expr.value
                and new_body is expr.body):
            res = expr
        else:
            res = expr.name.let(type=new_type, value=new_val, body=new_body)
    elif isinstance(expr, Proj):
        new_se = _bind_fvars_rec(
            expr.struct_expr, fvar_idx, limit, depth, memo,
        )
        res = expr if new_se is expr.struct_expr else expr.with_expr(new_se)
    else:
        return expr
    memo[key] = res
    return res


def _bind_fvars(expr, fvar_idx, limit):
    """DAG-memoized substitution of `fvars[0..limit-1]` with de Bruijn indices
    starting at 0 (innermost `fvars[limit-1]` -> 0)."""
    if limit <= 0 or not fvar_idx or not expr.has_fvar():
        return expr
    if isinstance(expr, FVar):
        k = fvar_idx.get(expr.id, -1)
        if 0 <= k < limit:
            return _mk_bvar(limit - 1 - k)
        return expr
    memo = r_dict(_expr_depth_eq, _expr_depth_hash)
    return _bind_fvars_rec(expr, fvar_idx, limit, 0, memo)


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
    body = _bind_fvars(body, fvar_idx, n)
    i = n - 1
    while i >= 0:
        fvar = fvars[i]
        assert isinstance(fvar, FVar)
        binder = fvar.binder
        new_type = _bind_fvars(binder.type, fvar_idx, i)
        if new_type is not binder.type:
            binder = binder.with_type(new_type)
        body = ForAll(binder, body) if is_pi else Lambda(binder, body)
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
    return ForAll(Name.ANONYMOUS.binder(dom), cod.incr_free_bvars(1, 0))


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
        result = _bind_fvars(body, fvar_idx, n)
        for i in range(n - 1, -1, -1):
            item = items[i]
            binder = item.binder if isinstance(item, FVar) else item
            assert isinstance(binder, Binder)
            new_type = _bind_fvars(binder.type, fvar_idx, i)
            if new_type is not binder.type:
                binder = binder.with_type(new_type)
            result = ForAll(binder, result) if is_pi else Lambda(binder, result)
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
