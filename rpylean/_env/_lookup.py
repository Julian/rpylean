"""
Declaration lookup, demand-loading resolver, and visibility helpers.
"""

from rpython.rlib.jit import dont_look_inside, elidable

from rpylean.exceptions import UnknownDeclaration
from rpylean.objects import StrName


class DeclStore(object):
    """Lightweight handle bundling an `Environment`'s declaration table,
    `FlatDAG`, and `PropMaskStore` for static analyses and `ScalarVM`."""

    _attrs_ = ['declarations', 'dag', 'prop_masks']
    _immutable_fields_ = ['declarations', 'prop_masks', 'dag?']

    def __init__(self, declarations, dag=None, prop_masks=None):
        self.declarations = declarations
        self.dag = dag
        self.prop_masks = prop_masks


def get_decl(declarations, name):
    """
    Look up a declaration by name.

    This is a hot path during type checking — called for every constant.
    The `StrName`-side inline cache (`_decl_dict` / `_decl_cached`) answers
    repeat lookups with two field reads instead of a dict probe.
    """
    if isinstance(name, StrName):
        if name._decl_dict is declarations:
            return name._decl_cached
        try:
            decl = _get_decl(declarations, name)
        except KeyError:
            decl = _demand_decl(declarations, name)
        name._decl_dict = declarations
        name._decl_cached = decl
        return decl
    try:
        return _get_decl(declarations, name)
    except KeyError:
        return _demand_decl(declarations, name)


@elidable
def _get_decl(declarations, name):
    return declarations[name]


@dont_look_inside
def _demand_decl(declarations, name):
    """
    Miss path for `get_decl`: ask the installed `Resolver` (if any) to
    demand-load `name`, then re-read the dict.

    Kept outside the `@elidable` inner so the fast path stays foldable:
    a name misses at most once — after the resolver registers it the
    binding is immutable, the same effective-purity argument the
    streaming parser's append-only dict already relies on. The fresh
    dict read (rather than trusting `_get_decl`'s raise) also keeps
    this correct if the JIT baked a miss into a trace.
    """
    if name not in declarations:
        resolver = _RESOLVER.current
        if resolver is not None:
            resolver.resolve(name)
    if name not in declarations:
        raise UnknownDeclaration(name)
    return declarations[name]


def find_decl(declarations, name):
    """
    `get_decl`, but with a `None` miss instead of an `UnknownDeclaration`.

    For "classify this constant" probes (is it a recursor? is it
    delta-reducible?) which bail out of a reduction strategy when the
    name is absent — routing them through `get_decl` keeps them
    demand-loading under `ffi check`, where a raw `.get` would
    misclassify a merely not-yet-walked constant.
    """
    try:
        return get_decl(declarations, name)
    except UnknownDeclaration:
        return None


class Resolver(object):
    """
    Demand-loads declarations that a `get_decl` lookup missed.

    Installed via `using_resolver` when a backing store can produce
    declarations the environment hasn't registered yet — `ffi check`'s
    hash-ordered bucket walk being the motivating case. `resolve`
    registers the named declaration when the store has it and returns
    nothing either way; the caller re-reads the dict afterwards and
    raises `UnknownDeclaration` if the name is still absent.
    """

    _attrs_ = []

    def resolve(self, name):
        raise NotImplementedError


class _ResolverHolder(object):
    def __init__(self):
        self.current = None


_RESOLVER = _ResolverHolder()


def get_resolver():
    """Return the currently installed `Resolver`, or `None`."""
    return _RESOLVER.current


class using_resolver(object):
    """Install a `Resolver` for the duration of a ``with`` block,
    restoring the previous resolver on exit."""

    _attrs_ = ['_resolver', '_prev']

    def __init__(self, resolver):
        self._resolver = resolver
        self._prev = None

    def __enter__(self):
        self._prev = _RESOLVER.current
        _RESOLVER.current = self._resolver
        return self._resolver

    def __exit__(self, *args):
        _RESOLVER.current = self._prev


def _decl_visible(current, target):
    """Whether ``target`` is in scope when checking ``current`` (same block
    or declared at or before ``current`` in an ordered stream)."""
    if current is None or current.index < 0:
        return True
    if current.group >= 0 and target.group == current.group:
        return True
    return target.index <= current.index


def constructor_decls(ind, declarations):
    """
    The constructor `Declaration`s of `ind`, in `ctor_names` order.

    `ind.constructors` is complete whenever the parser registered this
    inductive (blocks register types and ctors together), but the FFI walk
    hands constructors out as separate constants in hash order — so when the
    walked list is short, derive it from the authoritative `ctor_names` via
    `get_decl`, which demand-loads under `ffi check`.
    """
    constructors = ind.constructors
    if len(constructors) == len(ind.ctor_names):
        return constructors
    constructors = [
        get_decl(declarations, each) for each in ind.ctor_names
    ]
    ind.constructors = constructors
    return constructors
