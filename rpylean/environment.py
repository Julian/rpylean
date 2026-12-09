from __future__ import print_function

import os
from sys import stderr
from time import clock
from traceback import print_exc

from rpython.rlib import rgc
from rpython.rlib.listsort import make_timsort_class
from rpython.rlib.objectmodel import always_inline, not_rpython, we_are_translated

from rpylean.display import StreamTracer, Tracer  # noqa: F401 (re-exported)
from rpylean._env._analyses import PropMaskStore, prewarm_decl_batch
from rpylean._env._lookup import (  # noqa: F401 (Resolver/using_resolver re-exported)
    DeclStore,
    Resolver,
    find_decl,
    get_decl,
    using_resolver,
)
from rpylean._rlib import r_dict_eq, rgcstats
from rpylean._scalar._vm import ScalarVM
from rpylean.exceptions import (
    AlreadyDeclared,
    CheckError,
    DuplicateLevels,
    InvalidDeclaration,
    InvalidInductive,
    KernelError,
)
from rpylean.exporter import Exporter
from rpylean.kernel import acquire, recursors_of
from rpylean._objects._dag import FlatDAG
from rpylean._objects._decls import NO_GROUP
from rpylean._objects._names import _COW_FLAG
from rpylean.objects import (
    LEVEL_ZERO,
    Constructor,
    Definition,
    Inductive,
    Name,
    Opaque,
    Recursor,
    StrName,
    Theorem,
    name_dict,
)


# `NO_GROUP` is defined in `rpylean._objects._decls` and re-exported here.


class DeclarationHook(object):
    """
    Base class for streaming hooks invoked on each newly-registered declaration.
    """

    _attrs_ = []

    def on_declaration(self, decl):
        """Return a truthy value to abort the consume loop early."""
        return False

    def on_chunk_end(self):
        """Called after all declarations parsed in one stream chunk have been
        fed to `on_declaration`. Return truthy to abort early."""
        return False

    def can_reset_dag_scratch(self):
        """Return True when no unchecked declarations still reference the
        compacting `FlatDAG` scratch slab."""
        return True

    def has_inflight_children(self):
        """Return True when forked worker children are concurrently reading
        the current `FlatDAG` scratch snapshot."""
        return False

    def should_skip(self, decl):
        """Whether ``decl`` is filtered out before type-checking."""
        return False

    def uncount_skipped(self):
        """Undo a prior seen-count increment when a skipped decl is re-queued."""

    def finish(self):
        """Flush any buffered work at end-of-stream. Return truthy if aborted."""
        return False

    def abort(self):
        """Clean up any in-flight background work on unexpected exception."""


def _check_duplicate_levels(name, levels):
    nl = len(levels)
    if nl == 2:
        if levels[0] is levels[1]:
            raise DuplicateLevels(name, levels, levels[1])
    elif nl == 3:
        l0, l1, l2 = levels[0], levels[1], levels[2]
        if l0 is l1:
            raise DuplicateLevels(name, levels, l1)
        if l0 is l2 or l1 is l2:
            raise DuplicateLevels(name, levels, l2)
    elif nl > 3:
        seen = {}
        for level in levels:
            if level in seen:
                raise DuplicateLevels(name, levels, level)
            seen[level] = True


def _decl_lt(a, b):
    """Order declarations by registration index (ordered first), then name."""
    ai = a.index
    bi = b.index
    if ai >= 0:
        if bi < 0:
            return True
        if ai != bi:
            return ai < bi
    elif bi >= 0:
        return False
    return a.name.str() < b.name.str()


_DeclTimSort = make_timsort_class(lt=_decl_lt)


def _link_inductive_groups(env, declarations):
    """
    Place each inductive's constructors and recursors in its block when
    constructed programmatically via `Environment.having` (where members
    are passed as separate declarations without an explicit `group=`).
    """
    groups = env._groups
    if groups is None:
        groups = name_dict()
        env._groups = groups
    for each in declarations:
        kind = each.kind
        if isinstance(kind, Inductive):
            g = each.group
            groups[each.name] = g
            for member in kind.constructors:
                member.set_group(g)
            for member in kind.recursors:
                member.set_group(g)
    for each in declarations:
        kind = each.kind
        if isinstance(kind, Constructor):
            group = groups.get(kind.induct, -1)
            if group >= 0:
                each.set_group(group)


class CheckResult(object):
    """
    The outcome of type-checking a single declaration.

    `elapsed` is wall/CPU clock; `gc_elapsed` is the time the runtime
    spent in GC during this check (subtract for "real work" time);
    `bytes_allocated` is the change in OS-allocated GC heap bytes
    (`rgc.TOTAL_ALLOCATED_MEMORY`: arenas + raw-malloced + nursery) across
    this check — an instantaneous snapshot delta rather than a cumulative
    nursery counter, so it can be negative when major GC frees arenas;
    `live_memory` is the live heap size at the *end* of the check —
    a sequence of decls whose `live_memory` keeps climbing is
    permanently growing the working set, vs. churning through
    ephemeral allocations that the GC reclaims back to a stable
    plateau.
    `peak_growth` is how much this decl pushed the process-wide peak
    heap up: 0 means the decl fit within previously-seen high-water
    headroom; positive means the run needed *more* memory to clear it.
    """

    _attrs_ = [
        'elapsed', 'gc_elapsed', 'bytes_allocated', 'live_memory',
        'peak_growth', 'error',
    ]

    def __init__(
        self,
        elapsed=0.0,
        gc_elapsed=0.0,
        bytes_allocated=0,
        live_memory=0,
        peak_growth=0,
        error=None,
    ):
        self.elapsed = elapsed
        self.gc_elapsed = gc_elapsed
        self.bytes_allocated = bytes_allocated
        self.live_memory = live_memory
        self.peak_growth = peak_growth
        self.error = error


_DEFAULT_TRACER = Tracer()


class Environment(object):
    """
    A Lean environment with its declarations.
    """

    _attrs_ = [
        'declarations', 'tracer',
        'max_wall_time', 'max_memory',
        'cow_mode', '_prepopulated', 'dag', 'prop_masks', 'store',
        '_scalar_vm', '_groups',
        '_inductive_cache_first', '_inductive_cache_specs',
    ]
    # `declarations` is fully immutable: the reference is set in
    # `__init__` and never reassigned (the dict's *contents* are
    # mutated as decls are parsed, but the reference isn't). The
    # limits change only at run-setup time (CLI options) or at REPL
    # command boundaries — never inside the check loop.
    _immutable_fields_ = [
        'declarations',
        'prop_masks',
        'store',
        'tracer?',
        'max_wall_time?',
        'max_memory?',
        'cow_mode?',
        '_scalar_vm?',
    ]

    def __init__(self, declarations=None, tracer=None):
        if declarations is None:
            self.declarations = name_dict()
            self._prepopulated = False
        else:
            self.declarations = declarations
            self._prepopulated = len(declarations) > 0
        self.tracer = _DEFAULT_TRACER if tracer is None else tracer
        self.max_wall_time = 0.0
        self.max_memory = 0
        self.cow_mode = False
        self.dag = None
        self.prop_masks = PropMaskStore()
        self.store = DeclStore(self.declarations, None, self.prop_masks)
        self._scalar_vm = None
        # Block name (see `Declaration.group_key`) -> group id, created
        # lazily when ordered registration encounters a block member.
        self._groups = None
        self._inductive_cache_first = None
        self._inductive_cache_specs = None
        if self._prepopulated:
            for decl in self.declarations.itervalues():
                if decl.type is not None:
                    self._intern_decl(decl)
                elif decl._prop_mask <= -2:
                    decl._prop_mask = 0

    @not_rpython
    def __getitem__(self, value):
        name = value if isinstance(value, Name) else Name.from_str(value)
        return self.declarations[name]

    def __eq__(self, other):
        if self.__class__ is not other.__class__:
            return NotImplemented
        return r_dict_eq(self.declarations, other.declarations)

    def __ne__(self, other):
        return not self == other

    def __repr__(self):
        return "<Environment with %s declarations>" % (len(self.declarations),)

    def set_dag(self, dag):
        """Attach ``dag`` to both `self.dag` and `self.store.dag`."""
        self.dag = dag
        self.store.dag = dag

    def release_dag(self):
        """Free any attached unmanaged `FlatDAG` and detach it."""
        if self.dag is not None:
            self.dag.free()
            self.set_dag(None)

    def close(self):
        """Release unmanaged resources owned by this environment."""
        self.release_dag()

    @always_inline
    def check_name(self, name):
        """
        Lean's ``environment.check_name``: nothing may already be
        declared under ``name``.
        """
        env_decls = self.declarations
        if isinstance(name, StrName):
            cached_dict = name._decl_dict
            if cached_dict is not None:
                if cached_dict is env_decls or name in env_decls:
                    raise AlreadyDeclared(
                        name, env_decls,
                        env_decls[name].materialize(self.dag),
                    )
            elif self._prepopulated and name in env_decls:
                raise AlreadyDeclared(
                    name, env_decls,
                    env_decls[name].materialize(self.dag),
                )
        elif name in env_decls:
            raise AlreadyDeclared(
                name, env_decls,
                env_decls[name].materialize(self.dag),
            )

    def ensure_dag(self):
        """Return this environment's `FlatDAG`, lazily creating a small one
        for AST-populated environments (FFI, stdin, REPL, unit tests)."""
        dag = self.dag
        if dag is None:
            dag = FlatDAG.new_interning(256)
            self.set_dag(dag)
        return dag

    def _intern_decl(self, decl):
        """Intern AST ``decl.type``, `Definition.value`, and `RecRule.rhs`
        into `self.dag` so static analyses always run on `FlatDAG`."""
        dag = self.ensure_dag()
        decl.type_id = dag.intern_expr(decl.type)
        if decl._prop_mask != 0:
            decl._prop_mask = 0
        kind = decl.kind
        if isinstance(kind, Definition):
            if kind.value is not None:
                kind.value_id = dag.intern_expr(kind.value)
                # Clear stale `_DefCache` if a test reused the same `Definition`
                # object across multiple `Environment` instances.
                if kind._cache is not None:
                    kind._cache = None
        elif isinstance(kind, Recursor):
            for rule in kind.rules:
                if rule.rhs is not None:
                    rule.rhs_id = dag.intern_expr(rule.rhs)

    def register_declaration(self, decl, group=-1, ordered=True):
        """
        Validate and register ``decl`` in this environment.

        When ``ordered`` is True (export streams and `Environment.having`),
        records declaration order (`decl.index`) and block membership
        (`decl.group`), using ``group`` when the caller is registering a
        whole inductive block. Pass ``ordered=False`` when declarations
        arrive out of dependency order (e.g. demand-loaded via FFI).
        """
        env_decls = self.declarations
        dname = decl.name
        self.check_name(dname)
        _check_duplicate_levels(dname, decl.levels)
        if decl.type is not None and (self.dag is None or self.dag._intern_mode):
            self._intern_decl(decl)
        elif decl._prop_mask <= -2:
            decl._prop_mask = 0
        if ordered:
            self._place(decl, group)
        env_decls[dname] = decl
        if isinstance(dname, StrName):
            dname._decl_dict = env_decls
            dname._decl_cached = decl

    def _place(self, decl, group):
        index = len(self.declarations)
        decl.set_index(index)
        if group == NO_GROUP:
            return
        key = decl.group_key()
        if group < 0:
            if key is None:
                return
            if self._groups is None:
                self._groups = name_dict()
            group = self._groups.get(key, -1)
            if group < 0:
                group = index
        if key is not None:
            if self._groups is None:
                self._groups = name_dict()
            if key not in self._groups:
                self._groups[key] = group
        decl.set_group(group)

    @staticmethod
    def having(declarations, tracer=None):
        """
        Construct an environment with the given declarations.

        Constructors and recursors attached to an `Inductive` declaration are
        registered automatically unless also passed explicitly in
        ``declarations``.
        """
        env = Environment(tracer=tracer)
        decls = list(declarations)
        explicit = name_dict()
        for each in decls:
            explicit[each.name] = True
        has_inductive = False
        for each in decls:
            env.register_declaration(each)
            kind = each.kind
            if isinstance(kind, Inductive):
                has_inductive = True
                for member in kind.constructors:
                    if (member.name not in explicit
                            and member.name not in env.declarations):
                        env.register_declaration(member, group=each.group)
                for member in kind.recursors:
                    if (member.name not in explicit
                            and member.name not in env.declarations):
                        env.register_declaration(member, group=each.group)
        if has_inductive:
            _link_inductive_groups(env, decls)
        return env

    def find(self, name):
        """Return the declaration named ``name`` (consulting any active
        `Resolver`), or ``None`` if absent."""
        return find_decl(self.declarations, name)

    def set_cow_mode(self, enabled):
        """Enable or disable COW-safe checking on this environment and process
        AST caches, returning a saved state token for `restore_cow_mode`."""
        prev = (1 if self.cow_mode else 0) | (2 if _COW_FLAG.enabled else 0)
        self.cow_mode = enabled
        _COW_FLAG.enabled = enabled
        return prev

    def restore_cow_mode(self, prev):
        """Restore the COW state saved by `set_cow_mode`."""
        self.cow_mode = (prev & 1) != 0
        _COW_FLAG.enabled = (prev & 2) != 0

    def prewarm_batch(self, batch):
        """Pre-populate static per-declaration caches in the parent before
        ``fork()`` so worker children share them read-only over COW."""
        prewarm_decl_batch(batch, self.store)

    def cached_recursors(self, first):
        """Return the cached `RecursorSpec` list for inductive block ``first``,
        or ``None`` on miss."""
        if self._inductive_cache_first is first:
            return self._inductive_cache_specs
        return None

    def cache_recursors(self, first, specs):
        """Remember the generated `RecursorSpec` list for inductive block ``first``."""
        self._inductive_cache_first = first
        self._inductive_cache_specs = specs

    def checker(self, decl=None, allow_warm=False):
        """Acquire a pooled `KernelChecker` for this environment (use as a context manager)."""
        return acquire(self, decl, allow_warm=allow_warm)

    def scalar_vm(self):
        """Return the lazily-created `ScalarVM` for this environment."""
        vm = self._scalar_vm
        if vm is None:
            vm = ScalarVM(self.store)
            self._scalar_vm = vm
        return vm

    def _first_inductive(self, ind_decl):
        kind = ind_decl.kind
        assert isinstance(kind, Inductive)
        if not kind.all:
            raise InvalidInductive(self.declarations, "inductive block is empty")
        first = get_decl(self.declarations, kind.all[0])
        if not isinstance(first.kind, Inductive):
            raise InvalidInductive(
                self.declarations,
                "%s is not an inductive type" % kind.all[0].str(),
            )
        return first

    def recursors_for(self, ind_decl):
        """Generate the kernel recursor `Declaration`s for ``ind_decl``."""
        first = self._first_inductive(ind_decl)
        with self.checker(first) as checker:
            specs = recursors_of(first, checker)
        return [spec.to_declaration(first) for spec in specs]

    def add_recursors(self, ind_decl):
        """Generate and register the kernel recursors for ``ind_decl``,
        returning the registered `Declaration`s.

        In an ordered environment, call before registering declarations
        that reference the generated recursors.
        """
        first = self._first_inductive(ind_decl)
        with self.checker(first) as checker:
            specs = recursors_of(first, checker)
        recs = [spec.to_declaration(first) for spec in specs]
        ordered = first.index >= 0
        for rec in recs:
            self.register_declaration(rec, group=first.group, ordered=ordered)
        return recs

    def export(self, stream, names=None):
        """Write this environment as lean4export NDJSON to ``stream``."""
        decls = self.declarations.values()
        _DeclTimSort(decls).sort()
        exporter = Exporter(stream)
        exporter.register_all(decls)
        exporter.export(names)

    @not_rpython
    def to_export_str(self, names=None):
        """Serialize this environment to a lean4export NDJSON string."""
        from StringIO import StringIO

        buf = StringIO()
        self.export(buf, names)
        return buf.getvalue()

    def type_check(self, declarations=None, printer=None):
        """
        Type check each declaration, yielding only the errors.
        """
        if declarations is None:
            declarations = self.declarations.values()
        measure = printer is not None
        for each in declarations:
            result = self.type_check_one(each, printer=printer, measure=measure)
            if result.error is not None:
                yield result.error

    def check_decl(self, decl):
        """
        Type-check a single declaration without the `CheckResult`
        bookkeeping `type_check_one` does — returns the `KernelError` (or
        ``None`` on success) directly. Convenience for tests and
        scripts that want a one-shot check; production paths should
        use `type_check_one`.
        """
        with self.checker(decl) as checker:
            return checker.check_declaration(decl)

    def type_check_one(self, decl, printer=None, measure=True):
        """
        Type check a single declaration, returning a `CheckResult`.
        """
        if printer is not None:
            printer.before(self, decl)
        allow_warm = (
            decl.index >= 0
            and decl.group < 0
            and decl.kind.allows_warm_cache()
            and not self.tracer.recording
            and self.max_memory == 0
        )
        result = self._run_type_check_one(
            decl, measure or printer is not None, allow_warm,
        )
        if printer is not None:
            printer.after(self, decl, result)
        return result

    def _run_type_check_one(self, decl, measure, allow_warm):
        if measure:
            gc_start = rgcstats.gc_time_seconds()
            bytes_start = rgcstats.bytes_allocated()
            peak_start = rgcstats.peak_memory()
            start = clock()
        else:
            gc_start = 0.0
            bytes_start = 0
            peak_start = 0
            start = 0.0

        checker = acquire(self, decl, allow_warm=allow_warm)
        error = None
        failed = True
        try:
            error = checker.check_declaration(decl)
            failed = error is not None
        except CheckError as err:
            if err.name is None:
                err.name = decl.name
            error = err
        except KernelError as err:
            error = InvalidDeclaration(
                decl.materialize(self.dag),
                err, self.declarations,
            )
        except Exception:
            if not we_are_translated():
                print_exc(None, stderr)
                stderr.write("\nwhile checking ")
                stderr.write(decl.name.str())
                stderr.write("\n\n")
                if os.environ.get("RPYLEAN_PDB"):
                    import pdb
                    pdb.post_mortem()
            raise
        finally:
            if measure:
                elapsed = clock() - start
                gc_elapsed = rgcstats.gc_time_seconds() - gc_start
                bytes_allocated = rgcstats.bytes_allocated() - bytes_start
            else:
                elapsed = 0.0
                gc_elapsed = 0.0
                bytes_allocated = 0
            recheck = checker.recheck_on_error
            checker.release(failed)
            if self.tracer.recording:
                self.tracer.reset_decl()
        if error is not None and recheck and error.allow_cold_recheck:
            # Re-check on a clean cold checker so error diagnostics keep exact
            # binder names and original Expr highlight spans.
            return self._run_type_check_one(decl, measure, False)
        if error is not None and error.flush_caches_on_error:
            # The decl blew the memory cap: clear persistent caches and
            # collect now so the next decl starts from a shrunken heap
            # instead of riding the high-water mark into swap.
            self._scalar_vm = None
            self._inductive_cache_first = None
            self._inductive_cache_specs = None
            rgc.collect()
        if measure:
            live_memory = rgcstats.live_memory()
            peak_growth = rgcstats.peak_memory() - peak_start
        else:
            live_memory = 0
            peak_growth = 0
        return CheckResult(
            elapsed, gc_elapsed, bytes_allocated, live_memory,
            peak_growth, error,
        )

    def all(self):
        """
        All declarations in the environment.
        """
        return _AllDeclarations(self.declarations)

    def only(self, names):
        """
        Yield declarations whose name is in the given collection.
        """
        if not names:
            return self.all()
        return _NamedDeclarations(self.declarations, names)

    def public(self):
        """
        All public declarations in the environment.
        """
        return self.all().public()

    def def_eq(self, expr1, expr2):
        """
        Definitional equality, with a pooled `KernelChecker`.

        Each call gets a fresh checker session, outside any declaration, so
        nothing accumulates across calls: for tests and REPL paths that
        need a single comparison. A declaration's check acquires one
        checker session and uses it throughout, so its memos are scoped to
        the declaration.
        """
        with self.checker() as checker:
            return checker.def_eq_expr(expr1, expr2)

    def infer(self, expr):
        """
        Type inference, with a pooled `KernelChecker`. See `def_eq`.
        """
        with self.checker() as checker:
            return checker.infer_expr(expr)

    def whnf(self, expr):
        """
        Weak head normal form, with a pooled `KernelChecker`. See
        `def_eq`.
        """
        with self.checker() as checker:
            return checker.whnf_expr(expr)

    def eval_scalar(self, expr):
        """
        Evaluate a closed expression to a `LitNat` or `Bool` constant, with a
        pooled `KernelChecker`, or return ``None``. See `def_eq`.
        """
        with self.checker() as checker:
            return checker.eval_scalar_expr(expr)


#: The empty environment.
Environment.EMPTY = Environment.having([])


class _Declarations(object):
    _attrs_ = []

    def __iter__(self):
        return self

    def public(self):
        return _PublicDeclarations(self)


class _AllDeclarations(_Declarations):
    _attrs_ = ['declarations', 'iter']

    def __init__(self, declarations):
        self.declarations = declarations
        self.iter = iter(self.declarations.itervalues())

    def next(self):
        return next(self.iter)


class _NamedDeclarations(_Declarations):
    _attrs_ = ['declarations', 'names', 'iter']

    def __init__(self, declarations, names):
        self.declarations = declarations
        self.names = names
        self.iter = iter(self.names)

    def next(self):
        name = next(self.iter)
        assert name in self.declarations, name.str()
        return self.declarations[name]


class _PublicDeclarations(_Declarations):
    _attrs_ = ['iter']

    def __init__(self, iterator):
        self.iter = iterator

    def next(self):
        for declaration in self.iter:
            if declaration.name.is_private:
                continue
            return declaration
        raise StopIteration
