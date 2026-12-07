"""
FFI session orchestration, collector/resolver adapters, and transitive
export-closure loading for `rpylean ffi` subcommands.
"""

from time import time

from rpylean._rlib import rgcstats
from rpylean.environment import Environment, Resolver, using_resolver
from rpylean.ffi import FFI, read_constant_info, read_name
from rpylean.objects import (
    DeclKindWalker,
    ExprWalker,
    Name,
    expr_id_dict,
    name_dict,
)


def _check_ffi_env(
    ffi_obj, env_obj, env, runner, run, local_only, check_deps, stderr,
):
    """Type-check declarations from an FFI ``Lean.Kernel.Environment``.

    Returns the number of explicitly requested ``--filter`` names that were
    not found in ``env_obj``.
    """
    # When walking all constants with no filter, every constant is already
    # visited — collecting a duplicate `dep_queue` is unnecessary.
    need_dep_queue = check_deps and (
        local_only
        or run.filter_names is not None
        or run.filter_match is not None
    )
    dep_queue = [] if need_dep_queue else None
    collector = _FFICollector(env, runner)
    missing = 0
    with using_resolver(_FFIResolver(ffi_obj, env_obj, env, loaded=dep_queue)):
        aborted = False
        if run.filter_names is not None:
            # Fast path: look up each filtered name individually rather than
            # walking the ConstMap.
            for fname in run.filter_names:
                decl = ffi_obj.read_constant_named(env_obj, fname)
                if decl is None:
                    stderr.write("%s: not found\n" % fname.str())
                    missing += 1
                    continue
                if collector.handle(decl):
                    aborted = True
                    break
        elif local_only:
            aborted = ffi_obj.each_local_constant(env_obj, collector)
        else:
            aborted = ffi_obj.each_constant(env_obj, collector)

        if need_dep_queue and not aborted and dep_queue is not None:
            # Check every imported/referenced declaration that was demand-loaded
            # while checking the roots, bypassing root-level filters.
            runner.clear_filters()
            i = 0
            while i < len(dep_queue):
                dep = dep_queue[i]
                i += 1
                if collector.handle(dep):
                    break
    return missing


def _ffi_check_modules(prefix, targets, run, check_deps, stderr):
    start = time()
    abort_at = run.max_fail if run.max_fail > 0 else 0
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        env, runner, tracer = run.start(abort_at)
        bytes_at_start = rgcstats.bytes_allocated()
        missing = 0
        try:
            try:
                missing = _check_ffi_env(
                    ffi_obj, env_obj, env, runner, run,
                    local_only=False,
                    check_deps=check_deps,
                    stderr=stderr,
                )
            finally:
                ffi_obj.release(env_obj)
        finally:
            run.summarize(runner, tracer, bytes_at_start)
    stderr.write("checked in %fs\n" % (time() - start,))
    return 1 if (runner.failures or missing) else 0


def _ffi_check_files(prefix, sources, run, check_deps, check_imports, stderr):
    failures = 0
    with FFI.from_prefix(prefix) as ffi_obj:
        for source, file_name, module_name in sources:
            start = time()
            if run.max_fail > 0:
                abort_at = run.max_fail - failures
                if abort_at < 1:
                    abort_at = 1
            else:
                abort_at = 0
            env_obj = ffi_obj.elaborate_source(
                source, file_name=file_name, module_name=module_name,
            )
            if not env_obj:
                failures += 1
                if 0 < run.max_fail <= failures:
                    break
                continue
            env, runner, tracer = run.start(abort_at)
            bytes_at_start = rgcstats.bytes_allocated()
            missing = 0
            try:
                try:
                    missing = _check_ffi_env(
                        ffi_obj, env_obj, env, runner, run,
                        local_only=not check_imports,
                        check_deps=check_deps,
                        stderr=stderr,
                    )
                finally:
                    ffi_obj.release(env_obj)
            finally:
                run.summarize(runner, tracer, bytes_at_start)
            stderr.write("checked in %fs\n" % (time() - start,))
            failures += runner.failures + missing
            if 0 < run.max_fail <= failures:
                break
    return 1 if failures else 0


def _ffi_repl_modules(prefix, targets):
    env = Environment()
    collector = _FFILoader(env)
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        try:
            ffi_obj.each_constant(env_obj, collector)
        finally:
            ffi_obj.release(env_obj)
    return env


_NAT_NAME = Name.simple("Nat")
_STRING_NAME = Name.simple("String")
_STRING_OF_LIST_NAME = _STRING_NAME.child("ofList")
_LIST_NAME = Name.simple("List")
_CHAR_NAME = Name.simple("Char")
_CHAR_OF_NAT_NAME = _CHAR_NAME.child("ofNat")


def _enqueue_name(name, queue, seen):
    if name not in seen:
        seen[name] = True
        queue.append(name)


class _ExportExprDepCollector(ExprWalker):
    _attrs_ = ['queue', 'seen', 'lit_flags', 'stack']

    def __init__(self, queue, seen, lit_flags):
        self.queue = queue
        self.seen = seen
        self.lit_flags = lit_flags
        self.stack = []

    def collect(self, expr):
        visited = expr_id_dict()
        stack = self.stack
        stack.append(expr)
        while stack:
            cur = stack.pop()
            if cur in visited:
                continue
            visited[cur] = True
            cur.accept(self)

    def visit_const(self, expr):
        _enqueue_name(expr.name, self.queue, self.seen)

    def visit_app(self, expr):
        self.stack.append(expr.arg)
        self.stack.append(expr.fn)

    def visit_fun(self, expr):
        self.stack.append(expr.body)
        self.stack.append(expr.type)

    def visit_let(self, expr):
        self.stack.append(expr.body)
        self.stack.append(expr.value)
        self.stack.append(expr.type)

    def visit_proj(self, expr):
        _enqueue_name(expr.struct_name, self.queue, self.seen)
        self.stack.append(expr.struct_expr)

    def visit_lit_nat(self, expr):
        self.lit_flags[0] = True
        _enqueue_name(_NAT_NAME, self.queue, self.seen)

    def visit_lit_str(self, expr):
        self.lit_flags[1] = True
        _enqueue_name(_STRING_NAME, self.queue, self.seen)
        _enqueue_name(_STRING_OF_LIST_NAME, self.queue, self.seen)
        _enqueue_name(_LIST_NAME, self.queue, self.seen)
        _enqueue_name(_CHAR_NAME, self.queue, self.seen)
        _enqueue_name(_CHAR_OF_NAT_NAME, self.queue, self.seen)


class _DeclDepEnqueuer(DeclKindWalker):
    _attrs_ = ['queue', 'seen', 'expr_collector']

    def __init__(self, queue, seen, lit_flags):
        self.queue = queue
        self.seen = seen
        self.expr_collector = _ExportExprDepCollector(queue, seen, lit_flags)

    def enqueue(self, decl):
        self.expr_collector.collect(decl.type)
        decl.kind.accept(self)

    def visit_definition(self, kind):
        self.expr_collector.collect(kind.value)
        if kind.all is not None:
            for n in kind.all:
                _enqueue_name(n, self.queue, self.seen)

    def visit_theorem(self, kind):
        if kind.value is not None:
            self.expr_collector.collect(kind.value)

    def visit_opaque(self, kind):
        if kind.value is not None:
            self.expr_collector.collect(kind.value)

    def visit_inductive(self, kind):
        for n in kind.all:
            _enqueue_name(n, self.queue, self.seen)
            _enqueue_name(n.child("rec"), self.queue, self.seen)
        if kind.num_nested > 0 and kind.all:
            first_ind = kind.all[0]
            for k in range(1, kind.num_nested + 1):
                _enqueue_name(first_ind.child("rec_%d" % k), self.queue, self.seen)
        for cname in kind.ctor_names:
            _enqueue_name(cname, self.queue, self.seen)

    def visit_constructor(self, kind):
        if kind.induct is not None:
            _enqueue_name(kind.induct, self.queue, self.seen)

    def visit_recursor(self, kind):
        for n in kind.all:
            _enqueue_name(n, self.queue, self.seen)
        for rule in kind.rules:
            _enqueue_name(rule.ctor_name, self.queue, self.seen)
            self.expr_collector.collect(rule.rhs)


def _load_export_closure(ffi_obj, env_obj, exporter, root_names):
    """Demand-load ``root_names`` and their transitive dependencies into
    ``exporter``.

    Returns extra prefix roots (e.g. `Nat`, `String.ofList`, `Char.ofNat`)
    that must be emitted ahead of ``root_names`` whenever `LitNat` / `LitStr`
    terms appear in the closure.
    """
    queue = []
    seen = name_dict()
    lit_flags = [False, False]  # [has_lit_nat, has_lit_str]
    enqueuer = _DeclDepEnqueuer(queue, seen, lit_flags)
    for name in root_names:
        _enqueue_name(name, queue, seen)
    i = 0
    while i < len(queue):
        name = queue[i]
        i += 1
        decl = exporter.decls.get(name, None)
        if decl is None:
            decl = ffi_obj.read_constant_named(env_obj, name)
            if decl is None:
                continue
            exporter.register(decl)
        enqueuer.enqueue(decl)
    extra_roots = []
    if lit_flags[0] and _NAT_NAME in exporter.decls:
        extra_roots.append(_NAT_NAME)
    if lit_flags[1]:
        for name in [
            _STRING_NAME, _LIST_NAME, _CHAR_NAME,
            _CHAR_OF_NAT_NAME, _STRING_OF_LIST_NAME,
        ]:
            if name in exporter.decls:
                extra_roots.append(name)
    return extra_roots


def _ffi_export_load(
    prefix, is_module, targets, source, file_name, module_name,
    filter_names, exporter, stderr,
):
    """Populate ``exporter`` from an FFI session; returns ``(ok, emit_names)``."""
    emit_names = filter_names
    with FFI.from_prefix(prefix) as ffi_obj:
        exporter.set_lean_meta(ffi_obj.lean_version, ffi_obj.lean_githash)
        if is_module:
            env_obj = ffi_obj.import_modules(targets)
        else:
            env_obj = ffi_obj.elaborate_source(
                source, file_name=file_name, module_name=module_name,
            )
            if not env_obj:
                return False, None
        try:
            if filter_names is not None:
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, filter_names,
                )
                missing = False
                for fname in filter_names:
                    if fname not in exporter.decls:
                        stderr.write(
                            "%s does not exist in the environment.\n"
                            % fname.str()
                        )
                        missing = True
                if missing:
                    return False, None
                emit_names = extra_roots + filter_names
            elif is_module:
                collector = _ExportCollector(exporter)
                ffi_obj.each_constant(env_obj, collector)
            else:
                local = _LocalExportCollector(exporter)
                ffi_obj.each_local_constant(env_obj, local)
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, local.roots,
                )
                emit_names = extra_roots + local.roots
        finally:
            ffi_obj.release(env_obj)
    return True, emit_names


class _FFICollectorBase(object):
    """Common base for ``FFI.each_constant`` / ``each_local_constant`` callbacks."""

    _attrs_ = []

    def on_constant(self, name_obj, ci_obj):
        return self.handle(read_constant_info(ci_obj))

    def handle(self, decl):
        raise NotImplementedError


class _ExportCollector(_FFICollectorBase):
    """Register every walked constant with the Exporter."""

    _attrs_ = ['exporter']

    def __init__(self, exporter):
        self.exporter = exporter

    def handle(self, decl):
        self.exporter.register(decl)
        return False


class _LocalExportCollector(_FFICollectorBase):
    """Register local constants with the Exporter and collect non-internal roots."""

    _attrs_ = ['exporter', 'roots']

    def __init__(self, exporter):
        self.exporter = exporter
        self.roots = []

    def handle(self, decl):
        self.exporter.register(decl)
        if not decl.name.is_internal and not decl.is_unsafe():
            self.roots.append(decl.name)
        return False


class _FFILoader(_FFICollectorBase):
    """Register every walked constant into an environment (for ``ffi repl``)."""

    _attrs_ = ['env']

    def __init__(self, env):
        self.env = env

    def handle(self, decl):
        self.env.register_declaration(decl, ordered=False)
        return False


class _FFICollector(_FFICollectorBase):
    """Register -> stream-check, one declaration at a time, deduplicated."""

    _attrs_ = ['env', 'runner', 'checked', 'skipped']

    def __init__(self, env, runner):
        self.env = env
        self.runner = runner
        self.checked = name_dict()
        self.skipped = name_dict()

    def on_constant(self, name_obj, ci_obj):
        name = read_name(name_obj)
        if name in self.checked:
            return False
        existing = self.env.declarations.get(name, None)
        if existing is not None:
            return self._finish_decl(existing)
        return self.handle(read_constant_info(ci_obj))

    def handle(self, decl):
        name = decl.name
        if name in self.checked:
            return False
        if self.runner.should_skip(decl):
            self.skipped[name] = True
            return self.runner.on_declaration(decl)
        declarations = self.env.declarations
        if name in declarations:
            decl = declarations[name]
        else:
            self.env.register_declaration(decl, ordered=False)
        return self._finish_decl(decl)

    def _finish_decl(self, decl):
        if self.runner.should_skip(decl):
            self.skipped[decl.name] = True
            return self.runner.on_declaration(decl)
        if decl.name in self.skipped:
            # Avoid double-counting `n_seen` when a previously-skipped local
            # decl is later checked as a transitive dependency.
            self.runner.uncount_skipped()
        self.checked[decl.name] = True
        return self.runner.on_declaration(decl)


class _FFIResolver(Resolver):
    """Demand-load missing declarations from the Lean environment."""

    _attrs_ = ['ffi', 'env_obj', 'env', 'loaded']

    def __init__(self, ffi, env_obj, env, loaded=None):
        self.ffi = ffi
        self.env_obj = env_obj
        self.env = env
        self.loaded = loaded

    def resolve(self, name):
        decl = self.ffi.read_constant_named(self.env_obj, name)
        if decl is not None:
            self.env.register_declaration(decl, ordered=False)
            if self.loaded is not None:
                self.loaded.append(decl)
