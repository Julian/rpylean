"""
FFI session orchestration, collector/resolver adapters, and transitive
export-closure loading for `rpylean ffi` subcommands.
"""

from time import time

from rpylean._rlib import rgcstats
from rpylean.display import Printer
from rpylean.environment import Environment, Resolver, using_resolver
from rpylean.exporter import (
    _CHAR_NAME,
    _CHAR_OF_NAT_NAME,
    _LIST_NAME,
    _NAT_NAME,
    _STRING_NAME,
    _STRING_OF_LIST_NAME,
    _enqueue_dep as _enqueue_name,
    collect_dag_deps,
)
from rpylean.ffi import FFI
from rpylean.objects import (
    DeclKindWalker,
    FlatDAG,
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
    keep_binder_names = Printer.needs_binder_names(run.print_mode)
    dag = env.ensure_dag()
    if keep_binder_names:
        dag.enable_binder_names()
    collector = _FFICollector(env, runner, dag, ffi=ffi_obj)
    missing = 0
    with using_resolver(_FFIResolver(
        ffi_obj, env_obj, env, loaded=dep_queue, dag=dag,
    )):
        aborted = False
        if run.filter_names is not None:
            # Fast path: look up each filtered name individually rather than
            # walking the ConstMap.
            for fname in run.filter_names:
                decl = ffi_obj.read_constant_named(env_obj, fname, dag)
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
        runner.finish()
    return missing


def _run_ffi_check_env(
    ffi_obj, env_obj, run, abort_at, local_only, check_deps, stderr,
):
    start = time()
    env, runner, tracer = run.start(abort_at)
    bytes_at_start = rgcstats.bytes_allocated()
    missing = 0
    try:
        try:
            missing = _check_ffi_env(
                ffi_obj, env_obj, env, runner, run,
                local_only=local_only,
                check_deps=check_deps,
                stderr=stderr,
            )
        except:
            runner.abort()
            raise
        finally:
            ffi_obj.release(env_obj)
            env.close()
    finally:
        run.summarize(runner, tracer, bytes_at_start)
    stderr.write("checked in %fs\n" % (time() - start,))
    return runner.failures + missing


def _ffi_check_modules(prefix, targets, run, check_deps, stderr):
    abort_at = run.max_fail if run.max_fail > 0 else 0
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        failed = _run_ffi_check_env(
            ffi_obj, env_obj, run, abort_at, False, check_deps, stderr,
        )
    return 1 if failed else 0


def _ffi_check_files(prefix, sources, run, check_deps, check_imports, stderr):
    failures = 0
    with FFI.from_prefix(prefix) as ffi_obj:
        for source, file_name, module_name in sources:
            abort_at = run.abort_at_for(failures)
            env_obj = ffi_obj.elaborate_source(
                source, file_name=file_name, module_name=module_name,
            )
            if not env_obj:
                failures += 1
                if 0 < run.max_fail <= failures:
                    break
                continue
            failures += _run_ffi_check_env(
                ffi_obj, env_obj, run, abort_at, not check_imports, check_deps, stderr,
            )
            if 0 < run.max_fail <= failures:
                break
    return 1 if failures else 0


def _ffi_repl_modules(prefix, targets):
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.import_modules(targets)
        env = Environment()
        try:
            try:
                ffi_obj.each_constant(env_obj, _FFILoader(ffi_obj, env))
            finally:
                ffi_obj.release(env_obj)
        except:
            env.close()
            raise
    return env


def _ffi_repl_file(
    prefix, source, file_name, module_name,
    run_repl, args, stdin, stdout, stderr,
):
    with FFI.from_prefix(prefix) as ffi_obj:
        env_obj = ffi_obj.elaborate_source(
            source, file_name=file_name, module_name=module_name,
        )
        if not env_obj:
            return 1
        env = Environment()
        try:
            ffi_obj.each_local_constant(env_obj, _FFILoader(ffi_obj, env))
            with using_resolver(_FFIResolver(ffi_obj, env_obj, env)):
                return run_repl(env, args, stdin, stdout, stderr)
        finally:
            ffi_obj.release(env_obj)
            env.close()


class _DeclDepEnqueuer(DeclKindWalker):
    _attrs_ = ['dag', 'queue', 'seen', 'lit_flags']

    def __init__(self, dag, queue, seen, lit_flags):
        self.dag = dag
        self.queue = queue
        self.seen = seen
        self.lit_flags = lit_flags

    def enqueue(self, decl):
        collect_dag_deps(self.dag, decl.type_id, self.queue, self.seen, self.lit_flags)
        decl.kind.accept(self)

    def visit_definition(self, kind):
        collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)
        if kind.all is not None:
            for n in kind.all:
                _enqueue_name(n, self.queue, self.seen)

    def visit_theorem(self, kind):
        if kind.value_id >= 0:
            collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)

    def visit_opaque(self, kind):
        if kind.value_id >= 0:
            collect_dag_deps(self.dag, kind.value_id, self.queue, self.seen, self.lit_flags)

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
            collect_dag_deps(self.dag, rule.rhs_id, self.queue, self.seen, self.lit_flags)


def _load_export_closure(ffi_obj, env_obj, exporter, root_names, dag):
    """Demand-load ``root_names`` and their transitive dependencies into
    ``exporter``.

    Returns extra prefix roots (e.g. `Nat`, `String.ofList`, `Char.ofNat`)
    that must be emitted ahead of ``root_names`` whenever `LitNat` / `LitStr`
    terms appear in the closure.
    """
    queue = []
    seen = name_dict()
    lit_flags = [False, False]  # [has_lit_nat, has_lit_str]
    enqueuer = _DeclDepEnqueuer(dag, queue, seen, lit_flags)
    for name in root_names:
        _enqueue_name(name, queue, seen)
    i = 0
    while i < len(queue):
        name = queue[i]
        i += 1
        decl = exporter.decls.get(name, None)
        if decl is None:
            decl = ffi_obj.read_constant_named(env_obj, name, dag)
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
        dag = FlatDAG.new_interning(1024)
        dag.enable_binder_names()
        exporter.set_dag(dag, owns=True)
        try:
            if filter_names is not None:
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, filter_names, dag,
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
                    dag.free()
                    exporter.set_dag(None, owns=False)
                    return False, None
                emit_names = extra_roots + filter_names
            elif is_module:
                collector = _ExportCollector(ffi_obj, exporter, dag)
                ffi_obj.each_constant(env_obj, collector)
            else:
                local = _ExportCollector(
                    ffi_obj, exporter, dag, collect_roots=True,
                )
                ffi_obj.each_local_constant(env_obj, local)
                extra_roots = _load_export_closure(
                    ffi_obj, env_obj, exporter, local.roots, dag,
                )
                emit_names = extra_roots + local.roots
        except:
            dag.free()
            exporter.set_dag(None, owns=False)
            raise
        finally:
            ffi_obj.release(env_obj)
    return True, emit_names


class _FFICollectorBase(object):
    """Common base for ``FFI.each_constant`` / ``each_local_constant`` callbacks."""

    _attrs_ = ['ffi', 'dag']

    def __init__(self, ffi=None, dag=None):
        self.ffi = ffi
        self.dag = dag

    def on_constant(self, name_obj, ci_obj):
        assert self.ffi is not None and self.dag is not None
        return self.handle(self.ffi.read_constant_info(ci_obj, self.dag))

    def handle(self, decl):
        raise NotImplementedError


class _ExportCollector(_FFICollectorBase):
    """Register walked constants with the Exporter, optionally collecting
    non-internal, non-unsafe root names."""

    _attrs_ = ['exporter', 'roots']

    def __init__(self, ffi, exporter, dag, collect_roots=False):
        _FFICollectorBase.__init__(self, ffi=ffi, dag=dag)
        self.exporter = exporter
        self.roots = [] if collect_roots else None

    def handle(self, decl):
        self.exporter.register(decl)
        if (self.roots is not None
                and not decl.name.is_internal
                and not decl.is_unsafe()):
            self.roots.append(decl.name)
        return False


class _FFILoader(_FFICollectorBase):
    """Register every walked constant into an environment (for ``ffi repl``)."""

    _attrs_ = ['env']

    def __init__(self, ffi, env):
        dag = env.ensure_dag()
        dag.enable_binder_names()
        _FFICollectorBase.__init__(self, ffi=ffi, dag=dag)
        self.env = env

    def handle(self, decl):
        self.env.register_declaration(decl, ordered=False)
        return False


class _FFICollector(_FFICollectorBase):
    """Register -> stream-check, one declaration at a time, deduplicated."""

    _attrs_ = ['env', 'runner', 'checked', 'skipped']

    def __init__(self, env, runner, dag=None, ffi=None):
        _FFICollectorBase.__init__(self, ffi=ffi, dag=dag)
        self.env = env
        self.runner = runner
        self.checked = name_dict()
        self.skipped = name_dict()

    def on_constant(self, name_obj, ci_obj):
        assert self.ffi is not None and self.dag is not None
        name = self.ffi.read_name(name_obj)
        if name in self.checked:
            return False
        existing = self.env.declarations.get(name, None)
        if existing is not None:
            return self._finish_decl(existing)
        return self.handle(self.ffi.read_constant_info(ci_obj, self.dag))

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

    _attrs_ = ['ffi', 'env_obj', 'env', 'loaded', 'dag']

    def __init__(self, ffi, env_obj, env, loaded=None, dag=None):
        self.ffi = ffi
        self.env_obj = env_obj
        self.env = env
        self.loaded = loaded
        if dag is None:
            dag = env.ensure_dag()
        self.dag = dag

    def resolve(self, name):
        decl = self.ffi.read_constant_named(self.env_obj, name, self.dag)
        if decl is not None:
            self.env.register_declaration(decl, ordered=False)
            if self.loaded is not None:
                self.loaded.append(decl)
