"""
An FFI to Real Lean.

The basic flow:

    with FFI.from_prefix(prefix) as ffi:
        env = ffi.import_modules(["Init"])
        ci = ffi.find_constant(env, "Nat")
        ...

`__enter__` initialises Lean's runtime, the Init/Lean modules, the search
path (rooted at `prefix` so we are not coupled to `$PATH`'s `lean`),
initializer execution, and the task manager. It also resolves and caches
the function pointers we use on hot paths and runs `_layout_self_test`.
The first `import_modules` or non-`prelude` `elaborate_source` call also
runs `_deep_self_test`, which probes the loaded-env shapes
(ConstantInfo, forallE) we depend on in the walker.

# Lean-side data structures we construct or consume

- `Lean.Import` (built by `_build_import`): ctor tag 0 with 1 obj
  field (`module : Name`) and 8 trailing scalar bytes covering three
  Bool flags (`importAll`, `isExported`, `isMeta`) + padding.

- `Lean.OLeanLevel`, `Lean.IO.Error`: see the named constants at the
  top of this module.

- `Lean.Kernel.Environment` (returned by `import_modules` /
  `elaborate_source` via `lean_elab_environment_to_kernel_env`): field 0
  is `constants : ConstMap` (see `Lean/Environment.lean`).

- `Lean.ConstMap` (consumed by `each_constant` / `each_local_constant`):
  two object fields — `map₁ : ImportedConsts ConstantInfo` and
  `map₂ : PHashMap Name ConstantInfo` (see `Lean/ConstMap.lean`).

  - `ImportedConsts α` has `[cache? : Option LookupCache, tree : ImportedTree α]`.
    `ImportedTree α` is `mod(modIdx, ConstTrie)` | `merged(key, entry?, children)` |
    `lazy(key, entry?, Thunk (Array ImportedTree))` (forced via `lean_thunk_get_core`),
    and `ConstTrie α` is `leaf(key, val)` | `inner(key, children)` |
    `node(key, val, children)` (see `Lean/ConstTrie.lean`).
  - `PHashMap α β` is a 1-field structure unboxed directly to its root `Node`:
    `entries(Array Entry)` | `collision(keys, vals)` where `Entry` is
    `entry(key, val)` | `ref(node)` | `null` (scalar `2`)
    (see `Lean/Data/PersistentHashMap.lean`).

The walker (`rpylean.ffi._runtime`) catalogues the rest of the
layouts we depend on, ctor by ctor.
"""
from __future__ import print_function

from os.path import join
import os

from rpython.rlib.objectmodel import specialize
from rpython.rlib.rdynload import RTLD_LAZY, dlclose, dlopen, dlsym
from rpython.rlib.rfile import create_popen_file
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean._rlib.rdynload import shared_library_name
from rpylean._rlib.rposix import redirect_fd
from rpylean.ffi import _lltypes as _lean, _runtime
from rpylean.ffi._lltypes import FFIError
from rpylean.objects import NumName, StrName


def detect_prefix():
    """
    Find a Lean toolchain prefix without requiring `--prefix` on the
    command line. Tries, in order:

      1. The ``LEAN_PREFIX`` environment variable.
      2. The output of ``lean --print-prefix``, run via popen.

    Returns ``None`` if neither yields a non-empty string. Callers
    that need a usable prefix should report a friendly error in that
    case (a typical message: "no --prefix and no `lean` on PATH").

    Spelled as a top-level function so it's callable without
    instantiating ``FFI`` first; the CLI uses it before deciding
    whether to dlopen anything.
    """
    env = os.environ.get("LEAN_PREFIX")
    if env:
        return env
    try:
        # `2>/dev/null` so a missing `lean` doesn't spam stderr; we
        # rely on the empty-stdout case to detect failure.
        pipe = create_popen_file("lean --print-prefix 2>/dev/null", "r")
    except OSError:
        return None
    try:
        line = pipe.readline()
    finally:
        pipe.close()
    line = line.strip()
    if not line:
        return None
    return line


# Magic numbers used when calling into Lean's compiled APIs. Named here
# so the grep target is in one place and the rationale is captured.

#: Above this trust level, the kernel skips re-checking declarations.
#: We're going to re-check everything in rpylean, so we want Lean's
#: importer to load decls without its own kernel pass — saving time
#: at the cost of relying on rpylean for soundness, which is the
#: whole point.
TRUST_LEVEL_BELIEVER = 1024

#: `Lean.OLeanLevel.private` ctor tag — load every visibility (exported,
#: server, private). See `Lean.OLeanLevel` in Lean's source.
OLEAN_LEVEL_PRIVATE = 2

#: `IO.Error.userError` is constructor tag 18 (the last constructor of
#: `Lean.IO.Error`, after every OS-error variant). When `importModules`
#: returns `Except.error e` and `e` has this tag, field 0 is the
#: error-message `String`.
IO_ERROR_USER = 18

#: Shared libraries opened from ``<prefix>/lib/lean``, in dependency order.
_LEAN_LIBS = ["Init_shared", "leanshared", "leanshared_1"]


class FFI(object):
    """
    Dynamic loader for Lean libraries and functions.
    """

    _attrs_ = [
        'prefix', 'Init_shared', 'leanshared', 'leanshared_1',
        '_close', '_deep_self_test_done', '_tm_started', '_walk',
        '_alloc_object', '_mk_string_from_bytes', '_name_mk_string',
        '_name_mk_numeral',
        '_array_empty', '_empty_array', '_array_push',
        '_init_sp', '_enable_init', '_import_modules', '_run_frontend',
        '_to_kernel_env', '_env_find', '_options_empty',
        '_options_update_bool', '_thunk_get_core',
        '_dec_ref_cold', '_cstr_to_nat',
        '_finalize_tm',
        'lean_version', 'lean_githash',
    ]

    @staticmethod
    def from_prefix(prefix):
        """
        Talk to a Lean interpreter via FFI.
        """
        lib = join(prefix, "lib/lean")
        opened = []
        try:
            for name in _LEAN_LIBS:
                opened.append(
                    dlopen(join(lib, shared_library_name(name)), RTLD_LAZY),
                )
        except Exception:
            while opened:
                dlclose(opened.pop())
            raise
        return FFI(
            prefix=prefix,
            Init_shared=opened[0],
            leanshared=opened[1],
            leanshared_1=opened[2],
            close=True,
        )

    def __init__(self, Init_shared, leanshared_1, leanshared, prefix=None,
                 close=False):
        self.prefix = prefix
        self.Init_shared = Init_shared
        self.leanshared = leanshared
        self.leanshared_1 = leanshared_1
        self._close = close
        self._deep_self_test_done = False
        self._tm_started = False
        self._walk = _runtime._WalkState()

    def __enter__(self):
        """
        Initialise the Lean runtime, Std/Init/Lean libraries, search path,
        initializer execution, and task manager.

        Mirrors `lean_main` in `src/util/shell.cpp` so both `import_modules`
        and `elaborate_source` (`Lean.Elab.runFrontend`) are callable.
        """
        ok = False
        self._walk.reset()
        try:
            self._sym(_lean.initialize_lean, "lean_initialize")()
            self._dec_ref_cold = self._sym(_lean.dec_ref_cold, "lean_dec_ref_cold")
            self._cstr_to_nat = self._sym(_lean.cstr_to_nat, "lean_cstr_to_nat")

            # Resolve and cache every function pointer we'll call repeatedly,
            # so per-call methods avoid re-dlsym'ing on hot paths like
            # `find_constant` and `each_constant`'s inner loop.
            self._alloc_object = self._sym(_lean.alloc_object, "lean_alloc_object")
            self._mk_string_from_bytes = self._sym(
                _lean.mk_string_from_bytes, "lean_mk_string_from_bytes",
            )
            self._name_mk_string = self._sym(
                _lean.name_mk_string, "lean_name_mk_string",
            )
            self._name_mk_numeral = self._sym(
                _lean.name_mk_string, "lean_name_mk_numeral",
            )
            self._array_empty = self._sym(_lean.array_empty_fn, "l_Array_empty")
            self._empty_array = self._array_empty()
            self._sym(_lean.mark_persistent, "lean_mark_persistent")(
                self._empty_array,
            )
            self._array_push = self._sym(_lean.array_push, "lean_array_push")
            self._init_sp = self._sym(_lean.init_search_path, "l_Lean_initSearchPath")
            self._import_modules = self._sym(
                _lean.import_modules_fn, "l_Lean_importModules",
            )
            self._run_frontend = self._sym(
                _lean.run_frontend_fn, "l_Lean_Elab_runFrontend",
            )
            self._to_kernel_env = self._sym(
                _lean.to_kernel_env, "lean_elab_environment_to_kernel_env",
            )
            self._env_find = self._sym(_lean.environment_find, "lean_environment_find")
            self._options_empty = self._global_obj("l_Lean_Options_empty")
            self._options_update_bool = self._sym(
                _lean.options_update_bool, "lean_options_update_bool",
            )
            self._thunk_get_core = self._sym(
                _lean.thunk_get_core, "lean_thunk_get_core",
            )
            self._finalize_tm = self._sym(
                _lean.finalize_task_manager, "lean_finalize_task_manager",
            )

            # `l_Lean_versionString` and `l_Lean_githash` are static data
            # symbols holding `lean_object*` pointers to interned Strings.
            # dlsym returns the address of the slot; deref once to get the
            # String, then read its C string. They're initialised by
            # `lean_initialize` which we've already called.
            self.lean_version = _lean.string_cstr(
                self._global_obj("l_Lean_versionString"),
            )
            self.lean_githash = _lean.string_cstr(self._global_obj("l_Lean_githash"))

            # Search path & initializer execution must be set up while
            # `IO.initializing == true` (matching `src/util/shell.cpp`).
            if self.prefix is not None:
                self._init_search_path(self.prefix)
            self._enable_init = self._sym(
                _lean.enable_initializer_execution,
                "lean_enable_initializer_execution",
            )
            self._enable_initializer_execution()

            self._sym(
                _lean.io_mark_end_initialization,
                "lean_io_mark_end_initialization",
            )()
            self._sym(_lean.init_task_manager, "lean_init_task_manager")()
            self._tm_started = True
            self._layout_self_test()
            ok = True
            return self
        finally:
            if not ok:
                self.__exit__(None, None, None)

    def __exit__(self, *args):
        self._walk.reset()
        if self._tm_started:
            self._finalize_tm()
            self._tm_started = False
        if self._close:
            self._close = False
            dlclose(self.leanshared_1)
            dlclose(self.leanshared)
            dlclose(self.Init_shared)

    # ---- helpers --------------------------------------------------------

    @specialize.arg(1)
    def _sym(self, fn_type, name):
        """Resolve a Lean function symbol from ``leanshared``."""
        return rffi.cast(fn_type, dlsym(self.leanshared, name))

    def _global_obj(self, name):
        """Dereference a static ``lean_object *`` data slot in ``leanshared``."""
        return rffi.cast(
            rffi.CArrayPtr(_lean.Object), dlsym(self.leanshared, name),
        )[0]

    def _layout_self_test(self):
        """
        Probe runtime-object layouts that don't need a loaded env.

        Verifies, via `Name.mkStr Name.anonymous "rpylean"`:
        - ctor tag byte at header offset 7
        - object slots starting at header offset 8
        - string bytes starting at string-header offset 32

        Loaded-env shapes (ConstantInfo, forallE) are probed separately
        in `_deep_self_test` on the first `import_modules` call.
        """
        try:
            dlsym(self.leanshared, "lean_inductive_val_is_impredicative")
        except KeyError:
            raise FFIError(
                "Lean %s predates 4.38 (InductiveVal lacks isImpredicative); "
                "rpylean requires Lean >= 4.38" % self.lean_version,
            )
        probe = self._build_name("rpylean")
        try:
            if _lean.is_scalar(probe):
                raise FFIError("layout self-test: Name unexpectedly scalar")
            if _lean.ptr_tag(probe) != 1:
                raise FFIError("layout self-test: Name.str tag should be 1")
            parent = _lean.ctor_get(probe, 0)
            if not _lean.is_scalar(parent) or _lean.unbox(parent) != 0:
                raise FFIError(
                    "layout self-test: Name parent should be anonymous",
                )
            suffix = _lean.string_cstr(_lean.ctor_get(probe, 1))
            if suffix != "rpylean":
                raise FFIError(
                    "layout self-test: string roundtrip got " + suffix,
                )
        finally:
            self.release(probe)

    def _deep_self_test(self, env, require_nat=True):
        """
        Confirm the layouts we depend on for *loaded environments*:
        ConstantInfo's `toConstantVal` field-0 indirection and the
        forallE Expr ctor's slot ordering.

        Runs once per `FFI` session, on the first loaded environment
        that contains `Nat` (skipped for `prelude` files when
        `require_nat=False`). Returns True if the probe ran.
        """
        opt = self.find_constant(env, "Nat")
        try:
            if _lean.obj_tag(opt) == 0:
                if not require_nat:
                    return False
                raise FFIError("deep self-test: Nat not found in imported env")
            ci = _lean.ctor_get(opt, 0)
            if _lean.ptr_tag(ci) != 5:
                raise FFIError("deep self-test: Nat ConstantInfo tag should be 5 "
                               "(inductInfo)")
            # ConstantInfo.inductInfo wraps an InductiveVal whose field 0 is
            # `toConstantVal`. ConstantVal's first field is `name`.
            ind_val = _lean.ctor_get(ci, 0)
            cval = _lean.ctor_get(ind_val, 0)
            nat_name = _lean.ctor_get(cval, 0)
            if _lean.is_scalar(nat_name) or _lean.ptr_tag(nat_name) != 1:
                raise FFIError("deep self-test: Nat ConstantVal.name should be "
                               "Name.str")
            if _lean.string_cstr(_lean.ctor_get(nat_name, 1)) != "Nat":
                raise FFIError("deep self-test: ConstantVal.name field 1 should "
                               "be the suffix string \"Nat\"")
            if _lean.ctor_get_byte(ind_val, 6, 6) != 1:
                raise FFIError("deep self-test: Nat InductiveVal.hasLargeElim "
                               "scalar byte 6 should be 1")
        finally:
            self.release(opt)

        # `Nat.succ`'s type is `Nat → Nat`, i.e. a forallE Expr. Verify
        # the binder name is readable at slot 0 and the body is a Const
        # at slot 2 (Lean.Expr.forallE field order, modulo the cached
        # data scalar that doesn't move object slots).
        opt = self.find_constant(env, "Nat.succ")
        try:
            if _lean.obj_tag(opt) == 0:
                raise FFIError("deep self-test: Nat.succ not found")
            ci = _lean.ctor_get(opt, 0)
            cval = _lean.ctor_get(_lean.ctor_get(ci, 0), 0)
            type_expr = _lean.ctor_get(cval, 2)  # ConstantVal.type
            if _lean.is_scalar(type_expr) or _lean.ptr_tag(type_expr) != 7:
                raise FFIError("deep self-test: Nat.succ.type should be forallE "
                               "(tag 7)")
            # binder name (slot 0) is a Name; body (slot 2) is a Const with
            # name = `Nat`.
            binder_name = _lean.ctor_get(type_expr, 0)
            if _lean.is_scalar(binder_name) and _lean.unbox(binder_name) != 0:
                raise FFIError("deep self-test: forallE.binderName slot looks wrong")
            body = _lean.ctor_get(type_expr, 2)
            if _lean.is_scalar(body) or _lean.ptr_tag(body) != 4:
                raise FFIError("deep self-test: Nat.succ.type body should be a "
                               "Const (tag 4)")
        finally:
            self.release(opt)
        return True

    def _make_string(self, s):
        with rffi.scoped_str2charp(s) as buf:
            return self._mk_string_from_bytes(buf, rffi.cast(rffi.SIZE_T, len(s)))

    def _init_search_path(self, prefix):
        """
        Set Lean's `searchPathRef` so importModules / runFrontend can find
        olean files (merging `$LEAN_PATH` automatically).

        We pass `prefix` directly rather than calling `findSysroot`, which
        would shell out via $PATH and pick up a different toolchain than
        the one we dlopen'd.
        """
        sysroot = self._make_string(prefix)
        # Second arg is `sp : SearchPath := []` (List.nil = box(0)).
        res = self._init_sp(sysroot, _lean.box(0))
        ok = _lean.obj_tag(res) == 0
        self.release(res)
        if not ok:
            raise FFIError("initSearchPath failed for prefix " + prefix)

    def _enable_initializer_execution(self):
        # `Lean.enableInitializersExecution : BaseIO Unit` (Lean/ImportingFlag.lean)
        # always returns `Unit.unit` (`box(0)`).
        res = self._enable_init()
        self.release(res)

    def _raise_io_error(self, result, action):
        """Release a failed Lean `IO` result (`Except.error e`) and raise `FFIError`."""
        err = _lean.ctor_get(result, 0)
        if not _lean.is_scalar(err) and _lean.ptr_tag(err) == IO_ERROR_USER:
            msg = action + " failed: " + _lean.string_cstr(_lean.ctor_get(err, 0))
        else:
            msg = "%s failed (IO.Error tag=%d)" % (action, _lean.obj_tag(err))
        self.release(result)
        raise FFIError(msg)

    def _maybe_deep_self_test(self, kenv, require_nat=True):
        """Run `_deep_self_test` once per session, releasing `kenv` on failure."""
        if self._deep_self_test_done:
            return
        if not require_nat and _runtime.is_empty_imported_consts(
            kenv, self._thunk_get_core,
        ):
            return
        try:
            ran = self._deep_self_test(kenv, require_nat=require_nat)
        except Exception:
            self.release(kenv)
            raise
        if ran:
            self._deep_self_test_done = True

    def _unwrap_elab_env(self, result, elab_env, require_nat):
        """Own ``elab_env`` from ``result``, convert it to a
        `Kernel.Environment`, and run `_maybe_deep_self_test`."""
        self.inc(elab_env)
        self.release(result)
        kenv = self._to_kernel_env(elab_env)
        self._maybe_deep_self_test(kenv, require_nat=require_nat)
        return kenv

    def _build_skip_kernel_options(self):
        """Return a Lean `Options` with `debug.skipKernelTC := true`."""
        self.inc(self._options_empty)
        return self._options_update_bool(
            self._options_empty,
            self._build_name("debug.skipKernelTC"),
            rffi.cast(rffi.UCHAR, 1),
        )

    def _alloc_ctor(self, tag, num_objs, scalar_sz):
        """
        Allocate a fresh ctor object. m_rc=1; m_objs[] is uninitialised.
        """
        sz = _lean.OBJ_HDR_SIZE + 8 * num_objs + scalar_sz
        o = self._alloc_object(rffi.cast(rffi.SIZE_T, sz))
        rffi.cast(rffi.INTP, o)[0] = rffi.cast(rffi.INT, 1)
        b = rffi.cast(rffi.UCHARP, o)
        b[4] = rffi.cast(rffi.UCHAR, 0)
        b[5] = rffi.cast(rffi.UCHAR, 0)
        b[6] = rffi.cast(rffi.UCHAR, num_objs & 0xff)
        b[7] = rffi.cast(rffi.UCHAR, tag & 0xff)
        return o

    def _build_name(self, dotted):
        """Build a Lean.Name from a dotted string like 'Lean.Expr'."""
        n = _lean.box(0)  # Name.anonymous
        for piece in dotted.split("."):
            n = self._name_mk_string(n, self._make_string(piece))
        return n

    def _build_lean_name(self, name):
        """
        Build a Lean.Name mirroring an rpylean `Name`, preserving
        str/num component kinds — `_build_name`'s dotted-string split
        would turn a `Name.num` part like `_hyg.123` into a str part
        and miss on lookup.
        """
        parts = []
        cur = name
        while not cur.is_anonymous():
            parts.append(cur)
            cur = cur.parent
        n = _lean.box(0)  # Name.anonymous
        for i in range(len(parts) - 1, -1, -1):
            part = parts[i]
            if isinstance(part, StrName):
                n = self._name_mk_string(n, self._make_string(part.suffix))
            else:
                assert isinstance(part, NumName)
                small = part.small_idx()
                if small >= 0 and small < (1 << 62):
                    nat_obj = _lean.box(small)
                else:
                    with rffi.scoped_str2charp(part.idx_str()) as buf:
                        nat_obj = self._cstr_to_nat(buf)
                n = self._name_mk_numeral(n, nat_obj)
        return n

    def _build_import(self, module_name):
        """
        Build a `Lean.Import { module := <name>, isExported := true }`.

        The Import struct is ctor-tag 0 with 1 obj field (module) and 8
        scalar bytes (importAll, isExported, isMeta + padding).
        """
        imp = self._alloc_ctor(tag=0, num_objs=1, scalar_sz=8)
        _lean.ctor_set_obj(imp, 0, self._build_name(module_name))
        _lean.ctor_set_byte(imp, 1, 0, 0)  # importAll  = false
        _lean.ctor_set_byte(imp, 1, 1, 1)  # isExported = true
        _lean.ctor_set_byte(imp, 1, 2, 0)  # isMeta     = false
        for pad in range(3, 8):
            _lean.ctor_set_byte(imp, 1, pad, 0)
        return imp

    # ---- public API -----------------------------------------------------

    def import_modules(self, modules):
        """
        Load `modules` (list of dotted module names) into a fresh
        `Lean.Kernel.Environment` via `Lean.importModules`. Returns the
        kernel environment as an opaque `lean_object *`.

        Caller owns the returned reference. Pass it to `find_constant`,
        `each_constant`, or `each_local_constant`, and drop it with
        `release`.
        """
        # Any Expr/Level pointers cached from a previous env are now
        # invalid; their addresses may be reused by this fresh env.
        self._walk.reset()
        arr = self._array_empty()
        for m in modules:
            arr = self._array_push(arr, self._build_import(m))

        # `self._options_empty` is dlsym'd once in __enter__;
        # `self._empty_array` is persistent so borrowed/owned calls don't leak.
        result = self._import_modules(
            arr, self._options_empty,
            rffi.cast(rffi.UINT, TRUST_LEVEL_BELIEVER),
            self._empty_array,
            rffi.cast(rffi.UCHAR, 0),  # leakEnv
            rffi.cast(rffi.UCHAR, 0),  # loadExts
            rffi.cast(rffi.UCHAR, OLEAN_LEVEL_PRIVATE),
            _lean.box(1),  # empty `NameMap ImportArtifacts`; the empty
                            # `Std.TreeMap` is a nullary ctor encoded as
                            # the boxed scalar `1`. Confirmed against
                            # Lean's compiled C output for importModules.
        )
        if _lean.obj_tag(result) != 0:
            self._raise_io_error(result, "import")
        return self._unwrap_elab_env(
            result, _lean.ctor_get(result, 0), require_nat=True,
        )

    def elaborate_source(self, source, file_name="<stdin>",
                         module_name="_stdin", skip_kernel_tc=True):
        """
        Elaborate Lean source text in-process via `Lean.Elab.runFrontend`.

        Returns the resulting `Lean.Kernel.Environment` (`lean_object *`,
        caller owns the reference), or a NULL pointer (`not env`) if
        elaboration failed. Lean's diagnostics (errors, warnings, `#check`,
        etc.) are redirected to stderr so stdout stays clean for machine-
        readable outputs (`ffi export`, `ffi check --print=jsonl`). Raises
        `FFIError` on an IO-level failure.

        When `skip_kernel_tc` is True (the default), passes
        `debug.skipKernelTC := true` and `TRUST_LEVEL_BELIEVER` so Lean
        skips its own C++ kernel and rpylean is the sole type checker.
        """
        self._walk.reset()
        # `importModules (loadExts := true)` inside `runFrontend` resets the
        # initializer-execution flag via `withImporting`, so re-enable it
        # before each call to support elaborating multiple files in one session.
        self._enable_initializer_execution()
        if skip_kernel_tc:
            opts = self._build_skip_kernel_options()
            trust = TRUST_LEVEL_BELIEVER
        else:
            self.inc(self._options_empty)
            opts = self._options_empty
            trust = 0
        none_opt = _lean.box(0)  # Option.none
        # Redirect fd 1 -> fd 2 around `runFrontend` so Lean's `IO.print`
        # diagnostics (warnings, info, errors) go to stderr instead of
        # corrupting stdout streams like `ffi export` NDJSON or `--print=jsonl`.
        with redirect_fd(1, 2):
            result = self._run_frontend(
                self._make_string(source),
                opts,
                self._make_string(file_name),
                self._build_name(module_name),
                rffi.cast(rffi.UINT, trust),
                none_opt,                    # oleanFileName?
                none_opt,                    # ileanFileName?
                rffi.cast(rffi.UCHAR, 0),    # jsonOutput
                self._empty_array,           # errorOnKinds
                self._empty_array,           # plugins
                rffi.cast(rffi.UCHAR, 0),    # printStats
                none_opt,                    # setup?
                none_opt,                    # incrSaveFileName?
                none_opt,                    # incrLoadFileName?
                none_opt,                    # incrHeaderSaveFileName?
            )
        if _lean.obj_tag(result) != 0:
            self._raise_io_error(result, "elaboration")
        opt_env = _lean.ctor_get(result, 0)
        if _lean.obj_tag(opt_env) == 0:
            self.release(result)
            return lltype.nullptr(_lean.Object.TO)
        return self._unwrap_elab_env(
            result, _lean.ctor_get(opt_env, 0), require_nat=False,
        )

    def find_constant(self, env, dotted_name):
        """
        Look up a constant by name in a `Kernel.Environment`. Returns the
        `Option ConstantInfo` Lean object: tag 0 means `none`, tag 1 means
        `some`, with the ConstantInfo at field 0.

        `lean_environment_find` consumes its env argument; this method `inc`s
        env so the caller can continue using it.
        """
        self.inc(env)
        return self._env_find(env, self._build_name(dotted_name))

    def find_constant_named(self, env, name):
        """
        `find_constant` for an rpylean `Name`, built component-by-
        component so numeric parts survive the round trip.
        """
        self.inc(env)
        return self._env_find(env, self._build_lean_name(name))

    def read_name(self, o):
        """Convert a `Lean.Name` runtime object using this session's walk cache."""
        return self._walk.read_name(o)

    def read_constant_info(self, ci, dag):
        """Convert a `Lean.ConstantInfo` runtime object into a `Declaration`
        interned into ``dag``, using this session's walk cache."""
        return self._walk.read_constant_info(ci, dag)

    def read_constant_named(self, env, name, dag):
        """
        Look up ``name`` in ``env`` and walk it into a `Declaration`
        interned into ``dag``, returning ``None`` when absent. Releases
        the Lean `Option` box.
        """
        opt = self.find_constant_named(env, name)
        try:
            if _lean.obj_tag(opt) == 0:
                return None
            return self._walk.read_constant_info(_lean.ctor_get(opt, 0), dag)
        finally:
            self.release(opt)

    def inc(self, o):
        """Increment a strong reference to a Lean object (ST and MT safe).

        Mirrors `lean_inc_ref` in lean.h: skip scalars and persistent
        objects (`m_rc == 0`), bump ST objects (`m_rc > 0`) inline, and
        atomically decrement MT objects (`m_rc < 0`) via `_lean.inc_mt`.
        """
        if _lean.is_scalar(o):
            return
        p = rffi.cast(rffi.INTP, o)
        rc = rffi.cast(lltype.Signed, p[0])
        if rc > 0:
            p[0] = rffi.cast(rffi.INT, rc + 1)
        elif rc != 0:
            _lean.inc_mt(o)

    def release(self, o):
        """Drop one strong reference to a Lean object.

        Mirrors the inline `lean_dec_ref` from lean.h: skip scalars,
        decrement m_rc, hand off to `lean_dec_ref_cold` when rc == 1 or MT.
        """
        if _lean.is_scalar(o):
            return
        p = rffi.cast(rffi.INTP, o)
        rc = rffi.cast(lltype.Signed, p[0])
        if rc > 1:
            p[0] = rffi.cast(rffi.INT, rc - 1)
        elif rc != 0:
            # rc == 1 (ST) or rc < 0 (MT): let Lean's runtime handle it.
            self._dec_ref_cold(o)

    def each_constant(self, env, callback):
        """
        Walk every (Name, ConstantInfo) pair in `env` (`Kernel.Environment`) —
        imported constants (`map₁`) followed by locally declared constants
        (`map₂`) — calling ``callback.on_constant(name_obj, ci_obj)`` per
        entry. A truthy return from the callback ends the walk early; returns
        True iff stopped early.
        """
        return _runtime.walk_each_constant(env, self._thunk_get_core, callback)

    def each_local_constant(self, env, callback):
        """
        Walk only locally declared (Name, ConstantInfo) pairs (`map₂`) in
        `env` (`Kernel.Environment`), calling
        ``callback.on_constant(name_obj, ci_obj)`` per entry. A truthy return
        from the callback ends the walk early; returns True iff stopped early.
        """
        return _runtime.walk_each_local_constant(env, callback)


# Matches `checkComponentPortability` in `Lean/Elab/Import.lean`.
_FORBIDDEN_MODULE_CHARS = '<>"|?*!'
_FORBIDDEN_MODULE_NAMES = {
    "CON": True, "PRN": True, "AUX": True, "NUL": True,
    "COM1": True, "COM2": True, "COM3": True, "COM4": True, "COM5": True,
    "COM6": True, "COM7": True, "COM8": True, "COM9": True,
    "COM\xc2\xb9": True, "COM\xc2\xb2": True, "COM\xc2\xb3": True,
    "LPT1": True, "LPT2": True, "LPT3": True, "LPT4": True, "LPT5": True,
    "LPT6": True, "LPT7": True, "LPT8": True, "LPT9": True,
    "LPT\xc2\xb9": True, "LPT\xc2\xb2": True, "LPT\xc2\xb3": True,
}


def _is_portable_module_part(part):
    if part.upper() in _FORBIDDEN_MODULE_NAMES:
        return False
    for ch in part:
        if ch in _FORBIDDEN_MODULE_CHARS:
            return False
    return True


def module_name_from_path(path):
    """Derive a portable Lean module name for ``runFrontend`` from ``path``."""
    if path == "-":
        return "_stdin"
    slash = path.rfind("/")
    bslash = path.rfind("\\")
    sep = slash if slash > bslash else bslash
    base = path[sep + 1:] if sep >= 0 else path
    if base.endswith(".lean"):
        end = len(base) - 5
        assert end >= 0
        base = base[:end]
    parts = [p for p in base.split(".") if p]
    if not parts:
        return "_stdin"
    for p in parts:
        if not _is_portable_module_part(p):
            return "_stdin"
    return ".".join(parts)
