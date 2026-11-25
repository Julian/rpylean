"""
An FFI to Real Lean.

The basic flow:

    with FFI.from_prefix(prefix) as ffi:
        env = ffi.import_modules(["Init"])
        ci = ffi.find_constant(env, "Nat")
        ...

`__enter__` initialises Lean's runtime, the Init/Lean modules, and the
search path (rooted at `prefix` so we are not coupled to `$PATH`'s `lean`).
It also resolves and caches the function pointers we use on hot paths
and runs `_layout_self_test`. The first successful `import_modules`
also runs `_deep_self_test`, which probes the loaded-env shapes
(ConstantInfo, forallE) we depend on in the walker.

# Lean-side data structures we construct or consume

- `Lean.Import` (built by `_build_import`): ctor tag 0 with 1 obj
  field (`module : Name`) and 8 trailing scalar bytes covering three
  Bool flags (`importAll`, `isExported`, `isMeta`) + padding.

- `Lean.OLeanLevel`, `Lean.IO.Error`: see the named constants at the
  top of this module.

- `Lean.SMap Name ConstantInfo` (consumed by `each_constant`): three
  fields source-level (stage₁ Bool, map₁ Std.HashMap, map₂ PHashMap),
  but Lean's compiler inlines the HashMap → DHashMap → Raw wrapper
  chain, so `ctor_get(smap, 0)` is the HashMap and that HashMap
  directly has `[size:Nat, buckets:Array AssocList]` as its two obj
  fields. After `importModules` everything we want is in map₁; map₂
  stays empty until local additions, which we don't make.

  `AssocList` is the standard `inductive | nil | cons key value tail`;
  see `Std/Data/DHashMap/Internal/AssocList/Basic.lean`.

The walker (`rpylean.ffi._runtime`) catalogues the rest of the
layouts we depend on, ctor by ctor.
"""
from __future__ import print_function
from os.path import join
import os
import sys

from rpython.rlib.rdynload import RTLD_LAZY, dlclose, dlopen, dlsym
from rpython.rlib.rfile import create_popen_file
from rpython.rtyper.lltypesystem import lltype, rffi

from rpylean.ffi import _lltypes as _lean
from rpylean.ffi import _runtime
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


if sys.platform == "win32":
    def library(name):
        return "lib%s.dll" % name
elif sys.platform == "darwin":
    def library(name):
        return "lib%s.dylib" % name
else:
    def library(name):
        return "lib%s.so" % name


class FFI(object):
    """
    Dynamic loader for Lean libraries and functions.
    """

    _attrs_ = [
        'prefix', 'Init_shared', 'leanshared', 'leanshared_1',
        '_close', '_deep_self_test_done',
        '_alloc_object', '_mk_string', '_name_mk_string',
        '_name_mk_numeral',
        '_array_empty', '_array_push',
        '_init_sp', '_import_modules',
        '_env_find', '_env_constants', '_options_empty',
        '_dec_ref_cold', '_cstr_to_nat',
        'lean_version', 'lean_githash',
    ]

    @staticmethod
    def from_prefix(prefix):
        """
        Talk to a Lean interpreter via FFI.
        """
        lib = join(prefix, "lib/lean")
        init_shared = dlopen(join(lib, library("Init_shared")), RTLD_LAZY)
        try:
            leanshared = dlopen(join(lib, library("leanshared")), RTLD_LAZY)
        except Exception:
            dlclose(init_shared)
            raise
        try:
            leanshared_1 = dlopen(join(lib, library("leanshared_1")), RTLD_LAZY)
        except Exception:
            dlclose(leanshared)
            dlclose(init_shared)
            raise
        return FFI(
            prefix=prefix,
            Init_shared=init_shared,
            leanshared=leanshared,
            leanshared_1=leanshared_1,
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

    def __enter__(self):
        """
        Initialise the Lean runtime, load Init+Lean, and set the search path.

        After this returns, `import_modules` is callable.
        """
        S = self.leanshared
        rffi.cast(_lean.initialize_runtime_module,
                  dlsym(S, "lean_initialize_runtime_module"))()
        self._dec_ref_cold = rffi.cast(_lean.dec_ref_cold,
                                       dlsym(S, "lean_dec_ref_cold"))
        self._cstr_to_nat = rffi.cast(_lean.cstr_to_nat,
                                      dlsym(S, "lean_cstr_to_nat"))

        # Module init: Init and Lean must be initialised before importModules.
        # Each `initialize_<M>(builtin, world)` returns Except IO.Error Unit.
        self._init_module("initialize_Init")
        self._init_module("initialize_Lean")

        rffi.cast(_lean.io_mark_end_initialization,
                  dlsym(S, "lean_io_mark_end_initialization"))()

        # Resolve and cache every function pointer we'll call repeatedly,
        # so per-call methods avoid re-dlsym'ing on hot paths like
        # `find_constant` and `each_constant`'s inner loop.
        self._alloc_object = rffi.cast(_lean.alloc_object,
                                       dlsym(S, "lean_alloc_object"))
        self._mk_string = rffi.cast(_lean.mk_string,
                                    dlsym(S, "lean_mk_string"))
        self._name_mk_string = rffi.cast(_lean.name_mk_string,
                                         dlsym(S, "lean_name_mk_string"))
        self._name_mk_numeral = rffi.cast(_lean.name_mk_string,
                                          dlsym(S, "lean_name_mk_numeral"))
        self._array_empty = rffi.cast(_lean.array_empty_fn,
                                      dlsym(S, "l_Array_empty"))
        self._array_push = rffi.cast(_lean.array_push,
                                     dlsym(S, "lean_array_push"))
        self._init_sp = rffi.cast(_lean.init_search_path,
                                  dlsym(S, "l_Lean_initSearchPath"))
        self._import_modules = rffi.cast(_lean.import_modules_fn,
                                         dlsym(S, "l_Lean_importModules"))
        self._env_find = rffi.cast(_lean.environment_find,
                                   dlsym(S, "l_Lean_Environment_find_x3f"))
        self._env_constants = rffi.cast(_lean.environment_constants,
                                        dlsym(S, "l_Lean_Environment_constants"))
        self._options_empty = rffi.cast(rffi.CArrayPtr(_lean.Object),
                                        dlsym(S, "l_Lean_Options_empty"))[0]

        # `l_Lean_versionString` and `l_Lean_githash` are static data
        # symbols holding `lean_object*` pointers to interned Strings.
        # dlsym returns the address of the slot; deref once to get the
        # String, then read its C string. They're initialised by
        # `initialize_Lean` which we've already called.
        self.lean_version = _lean.string_cstr(
            rffi.cast(rffi.CArrayPtr(_lean.Object),
                      dlsym(S, "l_Lean_versionString"))[0],
        )
        self.lean_githash = _lean.string_cstr(
            rffi.cast(rffi.CArrayPtr(_lean.Object),
                      dlsym(S, "l_Lean_githash"))[0],
        )

        if self.prefix is not None:
            self._init_search_path(self.prefix)
        self._layout_self_test()
        return self

    def __exit__(self, *args):
        _runtime.reset_walk_caches()
        if self._close:
            dlclose(self.Init_shared)
            dlclose(self.leanshared)
            dlclose(self.leanshared_1)

    # ---- helpers --------------------------------------------------------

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

    def _deep_self_test(self, env):
        """
        Confirm the layouts we depend on for *loaded environments*:
        ConstantInfo's `toConstantVal` field-0 indirection and the
        forallE Expr ctor's slot ordering.

        Runs once per `FFI` session, the first time `import_modules`
        returns a usable environment. Any module — Init at minimum —
        will have `Nat` and `Nat.succ`, so we use them as the canary.
        """
        opt = self.find_constant(env, "Nat")
        try:
            if _lean.obj_tag(opt) == 0:
                raise FFIError("deep self-test: Nat not found in imported env")
            ci = _lean.ctor_get(opt, 0)
            if _lean.ptr_tag(ci) != 5:
                raise FFIError("deep self-test: Nat ConstantInfo tag should be 5 "
                               "(inductInfo)")
            # ConstantInfo.inductInfo wraps an InductiveVal whose field 0 is
            # `toConstantVal`. ConstantVal's first field is `name`.
            cval = _lean.ctor_get(_lean.ctor_get(ci, 0), 0)
            nat_name = _lean.ctor_get(cval, 0)
            if _lean.is_scalar(nat_name) or _lean.ptr_tag(nat_name) != 1:
                raise FFIError("deep self-test: Nat ConstantVal.name should be "
                               "Name.str")
            if _lean.string_cstr(_lean.ctor_get(nat_name, 1)) != "Nat":
                raise FFIError("deep self-test: ConstantVal.name field 1 should "
                               "be the suffix string \"Nat\"")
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

    def _make_string(self, s):
        with rffi.scoped_str2charp(s) as buf:
            return self._mk_string(buf)

    def _init_module(self, sym_name):
        sym = dlsym(self.leanshared, sym_name)
        init = rffi.cast(_lean.initialize_module, sym)
        res = init(rffi.cast(rffi.UINT, 1), _lean.io_mk_world())
        ok = _lean.obj_tag(res) == 0
        self.release(res)
        if not ok:
            raise FFIError("Lean module init failed: %s" % sym_name)

    def _init_search_path(self, prefix):
        """
        Set Lean's `searchPathRef` so importModules can find olean files.

        We pass `prefix` directly rather than calling `findSysroot`, which
        would shell out via $PATH and pick up a different toolchain than
        the one we dlopen'd.
        """
        sysroot = self._make_string(prefix)
        res = self._init_sp(sysroot, _lean.io_mk_world())
        ok = _lean.obj_tag(res) == 0
        self.release(res)
        if not ok:
            raise FFIError("initSearchPath failed for prefix " + prefix)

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
                small = part._small_idx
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
        Lean.Environment via `Lean.importModules`. Returns the environment
        as an opaque `lean_object *`.

        Caller owns the returned reference. Pass it to `find_constant` to
        look up declarations.
        """
        # Any Expr/Level pointers cached from a previous env are now
        # invalid; their addresses may be reused by this fresh env.
        _runtime.reset_walk_caches()
        arr = self._array_empty()
        for m in modules:
            arr = self._array_push(arr, self._build_import(m))

        # `self._options_empty` is dlsym'd once in __enter__.
        result = self._import_modules(
            arr, self._options_empty,
            rffi.cast(rffi.UINT, TRUST_LEVEL_BELIEVER),
            self._array_empty(),
            rffi.cast(rffi.UCHAR, 0),  # leakEnv
            rffi.cast(rffi.UCHAR, 0),  # loadExts
            rffi.cast(rffi.UCHAR, OLEAN_LEVEL_PRIVATE),
            _lean.box(1),  # empty `NameMap ImportArtifacts`; the empty
                            # `Std.TreeMap` is a nullary ctor encoded as
                            # the boxed scalar `1`. Confirmed against
                            # Lean's compiled C output for importModules.
        )
        if _lean.obj_tag(result) != 0:
            err = _lean.ctor_get(result, 0)
            if not _lean.is_scalar(err) and _lean.ptr_tag(err) == IO_ERROR_USER:
                msg = (
                    "import failed: "
                    + _lean.string_cstr(_lean.ctor_get(err, 0))
                )
            else:
                msg = "import failed (IO.Error tag=%d)" % _lean.obj_tag(err)
            self.release(result)
            raise FFIError(msg)
        env = _lean.ctor_get(result, 0)
        self.inc(env)
        self.release(result)
        if not self._deep_self_test_done:
            try:
                self._deep_self_test(env)
            except Exception:
                self.release(env)
                raise
            self._deep_self_test_done = True
        return env

    def find_constant(self, env, dotted_name):
        """
        Look up a constant by name. Returns the `Option ConstantInfo` Lean
        object: tag 0 means `none`, tag 1 means `some`, with the
        ConstantInfo at field 0.

        `find?` consumes its env argument; this method `inc`s env so the
        caller can continue using it.
        """
        self.inc(env)
        return self._env_find(env, self._build_name(dotted_name),
                              rffi.cast(rffi.UCHAR, 0))

    def find_constant_named(self, env, name):
        """
        `find_constant` for an rpylean `Name`, built component-by-
        component so numeric parts survive the round trip.
        """
        self.inc(env)
        return self._env_find(env, self._build_lean_name(name),
                              rffi.cast(rffi.UCHAR, 0))

    def read_constant_named(self, env, name):
        """
        Look up ``name`` in ``env`` and walk it into a `Declaration`,
        returning ``None`` when absent. Releases the Lean `Option` box.
        """
        opt = self.find_constant_named(env, name)
        try:
            if _lean.obj_tag(opt) == 0:
                return None
            return _runtime.read_constant_info(_lean.ctor_get(opt, 0))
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
        Walk every imported (Name, ConstantInfo) pair, calling
        ``callback.on_constant(name_obj, ci_obj)`` per entry. A truthy
        return from the callback ends the walk early.

        Reads `Lean.Environment.constants : SMap Name ConstantInfo`
        directly. The SMap's `map1 : Std.HashMap` holds imported
        constants (everything we want after `importModules`); `map2 :
        PHashMap` is for locally-added constants and is empty post-import.
        """
        self.inc(env)
        smap = self._env_constants(env)
        try:
            # SMap: ctor_get(0) = map1 (Std.HashMap) — Lean inlines the
            # HashMap -> DHashMap -> Raw chain so this single ctor has both
            # `size` (field 0, ignored) and `buckets` (field 1) directly.
            hashmap = _lean.ctor_get(smap, 0)
            buckets = _lean.ctor_get(hashmap, 1)
            n = _lean.array_size(buckets)
            for i in range(n):
                cur = _lean.array_get(buckets, i)
                # AssocList: tag 0 = nil (scalar); tag 1 = cons(key, value, tail).
                while not _lean.is_scalar(cur) and _lean.ptr_tag(cur) == 1:
                    if callback.on_constant(_lean.ctor_get(cur, 0),
                                            _lean.ctor_get(cur, 1)):
                        return
                    cur = _lean.ctor_get(cur, 2)
        finally:
            self.release(smap)


class FFIError(Exception):
    """An error raised by the FFI when Lean returns a failure."""

    _attrs_ = ['msg']

    def __init__(self, msg):
        self.msg = msg

    def __str__(self):
        return self.msg
