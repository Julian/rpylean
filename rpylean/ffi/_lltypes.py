"""
Low-level types for FFI with Lean.

Mirrors the static-inline primitives from `lean.h` so we can read and
construct Lean runtime objects directly from RPython, without needing a
shim library.

# Object header

    typedef struct {
        int      m_rc;          // bytes 0-3
        unsigned m_cs_sz : 16;  // bytes 4-5
        unsigned m_other : 8;   // byte  6
        unsigned m_tag   : 8;   // byte  7
    } lean_object;

A constructor object follows the header with `lean_object * m_objs[]`
(`m_other` is the count), then trailing scalar bytes. `ctor_get(o, i)`
reads slot `i` at header+8+8*i; `ctor_set_byte(o, num_objs, k, v)`
writes one scalar byte at header+8+8*num_objs+k.

A string object has header + `m_size:size_t` + `m_capacity:size_t` +
`m_length:size_t` + UTF-8 bytes; `string_cstr` reads at offset 32.

An array object has header + `m_size:size_t` + `m_capacity:size_t` +
`m_data[]:lean_object*`; `array_size` reads offset 8 and `array_get`
reads each pointer starting at offset 24.

Scalar (small-immediate) values are pointer-encoded with bit 0 set:
`box(n) = (n << 1) | 1`, `unbox(o) = (uintptr_t)o >> 1`, and
`is_scalar(o) = ((uintptr_t)o & 1) == 1`.

# ABI

Every Lean function consumes its `lean_object *` arguments unless they
are marked `@&` in the signature. Callers that want to keep using the
borrowed reference must `inc()` it before each consume-call; conversely
`FFI.release(o)` drops one ref (mirroring inline `lean_dec_ref`).

# Where to look when this drifts

Each layout constant here is verified at startup by `FFI`:
`_layout_self_test` exercises the synthetic shapes (Name, ctor header,
string body), and `_deep_self_test` covers the loaded-env shapes
(ConstantInfo's `toConstantVal` indirection, forallE's slot order).
`rpylean.ffi._runtime`'s module docstring catalogues every ctor we
walk and points at its Lean source.
"""
from __future__ import print_function

from rpython.rlib.rarithmetic import intmask, r_uint
from rpython.rtyper.lltypesystem.lltype import FuncType, Ptr, Struct, Void
from rpython.rtyper.lltypesystem import rffi, lltype
from rpython.translator.tool.cbuild import ExternalCompilationInfo


class FFIError(Exception):
    """An error raised by the FFI when Lean returns a failure or unexpected layout."""

    _attrs_ = ['msg']

    def __init__(self, msg):
        self.msg = msg

    def __str__(self):
        return self.msg


Object = Ptr(Struct('lean_object'))

initialize_lean = Ptr(FuncType([], Void))
enable_initializer_execution = Ptr(FuncType([], Object))
io_mark_end_initialization = Ptr(FuncType([], Void))
init_task_manager = Ptr(FuncType([], Void))
finalize_task_manager = Ptr(FuncType([], Void))
mk_string_from_bytes = Ptr(FuncType([rffi.CCHARP, rffi.SIZE_T], Object))
mark_persistent = Ptr(FuncType([Object], Void))

# Allocator and helpers we resolve inside libleanshared.
alloc_object = Ptr(FuncType([rffi.SIZE_T], Object))
name_mk_string = Ptr(FuncType([Object, Object], Object))
array_empty_fn = Ptr(FuncType([], Object))
array_push = Ptr(FuncType([Object, Object], Object))
init_search_path = Ptr(FuncType([Object, Object], Object))
options_update_bool = Ptr(FuncType([Object, Object, rffi.UCHAR], Object))
thunk_get_core = Ptr(FuncType([Object], Object))
# `@[export lean_elab_environment_to_kernel_env]`: `Environment → Kernel.Environment`
to_kernel_env = Ptr(FuncType([Object], Object))
# `@[export lean_environment_find]`: `Kernel.Environment → Name → Option ConstantInfo`
environment_find = Ptr(FuncType([Object, Object], Object))
import_modules_fn = Ptr(FuncType(
    # imports, opts, trustLevel, plugins, leakEnv, loadExts, level, arts
    [Object, Object, rffi.UINT, Object, rffi.UCHAR, rffi.UCHAR, rffi.UCHAR, Object],
    Object,
))
run_frontend_fn = Ptr(FuncType(
    # input, opts, fileName, mainModuleName, trustLevel, oleanFileName?,
    # ileanFileName?, jsonOutput, errorOnKinds, plugins, printStats,
    # setup?, incrSaveFileName?, incrLoadFileName?, incrHeaderSaveFileName?
    [
        Object, Object, Object, Object, rffi.UINT,
        Object, Object, rffi.UCHAR, Object, Object, rffi.UCHAR,
        Object, Object, Object, Object,
    ],
    Object,
))


# -- inlined helpers from lean.h --

OBJ_HDR_SIZE = 8
STRING_HDR_SIZE = 8 + 8 + 8 + 8  # header + size + capacity + length
ARRAY_HDR_SIZE = 8 + 8 + 8       # header + m_size + m_capacity


def box(n):
    return rffi.cast(Object, (r_uint(n) << 1) | r_uint(1))


def io_mk_world():
    return box(0)


def is_scalar(o):
    return (rffi.cast(lltype.Unsigned, o) & 1) == 1


def unbox(o):
    return rffi.cast(lltype.Unsigned, o) >> 1


def ptr_tag(o):
    """The constructor tag of a heap object (byte 7 of the header)."""
    return rffi.cast(lltype.Signed, rffi.cast(rffi.UCHARP, o)[7])


def obj_tag(o):
    """Tag-or-scalar: like `lean_obj_tag` from lean.h."""
    if is_scalar(o):
        return rffi.cast(lltype.Signed, unbox(o))
    return ptr_tag(o)


def ctor_get(o, i):
    """Borrow the i-th object pointer in a constructor's m_objs array."""
    base = rffi.cast(rffi.CArrayPtr(Object),
                     rffi.ptradd(rffi.cast(rffi.CCHARP, o), OBJ_HDR_SIZE))
    return base[i]


def ctor_set_obj(o, i, v):
    """Store v into the i-th object slot. Transfers ownership of v."""
    base = rffi.cast(rffi.CArrayPtr(Object),
                     rffi.ptradd(rffi.cast(rffi.CCHARP, o), OBJ_HDR_SIZE))
    base[i] = v


def ctor_get_byte(o, num_objs, byte_offset):
    """Read one scalar byte from a ctor's trailing scalar area.

    `byte_offset` is relative to the start of the scalar area, which sits
    immediately after the 8 * num_objs object-pointer bytes. For `Expr`
    ctors, the first 8 scalar bytes hold Lean's cached `data` hash so
    user-level scalar fields (`binderInfo`, `nondep`) start at offset 8.
    """
    return rffi.cast(
        lltype.Signed,
        rffi.cast(
            rffi.UCHARP,
            rffi.ptradd(
                rffi.cast(rffi.CCHARP, o),
                OBJ_HDR_SIZE + 8 * num_objs,
            ),
        )[byte_offset],
    )


def ctor_get_uint32(o, num_objs, byte_offset):
    """Read a 4-byte little-endian uint32 from a ctor's scalar area."""
    p = rffi.cast(
        rffi.UINTP,
        rffi.ptradd(
            rffi.cast(rffi.CCHARP, o),
            OBJ_HDR_SIZE + 8 * num_objs + byte_offset,
        ),
    )
    return intmask(p[0])


def ctor_set_byte(o, num_objs, byte_offset, value):
    """Store one scalar byte in the trailing scalar area of a ctor."""
    p = rffi.cast(rffi.UCHARP,
                  rffi.ptradd(rffi.cast(rffi.CCHARP, o),
                              OBJ_HDR_SIZE + 8 * num_objs))
    p[byte_offset] = rffi.cast(rffi.UCHAR, value)


def array_size(o):
    """The number of elements in a `lean_array_object`."""
    p = rffi.cast(rffi.CArrayPtr(rffi.SIZE_T),
                  rffi.ptradd(rffi.cast(rffi.CCHARP, o), OBJ_HDR_SIZE))
    return rffi.cast(lltype.Signed, p[0])


def array_get(o, i):
    """The i-th element of a `lean_array_object`'s `m_data[]`."""
    base = rffi.cast(rffi.CArrayPtr(Object),
                     rffi.ptradd(rffi.cast(rffi.CCHARP, o), ARRAY_HDR_SIZE))
    return base[i]


def string_cstr(o):
    """Read a Lean string's UTF-8 bytes as a Python str (NUL-safe)."""
    n = array_size(o)
    if n <= 1:
        return ""
    return rffi.charpsize2str(
        rffi.cast(
            rffi.CCHARP,
            rffi.ptradd(rffi.cast(rffi.CCHARP, o), STRING_HDR_SIZE),
        ),
        n - 1,
    )


# Small C helpers for operations requiring C11 atomics or stdio flushing:
# - `rpylean_lean_inc_mt`: mirrors `lean_inc_ref_n` in lean.h (atomic relaxed
#   decrement of negative `m_rc`, respecting Lean 4.37's `LEAN_RC_STICKY` band).
# - `rpylean_lean_thunk_get_val`: atomic acquire load of `lean_thunk_object.m_value`
#   (offset 8), pairing with `lean_thunk_get_core`'s atomic store on ARM64.
# - `rpylean_flush_stdio`: `fflush(NULL)` before/after fd 1 redirection around
#   `Lean.Elab.runFrontend`.
_ffi_helpers_eci = ExternalCompilationInfo(
    post_include_bits=[
        "RPY_EXTERN void rpylean_lean_inc_mt(void *o);",
        "RPY_EXTERN void *rpylean_lean_thunk_get_val(void *o);",
        "RPY_EXTERN void rpylean_flush_stdio(void);",
    ],
    separate_module_sources=["""
#include <limits.h>
#include <stdio.h>

RPY_EXTERN void rpylean_lean_inc_mt(void *o) {
    int rc = __atomic_load_n((int *)o, __ATOMIC_RELAXED);
    if ((unsigned)rc > (unsigned)(INT_MIN + 0x10000000)) {
        __atomic_fetch_sub((int *)o, 1, __ATOMIC_RELAXED);
    }
}

RPY_EXTERN void *rpylean_lean_thunk_get_val(void *o) {
    return __atomic_load_n((void * const *)((char *)o + 8), __ATOMIC_ACQUIRE);
}

RPY_EXTERN void rpylean_flush_stdio(void) {
    fflush(NULL);
}
"""],
)
_c_inc_mt = rffi.llexternal(
    "rpylean_lean_inc_mt", [rffi.VOIDP], lltype.Void,
    compilation_info=_ffi_helpers_eci, _nowrapper=True,
)
_c_thunk_get_val = rffi.llexternal(
    "rpylean_lean_thunk_get_val", [rffi.VOIDP], rffi.VOIDP,
    compilation_info=_ffi_helpers_eci, _nowrapper=True,
)
_c_flush_stdio = rffi.llexternal(
    "rpylean_flush_stdio", [], lltype.Void,
    compilation_info=_ffi_helpers_eci, _nowrapper=True,
)


def inc_mt(o):
    """Atomically increment the refcount of a multi-threaded Lean object (`m_rc < 0`)."""
    _c_inc_mt(rffi.cast(rffi.VOIDP, o))


def thunk_get_val(o):
    """Atomically load `lean_thunk_object.m_value` with acquire ordering."""
    return rffi.cast(Object, _c_thunk_get_val(rffi.cast(rffi.VOIDP, o)))


def flush_stdio():
    """Flush all open C stdio streams (`fflush(NULL)`)."""
    _c_flush_stdio()


# Function pointer types for cold-path refcount helpers and big-nat parsing.
dec_ref_cold = Ptr(FuncType([Object], Void))
cstr_to_nat = Ptr(FuncType([rffi.CCHARP], Object))
