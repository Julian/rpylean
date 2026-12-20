"""
C11/GCC atomic load and fetch-modify primitives for RPython FFI interop.

Compiled via ``separate_module_sources`` so real atomic memory operations are
used both when translated and when running untranslated on PyPy alongside
multi-threaded native C/C++ libraries.
"""

from __future__ import absolute_import

from rpython.rlib.objectmodel import always_inline, specialize
from rpython.rtyper.lltypesystem import lltype, rffi
from rpython.translator.tool.cbuild import ExternalCompilationInfo

_atomic_eci = ExternalCompilationInfo(
    includes=["stdint.h"],
    post_include_bits=[
        "RPY_EXTERN void *rlib_atomic_load_ptr_acquire(const void *p);",
        "RPY_EXTERN int32_t rlib_atomic_load_i32_relaxed(const void *p);",
        "RPY_EXTERN int32_t rlib_atomic_fetch_sub_i32_relaxed(void *p, int32_t delta);",
    ],
    separate_module_sources=["""
#include <stdint.h>
#ifdef _MSC_VER
#include <intrin.h>
#endif

RPY_EXTERN void *rlib_atomic_load_ptr_acquire(const void *p) {
#if defined(_MSC_VER)
    void *val = *(void * const volatile *)p;
    _ReadWriteBarrier();
    return val;
#else
    return __atomic_load_n((void * const *)p, __ATOMIC_ACQUIRE);
#endif
}

RPY_EXTERN int32_t rlib_atomic_load_i32_relaxed(const void *p) {
#if defined(_MSC_VER)
    return *(const volatile int32_t *)p;
#else
    return __atomic_load_n((const int32_t *)p, __ATOMIC_RELAXED);
#endif
}

RPY_EXTERN int32_t rlib_atomic_fetch_sub_i32_relaxed(void *p, int32_t delta) {
#if defined(_MSC_VER)
    return (int32_t)_InterlockedExchangeAdd((volatile long *)p, -(long)delta);
#else
    return __atomic_fetch_sub((int32_t *)p, delta, __ATOMIC_RELAXED);
#endif
}
"""],
)

_c_load_ptr_acquire = rffi.llexternal(
    "rlib_atomic_load_ptr_acquire",
    [rffi.CONST_VOIDP],
    rffi.VOIDP,
    compilation_info=_atomic_eci,
    _nowrapper=True,
    releasegil=False,
    sandboxsafe=True,
)
_c_load_i32_relaxed = rffi.llexternal(
    "rlib_atomic_load_i32_relaxed",
    [rffi.CONST_VOIDP],
    rffi.INT,
    compilation_info=_atomic_eci,
    _nowrapper=True,
    releasegil=False,
    sandboxsafe=True,
)
_c_fetch_sub_i32_relaxed = rffi.llexternal(
    "rlib_atomic_fetch_sub_i32_relaxed",
    [rffi.VOIDP, rffi.INT],
    rffi.INT,
    compilation_info=_atomic_eci,
    _nowrapper=True,
    releasegil=False,
    sandboxsafe=True,
)


@always_inline
@specialize.ll()
def atomic_load_ptr_acquire(ptr):
    """Atomically load a pointer from ``ptr`` with acquire memory ordering."""
    return _c_load_ptr_acquire(rffi.cast(rffi.CONST_VOIDP, ptr))


@always_inline
@specialize.ll()
def atomic_load_i32_relaxed(ptr):
    """Atomically load a signed 32-bit int from ``ptr`` with relaxed ordering."""
    return rffi.cast(
        lltype.Signed,
        _c_load_i32_relaxed(rffi.cast(rffi.CONST_VOIDP, ptr)),
    )


@always_inline
@specialize.ll()
def atomic_fetch_sub_i32_relaxed(ptr, delta):
    """Atomically subtract ``delta`` from the signed 32-bit int at ``ptr``
    with relaxed ordering and return the previous value."""
    return rffi.cast(
        lltype.Signed,
        _c_fetch_sub_i32_relaxed(
            rffi.cast(rffi.VOIDP, ptr),
            rffi.cast(rffi.INT, delta),
        ),
    )
