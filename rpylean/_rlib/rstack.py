"""
OS stack-limit raising and RPython stack-budget sizing.

The main thread's stack is sized from ``RLIMIT_STACK`` when the process
starts, so obtaining a larger stack means raising the soft limit (up to the
hard limit) and re-executing the binary, then sizing RPython's stack-check
threshold and shadowstack root depth to match.
"""

from __future__ import absolute_import

from rpython.rlib import rgc
from rpython.rlib.rstack import _stack_set_length_fraction
from rpython.rtyper.lltypesystem import rffi
from rpython.translator.tool.cbuild import ExternalCompilationInfo


#: Default stack size to request, where the system's hard limit allows it.
WANTED = 1024 * 1024 * 1024

#: What RPython takes a stack budget, and its shadowstack's depth, to
#: be multiples of.
_UNIT = 768 * 1024
_SHADOWSTACK_UNIT = 163840

_eci = ExternalCompilationInfo(
    includes=[
        "sys/resource.h", "unistd.h", "stdlib.h", "limits.h", "stdint.h",
    ],
    post_include_bits=[
        (
            "RPY_EXTERN long rlib_grow_stack("
            "long wanted, const char *env_var, char **argv);"
        ),
    ],
    separate_module_sources=["""
#include <sys/resource.h>
#include <unistd.h>
#include <stdlib.h>
#include <limits.h>
#include <stdint.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

static int rlib_executable(char *path, size_t size) {
#ifdef __APPLE__
    uint32_t length = (uint32_t)size;
    return _NSGetExecutablePath(path, &length) == 0;
#else
    ssize_t length = readlink("/proc/self/exe", path, size - 1);
    if (length <= 0)
        return 0;
    path[length] = 0;
    return 1;
#endif
}

/* The stack this process has, in bytes, having first restarted it with
   up to `wanted` if it had less and may have more. */
RPY_EXTERN long rlib_grow_stack(
    long wanted, const char *env_var, char **argv
) {
    struct rlimit limit;
    char path[PATH_MAX];
    rlim_t current, target;
    int have_path;

    if (wanted <= 0)
        return 0;
    if (getrlimit(RLIMIT_STACK, &limit) != 0)
        return 0;
    current = limit.rlim_cur;
    if (current == RLIM_INFINITY || current >= (rlim_t)wanted)
        return wanted;
    /* Refuse to re-exec without a non-empty sentinel env var, preventing an
       infinite exec loop if the OS clamps or resets RLIMIT_STACK on exec. */
    if (env_var == NULL || env_var[0] == 0)
        return (long)current;
    if (getenv(env_var) != NULL) {
        unsetenv(env_var);
        return (long)current;
    }

    target = (rlim_t)wanted;
    if (limit.rlim_max != RLIM_INFINITY && limit.rlim_max < target)
        target = limit.rlim_max;
    if (target <= current)
        return (long)current;

    have_path = rlib_executable(path, sizeof(path));
    if (!have_path && (argv == NULL || argv[0] == NULL || argv[0][0] == 0))
        return (long)current;

    limit.rlim_cur = target;
    if (setrlimit(RLIMIT_STACK, &limit) != 0)
        return (long)current;
    setenv(env_var, "1", 1);
    if (have_path)
        execv(path, argv);
    if (argv != NULL && argv[0] != NULL && argv[0][0] != 0)
        execvp(argv[0], argv);

    unsetenv(env_var);
    limit.rlim_cur = current;
    setrlimit(RLIMIT_STACK, &limit);
    return (long)current;
}
"""],
)

_grow_stack = rffi.llexternal(
    "rlib_grow_stack",
    [rffi.LONG, rffi.CCHARP, rffi.CCHARPP],
    rffi.LONG,
    compilation_info=_eci,
)


def grow(argv, fallback, wanted=WANTED, env_var="_RSTACK_GROWN"):
    """
    Give the process as much stack as the system allows (up to ``wanted``),
    restarting the process if that is what it takes, and budget RPython's
    stack check and shadowstack depth for it. With no way to tell how much
    stack there is, budget ``fallback`` units (of 768 KB).

    ``env_var`` must be a non-empty environment-variable name set across the
    restart so a hard-limited process never re-execs in a loop (and callers
    can pre-set it to disable re-exec).
    """
    assert env_var is not None and len(env_var) > 0
    ll_argv = rffi.liststr2charpp(argv)
    try:
        with rffi.scoped_str2charp(env_var) as ll_env:
            size = _grow_stack(wanted, ll_env, ll_argv)
    finally:
        rffi.free_charpp(ll_argv)
    fraction = fallback
    if size > 0:
        # The rest is left for whatever runs once the budget is spent.
        fraction = (size - size / 8) / float(_UNIT)
    _stack_set_length_fraction(fraction)
    rgc.increase_root_stack_depth(int(fraction * _SHADOWSTACK_UNIT))
