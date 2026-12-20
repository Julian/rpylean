"""
Dynamic library naming, typed symbol lookup, and transactional multi-library
open/close helpers extending ``rpython.rlib.rdynload``.
"""

from __future__ import absolute_import

import sys

from rpython.rlib.objectmodel import specialize
from rpython.rlib.rdynload import RTLD_LAZY, dlclose, dlopen, dlsym
from rpython.rtyper.lltypesystem import rffi

if sys.platform == "win32":
    def shared_library_name(name, prefix="lib"):
        """Return the platform shared library filename for ``name``.

        ``prefix`` defaults to ``"lib"`` (matching POSIX and MinGW/GCC toolchains);
        pass ``prefix=""`` for native MSVC DLL names.
        """
        return "%s%s.dll" % (prefix, name)
elif sys.platform == "darwin":
    def shared_library_name(name, prefix="lib"):
        """Return the platform shared library filename for ``name``."""
        return "%s%s.dylib" % (prefix, name)
else:
    def shared_library_name(name, prefix="lib"):
        """Return the platform shared library filename for ``name``."""
        return "%s%s.so" % (prefix, name)


@specialize.arg(1)
def dlsym_as(handle, ptr_type, name):
    """Resolve symbol ``name`` from ``handle`` and cast it to ``ptr_type``."""
    return rffi.cast(ptr_type, dlsym(handle, name))


@specialize.arg(1)
def dlsym_slot(handle, val_type, name):
    """Resolve global data symbol ``name`` in ``handle`` as ``CArrayPtr(val_type)``."""
    return rffi.cast(rffi.CArrayPtr(val_type), dlsym(handle, name))


@specialize.arg(1)
def dlsym_global(handle, val_type, name):
    """Read the value stored in global data symbol ``name`` of type ``val_type``."""
    return dlsym_slot(handle, val_type, name)[0]


def has_symbol(handle, name):
    """Return True iff symbol ``name`` is exported by ``handle``."""
    try:
        dlsym(handle, name)
        return True
    except KeyError:
        return False


def dlopen_all(paths, mode=RTLD_LAZY):
    """Open an ordered list of shared libraries, rolling back in reverse order
    if any ``dlopen`` fails."""
    opened = []
    try:
        for path in paths:
            opened.append(dlopen(path, mode))
    except Exception:
        dlclose_all(opened)
        raise
    return opened


def dlclose_all(handles):
    """Close shared library ``handles`` in reverse dependency order."""
    i = len(handles) - 1
    while i >= 0:
        dlclose(handles[i])
        i -= 1
