"""
Dynamic library naming helpers extending ``rpython.rlib.rdynload``.
"""

from __future__ import absolute_import

import sys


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
