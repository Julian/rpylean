"""
Load a bunch of useful stuff for poking at an environment at a PyPy REPL.

Expected to be used via `pypy -i`.
"""
from __future__ import print_function

from pprint import pprint as pp  # noqa: F401
import os

from rpylean import objects as o
from rpylean.ffi import FFI
from rpylean.parser import from_export

Name = o.Name
n = names = o.names


__example__ = os.environ.get("RPYLEAN_EXAMPLE", "")
if __example__:
    with open(__example__) as f:
        e = env = environment = from_export(f)
    del f
    print("Loaded `e = env = {!r}` from {!r}.".format(e, __example__))
else:
    Prop, Type = o.PROP, o.TYPE


def ffi():
    from rpylean.ffi import FFIError, detect_prefix

    prefix = detect_prefix()
    if prefix is None:
        raise FFIError("no $LEAN_PREFIX and `lean` not on PATH")
    return FFI.from_prefix(prefix)


for k, v in sorted(locals().items()):
    if k.startswith("_") or k in {"os", "print", "pp", "print_function"}:
        continue
    print("{} = {!r}".format(k, v))
