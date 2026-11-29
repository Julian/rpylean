#!/usr/bin/env python
"""RPython translation target for rpylean."""

from __future__ import print_function

import os
import subprocess
import sys


def git(*argv):
    cmd = ["git"]
    cmd.extend(argv)
    return subprocess.check_output(cmd, stderr=subprocess.PIPE)


try:
    result = git("describe", "--always", "HEAD")
    git_version = result.decode("utf-8").strip()
    if git("status", "--porcelain"):
        git_version += "+dirty"
except (subprocess.CalledProcessError, OSError):
    git_version = "unknown"


# Write `rpylean/_version.py` *before* importing `rpylean.*`, so that
# `rpylean.exporter` / `rpylean.cli` embed the current build's version
# rather than the previous build's stale `_version.py`.
VERSION_TEMPLATE = """\
# Auto-generated during translation - do not edit manually
__version__ = "%s"
"""
VERSION_FILE = os.path.join(
    os.path.dirname(os.path.abspath(__file__)), "rpylean", "_version.py",
)
with open(VERSION_FILE, "wb") as _vf:
    _vf.write((VERSION_TEMPLATE % (git_version,)).encode("utf-8"))
print(
    "Updated %s with version: %s" % (VERSION_FILE, git_version,),
    file=sys.stderr,
)

from rpylean._rlib import rstack
from rpylean._scalar._vm import configure_jit_defaults
from rpylean.cli import cli


# Floor the GC nursery to 32 MB.
#
# Type-checking allocates aggressively (intermediate App / Lambda from
# WHNF, dict resizes in the def_eq cache); on cache-fit-tuned defaults
# minor GCs dominate measured time. A 32 MB nursery cuts wall time ~29% on
# our benchmarks vs the 4 MB auto-estimate, and plateaus from there.
#
# We patch `estimate_best_nursery_size` rather than disabling auto-sizing
# entirely so that:
#   - Machines where the estimate already exceeds 32 MB are unaffected
#     (Intel servers with big L3 caches still get their L3/2 nursery).
#   - `PYPY_GC_NURSERY` still overrides everything (env var path is
#     consulted before estimate is called).
#   - The estimate-failure fallback (TRANSLATION_PARAMS["nursery_size"])
#     is untouched.
#
# `incminimark.py` imports `env` as a module and looks up
# `env.estimate_best_nursery_size` dynamically at call time, so replacing
# the module attribute here (before translation) takes effect in the
# translated binary.
from rpython.memory.gc import env as _gc_env

_RPYLEAN_NURSERY_FLOOR = 32 * 1024 * 1024
_unfloored_estimate = _gc_env.estimate_best_nursery_size


def _floored_estimate_best_nursery_size():
    n = _unfloored_estimate()
    if n > 0 and n < _RPYLEAN_NURSERY_FLOOR:
        return _RPYLEAN_NURSERY_FLOOR
    return n


_gc_env.estimate_best_nursery_size = _floored_estimate_best_nursery_size


#: How much of the stack the machine may use before a check reports
#: deep recursion where the stack's size can't be found out, as a
#: multiple of RPython's 768KB default budget: a main thread
#: ordinarily has 8MB.
STACK_BUDGET = 8.0


def main(argv):
    rstack.grow(argv, STACK_BUDGET, env_var="RPYLEAN_STACK_GROWN")
    configure_jit_defaults()
    return cli.main(argv)


def target(driver, args):
    driver.exe_name = "rpylean-%(backend)s"
    return main
