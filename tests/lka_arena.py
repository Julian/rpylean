"""
The hand-crafted Lean Kernel Arena fixtures, wherever they are.

Set ``LKA_TESTS_DIR`` to a checkout of ``lean-kernel-arena/tests``, or
fall back to the conventional sibling location.

A test ships either as an export next to its description, or as Lean
source the arena builds into an export under ``_build/tests`` (``lka.py
build-test NAME``); a built export is picked up from there when present.
"""

import json
import os

import py

_DEFAULT_PATH = py.path.local(__file__).dirpath().dirpath().dirpath().join(
    "lean-kernel-arena", "tests",
)
_ARENA = py.path.local(
    os.environ.get("LKA_TESTS_DIR", str(_DEFAULT_PATH)),
)


_BUILT = _ARENA.dirpath().join("_build", "tests")

#: The corpora, which take minutes and have their own harness.
_CORPORA = [
    "init-prelude", "init", "cedar", "std", "cslib", "navier-stokes-euler",
    "mathlib",
]


def is_legacy_v31_export(path):
    """Return True iff ``path`` declares legacy export format version 3.1.0."""
    with path.open() as fh:
        first_line = fh.readline()
    try:
        obj = json.loads(first_line)
        if not isinstance(obj, dict):
            return False
        meta = obj.get("meta")
        if not isinstance(meta, dict):
            return False
        fmt = meta.get("format")
        return isinstance(fmt, dict) and fmt.get("version") == "3.1.0"
    except (ValueError, AttributeError):
        return False


def cases():
    """
    Triples of (name, ndjson path, expected outcome) from the arena
    ``tests/``, whose subdirectories group tests (``perf/app-lam``).
    """
    if not _ARENA.isdir():
        return []
    cases = []
    for yaml in sorted(_ARENA.visit("*.yaml")):
        name = yaml.relto(_ARENA)[:-len(".yaml")]
        if name in _CORPORA:
            continue
        outcome = None
        multiple = False
        for line in yaml.readlines():
            line = line.strip()
            if line.startswith("outcome:"):
                outcome = line.split(":", 1)[1].strip()
            elif line == "multiple: true":
                multiple = True
        if multiple:
            for subdir, sub_outcome in (("good", "accept"), ("bad", "reject")):
                d = _BUILT.join(subdir, name)
                if not d.isdir():
                    d = _BUILT.join(name, subdir)
                if d.isdir():
                    for ndjson in sorted(d.listdir("*.ndjson")):
                        sub_name = "%s/%s" % (name, ndjson.purebasename)
                        cases.append((sub_name, ndjson, sub_outcome))
            continue
        ndjson = yaml.new(ext=".ndjson")
        if not ndjson.isfile():
            for cand in (
                _BUILT.join("good", name + ".ndjson"),
                _BUILT.join("bad", name + ".ndjson"),
                _BUILT.join(name + ".ndjson"),
            ):
                if cand.isfile():
                    ndjson = cand
                    break
            else:
                continue
        if outcome in ("accept", "reject", "either"):
            cases.append((name, ndjson, outcome))
    return cases
