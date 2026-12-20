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
import subprocess
import threading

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


def suite_paths(suite_dir):
    """Return ``(good_paths, bad_paths)`` for a cached LKA suite directory."""
    good = sorted(suite_dir.join("good").listdir("*.ndjson"))
    bad = sorted(suite_dir.join("bad").listdir("*.ndjson"))
    assert good and bad, "expected non-empty cached suite in %s" % suite_dir
    return good, bad


def stem_id(path):
    """Pytest parameter id for an NDJSON path (its filename stem)."""
    return path.purebasename


def case_id(case):
    """Pytest parameter id for a ``(name, path, outcome)`` triple."""
    name, _, outcome = case
    return "%s[%s]" % (name, outcome)


def assert_export_outcome(path, outcome):
    """Load and type-check ``path`` untranslated and assert ``outcome``
    (``'accept'``, ``'reject'``, or ``'either'``), forbidding ``DeepRecursion``
    from masking a rejection."""
    from rpylean.exceptions import DeepRecursion, ExportError
    from rpylean.parser import from_export

    try:
        with path.open() as fh:
            environment = from_export(fh)
    except ExportError:
        assert outcome != "accept"
        return
    try:
        errors = list(environment.type_check())
    finally:
        environment.close()
    if outcome == "accept":
        assert not errors, "expected accept but got %d errors" % len(errors)
    elif outcome == "reject":
        assert errors, "expected reject but checker accepted clean"
        assert not any(isinstance(e, DeepRecursion) for e in errors), (
            "rejected via stack overflow instead of type error: %r" % (errors,)
        )


def run_translated_check(path, outcome, timeout=300):
    """Run ``rpylean-c check`` on ``path`` with a watchdog timer and assert
    ``outcome``, forbidding ``deep recursion detected`` on ``'reject'``."""
    process = subprocess.Popen(
        ["rpylean-c", "check", str(path)],
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        env=dict(os.environ, PATH=".:" + os.environ.get("PATH", "")),
    )
    watchdog = threading.Timer(timeout, process.kill)
    watchdog.start()
    try:
        stdout, stderr = process.communicate()
    finally:
        watchdog.cancel()
    code = process.returncode
    if outcome == "accept":
        assert code == 0, (stdout, stderr)
    elif outcome == "reject":
        assert code == 1, (stdout, stderr)
        assert "deep recursion detected" not in stderr, (stdout, stderr)
    else:
        assert code in (0, 1), (stdout, stderr)
