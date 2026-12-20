"""
Regression tests against the hand-crafted Lean Kernel Arena fixtures
(``constlevels.ndjson``, ``nat-rec-rules.ndjson``, etc.).

The arena's tutorial archive is fetched by ``test_lka_tutorial``; the
focused regression tests live only in the arena's git tree (see
``tests.lka_arena`` for where they are looked for).

A test whose outcome is ``either`` may be accepted or rejected, but
must be decided.

The ``perf/`` tests nest terms deeper than an untranslated run's host
stack goes, and are run against the translated binary instead.
"""

from __future__ import print_function

import pytest

from tests import lka_arena

_CASES = [
    each for each in lka_arena.cases() if not each[0].startswith("perf/")
]


# Tests known to fail today — see commit message / arena yaml description.
# Removing an entry here means the bug is fixed.
_XFAIL = {}


@pytest.mark.skipif(not _CASES,
                    reason="lean-kernel-arena tests/ not available "
                           "(set LKA_TESTS_DIR or check it out alongside)")
@pytest.mark.parametrize("case", _CASES, ids=lka_arena.case_id)
def test_arena_outcome(case):
    name, path, outcome = case
    if name in _XFAIL:
        pytest.xfail(_XFAIL[name])
    if name.startswith("bad-prelude/"):
        pytest.skip("declined: native Nat reduction assumes a benign prelude")
    if lka_arena.is_legacy_v31_export(path):
        pytest.skip("fixture still declares legacy export format 3.1.0")
    lka_arena.assert_export_outcome(path, outcome)
