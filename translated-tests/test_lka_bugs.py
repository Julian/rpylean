"""
The Lean Kernel Arena's bug-regression fixtures (``bugs/``), against the
translated binary.
"""

import pytest

from tests import lka_arena
from tests.cache_lka_tutorial import ensure_bugs_downloaded

_GOOD, _BAD = lka_arena.suite_paths(ensure_bugs_downloaded())
_CASES = (
    [(path.purebasename, path, "accept") for path in _GOOD]
    + [(path.purebasename, path, "reject") for path in _BAD]
)

#: Every bug regression test is small and must decide well within 30 seconds
#: (stricter than the arena's 10s limit on ``nat-pow-huge`` allows margin for CI).
_TIMEOUT = 30


@pytest.mark.parametrize("case", _CASES, ids=lka_arena.case_id)
def test_bugs_translated(case):
    _, path, outcome = case
    lka_arena.run_translated_check(path, outcome, timeout=_TIMEOUT)
