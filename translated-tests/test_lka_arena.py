"""
The Lean Kernel Arena's fixtures, against the translated binary.
"""

import pytest

from tests import lka_arena

_CASES = lka_arena.cases()

#: Seconds a test may take; the arena allows far longer, but none of
#: these should need it.
_TIMEOUT = 300


@pytest.mark.skipif(not _CASES,
                    reason="lean-kernel-arena tests/ not available "
                           "(set LKA_TESTS_DIR or check it out alongside)")
@pytest.mark.parametrize("case", _CASES, ids=lka_arena.case_id)
def test_arena_outcome(case):
    name, path, outcome = case
    if name.startswith("bad-prelude/"):
        pytest.skip("declined: native Nat reduction assumes a benign prelude")
    if lka_arena.is_legacy_v31_export(path):
        pytest.skip("fixture still declares legacy export format 3.1.0")
    lka_arena.run_translated_check(path, outcome, timeout=_TIMEOUT)
