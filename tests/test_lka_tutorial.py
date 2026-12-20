"""
Tests from the Lean Kernel Arena tutorial suite.
"""

from __future__ import print_function

import pytest

from tests import lka_arena
from tests.cache_lka_tutorial import ensure_downloaded

GOOD, BAD = lka_arena.suite_paths(ensure_downloaded())


@pytest.mark.parametrize("path", GOOD, ids=lka_arena.stem_id)
def test_tutorial_good(path):
    lka_arena.assert_export_outcome(path, "accept")


@pytest.mark.parametrize("path", BAD, ids=lka_arena.stem_id)
def test_tutorial_bad(path):
    lka_arena.assert_export_outcome(path, "reject")
