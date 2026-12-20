"""
Tests from the Lean Kernel Arena renovation suite (Lean v4.38 kernel logic
renovation, export format 3.2.0).
"""

from __future__ import print_function

import pytest

from tests import lka_arena
from tests.cache_lka_tutorial import ensure_renovation_downloaded

GOOD, BAD = lka_arena.suite_paths(ensure_renovation_downloaded())


@pytest.mark.parametrize("path", GOOD, ids=lka_arena.stem_id)
def test_renovation_good(path):
    lka_arena.assert_export_outcome(path, "accept")


@pytest.mark.parametrize("path", BAD, ids=lka_arena.stem_id)
def test_renovation_bad(path):
    lka_arena.assert_export_outcome(path, "reject")
