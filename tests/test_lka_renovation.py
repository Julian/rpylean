"""
Tests from the Lean Kernel Arena renovation suite (Lean v4.38 kernel logic
renovation, export format 3.2.0).
"""

from __future__ import print_function

import pytest

from rpylean.exceptions import ExportError
from rpylean.parser import from_export
from tests.cache_lka_tutorial import ensure_renovation_downloaded

_cache_dir = ensure_renovation_downloaded()

GOOD = sorted(_cache_dir.join("good").listdir("*.ndjson"))
BAD = sorted(_cache_dir.join("bad").listdir("*.ndjson"))
assert GOOD and BAD, "expected non-empty cached renovation suite in %s" % _cache_dir


def _name_of(path):
    """Return the stem of a renovation NDJSON path, e.g. ``'001_ImpTrue'``."""
    return path.purebasename


@pytest.mark.parametrize("path", GOOD, ids=_name_of)
def test_renovation_good(path):
    with path.open() as fh:
        environment = from_export(fh)
    try:
        errors = list(environment.type_check())
    finally:
        environment.close()
    assert not errors


@pytest.mark.parametrize("path", BAD, ids=_name_of)
def test_renovation_bad(path):
    try:
        with path.open() as fh:
            environment = from_export(fh)
    except ExportError:
        return
    try:
        errors = list(environment.type_check())
    finally:
        environment.close()
    assert errors
