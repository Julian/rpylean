"""
Download and cache the Lean Kernel Arena tutorial, renovation, and bugs
NDJSON tests.

On first run, fetches the archive from the arena and extracts each suite into
``<repo>/.cache/<suite>/{good,bad}/``. Subsequent runs send a conditional GET
(``If-None-Match``) and skip extraction when the server returns ``304 Not
Modified`` (or reuse the on-disk cache if offline).

Run as a script to ensure the cache is populated and print the tutorial
cache directory:

    pypy tests/cache_lka_tutorial.py
"""

from __future__ import print_function

import tarfile
import urllib2

import py

_ARENA_URL = "https://arena.lean-lang.org/lean-arena-tests.tar.gz"
_CACHE_ROOT = py.path.local(__file__).dirpath().dirpath().join(".cache")
_SUITES = ("tutorial", "renovation", "bugs")
_ETAG_FILE = _CACHE_ROOT.join("tutorial", "etag")
_SYNCED = False


def _clear_ndjson(directory):
    if directory.isdir():
        for each in directory.listdir("*.ndjson"):
            each.remove()


def _has_ndjson(directory):
    return directory.isdir() and bool(directory.listdir("*.ndjson"))


def _ensure_suites_downloaded():
    global _SYNCED
    if _SYNCED:
        return
    suite_dirs = [
        (suite, _CACHE_ROOT.join(suite, "good"), _CACHE_ROOT.join(suite, "bad"))
        for suite in _SUITES
    ]
    cached = all(
        _has_ndjson(good) and _has_ndjson(bad)
        for _, good, bad in suite_dirs
    )

    headers = {}
    if cached and _ETAG_FILE.isfile():
        headers["If-None-Match"] = _ETAG_FILE.read().strip()

    request = urllib2.Request(_ARENA_URL, headers=headers)
    try:
        response = urllib2.urlopen(request)
    except urllib2.HTTPError as e:
        if e.code == 304:
            _SYNCED = True
            return
        if cached:
            _SYNCED = True
            return
        raise RuntimeError(
            "Failed to download lean-kernel-arena test archive: HTTP %d" % e.code
        )
    except Exception as e:  # noqa: BLE001
        if cached:
            _SYNCED = True
            return
        raise RuntimeError("Failed to download lean-kernel-arena test archive: %s" % e)

    prefixes = []
    for suite, good, bad in suite_dirs:
        good.ensure(dir=True)
        bad.ensure(dir=True)
        _clear_ndjson(good)
        _clear_ndjson(bad)
        prefixes.append(("good/%s/" % suite, good))
        prefixes.append(("bad/%s/" % suite, bad))

    if _ETAG_FILE.isfile():
        _ETAG_FILE.remove()

    with tarfile.open(fileobj=response, mode="r|gz") as tar:
        for member in tar:
            if not member.name.endswith(".ndjson"):
                continue
            for prefix, dest_dir in prefixes:
                if member.name.startswith(prefix):
                    dest = dest_dir.join(py.path.local(member.name).basename)
                    dest.write(tar.extractfile(member).read(), mode="wb")
                    break

    etag = response.info().getheader("ETag") or response.info().getheader(
        "Last-Modified"
    )
    if etag:
        _ETAG_FILE.write(etag)
    _SYNCED = True


def ensure_suite_downloaded(suite):
    """Ensure ``suite`` (one of ``_SUITES``) is cached locally and return its
    directory as a ``py.path.local``."""
    _ensure_suites_downloaded()
    return _CACHE_ROOT.join(suite)


def ensure_downloaded():
    """Ensure tutorial NDJSON files are cached locally."""
    return ensure_suite_downloaded("tutorial")


def ensure_renovation_downloaded():
    """Ensure kernel renovation NDJSON files are cached locally."""
    return ensure_suite_downloaded("renovation")


def ensure_bugs_downloaded():
    """Ensure arena bug-regression NDJSON files are cached locally."""
    return ensure_suite_downloaded("bugs")


if __name__ == "__main__":
    print(ensure_downloaded())
