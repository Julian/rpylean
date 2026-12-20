"""
Download and cache the Lean Kernel Arena tutorial and renovation NDJSON tests.

On first run, fetches the archive from the arena and extracts the tutorial
tests into ``<repo>/.cache/tutorial/{good,bad}/`` and the renovation tests
into ``<repo>/.cache/renovation/{good,bad}/``.
Subsequent runs send a conditional GET (``If-None-Match``) and skip
extraction when the server returns ``304 Not Modified``.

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
_CACHE_DIR = _CACHE_ROOT.join("tutorial")
_RENOVATION_DIR = _CACHE_ROOT.join("renovation")
_ETAG_FILE = _CACHE_DIR.join("etag")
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
    tut_good = _CACHE_DIR.join("good")
    tut_bad = _CACHE_DIR.join("bad")
    ren_good = _RENOVATION_DIR.join("good")
    ren_bad = _RENOVATION_DIR.join("bad")
    cached = (
        _has_ndjson(tut_good) and _has_ndjson(tut_bad)
        and _has_ndjson(ren_good) and _has_ndjson(ren_bad)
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
        raise RuntimeError(
            "Failed to download lean-kernel-arena test archive: HTTP %d" % e.code
        )
    except Exception as e:  # noqa: BLE001
        raise RuntimeError("Failed to download lean-kernel-arena test archive: %s" % e)

    if _ETAG_FILE.isfile():
        _ETAG_FILE.remove()
    for d in (_CACHE_DIR, tut_good, tut_bad, _RENOVATION_DIR, ren_good, ren_bad):
        d.ensure(dir=True)
    for d in (tut_good, tut_bad, ren_good, ren_bad):
        _clear_ndjson(d)

    prefixes = (
        ("good/tutorial/", tut_good),
        ("bad/tutorial/", tut_bad),
        ("good/renovation/", ren_good),
        ("bad/renovation/", ren_bad),
    )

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


def ensure_downloaded():
    """
    Ensure tutorial NDJSON files are cached locally, downloading if needed.

    Returns the tutorial cache directory as a ``py.path.local``.
    """
    _ensure_suites_downloaded()
    return _CACHE_DIR


def ensure_renovation_downloaded():
    """
    Ensure kernel renovation NDJSON files are cached locally, downloading if needed.

    Returns the renovation cache directory as a ``py.path.local``.
    """
    _ensure_suites_downloaded()
    return _RENOVATION_DIR


if __name__ == "__main__":
    print(ensure_downloaded())
