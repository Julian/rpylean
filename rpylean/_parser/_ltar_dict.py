"""
Zstandard dictionary discovery, `leantar` binary scraping, and user-cache
persistence for Lean `.ltar` / `leangz` archives.
"""

from __future__ import absolute_import

import os

from rpython.rlib.listsort import TimSort
from rpython.rlib.rarithmetic import intmask, r_uint

from rpylean._rlib import rhex, rposix, rraw, rzstd
from rpylean.exceptions import LtarError

#: Known Lean `leangz` Zstandard dictionary ID and exact byte length.
LEANGZ_DICT_ID = r_uint(0x5F4737D2)
LEANGZ_DICT_SIZE = 486250


def _extract_dict_from_binary(bin_path, dict_id, expected_size):
    data = rposix.read_file_bytes(bin_path)
    if data is None or len(data) < expected_size:
        return None
    needle = rzstd.ZSTD_DICT_MAGIC + rraw.pack_u32_le(intmask(dict_id))
    off = data.find(needle)
    if off < 0 or off + expected_size > len(data):
        return None
    return data[off : off + expected_size]


def _add_candidate_path(out, seen, p):
    if p and p not in seen:
        seen[p] = None
        out.append(p)


def _bin_leantar(prefix):
    return os.path.join(prefix, "bin" + os.sep + "leantar")


def _passive_leantar_paths():
    """Collect candidate ``leantar`` paths using only passive filesystem/env
    lookups (never spawning subprocesses)."""
    out = []
    seen = {}
    prefix = os.environ.get("LEAN_PREFIX")
    if prefix:
        _add_candidate_path(out, seen, _bin_leantar(prefix))

    path_env = os.environ.get("PATH")
    if path_env:
        for d in path_env.split(os.pathsep):
            if d:
                _add_candidate_path(out, seen, os.path.join(d, "leantar"))

    elan_dirs = []
    elan_home = os.environ.get("ELAN_HOME")
    if elan_home:
        elan_dirs.append(os.path.join(elan_home, "toolchains"))
    xdg_data = os.environ.get("XDG_DATA_HOME")
    if xdg_data:
        elan_dirs.append(os.path.join(xdg_data, "elan" + os.sep + "toolchains"))
    home = os.environ.get("HOME")
    if home:
        elan_dirs.append(os.path.join(home, ".elan" + os.sep + "toolchains"))
        elan_dirs.append(
            os.path.join(
                home,
                ".local" + os.sep + "share" + os.sep + "elan" + os.sep + "toolchains",
            ),
        )
    for tc_root in elan_dirs:
        try:
            entries = os.listdir(tc_root)
        except OSError:
            continue
        TimSort(entries).sort()
        i = len(entries) - 1
        while i >= 0:
            _add_candidate_path(
                out, seen, _bin_leantar(os.path.join(tc_root, entries[i])),
            )
            i -= 1
    return out


def _popen_lean_leantar_path():
    line = rposix.popen_first_line("lean --print-prefix", quiet_stderr=True)
    return _bin_leantar(line) if line else ""


def _dict_cache_path(dict_id, create=False):
    cdir = rposix.user_cache_dir("rpylean", create=create)
    if not cdir:
        return ""
    return os.path.join(cdir, "zstd_dict_%s.bin" % rhex.hex_u32(dict_id))


def _try_ddict_from_bytes(data, dict_id):
    if data is None or len(data) < 8:
        return None
    try:
        dd = rzstd.ZstdDDict.from_bytes(data, env_var="RPYLEAN_LIBZSTD")
    except rzstd.ZstdError:
        return None
    if dd.dict_id == dict_id:
        return dd
    dd.free()
    return None


def _try_extract_and_cache(cand, dict_id):
    data = _extract_dict_from_binary(cand, dict_id, LEANGZ_DICT_SIZE)
    if data is None:
        return None
    dd = _try_ddict_from_bytes(data, dict_id)
    if dd is not None:
        save_path = _dict_cache_path(dict_id, create=True)
        if save_path:
            rposix.write_file_atomic_quiet(save_path, data)
    return dd


def load_zstd_dict(dict_id):
    """Locate and digest the Zstandard dictionary matching ``dict_id``."""
    explicit = os.environ.get("RPYLEAN_ZSTD_DICT")
    if explicit:
        data = rposix.read_file_bytes(explicit)
        if data is None:
            raise LtarError("could not read zstd dictionary at %s" % explicit)
        dd = rzstd.ZstdDDict.from_bytes(data, env_var="RPYLEAN_LIBZSTD")
        if dd.dict_id != r_uint(0) and dd.dict_id != dict_id:
            got = dd.dict_id
            dd.free()
            raise LtarError(
                "zstd dictionary at %s has id 0x%s, expected 0x%s"
                % (explicit, rhex.hex_u32(got), rhex.hex_u32(dict_id))
            )
        return dd

    cpath = _dict_cache_path(dict_id, create=False)
    if cpath:
        dd = _try_ddict_from_bytes(rposix.read_file_bytes(cpath), dict_id)
        if dd is not None:
            return dd

    if dict_id == LEANGZ_DICT_ID:
        for cand in _passive_leantar_paths():
            dd = _try_extract_and_cache(cand, dict_id)
            if dd is not None:
                return dd
        # Fallback: ask `lean --print-prefix` only if passive lookup missed.
        popen_cand = _popen_lean_leantar_path()
        if popen_cand:
            dd = _try_extract_and_cache(popen_cand, dict_id)
            if dd is not None:
                return dd

    raise LtarError(
        "zstd dictionary 0x%s not found (install Lean/leantar or set "
        "RPYLEAN_ZSTD_DICT)" % rhex.hex_u32(dict_id)
    )
