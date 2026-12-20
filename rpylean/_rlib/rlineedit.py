"""
Optional line editing for the REPL via libedit or GNU readline.

We dlopen the platform's native line-editing library at runtime and use
its ``readline``/``add_history`` to give the REPL history navigation and
cursor editing. GNU readline and BSD libedit export the same symbols, so
a single binding covers either one; the caller falls back to a plain
``stdin.readline()`` when neither library is present.
"""
from __future__ import absolute_import

from rpython.rlib import rlocale
from rpython.rlib.rarithmetic import intmask
from rpython.rlib.rdynload import (
    RTLD_NOW,
    DLOpenError,
    dlclose,
    dlopen,
)
from rpython.rtyper.annlowlevel import llhelper
from rpython.rtyper.lltypesystem import lltype, rffi
from rpython.rtyper.lltypesystem.lltype import FuncType, Ptr, Void
from rpython.translator.tool.cbuild import ExternalCompilationInfo

from rpylean._rlib.rdynload import dlsym_as, dlsym_slot, has_symbol
from rpylean._rlib.rposix import user_cache_dir

#: ``char *readline(const char *prompt)``
RL_READLINE = Ptr(FuncType([rffi.CCHARP], rffi.CCHARP))
#: ``void add_history(const char *line)``
RL_ADD_HISTORY = Ptr(FuncType([rffi.CCHARP], Void))
#: ``int read_history(const char *)`` / ``int write_history(const char *)``
RL_HISTORY_FILE = Ptr(FuncType([rffi.CCHARP], rffi.INT))
#: ``int history_truncate_file(const char *, int nlines)``
RL_TRUNCATE_FILE = Ptr(FuncType([rffi.CCHARP, rffi.INT], rffi.INT))
#: ``char *rl_compentry_func_t(const char *text, int state)``, the type of
#: the ``rl_completion_entry_function`` generator we install.
RL_COMPENTRY = Ptr(FuncType([rffi.CCHARP, rffi.INT], rffi.CCHARP))
_COMPENTRY_SLOT = rffi.CArrayPtr(RL_COMPENTRY)

#: Cap on the saved history file, so it doesn't grow without bound.
HISTORY_MAX = 1000

#: ``readline`` hands back a ``malloc``'d buffer the caller must ``free``.
c_free = rffi.llexternal(
    "free", [rffi.VOIDP], lltype.Void,
    compilation_info=ExternalCompilationInfo(includes=["stdlib.h"]),
    _nowrapper=True,
)
#: A ``malloc``'d copy, for completion matches that ``readline`` later frees.
c_strdup = rffi.llexternal(
    "strdup", [rffi.CCHARP], rffi.CCHARP,
    compilation_info=ExternalCompilationInfo(includes=["string.h"]),
)


class Completer(object):
    """Base class for stateful TAB-completion providers."""

    _attrs_ = []

    def complete(self, prefix):
        return []


def _no_matches(prefix):
    """The default matcher: complete nothing."""
    return []


class _Completion(object):
    """Mutable state shared with the C completion callback."""

    _attrs_ = ['matcher', 'completer', 'matches']

    def __init__(self):
        self.matcher = _no_matches
        self.completer = None
        self.matches = []


#: Singleton the C callback reads, since the callback is a bare function (it
#: can't carry a ``self``). RPython forbids mutating module globals but allows
#: mutating a prebuilt instance's fields, so the state lives on one here.
_completion = _Completion()


def _completion_generator(text, state):
    """
    Yield successive completions of ``text`` — the ``readline`` generator ABI.

    Called with ``state`` 0, 1, 2, ..., it computes the matches once (lazily,
    via the injected completer or matcher) on the first call and returns one
    per call as a fresh ``malloc``'d string ``readline`` takes ownership of, or
    NULL once the matches are exhausted.
    """
    i = intmask(state)
    if i == 0:
        prefix = rffi.charp2str(text)
        if _completion.completer is not None:
            _completion.matches = _completion.completer.complete(prefix)
        else:
            _completion.matches = _completion.matcher(prefix)
    if i < 0 or i >= len(_completion.matches):
        _completion.matches = []
        return lltype.nullptr(rffi.CCHARP.TO)
    ll_match = rffi.str2charp(_completion.matches[i])
    out = c_strdup(ll_match)
    rffi.free_charp(ll_match)
    return out

#: GNU readline's markers bracketing non-printing characters in a prompt.
RL_IGNORE_START = "\001"
RL_IGNORE_END = "\002"


def _marked_prompt(prefix, text, reset):
    """
    Assemble a coloured prompt for GNU readline.

    Brackets the colour escapes with ``\001``/``\002`` so readline measures
    the prompt's visible width correctly across edits and line wraps.
    """
    if not prefix:
        return text
    return (
        RL_IGNORE_START + prefix + RL_IGNORE_END
        + text
        + RL_IGNORE_START + reset + RL_IGNORE_END
    )


def _bare_prompt(prefix, text, reset):
    """
    Assemble a coloured prompt for libedit.

    libedit hoists bracketed escapes to the front of the prompt (cancelling
    the colour), so the escapes are left inline and unmarked instead.
    """
    if not prefix:
        return text
    return prefix + text + reset

#: Candidate shared libraries, in per-platform preference order. Names for
#: the wrong platform simply fail to ``dlopen`` and are skipped.
_CANDIDATES = [
    "libedit.dylib", "libedit.3.dylib",     # macOS / BSD: native
    "libreadline.dylib",                     # macOS: Homebrew readline
    "libreadline.so", "libreadline.so.8",    # Linux: native
    "libreadline.so.7", "libreadline.so.6",
    "libedit.so.2", "libedit.so.0", "libedit.so",  # Linux: libedit fallback
]


def _resolve_history_path(history_path, app_name):
    if history_path:
        return history_path
    if not app_name:
        return ""
    app_dir = user_cache_dir(app_name, create=True)
    if not app_dir:
        return ""
    return app_dir + "/history"


def _set_ctype_locale():
    """
    Apply the environment's character encoding for the line editor.

    ``readline`` needs ``LC_CTYPE`` set to measure the width of multi-byte
    UTF-8 prompt glyphs correctly.
    """
    category = rlocale.cConfig.LC_CTYPE
    if category is None:
        return
    try:
        rlocale.setlocale(category, "")
    except rlocale.LocaleError:
        pass


class LineEditor(object):
    """A thin wrapper over a dlopen'd ``readline``-compatible library."""

    _attrs_ = [
        "_handle",
        "_readline",
        "_add_history",
        "_read_history",
        "_write_history",
        "_truncate_history",
        "_history_path",
        "format_prompt",
        "_last_history",
        "_compentry_slot",
        "_closed",
    ]
    _immutable_fields_ = [
        "_handle",
        "_readline",
        "_add_history",
        "_read_history",
        "_write_history",
        "_truncate_history",
        "_history_path",
        "format_prompt",
    ]

    def __init__(
        self,
        handle,
        readline,
        add_history,
        read_history,
        write_history,
        truncate_history,
        history_path,
        format_prompt,
    ):
        self._handle = handle
        self._readline = readline
        self._add_history = add_history
        self._read_history = read_history
        self._write_history = write_history
        self._truncate_history = truncate_history
        self._history_path = history_path
        #: ``(prefix, text, reset) -> str``: assembles a coloured prompt the
        #: loaded library renders correctly. See ``_marked_prompt`` (GNU
        #: readline) and ``_bare_prompt`` (libedit).
        self.format_prompt = format_prompt
        #: The last line added to history, to collapse adjacent duplicates.
        self._last_history = ""
        self._compentry_slot = lltype.nullptr(_COMPENTRY_SLOT.TO)
        self._closed = False

    def close(self):
        """Release the dlopen'd library handle and reset completion state."""
        if self._closed:
            return
        self._closed = True
        if self._compentry_slot:
            self._compentry_slot[0] = lltype.nullptr(RL_COMPENTRY.TO)
            self._compentry_slot = lltype.nullptr(_COMPENTRY_SLOT.TO)
        _completion.matcher = _no_matches
        _completion.completer = None
        _completion.matches = []
        dlclose(self._handle)

    def readline(self, prompt):
        """
        Read a line without its trailing newline, or ``None`` at end of input.

        End of input is Ctrl-D on an empty line.
        """
        with rffi.scoped_str2charp(prompt) as ll_prompt:
            ll_line = self._readline(ll_prompt)
        if not ll_line:
            return None
        line = rffi.charp2str(ll_line)
        c_free(rffi.cast(rffi.VOIDP, ll_line))
        return line

    def _install_compentry(self):
        try:
            slot = dlsym_slot(
                self._handle, RL_COMPENTRY, "rl_completion_entry_function",
            )
        except KeyError:
            return False
        self._compentry_slot = slot
        slot[0] = llhelper(RL_COMPENTRY, _completion_generator)
        return True

    def enable_completion(self, matcher):
        """Install TAB completion driven by bare function ``matcher(prefix) -> [str]``."""
        if not self._install_compentry():
            return
        _completion.completer = None
        _completion.matches = []
        _completion.matcher = matcher

    def enable_completer(self, completer):
        """Install TAB completion driven by a stateful :class:`Completer`."""
        if not self._install_compentry():
            return
        _completion.matcher = _no_matches
        _completion.matches = []
        _completion.completer = completer

    def add_history(self, line):
        if line == self._last_history:
            return
        self._last_history = line
        with rffi.scoped_str2charp(line) as ll_line:
            self._add_history(ll_line)

    def load_history(self):
        if not self._read_history or not self._history_path:
            return
        with rffi.scoped_str2charp(self._history_path) as ll_path:
            self._read_history(ll_path)

    def save_history(self):
        if not self._write_history or not self._history_path:
            return
        with rffi.scoped_str2charp(self._history_path) as ll_path:
            self._write_history(ll_path)
            if self._truncate_history:
                self._truncate_history(ll_path, rffi.cast(rffi.INT, HISTORY_MAX))


def try_open(history_path="", app_name=None):
    """
    Open the first available line-editing library, or ``None`` if none load.

    If ``history_path`` is non-empty, history is loaded/saved at that path.
    Otherwise, if ``app_name`` is given, history defaults to
    ``<user_cache_dir(app_name)>/history``.
    """
    null_history = lltype.nullptr(RL_HISTORY_FILE.TO)
    null_truncate = lltype.nullptr(RL_TRUNCATE_FILE.TO)
    for name in _CANDIDATES:
        try:
            handle = dlopen(name, RTLD_NOW)
        except DLOpenError:
            continue

        try:
            readline = dlsym_as(handle, RL_READLINE, "readline")
            add_history = dlsym_as(handle, RL_ADD_HISTORY, "add_history")
        except KeyError:
            dlclose(handle)
            continue

        read_history = null_history
        write_history = null_history
        truncate_history = null_truncate
        try:
            read_history = dlsym_as(handle, RL_HISTORY_FILE, "read_history")
            write_history = dlsym_as(handle, RL_HISTORY_FILE, "write_history")
        except KeyError:
            read_history = null_history
            write_history = null_history
        try:
            truncate_history = dlsym_as(
                handle, RL_TRUNCATE_FILE, "history_truncate_file",
            )
        except KeyError:
            truncate_history = null_truncate

        # libedit emulates the readline API but provides the native editline
        # entry points too; GNU readline does not. The two disagree on prompt
        # escape handling, so pick the matching prompt assembler here.
        format_prompt = (
            _bare_prompt if has_symbol(handle, "el_init") else _marked_prompt
        )

        _set_ctype_locale()
        return LineEditor(
            handle,
            readline,
            add_history,
            read_history,
            write_history,
            truncate_history,
            _resolve_history_path(history_path, app_name),
            format_prompt,
        )
    return None
