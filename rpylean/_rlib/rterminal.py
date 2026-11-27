"""
Terminal helpers for RPython: width detection via ``ioctl(TIOCGWINSZ)`` and
24-bit ANSI SGR escape formatting.
"""

from __future__ import absolute_import

from rpython.rtyper.lltypesystem import lltype, rffi
from rpython.rtyper.tool import rffi_platform
from rpython.translator.tool.cbuild import ExternalCompilationInfo

#: ANSI SGR reset escape sequence.
ANSI_RESET = "\033[0m"


def ansi_fg_rgb(hex_color, bold=False):
    """
    Build a 24-bit ANSI foreground colour escape prefix from a 6-digit hex
    RGB string (e.g. ``"569cd6"``), or ``None`` if ``hex_color`` is ``None``.
    """
    if hex_color is None:
        return None
    if len(hex_color) != 6:
        raise ValueError("expected 6-digit hex RGB color")
    r = int(hex_color[0:2], 16)
    g = int(hex_color[2:4], 16)
    b = int(hex_color[4:6], 16)
    if bold:
        return "\033[1;38;2;%d;%d;%dm" % (r, g, b)
    return "\033[38;2;%d;%d;%dm" % (r, g, b)

_eci = ExternalCompilationInfo(includes=["sys/ioctl.h", "unistd.h"])


class _CConfig(object):
    _compilation_info_ = _eci
    TIOCGWINSZ = rffi_platform.DefinedConstantInteger("TIOCGWINSZ")


# `DefinedConstantInteger` resolves to the platform's value at translation
# time, or `None` where the macro is absent (e.g. Windows). Fall back to 0
# so the `ioctl` argument stays a plain int; `terminal_width` guards on it.
_TIOCGWINSZ = rffi_platform.configure(_CConfig)["TIOCGWINSZ"] or 0

# `struct winsize` from <sys/ioctl.h>; only `ws_col` interests us.
_WINSIZE = rffi.CStruct(
    "winsize",
    ("ws_row", rffi.USHORT),
    ("ws_col", rffi.USHORT),
    ("ws_xpixel", rffi.USHORT),
    ("ws_ypixel", rffi.USHORT),
)

# `ioctl` is variadic (`int ioctl(int, unsigned long, ...)`). Passing
# `natural_arity=2` matches the C ABI on platforms (e.g. macOS arm64) where
# variadic arguments are passed on the stack.
_c_ioctl = rffi.llexternal(
    "ioctl", [rffi.INT, rffi.ULONG, rffi.VOIDP], rffi.INT,
    compilation_info=_eci, save_err=rffi.RFFI_SAVE_ERRNO, natural_arity=2,
)


def terminal_width(fd):
    """
    The width in columns of the terminal on file descriptor ``fd``, or
    ``-1`` if it cannot be determined.
    """
    if _TIOCGWINSZ == 0:
        return -1
    ws = lltype.malloc(_WINSIZE, flavor="raw")
    try:
        rc = _c_ioctl(fd, rffi.cast(rffi.ULONG, _TIOCGWINSZ),
                      rffi.cast(rffi.VOIDP, ws))
        if rc != 0:
            return -1
        col = rffi.getintfield(ws, "c_ws_col")
        if col <= 0:
            return -1
        return col
    finally:
        lltype.free(ws, flavor="raw")
