"""
Lean/rpylean syntax-highlighting token palette built on ``rpylean._rlib.rtokens``.
"""

from rpylean._rlib.rtokens import (  # noqa: F401
    FORMAT_PLAIN,
    NO_SPAN,
    PLAIN,
    BufferTokenWriter,
    Diagnostic,
    Token,
    TokenWriter,
    build_theme,
    make_color_formatter,
    writer_from_arg as _writer_from_arg,
)

KEYWORD = Token("keyword", default_color="569cd6", bold=True)
TRACE = Token("trace", default_color="808080")
DECL_NAME = Token("decl.name", default_color="dcdcaa", bold=True)
BINDER_NAME = Token("binder.name", default_color="c586c0")
SORT = Token("sort", default_color="4ec9b0")
LITERAL = Token("literal", default_color="b5cea8")
LEVEL = Token("level", default_color="9cdcfe")
PUNCT = Token("punctuation", default_color="cccccc")
OPERATOR = Token("operator", default_color="d4d4d4", bold=True)

MESSAGE = Token("message", default_color="808080")
ERROR = Token("error", default_color="cc0000")

PROMPT = Token("prompt", default_color="908084")

#: Heat tokens for `--print dots` color coding. Buckets are log-scale on
#: elapsed wall time; see `_heat_level` in `rpylean._display._printers`.
HEAT_0 = Token("heat0", default_color="606060")            # dim grey
HEAT_1 = Token("heat1")                                    # default
HEAT_2 = Token("heat2", default_color="d7d75f")            # yellow
HEAT_3 = Token("heat3", default_color="ff8c00")            # orange
HEAT_4 = Token("heat4", default_color="ff5555", bold=True) # red bold

DEFAULT_THEME = build_theme([
    KEYWORD, TRACE, DECL_NAME, BINDER_NAME, SORT, LITERAL, LEVEL, PUNCT,
    OPERATOR, PLAIN, MESSAGE, ERROR, PROMPT,
    HEAT_0, HEAT_1, HEAT_2, HEAT_3, HEAT_4,
])

FORMAT_COLOR = make_color_formatter(DEFAULT_THEME)


def writer_from_arg(string, stream):
    """Create a token writer from a CLI ``--color`` argument using ``DEFAULT_THEME``."""
    return _writer_from_arg(string, stream, FORMAT_COLOR)
