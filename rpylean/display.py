"""
Public display facade: pretty-printing, token streams, formatting width,
printers, and kernel tracing.
"""

from rpylean._display._format import (  # noqa: F401
    DEFAULT_WIDTH,
    set_render_width,
    using_render_budget,
)
from rpylean._display._pretty import (  # noqa: F401
    decl_tokens,
    expr_tokens,
    name_tokens,
)
from rpylean._display._printers import Printer  # noqa: F401
from rpylean._display._tokens import (  # noqa: F401
    BufferTokenWriter,
    DECL_NAME,
    DEFAULT_THEME,
    Diagnostic,
    ERROR,
    FORMAT_COLOR,
    FORMAT_PLAIN,
    LITERAL,
    MESSAGE,
    NO_SPAN,
    PLAIN,
    PROMPT,
    PUNCT,
    writer_from_arg,
)
from rpylean._display._tracer import StreamTracer, Tracer  # noqa: F401
