"""
Syntax-highlighted token streams, span-underlined diagnostics, and stream/buffer
token writers for RPython.
"""

from __future__ import absolute_import

from functools import wraps

from rpython.rlib.rstring import StringBuilder

from rpylean._rlib.rcli import UsageError
from rpylean._rlib.rterminal import ANSI_RESET, ansi_fg_rgb
from rpylean._rlib.rutf8 import codepoint_count


class Token(object):
    """A syntactic category tag for pretty-printed output."""

    _attrs_ = ['name', 'ansi_prefix']

    def __init__(self, name, default_color=None, bold=False):
        self.name = name
        self.ansi_prefix = ansi_fg_rgb(default_color, bold)

    def emit(self, text):
        """Produce a ``(str, str)`` pair for use in a token stream."""
        return (self.name, text)

    def __repr__(self):
        return "Token(%r)" % self.name


#: Default unstyled token category.
PLAIN = Token("plain")

#: Sentinel indicating no span is present on a ``Diagnostic``.
NO_SPAN = (-1, -1)


def build_theme(tokens):
    """Build a ``{tag_name: ansi_prefix}`` theme dict from ``Token`` instances."""
    theme = {}
    for token in tokens:
        prefix = token.ansi_prefix
        if prefix is not None:
            theme[token.name] = prefix
    return theme


def formatter(tag_text_to_str):
    """Lift a ``(tag, text) -> str`` function into a token-stream formatter."""
    @wraps(tag_text_to_str)
    def format(tokens):
        return "".join([tag_text_to_str(tag, text) for tag, text in tokens])

    return format


@formatter
def FORMAT_PLAIN(tag, text):
    return text


def make_color_formatter(theme):
    """Build an RPython-compatible ANSI color formatter for ``theme``."""
    @formatter
    def format_color(tag, text):
        if tag not in theme:
            return text
        return theme[tag] + text + ANSI_RESET

    return format_color


class Diagnostic(object):
    """
    A token list paired with an optional span and message for diagnostics.

    ``tokens`` is a plain token list (list of ``(tag, text)`` pairs).
    ``span`` is a ``(start, end)`` pair of token indices into ``tokens``
    delimiting the subexpression to underline, or ``NO_SPAN`` when there is
    no underline.
    ``message`` is a token list for the diagnostic message shown below
    the caret underline.
    """

    _attrs_ = ['tokens', 'span', 'message']

    def __init__(self, tokens, span, message):
        self.tokens = tokens
        self.span = span
        self.message = message

    def __str__(self):
        return self.format_with(FORMAT_PLAIN)

    def format_with(self, fmt):
        """
        Render this diagnostic into a string using the given formatter.

        When a span is present, a ``^^^^`` caret line is inserted below each
        output line that overlaps the span.  The diagnostic message is
        attached (indented to the caret column) after the last caret line.
        Lines after the last span line are omitted so that content rendered
        after the marked expression does not dangle below the message.
        """
        tokens = self.tokens
        span = self.span
        message = self.message

        if span == NO_SPAN:
            return fmt(tokens) + fmt(message)

        span_start_idx, span_end_idx = span

        # Render line by line, tracking which lines contain the span.
        # Format each line fragment separately so ANSI codes never cross
        # newlines or bleed into caret lines.
        lines = []          # completed rendered lines
        current = []        # buffer for the current line
        line_extents = []   # per line: list of (start_col, end_col)

        in_span = False
        span_start_col = 0
        current_extents = []
        col = 0             # plain-text column

        for i, (tag, text) in enumerate(tokens):
            if i == span_start_idx:
                in_span = True
                span_start_col = col

            if in_span and i == span_end_idx:
                in_span = False
                current_extents.append((span_start_col, col))

            plain_parts = text.split("\n")
            for p, plain_part in enumerate(plain_parts):
                if p > 0:
                    if in_span:
                        current_extents.append((span_start_col, col))
                    lines.append("".join(current))
                    line_extents.append(list(current_extents))
                    current = []
                    current_extents = []
                    col = 0
                    if in_span:
                        span_start_col = 0
                if plain_part:
                    current.append(fmt([(tag, plain_part)]))
                    col += codepoint_count(plain_part)

        if in_span:
            current_extents.append((span_start_col, col))
        lines.append("".join(current))
        line_extents.append(list(current_extents))

        # Find the last line with a span extent to attach the message.
        last_span_line = -1
        for j in range(len(lines) - 1, -1, -1):
            if line_extents[j]:
                last_span_line = j
                break
        if last_span_line == -1:
            return fmt(tokens) + fmt(message)

        # Build output, inserting caret lines after spanned lines.
        result_parts = []
        for j, line in enumerate(lines):
            extents = line_extents[j]
            result_parts.append(line)
            if extents:
                leftmost = extents[0][0]
                rightmost = extents[0][1]
                for s, e in extents:
                    if s < leftmost:
                        leftmost = s
                    if e > rightmost:
                        rightmost = e
                caret_width = rightmost - leftmost
                if caret_width < 1:
                    caret_width = 1
                indent_str = " " * leftmost
                result_parts.append("\n")
                result_parts.append(indent_str)
                result_parts.append("^" * caret_width)
                if j == last_span_line:
                    if message:
                        # Split raw message tokens on newlines before formatting
                        # so leading "\n" stripping and per-line indentation
                        # never split ANSI escape sequences.
                        msg_lines = [[]]
                        stripped_leading = False
                        for mtag, mtext in message:
                            if not stripped_leading and mtext:
                                stripped_leading = True
                                if mtext.startswith("\n"):
                                    mtext = mtext[1:]
                            parts = mtext.split("\n")
                            for p, part in enumerate(parts):
                                if p > 0:
                                    msg_lines.append([])
                                if part:
                                    msg_lines[-1].append((mtag, part))
                        for msg_line_tokens in msg_lines:
                            result_parts.append("\n")
                            result_parts.append(indent_str)
                            if msg_line_tokens:
                                result_parts.append(fmt(msg_line_tokens))
                    break
            if j < len(lines) - 1:
                result_parts.append("\n")

        return "".join(result_parts)


class _TokenWriterBase(object):
    """Base token writer shared by stream-backed and buffered writers."""

    _attrs_ = ['formatter']

    def __init__(self, formatter=FORMAT_PLAIN):
        self.formatter = formatter

    def _write_raw(self, string):
        raise NotImplementedError

    def write(self, tokens):
        """Render tokens and write to output."""
        self._write_raw(self.formatter(tokens))

    def writeline(self, tokens):
        """Render tokens and write to output followed by a newline."""
        self.write(tokens)
        self._write_raw("\n")

    def writeline_diagnostic(self, diagnostic):
        """Render a ``Diagnostic`` and write a newline."""
        self._write_raw(diagnostic.format_with(self.formatter))
        self._write_raw("\n")

    def write_plain(self, string):
        """Write a plain string to the output."""
        assert string is not None
        self._write_raw(string)

    def flush(self):
        """Flush any buffered output."""


class TokenWriter(_TokenWriterBase):
    """A stream paired with a formatter, knowing how to write token streams."""

    _attrs_ = ['stream']

    def __init__(self, stream, formatter=FORMAT_PLAIN):
        _TokenWriterBase.__init__(self, formatter)
        self.stream = stream

    def _write_raw(self, string):
        self.stream.write(string)

    def flush(self):
        """Flush the underlying stream's buffers."""
        self.stream.flush()


class BufferTokenWriter(_TokenWriterBase):
    """An in-memory token writer backed by a ``StringBuilder``."""

    _attrs_ = ['_buf']

    def __init__(self, formatter=FORMAT_PLAIN):
        _TokenWriterBase.__init__(self, formatter)
        self._buf = StringBuilder()

    def _write_raw(self, string):
        self._buf.append(string)

    def reset(self):
        if self._buf.getlength() > 0:
            self._buf = StringBuilder()

    def getvalue(self):
        return self._buf.build()


def writer_from_arg(string, stream, color_formatter):
    """Create a ``TokenWriter`` from a CLI ``--color`` argument (auto|yes|no)."""
    if not string or string == "auto":
        fmt = color_formatter if stream.isatty() else FORMAT_PLAIN
    elif string == "yes":
        fmt = color_formatter
    elif string == "no":
        fmt = FORMAT_PLAIN
    else:
        raise UsageError("Unknown color choice: %s" % (string,))
    return TokenWriter(stream, fmt)
