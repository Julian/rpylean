"""
General whitespace/key-order-agnostic NDJSON value skipper and expression
reference-count pre-scanner (fallback when SWAR compact matching misses).
"""

from rpylean._swar_parser import _prescan_chunk_fast
from rpylean.exceptions import MalformedLine


def _skip_value(cursor):
    """Skip any JSON value without allocating strings or lists."""
    cursor.skip_ws()
    if cursor.pos >= cursor.length:
        raise MalformedLine("unexpected end of input")
    c = cursor.line[cursor.pos]
    if c == '"':
        cursor.skip_string()
    elif c == '-' or ('0' <= c <= '9'):
        cursor.skip_number()
    elif c == 't':
        if not cursor.match_lit("true"):
            raise MalformedLine("expected true at pos %d" % cursor.pos)
    elif c == 'f':
        if not cursor.match_lit("false"):
            raise MalformedLine("expected false at pos %d" % cursor.pos)
    elif c == 'n':
        if not cursor.match_lit("null"):
            raise MalformedLine("expected null at pos %d" % cursor.pos)
    elif c == '[':
        cursor.pos += 1
        if cursor.maybe(']'):
            return
        while True:
            _skip_value(cursor)
            if cursor.maybe(']'):
                return
            cursor.expect(',')
    elif c == '{':
        cursor.pos += 1
        if cursor.maybe('}'):
            return
        while True:
            cursor.skip_string()
            cursor.expect(':')
            _skip_value(cursor)
            if cursor.maybe('}'):
                return
            cursor.expect(',')
    else:
        raise MalformedLine("unsupported value at pos %d" % cursor.pos)


# ---- General expression refcount pre-scanner -----------------------------

def _prescan_expr_value(cursor, counts, ks, ke):
    if cursor.span_eq(ks, ke, "bvar") or cursor.span_eq(ks, ke, "sort"):
        cursor.read_int()
        return
    if cursor.span_eq(ks, ke, "natVal") or cursor.span_eq(ks, ke, "strVal"):
        cursor.skip_string()
        return
    if cursor.span_eq(ks, ke, "const"):
        _skip_value(cursor)
        return
    if cursor.span_eq(ks, ke, "app"):
        cursor.expect('{')
        fn_eidx = 0
        arg_eidx = 0
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "fn"):
                fn_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "arg"):
                arg_eidx = cursor.read_int()
            else:
                raise MalformedLine("unexpected key in app")
            if cursor.maybe('}'):
                counts.bump(fn_eidx)
                counts.bump(arg_eidx)
                return
            cursor.expect(',')
    if cursor.span_eq(ks, ke, "lam") or cursor.span_eq(ks, ke, "forallE"):
        cursor.expect('{')
        type_eidx = 0
        body_eidx = 0
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "type"):
                type_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "body"):
                body_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "binderInfo"):
                cursor.skip_string()
            elif cursor.span_eq(s, e, "name"):
                cursor.read_int()
            else:
                raise MalformedLine("unexpected key in binder")
            if cursor.maybe('}'):
                counts.bump(type_eidx)
                counts.bump(body_eidx)
                return
            cursor.expect(',')
    if cursor.span_eq(ks, ke, "letE"):
        cursor.expect('{')
        type_eidx = 0
        value_eidx = 0
        body_eidx = 0
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "type"):
                type_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "value"):
                value_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "body"):
                body_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "name"):
                cursor.read_int()
            elif cursor.span_eq(s, e, "nondep"):
                _skip_value(cursor)
            else:
                raise MalformedLine("unexpected key in letE")
            if cursor.maybe('}'):
                counts.bump(type_eidx)
                counts.bump(value_eidx)
                counts.bump(body_eidx)
                return
            cursor.expect(',')
    if cursor.span_eq(ks, ke, "proj"):
        cursor.expect('{')
        struct_eidx = 0
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "struct"):
                struct_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "idx") or cursor.span_eq(s, e, "typeName"):
                cursor.read_int()
            else:
                raise MalformedLine("unexpected key in proj")
            if cursor.maybe('}'):
                counts.bump(struct_eidx)
                return
            cursor.expect(',')
    if cursor.span_eq(ks, ke, "mdata"):
        cursor.expect('{')
        expr_eidx = -1
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "expr"):
                expr_eidx = cursor.read_int()
            elif cursor.span_eq(s, e, "data"):
                _skip_value(cursor)
            else:
                raise MalformedLine("unexpected key in mdata")
            if cursor.maybe('}'):
                if expr_eidx < 0:
                    raise MalformedLine("mdata missing `expr`")
                counts.bump(expr_eidx)
                return
            cursor.expect(',')
    raise MalformedLine("unknown expr discriminator")


def _prescan_decl(cursor, counts, has_value):
    cursor.expect('{')
    type_eidx = 0
    value_eidx = 0
    while True:
        s, e = cursor.read_key_span()
        if cursor.span_eq(s, e, "type"):
            type_eidx = cursor.read_int()
        elif has_value and cursor.span_eq(s, e, "value"):
            value_eidx = cursor.read_int()
        else:
            _skip_value(cursor)
        if cursor.maybe('}'):
            cursor.expect('}')
            counts.bump(type_eidx)
            if has_value:
                counts.bump(value_eidx)
            return
        cursor.expect(',')


def _prescan_recursor_record(cursor, counts):
    cursor.expect('{')
    type_eidx = 0
    while True:
        s, e = cursor.read_key_span()
        if cursor.span_eq(s, e, "type"):
            type_eidx = cursor.read_int()
        elif cursor.span_eq(s, e, "rules"):
            cursor.expect('[')
            if not cursor.maybe(']'):
                while True:
                    cursor.expect('{')
                    rhs_eidx = 0
                    while True:
                        rs, re_ = cursor.read_key_span()
                        if cursor.span_eq(rs, re_, "rhs"):
                            rhs_eidx = cursor.read_int()
                        else:
                            _skip_value(cursor)
                        if cursor.maybe('}'):
                            counts.bump(rhs_eidx)
                            break
                        cursor.expect(',')
                    if cursor.maybe(']'):
                        break
                    cursor.expect(',')
        else:
            _skip_value(cursor)
        if cursor.maybe('}'):
            counts.bump(type_eidx)
            return
        cursor.expect(',')


def _prescan_type_array(cursor, counts):
    cursor.expect('[')
    if cursor.maybe(']'):
        return
    while True:
        cursor.expect('{')
        type_eidx = 0
        while True:
            s, e = cursor.read_key_span()
            if cursor.span_eq(s, e, "type"):
                type_eidx = cursor.read_int()
            else:
                _skip_value(cursor)
            if cursor.maybe('}'):
                counts.bump(type_eidx)
                break
            cursor.expect(',')
        if cursor.maybe(']'):
            return
        cursor.expect(',')


def _prescan_inductive(cursor, counts):
    cursor.expect('{')
    while True:
        s, e = cursor.read_key_span()
        if cursor.span_eq(s, e, "types") or cursor.span_eq(s, e, "ctors"):
            _prescan_type_array(cursor, counts)
        elif cursor.span_eq(s, e, "recs"):
            cursor.expect('[')
            if not cursor.maybe(']'):
                while True:
                    _prescan_recursor_record(cursor, counts)
                    if cursor.maybe(']'):
                        break
                    cursor.expect(',')
        else:
            _skip_value(cursor)
        if cursor.maybe('}'):
            cursor.expect('}')
            return
        cursor.expect(',')


def _prescan_line(cursor, counts):
    start = cursor.pos
    res = _prescan_chunk_fast(cursor.line, start, cursor.length, counts)
    if res >= 0:
        cursor.pos = res
        return
    cursor.pos = start
    _prescan_line_general(cursor, counts)


def _prescan_line_general(cursor, counts):
    cursor.expect('{')
    ks, ke = cursor.read_key_span()
    if cursor.span_eq(ks, ke, "in") or cursor.span_eq(ks, ke, "il"):
        return
    if cursor.span_eq(ks, ke, "ie"):
        eidx = cursor.read_int()
        cursor.expect(',')
        ds, de = cursor.read_key_span()
        _prescan_expr_value(cursor, counts, ds, de)
        cursor.expect('}')
        counts.ensure(eidx)
        return
    if cursor.span_eq(ks, ke, "thm") or cursor.span_eq(ks, ke, "def") or cursor.span_eq(ks, ke, "opaque"):
        _prescan_decl(cursor, counts, True)
        return
    if cursor.span_eq(ks, ke, "axiom") or cursor.span_eq(ks, ke, "quot"):
        _prescan_decl(cursor, counts, False)
        return
    if cursor.span_eq(ks, ke, "inductive"):
        _prescan_inductive(cursor, counts)
        return
    if cursor.span_eq(ks, ke, "rec"):
        _prescan_recursor_record(cursor, counts)
        cursor.expect('}')
        return
    _prescan_expr_value(cursor, counts, ks, ke)
    cursor.expect(',')
    cursor.expect_key("ie")
    eidx = cursor.read_int()
    cursor.expect('}')
    counts.ensure(eidx)
