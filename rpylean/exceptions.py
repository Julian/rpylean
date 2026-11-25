from __future__ import print_function

from rpylean._tokens import (
    DECL_NAME,
    Diagnostic,
    ERROR,
    FORMAT_PLAIN,
    LITERAL,
    MESSAGE,
    NO_SPAN,
    PLAIN,
    PUNCT,
)


class ExportError(Exception):
    """
    Something is wrong with the export file.
    """

    _attrs_ = []

    def __str__(self):
        return FORMAT_PLAIN(self.tokens())

    def tokens(self):
        """
        Return a token list describing this error.  Must be overridden.
        """
        raise NotImplementedError


class MalformedLine(ExportError):
    """
    A line in the export file doesn't parse.
    """

    _attrs_ = ['message']

    def __init__(self, message):
        self.message = message

    def tokens(self):
        return [
            ERROR.emit("Malformed export line: "),
            PLAIN.emit(self.message),
        ]


class AlreadyDeclared(ExportError):
    """
    A declaration already exists in the environment.
    """

    _attrs_ = ['name', 'reason']

    def __init__(self, name, constants):
        self.name = name
        reason = [ERROR.emit("already declared as ")] + (
            constants[name].tokens(constants)
        )
        self.reason = reason

    def tokens(self):
        return [
            ERROR.emit("Invalid declaration "),
            DECL_NAME.emit(self.name.str()),
            PLAIN.emit(": "),
        ] + self.reason


class DuplicateLevels(ExportError):
    """
    A declaration has duplicate level parameters.
    """

    _attrs_ = ['name', 'levels', 'duplicate']

    def __init__(self, name, levels, duplicate):
        self.name = name
        self.levels = levels
        self.duplicate = duplicate

    def tokens(self):
        level_strs = ", ".join([l.str() for l in self.levels])
        return [
            ERROR.emit("Invalid declaration "),
            DECL_NAME.emit(
                "%s.{%s}" % (self.name.str(), level_strs),
            ),
            PLAIN.emit(": "),
            ERROR.emit("duplicate level parameter "),
            DECL_NAME.emit(self.duplicate.str()),
        ]


class ReflexiveKError(ExportError):
    """
    A reflexive inductive type has a bad recursor.

    Reflexive inductive types cannot support K-like reduction, which
    requires a single constructor with 0 arguments.
    """

    _attrs_ = ['name', 'rec_name']

    def __init__(self, name, rec_name):
        self.name = name
        self.rec_name = rec_name

    def tokens(self):
        return [
            ERROR.emit("Invalid declaration "),
            DECL_NAME.emit(self.name.str()),
            PLAIN.emit(": "),
            ERROR.emit("declaration is reflexive but recursor "),
            DECL_NAME.emit(self.rec_name.str()),
            ERROR.emit(" claims to support k-like reduction"),
        ]


class UnknownQuotient(ExportError):
    """
    An unknown quotient declaration was found.

    Only a specific set of Quot declarations are expected and known compatible
    with Lean's type theory.
    """

    _attrs_ = ['name', 'type']

    def __init__(self, name, type):
        self.name = name
        self.type = type

    def tokens(self):
        return [
            ERROR.emit("Unknown quotient declaration: "),
            DECL_NAME.emit(self.name.str()),
        ]


class W_Error(Exception):
    """
    An exception which might happen at (rpylean) runtime.
    """

    _attrs_ = []

    def __str__(self):
        """
        Show our runtime message when we're raised in Python-land.
        """
        return FORMAT_PLAIN(self.tokens())

    def tokens(self):
        """
        Return a token list describing this error.  Must be overridden.
        """
        raise NotImplementedError

    def write_to(self, writer):
        """Write this error to a TokenWriter."""
        writer.writeline(self.tokens())

    def diagnostic_in(self, declaration, declarations):
        """A ``Diagnostic`` for this error within the given declaration."""
        tokens = [DECL_NAME.emit(declaration.name.str()), PLAIN.emit(" : ")]
        tokens += declaration.type.tokens(declarations)
        message = [PLAIN.emit("\n")] + self.tokens()
        return Diagnostic(tokens, NO_SPAN, message)


class W_InvalidDeclaration(W_Error):
    """
    A type-checking error attributed to a specific declaration.
    """

    _attrs_ = ['declaration', 'inner', 'declarations']

    def __init__(self, declaration, inner, declarations):
        self.declaration = declaration
        self.inner = inner
        self.declarations = declarations

    def as_diagnostic(self):
        """Return this error as a ``Diagnostic`` with declaration context."""
        return self.inner.diagnostic_in(self.declaration, self.declarations)

    def _render_diagnostic(self):
        from rpylean.objects import _RENDER_BUDGET, _DIAGNOSTIC_RENDER_LIMIT
        _RENDER_BUDGET.remaining = _DIAGNOSTIC_RENDER_LIMIT
        try:
            return self.as_diagnostic()
        finally:
            _RENDER_BUDGET.remaining = -1

    def tokens(self):
        d = self._render_diagnostic()
        return d.tokens + d.message

    def write_to(self, writer):
        """Write this error as a diagnostic with declaration context."""
        writer.writeline_diagnostic(self._render_diagnostic())


class UnknownDeclaration(W_Error):
    """
    A constant refers to a name that the environment does not declare.
    """

    _attrs_ = ['name']

    def __init__(self, name):
        self.name = name

    def tokens(self):
        return [
            ERROR.emit("unknown declaration "),
            DECL_NAME.emit(self.name.str()),
        ]


class LooseBoundVariable(W_Error):
    """
    An expression contains an unbound de Bruijn variable.
    """

    _attrs_ = ['bvar_id']

    def __init__(self, bvar_id):
        self.bvar_id = bvar_id

    def tokens(self):
        return [
            ERROR.emit("loose bound variable #%d" % self.bvar_id),
        ]


class UndeclaredLevelParam(W_Error):
    """
    A declaration mentions a universe parameter not listed in its levelParams.
    """

    _attrs_ = ['param']

    def __init__(self, param):
        self.param = param

    def tokens(self):
        return [
            ERROR.emit("undeclared universe parameter "),
            DECL_NAME.emit(self.param.str()),
        ]


class IncorrectLevelCount(W_Error):
    """
    A constant is instantiated with the wrong number of universe levels.
    """

    _attrs_ = ['name', 'expected', 'got']

    def __init__(self, name, expected, got):
        self.name = name
        self.expected = expected
        self.got = got

    def tokens(self):
        return [
            ERROR.emit("incorrect number of universe levels for "),
            DECL_NAME.emit(self.name.str()),
            ERROR.emit(
                ": expected %d, got %d" % (self.expected, self.got)
            ),
        ]


class InvalidProjection(W_Error):
    """
    A projection expression is invalid.
    """

    _attrs_ = ['struct_name', 'field_index', 'expr', '_suffix']

    def __init__(self, struct_name, field_index, expr, suffix_tokens):
        self.struct_name = struct_name
        self.field_index = field_index
        self.expr = expr
        self._suffix = suffix_tokens

    def tokens(self):
        return [
            ERROR.emit("invalid projection "),
            DECL_NAME.emit(self.struct_name.str()),
            PUNCT.emit("."),
            LITERAL.emit("%d" % self.field_index),
            ERROR.emit(": "),
        ] + self._suffix

    def diagnostic_in(self, declaration, declarations):
        if self.expr is not None:
            span_holder = [NO_SPAN]
            tokens = declaration.tokens(
                declarations, mark=self.expr, span_holder=span_holder,
            )
            if span_holder[0] != NO_SPAN:
                message = [MESSAGE.emit("\n")] + self._suffix
                return Diagnostic(tokens, span_holder[0], message)
            # Exact subexpression not found (e.g. nested lambdas);
            # fall back to marking the whole declaration value.
            value = declaration.w_kind.get_delta_reduce_target()
            if value is not None:
                span_holder = [NO_SPAN]
                tokens = declaration.tokens(
                    declarations, mark=value, span_holder=span_holder,
                )
                if span_holder[0] != NO_SPAN:
                    message = [MESSAGE.emit("\n")] + self.tokens()
                    return Diagnostic(tokens, span_holder[0], message)
        return W_Error.diagnostic_in(self, declaration, declarations)

    @staticmethod
    def not_a_structure(struct_name, field_index, num_constructors, expr):
        """The projection target is not a single-constructor inductive."""
        n = num_constructors
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                DECL_NAME.emit(struct_name.str()),
                ERROR.emit(
                    " is not a structure (it has %d constructor%s)"
                    % (n, "s" if n != 1 else "")
                ),
            ],
        )

    @staticmethod
    def unknown_structure(struct_name, field_index, expr):
        """The projection names a structure not in the environment."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                ERROR.emit("unknown structure "),
                DECL_NAME.emit(struct_name.str()),
            ],
        )

    @staticmethod
    def mismatched_structure(struct_name, field_index, actual_name, expr):
        """The projected value's type is a different structure."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                ERROR.emit("expected a value of type "),
                DECL_NAME.emit(struct_name.str()),
                ERROR.emit(", got one of type "),
                DECL_NAME.emit(actual_name.str()),
            ],
        )

    @staticmethod
    def not_a_structure_type(struct_name, field_index, expr):
        """The projected value's type is not headed by a constant."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                ERROR.emit("the projected value's type is not "),
                DECL_NAME.emit(struct_name.str()),
            ],
        )

    @staticmethod
    def not_an_inductive(struct_name, field_index, expr):
        """The projection names something which isn't an inductive type."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                DECL_NAME.emit(struct_name.str()),
                ERROR.emit(" is not an inductive type"),
            ],
        )

    @staticmethod
    def out_of_bounds(struct_name, field_index, num_fields, expr):
        """The field index exceeds the number of fields in the structure."""
        if num_fields == 0:
            info = "no fields"
        elif num_fields == 1:
            info = "only 1 field"
        else:
            info = "only %d fields" % num_fields
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [ERROR.emit("%s has %s" % (struct_name.str(), info))],
        )

    @staticmethod
    def non_prop_field(struct_name, field_index, expr):
        """The field is not propositional but the structure is Prop-valued."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                ERROR.emit(
                    "cannot project a non-propositional field"
                    " from a propositional structure"
                )
            ],
        )

    @staticmethod
    def indexed_structure(struct_name, field_index, num_indices, expr):
        """The inductive type has indices and does not support projections."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                DECL_NAME.emit(struct_name.str()),
                ERROR.emit(
                    " is not a structure (it has %d %s)"
                    % (num_indices, "index" if num_indices == 1 else "indices")
                ),
            ],
        )

    @staticmethod
    def param_count_mismatch(struct_name, field_index, expected, got, expr):
        """The projected value's type does not have the structure's parameter count."""
        return InvalidProjection(
            struct_name,
            field_index,
            expr,
            [
                DECL_NAME.emit(struct_name.str()),
                ERROR.emit(
                    " expects %d parameter%s, got %d"
                    % (expected, "" if expected == 1 else "s", got)
                ),
            ],
        )


class WallTimeExceeded(W_Error):
    """
    The maximum wall-clock time was exceeded for a declaration. Sampled
    from `def_eq` every 1024 calls, so the actual elapsed time at raise
    may overshoot the limit by however long a single sub-WHNF takes.
    """

    _attrs_ = ['declaration', 'elapsed', 'max_wall_time']

    def __init__(self, declaration, elapsed, max_wall_time):
        self.declaration = declaration
        self.elapsed = elapsed
        self.max_wall_time = max_wall_time

    def tokens(self):
        return [
            PLAIN.emit("in "),
            DECL_NAME.emit(self.declaration.name.str()),
            ERROR.emit(
                "\nwall-time limit exceeded (%fs elapsed, limit %fs)"
                % (self.elapsed, self.max_wall_time)
            ),
        ]


class MemoryExceeded(W_Error):
    """
    The memory limit was exceeded while checking a declaration —
    either the live heap or the declaration's growth of the process
    footprint high-water mark crossed it. Sampled together with the
    wall-time check, so the value at raise may overshoot the limit by
    whatever a single sampling window allocates.
    """

    _attrs_ = ['declaration', 'used', 'max_memory']

    def __init__(self, declaration, used, max_memory):
        self.declaration = declaration
        self.used = used
        self.max_memory = max_memory

    def tokens(self):
        return [
            PLAIN.emit("in "),
            DECL_NAME.emit(self.declaration.name.str()),
            ERROR.emit(
                "\nmemory limit exceeded (%d MB, limit %d MB)"
                % (self.used // (1024 * 1024),
                   self.max_memory // (1024 * 1024))
            ),
        ]
