from __future__ import print_function

from rpylean._display._format import using_render_budget
from rpylean._display._pretty import decl_tokens, expr_tokens, name_tokens
from rpylean._display._tokens import (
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
from rpylean.objects import Name, Opaque, SAFETY_UNSAFE, Theorem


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


class ExportVersionError(ExportError):
    """
    The export file version doesn't match one we know how to parse.
    """

    _attrs_ = ['got', 'expected']

    def __init__(self, got, expected):
        self.got = got
        self.expected = expected

    def tokens(self):
        return [
            ERROR.emit(
                "Expected export format version %s but got %s"
                % (
                    self.expected,
                    "no export metadata" if self.got is None else self.got,
                )
            ),
        ]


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

    _attrs_ = ['name', 'existing', 'constants']

    def __init__(self, name, constants):
        self.name = name
        self.existing = constants[name]
        self.constants = constants

    def tokens(self):
        with using_render_budget():
            reason = [ERROR.emit("already declared as ")] + (
                decl_tokens(self.existing, self.constants)
            )
        return [
            ERROR.emit("Invalid declaration "),
            DECL_NAME.emit(self.name.str()),
            PLAIN.emit(": "),
        ] + reason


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


def _render_budgeted(err):
    with using_render_budget():
        return err.as_diagnostic()


def _error_diagnostic(declaration, name, expr, prefix, message, declarations):
    """
    Build a ``Diagnostic`` for a type-checking error.

    When ``declaration`` is available, the full declaration is rendered
    with the offending ``expr`` span-marked.  Otherwise, a fallback
    showing ``prefix``, ``name``, and ``expr`` inline is used.
    """
    if declaration is not None:
        span_holder = [NO_SPAN]
        result = decl_tokens(
            declaration, declarations, mark=expr, span_holder=span_holder,
        )
        return Diagnostic(result, span_holder[0], message)
    if name is None:
        name = Name.ANONYMOUS
    result = [PLAIN.emit(prefix)]
    result += name_tokens(name, declarations)
    if expr is not None:
        result.append(PUNCT.emit(":\n  "))
        result += expr_tokens(expr, declarations)
    return Diagnostic(result, NO_SPAN, message)


class KernelError(Exception):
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
        tokens += expr_tokens(declaration.type, declarations)
        message = [PLAIN.emit("\n")] + self.tokens()
        return Diagnostic(tokens, NO_SPAN, message)


class InvalidDeclaration(KernelError):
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

    def tokens(self):
        d = _render_budgeted(self)
        return d.tokens + d.message

    def write_to(self, writer):
        """Write this error as a diagnostic with declaration context."""
        writer.writeline_diagnostic(_render_budgeted(self))


class UnknownDeclaration(KernelError):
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


class LooseBoundVariable(KernelError):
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


class UndeclaredLevelParam(KernelError):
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


class IncorrectLevelCount(KernelError):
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


class InvalidProjection(KernelError):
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
            tokens = decl_tokens(
                declaration, declarations, mark=self.expr,
                span_holder=span_holder,
            )
            if span_holder[0] != NO_SPAN:
                message = [MESSAGE.emit("\n")] + self._suffix
                return Diagnostic(tokens, span_holder[0], message)
            # Exact subexpression not found (e.g. nested lambdas);
            # fall back to marking the whole declaration value.
            kind = declaration.kind
            value = kind.get_delta_reduce_target()
            if value is None:
                if isinstance(kind, Theorem):
                    value = kind.value
                elif isinstance(kind, Opaque):
                    value = kind.value
            if value is not None:
                span_holder = [NO_SPAN]
                tokens = decl_tokens(
                    declaration, declarations, mark=value,
                    span_holder=span_holder,
                )
                if span_holder[0] != NO_SPAN:
                    message = [MESSAGE.emit("\n")] + self.tokens()
                    return Diagnostic(tokens, span_holder[0], message)
        return KernelError.diagnostic_in(self, declaration, declarations)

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


# ---- Type-checking errors (returned/raised by declaration checking) --------

class CheckError(KernelError):
    """
    Base class for type-checking errors returned by declaration checking.
    """

    _attrs_ = ['name', 'declaration', 'declarations']

    name = None
    declaration = None
    declarations = None

    def as_diagnostic(self):
        """Return this error as a ``Diagnostic``."""
        raise NotImplementedError

    def tokens(self):
        """Return a flat token list (without caret spans)."""
        d = _render_budgeted(self)
        return d.tokens + d.message

    def write_to(self, writer):
        """Write this error as a diagnostic with caret underlines."""
        writer.writeline_diagnostic(_render_budgeted(self))


class TypeMismatch(CheckError):
    """
    A term does not type check.
    """

    _attrs_ = ['term', 'expected_type', 'inferred_type']

    def __init__(self, declarations, term, expected_type, inferred_type, name=None):
        self.declarations = declarations
        self.term = term
        self.expected_type = expected_type
        self.inferred_type = inferred_type
        self.name = name

    def as_diagnostic(self):
        declarations = self.declarations
        message = [MESSAGE.emit("\nhas type\n  ")]
        message += expr_tokens(self.inferred_type, declarations)
        message += [MESSAGE.emit("\nbut is expected to have type\n  ")]
        message += expr_tokens(self.expected_type, declarations)
        return _error_diagnostic(
            self.declaration, self.name, self.term,
            "Type mismatch in ", message, declarations,
        )


class InvalidConstructorResult(CheckError):
    """
    A constructor's result type is not a valid application of its inductive.
    """

    _attrs_ = ['ctor_type']

    def __init__(self, declarations, ctor_type, name=None):
        self.declarations = declarations
        self.ctor_type = ctor_type
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit("\ninvalid return type")]
        return _error_diagnostic(
            self.declaration, self.name, self.ctor_type,
            "Invalid constructor ", message, self.declarations,
        )


class InvalidQuotient(CheckError):
    """
    A quotient declaration does not match Lean's fixed quotient signatures
    or prerequisites.
    """

    _attrs_ = ['reason', 'quot_type']

    def __init__(self, declarations, reason, quot_type, name=None):
        self.declarations = declarations
        self.reason = reason
        self.quot_type = quot_type
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit("\n" + self.reason)]
        return _error_diagnostic(
            self.declaration, self.name, self.quot_type,
            "Invalid quotient ", message, self.declarations,
        )


class ConstructorFieldCountMismatch(CheckError):
    """
    A constructor's declared num_fields does not match its type's binders.
    """

    _attrs_ = ['ctor_type', 'declared', 'actual']

    def __init__(self, declarations, ctor_type, declared, actual, name=None):
        self.declarations = declarations
        self.ctor_type = ctor_type
        self.declared = declared
        self.actual = actual
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit(
            "\nconstructor declares %d field%s"
            " but type has %d" % (
                self.declared,
                "s" if self.declared != 1 else "",
                self.actual,
            ),
        )]
        return _error_diagnostic(
            self.declaration, self.name, self.ctor_type,
            "Invalid constructor ", message, self.declarations,
        )


class InvalidRecursorRule(CheckError):
    """
    A recursor's rule doesn't match its inductive's structure: missing
    or extra rules, a rule whose `ctor` isn't a constructor of the
    inductive, or a mismatched `nfields`.
    """

    _attrs_ = ['summary']

    def __init__(self, declarations, summary, name=None):
        self.declarations = declarations
        self.summary = summary
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit("\n" + self.summary)]
        return _error_diagnostic(
            self.declaration, self.name, None,
            "Invalid recursor ", message, self.declarations,
        )


class InvalidInductive(CheckError):
    """
    An inductive block is one no recursor can be constructed for.
    """

    _attrs_ = ['summary']

    def __init__(self, declarations, summary, name=None):
        self.declarations = declarations
        self.summary = summary
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit("\n" + self.summary)]
        return _error_diagnostic(
            self.declaration, self.name, None,
            "Invalid inductive ", message, self.declarations,
        )


class NotYetDeclared(CheckError):
    """
    A declaration uses a constant not declared before it: a later
    declaration, or itself.
    """

    _attrs_ = ['const']

    def __init__(self, declarations, const, name=None):
        self.declarations = declarations
        self.const = const
        self.name = name

    def as_diagnostic(self):
        message = [MESSAGE.emit(
            "\n`%s` is not yet declared" % (self.const.name.str(),),
        )]
        return _error_diagnostic(
            self.declaration, self.name, self.const,
            "Invalid declaration ", message, self.declarations,
        )


class UnsafeReference(CheckError):
    """
    A declaration uses a constant less safe than itself: a safe one
    uses something partial or unsafe, or a partial one uses something
    unsafe.
    """

    _attrs_ = ['const', 'target_safety']

    def __init__(self, declarations, const, target_safety, name=None):
        self.declarations = declarations
        self.const = const
        self.target_safety = target_safety
        self.name = name

    def as_diagnostic(self):
        target = self.const.name.str()
        if self.target_safety == SAFETY_UNSAFE:
            summary = (
                "\n`%s` is unsafe; only an unsafe declaration may use it"
                % (target,)
            )
        else:
            summary = (
                "\n`%s` is partial; a safe declaration may not use it"
                % (target,)
            )
        message = [MESSAGE.emit(summary)]
        return _error_diagnostic(
            self.declaration, self.name, self.const,
            "Invalid declaration ", message, self.declarations,
        )


class NonPositiveOccurrence(CheckError):
    """
    A constructor field type has the inductive in a non-positive position.
    """

    _attrs_ = ['field_type', 'field_number']

    def __init__(self, declarations, field_type, field_number, name=None):
        self.declarations = declarations
        self.field_type = field_type
        self.field_number = field_number
        self.name = name

    def as_diagnostic(self):
        message = [
            MESSAGE.emit(
                "\narg #%d has a non-positive occurrence of the datatype"
                " being declared" % self.field_number,
            ),
        ]
        return _error_diagnostic(
            self.declaration, self.name, self.field_type,
            "Invalid constructor ", message, self.declarations,
        )


class NotASort(CheckError):
    """
    An expression does not have a Sort (Type or Prop) as its type.
    """

    _attrs_ = ['expr', 'inferred_type']

    def __init__(self, declarations, expr, inferred_type, name=None):
        self.declarations = declarations
        self.expr = expr
        self.inferred_type = inferred_type
        self.name = name

    def as_diagnostic(self):
        declarations = self.declarations
        message = [MESSAGE.emit("\nhas type\n  ")]
        message += expr_tokens(self.inferred_type, declarations)
        message += [MESSAGE.emit("\nbut is expected to be a Sort (Type or Prop)")]
        return _error_diagnostic(
            self.declaration, self.name, self.expr,
            "in ", message, declarations,
        )


class NotAProp(CheckError):
    """
    The type of a theorem is not a proposition (Sort 0).
    """

    _attrs_ = ['expr', 'inferred_sort']

    def __init__(self, declarations, expr, inferred_sort, name=None):
        self.declarations = declarations
        self.expr = expr
        self.inferred_sort = inferred_sort
        self.name = name

    def as_diagnostic(self):
        declarations = self.declarations
        message = [MESSAGE.emit("\nhas sort\n  ")]
        message += expr_tokens(self.inferred_sort, declarations)
        message += [MESSAGE.emit(
            "\nbut the type of a theorem must be a proposition (Prop)",
        )]
        return _error_diagnostic(
            self.declaration, self.name, self.expr,
            "in ", message, declarations,
        )


class NotAFunction(CheckError):
    """
    A non-function expression is being applied to an argument.
    """

    _attrs_ = ['expr', 'inferred_type']

    def __init__(self, declarations, expr, inferred_type, name=None):
        self.declarations = declarations
        self.expr = expr
        self.inferred_type = inferred_type
        self.name = name

    def as_diagnostic(self):
        declarations = self.declarations
        message = [MESSAGE.emit("\nfunction expected, term has type\n  ")]
        message += expr_tokens(self.inferred_type, declarations)
        return _error_diagnostic(
            self.declaration, self.name, self.expr,
            "in ", message, declarations,
        )


class DeepRecursion(CheckError):
    """
    Checking the declaration nested deeper than the stack allows.
    """

    _attrs_ = ['operation']

    def __init__(self, operation, name=None):
        #: What was recursing: the kernel operation that ran out of stack.
        self.operation = operation
        self.name = name

    def as_diagnostic(self):
        if self.name is not None:
            tokens = [PLAIN.emit("in "), DECL_NAME.emit(self.name.str())]
            message = [MESSAGE.emit(
                ":\ndeep recursion detected (in %s)" % self.operation,
            )]
        else:
            tokens = []
            message = [MESSAGE.emit(
                "deep recursion detected (in %s)" % self.operation,
            )]
        return Diagnostic(tokens, NO_SPAN, message)


class WallTimeExceeded(CheckError):
    """
    The per-declaration wall-time limit was exceeded. Sampled from `def_eq`
    every 1024 calls, so the actual elapsed time at raise may overshoot the
    limit by however long a single sub-WHNF takes.
    """

    _attrs_ = ['elapsed', 'max_wall_time']

    def __init__(self, name, elapsed, max_wall_time):
        self.name = name
        self.elapsed = elapsed
        self.max_wall_time = max_wall_time

    def as_diagnostic(self):
        tokens = [
            PLAIN.emit("in "),
            DECL_NAME.emit(self.name.str()),
        ]
        message = [MESSAGE.emit(
            ":\nwall-time limit exceeded (%fs elapsed, limit %fs)"
            % (self.elapsed, self.max_wall_time),
        )]
        return Diagnostic(tokens, NO_SPAN, message)


class MemoryExceeded(CheckError):
    """
    The per-declaration memory limit was exceeded — either the live heap or
    the declaration's growth of the process footprint high-water mark crossed
    it. Sampled together with the wall-time check.
    """

    _attrs_ = ['used', 'max_memory']

    def __init__(self, name, used, max_memory):
        self.name = name
        self.used = used
        self.max_memory = max_memory

    def as_diagnostic(self):
        tokens = [
            PLAIN.emit("in "),
            DECL_NAME.emit(self.name.str()),
        ]
        message = [MESSAGE.emit(
            ":\nmemory limit exceeded (%d MB, limit %d MB)"
            % (self.used // (1024 * 1024),
               self.max_memory // (1024 * 1024)),
        )]
        return Diagnostic(tokens, NO_SPAN, message)


class UniverseTooHigh(CheckError):
    """
    A constructor field's type lives in a universe too high for the inductive.
    """

    _attrs_ = [
        'ctor_type', 'field_type',
        'field_level', 'inductive_level',
    ]

    def __init__(
        self, declarations, ctor_type, field_type,
        field_level, inductive_level, name=None,
    ):
        self.declarations = declarations
        self.ctor_type = ctor_type
        self.field_type = field_type
        self.field_level = field_level
        self.inductive_level = inductive_level
        self.name = name

    def as_diagnostic(self):
        declarations = self.declarations
        message = [MESSAGE.emit("\nhas field of type\n  ")]
        message += expr_tokens(self.field_type, declarations)
        message += [
            MESSAGE.emit(
                "\nat universe level %s, but the inductive is at"
                " universe level %s" % (
                    self.field_level.str(),
                    self.inductive_level.str(),
                ),
            ),
        ]
        return _error_diagnostic(
            self.declaration, self.name, self.ctor_type,
            "Invalid constructor ", message, declarations,
        )
