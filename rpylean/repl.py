"""
Interactive REPL for rpylean, built on ``rpylean._rlib.rrepl``.
"""

from rpylean._rlib.rlineedit import Completer
from rpylean._rlib.rrepl import OPTIONAL, REPL, Quit  # noqa: F401
from rpylean.display import (
    ERROR,
    FORMAT_COLOR,
    PROMPT,
    StreamTracer,
    decl_tokens,
    name_tokens,
)
from rpylean.exceptions import KernelError
from rpylean.objects import Name

PROMPT_TEXT = "L∃∀N> "

_repl = REPL(
    prompt=PROMPT_TEXT,
    app_name="rpylean",
    prompt_token=PROMPT,
    error_token=ERROR,
    color_formatter=FORMAT_COLOR,
)


def _lookup_decl(env, name_str, stderrw):
    name = Name.from_str(name_str)
    declaration = env.find(name)
    if declaration is None:
        stderrw.write_plain("%s does not exist in the environment.\n" % name.str())
    return declaration


@_repl.command(["dump", "d"], help="Dump the current environment.")
def dump(env, _, __, stdoutw, ___):
    for each in env.public():
        stdoutw.writeline(decl_tokens(each, env.declarations, dag=env.dag))


@_repl.command(
    ["check", "c"],
    nargs=OPTIONAL,
    help=("Type check a declaration by name, or all declarations if no name is given."),
)
def check(env, args, _, stdoutw, stderrw):
    if not args:
        decls = env.declarations.values()
        succeeded = True
        for each in decls:
            error = env.type_check_one(each, measure=False).error
            if error is not None:
                succeeded = False
                error.write_to(stderrw)
        if succeeded:
            stdoutw.write_plain(
                "Checked %d declarations.\n" % len(decls),
            )
        return

    declaration = _lookup_decl(env, args[0], stderrw)
    if declaration is None:
        return

    error = env.type_check_one(declaration, measure=False).error
    if error is None:
        stdoutw.write_plain("%s correctly type checks.\n" % declaration.name.str())
    else:
        error.write_to(stdoutw)


@_repl.command(
    ["first", "f"],
    help="Find the first declaration which does not type check.",
)
def first(env, _, __, stdoutw, stderrw):
    for each in env.declarations.values():
        try:
            error = env.type_check_one(each, measure=False).error
        except Exception as error:  # noqa: BLE001
            stderrw.write_plain(
                "Unexpected error when checking %s: %s\n"
                % (
                    each.name.str(),
                    error,
                ),
            )
            return
        if error is not None:
            error.write_to(stdoutw)
            return
    stdoutw.write_plain("All declarations type check.\n")


@_repl.command(["print", "p"], nargs=1, help="Pretty print a declaration by name.")
def print_decl(env, args, _, stdoutw, stderrw):
    declaration = _lookup_decl(env, args[0], stderrw)
    if declaration is None:
        return
    stdoutw.writeline(decl_tokens(declaration, env.declarations, dag=env.dag))


@_repl.command(
    ["reduce", "r"],
    nargs=1,
    help="Step through WHNF reduction of a declaration's value.",
)
def reduce_decl(env, args, _, stdoutw, stderrw):
    declaration = _lookup_decl(env, args[0], stderrw)
    if declaration is None:
        return
    if not declaration.kind.has_delta_reduce_target():
        stderrw.write_plain(
            "%s has no reducible value.\n" % declaration.name.str(),
        )
        return

    const = declaration.const_with_level_params()

    prev_tracer = env.tracer
    env.tracer = StreamTracer(stdoutw)
    try:
        with env.checker(declaration) as checker:
            try:
                checker.whnf_expr(const)
            except KernelError as err:
                err.write_to(stderrw)
    finally:
        env.tracer = prev_tracer


@_repl.command(
    ["names", "n"],
    nargs=OPTIONAL,
    help=(
        "Show all non-private names in the environment, "
        "or those matching a prefix or length."
    ),
)
def names(env, args, stdin, stdoutw, stderrw):
    names = env.declarations.keys()
    if not args:
        names = [name for name in names if not name.is_private]
    elif len(args) == 1:
        arg = args[0].strip()
        if arg.isdigit():  # all names with at most `n` components
            try:
                n = int(arg)
            except OverflowError:
                pass
            else:
                names = [name for name in names if name.depth() <= n]
        else:  # all names starting with the given prefix
            names = [name for name in names if name.str().startswith(arg)]

    for name in names:
        stdoutw.writeline(name_tokens(name, env.declarations))


def _matching_completions(env, prefix):
    """Command names and public declaration names that start with ``prefix``.

    Computed lazily per TAB rather than materialised up front, so opening a
    REPL on a large environment (e.g. Mathlib) stays cheap.
    """
    result = _repl.matching_commands(prefix)
    for decl_name in env.declarations:
        if not decl_name.is_private:
            name_str = decl_name.str()
            if name_str.startswith(prefix):
                result.append(name_str)
    return result


class _EnvCompleter(Completer):
    """Stateful TAB completer for REPL commands and public Lean declarations."""

    _attrs_ = ['env']

    def __init__(self, env):
        self.env = env

    def complete(self, prefix):
        return _matching_completions(self.env, prefix)


def dispatch(env, input, stdin, stdoutw, stderrw):
    """Run a single REPL command line, returning its exit code."""
    return _repl.dispatch(env, input, stdin, stdoutw, stderrw)


def interact(env, color="auto"):
    """Start an interactive rpylean REPL session for ``env``."""
    _repl.interact(env, color=color, completer=_EnvCompleter(env))
