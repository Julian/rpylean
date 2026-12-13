"""
Tests for the rpylean REPL.
"""

from io import BytesIO
from textwrap import dedent

import pytest

from rpylean._display._tokens import BufferTokenWriter
from rpylean._rlib.rlineedit import _bare_prompt, _marked_prompt
from rpylean.environment import Environment
from rpylean.objects import NAT, Name
from rpylean.repl import Quit, _matching_completions, dispatch


def _writers():
    return BufferTokenWriter(), BufferTokenWriter()


class TestPrompt(object):
    PREFIX = "\033[1m"
    RESET = "\033[0m"

    def test_marked_brackets_escapes(self):
        """GNU readline gets its colour escapes wrapped in \001/\002."""
        assert _marked_prompt(self.PREFIX, "> ", self.RESET) == (
            "\001\033[1m\002> \001\033[0m\002"
        )

    def test_bare_leaves_escapes_inline(self):
        """libedit gets the escapes inline (it mishandles the markers)."""
        assert _bare_prompt(self.PREFIX, "> ", self.RESET) == "\033[1m> \033[0m"

    def test_no_prefix_is_just_text(self):
        """With no colour, both assemblers yield the bare prompt text."""
        assert _marked_prompt("", "> ", self.RESET) == "> "
        assert _bare_prompt("", "> ", self.RESET) == "> "


class TestCompletions(object):
    def test_includes_commands_and_public_decls(self):
        """Completions cover both REPL commands and public declaration names."""
        a_decl = Name.simple("a").axiom(type=NAT)
        env = Environment.having([a_decl])

        completions = _matching_completions(env, "")
        assert "check" in completions
        assert "a" in completions

    def test_filters_by_prefix(self):
        """Only candidates starting with the prefix are returned."""
        a_decl = Name.simple("alpha").axiom(type=NAT)
        env = Environment.having([a_decl])

        assert _matching_completions(env, "ch") == ["check"]
        assert _matching_completions(env, "alph") == ["alpha"]
        assert _matching_completions(env, "zzz") == []


class TestDispatch(object):
    def test_unknown_command_exits_nonzero(self):
        """An unknown command writes a diagnostic and returns exit code 1."""
        out, err = _writers()
        assert dispatch(Environment.EMPTY, "frobnicate", BytesIO(), out, err) == 1
        assert err.getvalue() == "Unknown command: frobnicate\n"
        assert out.getvalue() == ""

    def test_quit_raises_quit_with_success(self):
        """``exit``/``quit`` unwinds the loop via ``Quit`` with exit code 0."""
        out, err = _writers()
        with pytest.raises(Quit) as exc:
            dispatch(Environment.EMPTY, "exit", BytesIO(), out, err)
        assert exc.value.exit_code == 0

    def test_known_command_exits_zero(self):
        """A known command is dispatched (exit code 0); arguments pass through."""
        a_decl = Name.simple("a").axiom(type=NAT)
        env = Environment.having([a_decl])

        out, err = _writers()
        assert dispatch(env, "print a", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "axiom a : Nat\n"
        assert err.getvalue() == ""

    def test_argument_whitespace_is_stripped(self):
        a_decl = Name.simple("a").axiom(type=NAT)
        env = Environment.having([a_decl])

        out, err = _writers()
        assert dispatch(env, "print   a  ", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "axiom a : Nat\n"
        assert err.getvalue() == ""

    def test_missing_decl_reports_to_stderr(self):
        for cmd in ["print nope", "check nope", "reduce nope"]:
            out, err = _writers()
            assert dispatch(Environment.EMPTY, cmd, BytesIO(), out, err) == 0
            assert out.getvalue() == ""
            assert err.getvalue() == "nope does not exist in the environment.\n"

    def test_reduce_traces_each_step(self):
        """Dispatching ``reduce`` runs the command's WHNF tracing."""
        a_decl = Name.simple("a").axiom(type=NAT)
        b_decl = Name.simple("b").definition(type=NAT, value=a_decl.const())
        env = Environment.having([a_decl, b_decl])

        out, err = _writers()
        assert dispatch(env, "reduce b", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == dedent(
            u"""\
            whnf b
            whnf a
            """,
        )

    def test_dump_skips_private_and_terminates(self):
        pub = Name.simple("pub").axiom(type=NAT)
        priv = Name.from_str("Foo._private.bar.0.secret").axiom(type=NAT)
        env = Environment.having([priv, pub])

        out, err = _writers()
        assert dispatch(env, "dump", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "axiom pub : Nat\n"
        assert err.getvalue() == ""

    def test_check_single_decl_reports_kernel_error(self):
        bad = Name.simple("bad").axiom(type=Name.simple("Missing").const())
        env = Environment.having([bad])

        out, err = _writers()
        assert dispatch(env, "check bad", BytesIO(), out, err) == 0
        assert "unknown declaration Missing" in out.getvalue().decode("utf-8")
        assert err.getvalue() == ""

    def test_first_reports_kernel_error_as_diagnostic(self):
        bad = Name.simple("bad").axiom(type=Name.simple("Missing").const())
        env = Environment.having([bad])

        out, err = _writers()
        assert dispatch(env, "first", BytesIO(), out, err) == 0
        assert "unknown declaration Missing" in out.getvalue().decode("utf-8")
        assert err.getvalue() == ""

    def test_dispatch_handles_leading_whitespace_tabs_and_blank(self):
        a_decl = Name.simple("a").axiom(type=NAT)
        env = Environment.having([a_decl])

        out, err = _writers()
        assert dispatch(env, "  \tprint\ta  ", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "axiom a : Nat\n"
        assert err.getvalue() == ""

        out, err = _writers()
        assert dispatch(env, "   \t  ", BytesIO(), out, err) == 0
        assert out.getvalue() == "" and err.getvalue() == ""

    def test_reduce_catches_kernel_error_and_names_handles_huge_int(self):
        # Self-recursive def under a tight wall-time cap triggers WallTimeExceeded
        # (a KernelError) in _whnf_miss, which `reduce` must catch and report.
        loop_name = Name.simple("loop")
        loop = loop_name.definition(type=NAT, value=loop_name.const())
        env = Environment.having([loop])
        env.max_wall_time = 1e-9

        out, err = _writers()
        assert dispatch(env, "reduce loop", BytesIO(), out, err) == 0
        assert "wall-time limit exceeded" in err.getvalue().decode("utf-8")

        out, err = _writers()
        assert dispatch(env, "names 99999999999999999999999999999", BytesIO(), out, err) == 0
        assert "loop" in out.getvalue().decode("utf-8")
        assert err.getvalue() == ""

    def test_arity_checks_for_optional_and_fixed_commands(self):
        a_decl = Name.simple("a").axiom(type=NAT)
        env = Environment.having([a_decl])

        # Fixed nargs=0 rejects an argument.
        out, err = _writers()
        assert dispatch(env, "dump extra", BytesIO(), out, err) == 0
        assert "dump takes no arguments, got 1." in err.getvalue()
        assert out.getvalue() == ""

        # Fixed nargs=1 rejects missing argument.
        out, err = _writers()
        assert dispatch(env, "print", BytesIO(), out, err) == 0
        assert "print takes 1 arguments, got 0." in err.getvalue()
        assert out.getvalue() == ""

        # OPTIONAL commands accept both 0 and 1 arguments.
        out, err = _writers()
        assert dispatch(env, "names", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "a\n"
        assert err.getvalue() == ""

        out, err = _writers()
        assert dispatch(env, "names a", BytesIO(), out, err) == 0
        assert out.getvalue().decode("utf-8") == "a\n"
        assert err.getvalue() == ""
