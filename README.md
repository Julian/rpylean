# rpylean

A [Lean (4)](https://lean-lang.org/) type checker written in [(R)Python](https://rpython.readthedocs.io/).

## Installing

Binaries of `rpylean` are built via GitHub Actions, so you should be able to download and run one for your OS by visiting the [latest release](https://github.com/Julian/rpylean/releases/latest).

## Development

### Prerequisites

You'll need to install PyPy (2) and *also* to have a [checkout of PyPy](https://github.com/pypy/pypy) which contains the [RPython toolchain](https://rpython.readthedocs.io) in order to work on `rpylean`.

### Translation

Any RPython interpreter (program) can be run "untranslated" -- meaning as if it were a "normal" Python program on top of another Python interpreter -- or "translated", meaning as a standalone binary.
The former is great because it allows use of any Python tool to work on the interpreter, and critically, any Python *error handling* is propagated as normal.
A translated binary on the other hand is fast and self-contained, and doesn't depend on a Python interpreter at all.
So, the former is what you often use while developing, and the latter is what we build for actual use.
The translated binary has a JIT inserted; pass `--jit off` at runtime to disable it (or `--jit help` to see other tunable parameters).

To run `rpylean` untranslated (i.e. on top of a Python interpreter) run:

```sh
PYTHONPATH=<pypy-checkout>/ pypy -m rpylean check <path/to/lean4export/file>
```

or

```sh
just rpylean <any CLI args>
```

(if you follow the section below on `just`).

The argument you pass should be a file exported via [`lean4export`](https://github.com/leanprover/lean4export/).

#### Directly against a Lean toolchain

The `ffi` subcommand talks to a real Lean toolchain via FFI, elaborating `.lean` source files in-process (skipping Lean's kernel so `rpylean` is the sole type checker) or importing compiled modules directly:

```sh
rpylean ffi check foo.lean                     # elaborate & type-check local decls in foo.lean
rpylean ffi check --check-deps foo.lean        # also check transitively referenced imports
rpylean ffi check --check-imports foo.lean     # also check all imported declarations
rpylean ffi check --stdin < foo.lean           # read Lean source from stdin (or `-`)
rpylean ffi export foo.lean                    # emit lean4export-format NDJSON for foo.lean
rpylean ffi repl foo.lean                      # REPL on foo.lean (demand-loading imports)

rpylean ffi check -m Init                      # type-check every constant in module `Init`
rpylean ffi check -m --filter Nat.succ Init    # only specific declarations from `Init`
rpylean ffi export -m Init                     # emit lean4export-format NDJSON for `Init`
rpylean ffi repl -m Init                       # REPL with `Init` loaded
```

The Lean prefix is auto-detected from `$LEAN_PREFIX` or `lean --print-prefix`. Pass `--prefix /path/to/lean` to override. For Lake projects with dependencies, run under `lake env rpylean ffi check ...` so `$LEAN_PATH` is populated.

### Translating

To translate `rpylean` and build a binary run:

```sh
pypy <pypy-checkout>/rpython/bin/rpython --opt=jit targetrpylean.py
```

or

```sh
just translate
```

which will output a standalone `rpylean-c` binary usable with the same CLI as above.
Pass `--jit off` at runtime to disable the JIT.

### Testing

It's extremely important to write tests (in general) but certainly when working on RPython projects.
Translating can take around 30 seconds, so doing so each time you make a change is unrealistic.
Running the entire test suite however (as a normal Python program) takes less than a second.

There are some tests for `rpylean` which can be run via:

```sh
pypy <pypy-checkout>/pytest.py <rpylean-checkout>/tests
```

or

```sh
just test
```

### `justfile`

There's a `justfile` alongside this README which can be used to perform all of the commands mentioned above.
To use it, after [installing `just`](https://github.com/casey/just?tab=readme-ov-file#dotenv-settings) and cloning PyPy and `lean4export`, create a [`.env` file](https://github.com/casey/just?tab=readme-ov-file#dotenv-settings) containing:

```sh
PYPY_CHECKOUT=/path/to/pypy/checkout
LEAN4EXPORT_CHECKOUT=/path/to/lean4export/checkout
```

You can then run `just rpylean`, `just translate` and/or `just test`.

## Authorship

Early versions of `rpylean` were authored by Aaron Hill, Austin Letson and Julian Berman, as a learning exercise to learn about type checking in Lean.

Once the [Lean Kernel Arena](https://arena.lean-lang.org/) was created, and once large language models became better and better at performance optimization, Lean and overall software engineering, `rpylean` has increasingly become the product of AI (most recently Gemini Neon, previously Claude Opus and Fable).

## Resources

* [Type Checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/) by [@ammkrn](https://github.com/ammkrn)
* [lean4export](https://github.com/leanprover/lean4export)
* [RPython's documentation](https://rpython.readthedocs.io/en/latest/rlib.html)
