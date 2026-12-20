# rpylean

A [Lean (4)](https://lean-lang.org/) type checker written in [(R)Python](https://rpython.readthedocs.io/).

## Installing

Prebuilt binaries of `rpylean` are published on GitHub Actions for Linux (`x64`, `arm64`) and macOS (`x64`, `arm64`).
Download the `.tar.gz` archive for your platform from the [latest release](https://github.com/Julian/rpylean/releases/latest) (each archive contains an executable `rpylean` binary, accompanied by `SHA256SUMS` and Sigstore build provenance):

```sh
gh attestation verify rpylean-Linux-x64.tar.gz --repo Julian/rpylean
tar -xzf rpylean-Linux-x64.tar.gz
```

### Dependencies

`rpylean`'s binaries have no Python runtime dependency.
Reading `.ltar` archives dynamically loads `libzstd` at runtime, and the `ffi` subcommand requires a Lean `>= 4.38` toolchain.

## Usage

`rpylean` checks exported Lean 4 environments (both [`lean4export`](https://github.com/leanprover/lean4export/) NDJSON format `3.2.0` and `.ltar` archives):

```sh
rpylean check path/to/export.ndjson            # type-check an export (parallel by default)
rpylean check -j 1 --stats export.ndjson       # single-threaded with reduction statistics
rpylean check --filter Nat.succ export.ndjson  # check specific declaration(s)
rpylean dump export.ndjson Nat.succ            # pretty-print declarations (or --export to NDJSON)
rpylean repl export.ndjson                     # open an interactive REPL (or --command ...)
```

The translated binary includes a JIT; pass `--jit off` at runtime to disable it (or `--jit help` to see tunable parameters).

### Directly against a Lean toolchain

The `ffi` subcommand talks to a real Lean toolchain (`>= 4.38`, see [`lean-toolchain`](lean-toolchain)) via FFI, elaborating `.lean` source files in-process (skipping Lean's kernel so `rpylean` is the sole type checker) or importing compiled modules directly:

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

## Development

### Prerequisites

You'll need to install [PyPy 2.7](https://pypy.org/download.html) and *also* have a [checkout of PyPy](https://github.com/pypy/pypy) (which contains the [RPython toolchain](https://rpython.readthedocs.io)) in order to work on `rpylean`.
A Lean toolchain matching [`lean-toolchain`](lean-toolchain) (e.g. via `elan`) is needed for `ffi` functionality and tests (otherwise FFI tests are skipped).

### Running untranslated vs. translating

Any RPython interpreter (program) can be run "untranslated" -- meaning as if it were a "normal" Python program on top of another Python interpreter -- or "translated", meaning as a standalone binary.
The former is great because it allows use of any Python tool to work on the interpreter, and critically, any Python *error handling* is propagated as normal.
A translated binary on the other hand is fast and self-contained, and doesn't depend on a Python interpreter at all.
So, the former is what you often use while developing, and the latter is what we build for actual use.

To run `rpylean` untranslated (i.e. on top of a Python interpreter) run:

```sh
PYTHONPATH=<pypy-checkout>/ pypy -m rpylean check <path/to/export/file>
```

or

```sh
just rpylean <any CLI args>
```

(if you follow the section below on `just`).

To translate `rpylean` into a standalone `rpylean-c` binary run:

```sh
pypy <pypy-checkout>/rpython/bin/rpython --opt=jit targetrpylean.py
```

or

```sh
just translate
```

For release-grade performance (PGO + ThinLTO, matching CI builds with `--no-native`), run:

```sh
just translate-pgo
```

### Testing

It's extremely important to write tests (in general) but certainly when working on RPython projects.
Translating takes several minutes, so doing so after every small change is impractical; running targeted untranslated tests under PyPy is much faster (a single test file finishes in seconds, while the full suite — including arena tutorial/renovation fixtures and Lean FFI tests — runs ~1,500 tests in a couple of minutes).

Run the untranslated test suite via:

```sh
pypy <pypy-checkout>/pytest.py <rpylean-checkout>/tests
```

or

```sh
just test
```

After translating `rpylean-c`, run the post-translation test suite via:

```sh
just test-translated
```

### `justfile`

There's a `justfile` alongside this README covering common development workflows.
To use it, after [installing `just`](https://github.com/casey/just?tab=readme-ov-file#dotenv-settings) and cloning PyPy, create a [`.env` file](https://github.com/casey/just?tab=readme-ov-file#dotenv-settings) containing:

```sh
PYPY_CHECKOUT=/path/to/pypy/checkout
# Optional: only needed for `just lean4export` and `just export-simple`
LEAN4EXPORT_CHECKOUT=/path/to/lean4export/checkout
```

You can then run `just rpylean`, `just translate`, `just translate-pgo`, `just test`, `just test-translated`, `just repl`, `just bench`, or `just xray` (see `just --list` for all recipes).

## Authorship

Early versions of `rpylean` were authored by Aaron Hill, Austin Letson and Julian Berman, as a learning exercise to learn about type checking in Lean.

Once the [Lean Kernel Arena](https://arena.lean-lang.org/) was created, and once large language models became better and better at performance optimization, Lean and overall software engineering, `rpylean` has increasingly become the product of AI (most recently Gemini Neon, previously Claude Opus and Fable).

## Resources

* [Type Checking in Lean 4](https://ammkrn.github.io/type_checking_in_lean4/) by [@ammkrn](https://github.com/ammkrn)
* [lean4export](https://github.com/leanprover/lean4export)
* [RPython's documentation](https://rpython.readthedocs.io/en/latest/rlib.html)
