set dotenv-required

pypy := env('PYPY', 'pypy')
pypy_checkout := env('PYPY_CHECKOUT')
rpython := pypy_checkout / "rpython/bin/rpython"

package := justfile_directory() / "rpylean"
tests := justfile_directory() / "tests"
target := justfile_directory() / "targetrpylean.py"

translated := justfile_directory() / "rpylean-c"
translated_tests := justfile_directory() / "translated-tests"

export PYPY_DONT_RUN_SUBPROCESS := "1"

# Run rpylean (untranslated) with any extra arguments.
rpylean *ARGS:
    PYTHONPATH="{{ pypy_checkout }}/" "{{ pypy }}" -m rpylean {{ ARGS }}

# Ensure the tutorial NDJSON cache is populated, printing the cache directory.
_ensure-tutorial-cache:
    @just pypy "{{ tests }}/cache_lka_tutorial.py"

# Run the rpylean REPL on a tutorial example by name or number (e.g. 1, 001, 001_basicDef).
example name:
    cache=$(just _ensure-tutorial-cache) && \
    case '{{ name }}' in \
        *_*) pat="{{ name }}.ndjson" ;; \
        *)   pat="$(printf '%03d' '{{ name }}')_*.ndjson" ;; \
    esac && \
    just rpylean repl "$(find "$cache" -name "$pat")"

# Run pypy with rpylean on the PYTHONPATH.
pypy *ARGS:
    PYTHONPATH="{{ pypy_checkout }}:{{ justfile_directory() }}" "{{ pypy }}" {{ ARGS }}

# Run a PyPy REPL with rpylean imported.
i $RPYLEAN_EXAMPLE='' *ARGS:
    @just pypy -i "{{ package }}/_pypy_repl.py"

# Run the translated rpylean REPL.
repl *ARGS:
    "{{ translated }}" repl {{ ARGS }}

# Run lean4export with the provided arguments.
lean4export *ARGS:
    cd "${LEAN4EXPORT_CHECKOUT}" && lake exe lean4export {{ ARGS }}

# Run lean4export on some self-contained source code in a single file.
export-simple path:
    olean_output_dir=$(mktemp -d); \
    lean -o "$olean_output_dir/JustfileTemporary.olean" "{{ path }}" && \
    LEAN_PATH=$olean_output_dir just lean4export JustfileTemporary; \
    rm "$olean_output_dir/JustfileTemporary.olean"; \
    rmdir "$olean_output_dir"

# Translate (compile) rpylean into an rpylean-c binary.
translate *ARGS:
    "{{ pypy }}" "{{ rpython }}" --opt=jit --output="{{ translated }}" {{ ARGS }} "{{ target }}"

# Translate rpylean into an rpylean-c binary with PGO + ThinLTO.
translate-pgo *ARGS:
    python3 "{{ justfile_directory() }}/scripts/translate_pgo.py" --pypy "{{ pypy }}" --pypy-checkout "{{ pypy_checkout }}" --output "{{ translated }}" {{ ARGS }}

# Run rpylean's (untranslated) tests.
test *ARGS=tests:
    "{{ pypy }}" "{{ pypy_checkout }}/pytest.py" {{ ARGS }}

# Run rpylean's translated tests.
test-translated *ARGS=translated_tests:
    @just pypy "{{ pypy_checkout }}/pytest.py" {{ ARGS }}

# Run soundness checks and sequential A/B benchmarks (baseline vs candidate).
bench *ARGS:
    "{{ justfile_directory() }}/scripts/bench_ab.py" {{ ARGS }}

# Run the full refactoring performance & soundness gate (single-threaded + parallel/COW + JIT/DAG).
bench-gate *ARGS:
    "{{ justfile_directory() }}/scripts/bench_ab.py" --refactor-gate {{ ARGS }}

# Run diagnostic profiler (native sampling, PyPy alloc attribution, GC nursery).
xray *ARGS:
    "{{ justfile_directory() }}/scripts/xray.py" {{ ARGS }}
