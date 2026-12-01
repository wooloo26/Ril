# Development tooling and scripts

Repository verification is available both as standalone native Ril CLI packages under `tools/` (built and run via `ril build` or `ril run --backend aot -- <args...>`) and as Python reference scripts under `scripts/` (run with uv and Python 3.13).

## Native Ril repository tools (`tools/`)

Every tool under `tools/` is a self-contained Ril package built directly against the Ril standard library (`std/`):

```sh
# 1. Bidirectional SPEC.md <-> codes.rs parity, E0xxx traceability, and stdlib doc audit
./target/debug/ril run --backend aot tools/spec_audit -- --json

# 2. Markdown structure, local link, and Ril EBNF validation (reads scripts/pyproject.toml)
./target/debug/ril run --backend aot tools/doc_check

# 3. Compiler-independent benchmark runner with JSON baseline export and comparison
./target/debug/ril run --backend aot tools/bench -- --ril-bin ./target/release/ril --json baseline.json
./target/debug/ril run --backend aot tools/bench -- --ril-bin ./target/release/ril --compare baseline.json

# 4. Lean 4 formal proof build, examples, and 10 negative audit probes
./target/debug/ril run --backend aot tools/formal_check

# 5. Parallel black-box CUT conformance runner with differential testing and JSON scorecard
./target/debug/ril run --backend aot tools/conformance_check -- --ril-bin ./target/debug/ril --only conformance --jobs 4 --scorecard scorecard.json
./target/debug/ril run --backend aot tools/conformance_check -- --ril-bin /path/to/new-ril --diff ./target/debug/ril
```

## Python reference scripts (`scripts/`)

Run the commands below from the repository root with uv and Python 3.13.

### Script quality checks

```sh
uv sync --directory scripts --locked
uv run --directory scripts --locked quality
uv run --directory scripts --locked pytest
```

`quality` runs Ruff formatting and lint checks, mypy, pytest, and `doc_check`.

### Documentation validation

```sh
uv run --directory scripts --locked doc_check
uv run --directory scripts --locked doc_check ../doc/SPEC.md
```

`doc_check` checks Markdown structure, local links, and Ril EBNF. It scans the
repository by default. Explicit paths are relative to `scripts/`, and the
selected files share an EBNF production namespace.

### Black-box conformance verification

Run the compiler-independent conformance suite against any `RIL_BIN` implementing
the [CUT Contract](../conformance/CONTRACT.md):

```sh
uv run --directory scripts --locked conformance_check --ril-bin ../target/debug/ril
uv run --directory scripts --locked conformance_check --only conformance --max-tier T4
uv run --directory scripts --locked conformance_check --ril-bin /path/to/new-ril --diff ../target/debug/ril --scorecard scorecard.json
```

### Formal verification

With `lake` on `PATH`, run the Lean build, examples, and axiom audit.

```sh
uv run --directory scripts --locked formal_check
```

The runtime proofs cover finite execution prefixes, including prefixes of
diverging runs. See the [checker](../formal/RilAccess/Provenance/Kernel.lean)
and [machine proofs](../formal/RilAccess/Provenance/MachineProofs.lean).
