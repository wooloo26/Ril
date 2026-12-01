# Development scripts

Run the commands below from the repository root with uv and Python 3.13.

## Script quality checks

```sh
uv sync --directory scripts --locked
uv run --directory scripts --locked quality
uv run --directory scripts --locked pytest
```

`quality` runs Ruff formatting and lint checks, mypy, pytest, and `doc_check`.

## Documentation validation

```sh
uv run --directory scripts --locked doc_check
uv run --directory scripts --locked doc_check ../doc/SPEC.md
```

`doc_check` checks Markdown structure, local links, and Ril EBNF. It scans the
repository by default. Explicit paths are relative to `scripts/`, and the
selected files share an EBNF production namespace.

## Black-box conformance verification

Run the compiler-independent conformance suite against any `RIL_BIN` implementing
the [CUT Contract](../conformance/CONTRACT.md):

```sh
uv run --directory scripts --locked conformance_check --ril-bin ../target/debug/ril
uv run --directory scripts --locked conformance_check --only conformance --max-tier T4
uv run --directory scripts --locked conformance_check --ril-bin /path/to/new-ril --diff ../target/debug/ril --scorecard scorecard.json
```

## Pure-Ril spec and traceability audit

Build and run the self-hosted Ril auditor in `tools/spec_audit` (verifies
`doc/SPEC.md` diagnostic table + fenced blocks and `E0xxx` coverage across
`tests/*.ril` and `conformance/cases/`):

```sh
RIL_BIN=./target/debug/ril bash scripts/spec_audit.sh
```

## Compiler-independent benchmarks

Run standalone `.ril` workloads in `conformance/benches/` against any `RIL_BIN`:

```sh
RIL_BIN=./target/release/ril bash scripts/bench.sh
```

## Formal verification

With `lake` on `PATH`, run the Lean build, examples, and axiom audit.

```sh
uv run --directory scripts --locked formal_check
```

The runtime proofs cover finite execution prefixes, including prefixes of
diverging runs. See the [checker](../formal/RilAccess/Provenance/Kernel.lean)
and [machine proofs](../formal/RilAccess/Provenance/MachineProofs.lean).
