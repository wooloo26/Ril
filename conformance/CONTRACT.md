# Ril Compiler-Under-Test (CUT) Conformance Contract

This document defines the compiler-independent black-box interface used to verify any Ril compiler implementation against the [Ril Language Specification](../doc/SPEC.md).

A candidate compiler (referred to as the **Compiler-Under-Test**, or **CUT**) is invoked exclusively as an external executable (`RIL_BIN`). The conformance harness never links against internal compiler libraries, inspects internal IR representations, or matches diagnostic prose.

## Core CLI Contract

Every CUT that claims conformance to the language specification must implement the mandatory checking and execution commands below.

### Static Checking

```sh
$RIL_BIN check <path> --unit <bin|lib|snippet> --message-format json
```

- `<path>` is either a `.ril` source file or a package directory containing `ril.toml`.
- Exit status:
  - `0`: valid program (no diagnostic with `"severity": "error"`).
  - `1`: static error (at least one diagnostic with `"severity": "error"`).
  - `2` (or other non-`0`/`1`): usage error, I/O error, or internal compiler error.
- Standard output emits one JSON object per diagnostic line (JSONL). Normative fields checked by the harness:

```json
{"severity":"error","code":"E0301","primary":{"file":"pkg/main.ril","line":4}}
```

- `severity`: `"error"`, `"warning"`, or `"info"`.
- `code`: canonical diagnostic code from the [Diagnostic Error Codes Summary](../doc/SPEC.md#diagnostic-error-codes-summary) (`E0101`–`E0910`).
- `primary`: optional object containing `file` and 1-based `line` (plus optional `column`, `start`, `end`).
- Diagnostic wording (`message`, `notes`, `help`, `labels`, `fixes`) is explicitly non-normative and ignored by conformance checks.

### Execution

A CUT must support at least one execution mode declared in its capability profile (`backends`):

- Ahead-of-time build:
  ```sh
  $RIL_BIN build <path> -o <out_exe>
  ```
  Exit `0` writes a runnable executable at `<out_exe>`.
- Direct execution:
  ```sh
  $RIL_BIN run <path> --backend <jit|aot>
  ```
- Observable runtime semantics:
  - Normal completion exits with status `0` (or the case's `expect_exit`) and matches expected `stdout` bytes.
  - Unhandled `panic(msg)` / `assert` exits non-zero (not via abnormal abort signal when distinguishable) and emits panic text matching the profile's `panic_stderr_regex`. Language-level panic recovery is tested independently inside Ril via `Panic::recover`.
  - Unrecoverable runtime aborts (`@abort`, such as a double panic during `defer` unwinding) terminate abnormally (signal or profile-configured abort status).

## Capability Profiles

Compiler capabilities are declared in a TOML profile under `conformance/profiles/` so early-stage or alternative compilers can be validated incrementally without failing on unimplemented optional toolchain commands.

```toml
name = "rust-ril"
panic_stderr_regex = "(?:\\[RT_PANIC\\]\\s*|panic:\\s*)(.*)"
abort_stderr_regex = "\\[RT_ABORT:[^\\]]+\\]"

[capabilities]
stages = true
backends = ["jit", "aot"]
interfaces = true
inspect = true
fmt = true
lint = true
stack_promote = true
horn_ir = true
budget = false
gc_stress = true
```

- `stages`: supports `check --stage <source|lex|parse|hir|type|access|mir>`.
- `backends`: non-empty list drawn from `"aot"`, `"jit"`, `"run"`.
- `interfaces`: supports `check --unit lib --emit-interface <path>` and separate-compilation verification of consumers against `.rili` files.
- `inspect`: supports `inspect <path> --include <section>` emitting JSON behavioral facts (`pure`, `total`, `effect_ops`, `may_panic`, `may_abort`, `may_diverge`, `proofs`).
- `fmt`: supports `fmt --check <path>` (exit `0` formatted, `1` unformatted, `2` syntax error).
- `lint`: supports `lint --deny warnings --message-format json <path>`.
- `stack_promote`: supports `--opt-stack-promote`.
- `horn_ir`: supports `emit-ir <path> --format horn` for Lean `horn-oracle` cross-checking.
- `budget`: supports deterministic static-eval step budget overrides.
- `gc_stress`: honors `RIL_GC_STRESS=1` during runtime execution.

## Conformance Corpus Layout

To keep file counts compact while ensuring editors and language servers never emit false diagnostics on multi-case files, the conformance corpus is organized into three focused buckets:

1. **Behavior suites (`conformance/behavior/*.ril`)**: Tier-aligned, directly runnable standalone `.ril` programs (zero false LSP errors, formatted with `ril fmt`, lint-clean under `ril lint --deny warnings`). Leading comment headers declare runner metadata:
   - `-- @tier T0..T7` (required)
   - `-- @gc-stress` (optional; sets `RIL_GC_STRESS=1` when supported)
   - `-- @spec anchor1, anchor2` (optional traceability anchors)
   - `-- @expect-stdout "<line>"` (repeatable exact stdout lines)
   - `-- @expect-exit <N>` (optional; defaults to `0`)
2. **Compile-fail Markdown suites (`conformance/compile_fail/*.md`)**: Grouped negative test suites where every ```` ```ril ```` code fence starts with a column-0 `-- @case <id> compile-fail <E0xxx> tier=<T> [unit=lib|bin]` directive and optional `-- ^ E0xxx` line markers / `-- @forbid` directives. Keeping negative cases in `.md` avoids triggering `ril-lsp` on multi-case containers while remaining human-readable and `doc_check`-verified.
3. **Directory cases (`conformance/cases/<case-id>/`)**: Reserved strictly for multi-package projects (`ril.toml` dependencies, `.rili` separate compilation), process-level panic/abort checks, and `inspect` contracts, each with a `case.toml` manifest:

```toml
id = "panic-unhandled-cleanup"
tier = "T4"
kind = "run-panic"
entry = "src/main.ril"
spec = ["failure-model-and-purity", "effect-declarations-and-handlers"]
features = ["panic", "defer"]
expect_panic = "unhandled-boom"
expect_stdout = "cleanup-2\ncleanup-1\n"
```

### Supported `kind` Values

- `compile-pass`: `check` exits `0` with zero error diagnostics.
- `compile-fail`: `check` exits `1` and emits `expect_code` (optionally verifying `expect_line` and `forbid_codes`).
- `run-pass`: compiles and runs across enabled backends, verifying `expect_exit` (default `0`) and exact `expect_stdout` (when specified).
- `run-panic`: compiles and runs, verifying non-zero non-abort exit and `expect_panic` substring in stderr.
- `run-abort`: compiles and runs, verifying abnormal termination (abort signal or `abort_stderr_regex`).
- `interface-equiv`: requires `capabilities.interfaces`. Checks `consumer` against source `provider`, emits `provider.rili`, deletes `provider` `.ril` sources in a temporary copy, and verifies `consumer` yields the exact same verdict (`compile-pass`, `compile-fail` with `expect_code`, or `run-pass` with `expect_stdout`) against `.rili` alone.
- `inspect-check`: requires `capabilities.inspect`. Runs `inspect` and checks declarative assertions on exported symbol facts (`pure`, `total`, `may_panic`, `may_abort`, `may_diverge`).
- `fmt-check`: requires `capabilities.fmt`. Verifies `fmt --check` and idempotence on the entry source.

## Bootstrap Conformance Ladder

Cases are tagged with tiers `T0` through `T7` to guide bring-up of a new or self-hosted compiler:

- `T0`: Source UTF-8, lexer, parser, casing rules, minimal `fn main() -> ()`, JSON diagnostic output.
- `T1`: Core value types (`bool`, `int` BigInt, `f64`, `str`, `bytes`, `()`), evaluation order, `recur` loops and control flow, patterns, closures.
- `T2`: `SharedObject`, records/tuples/collections/sums, `ref`/`mut`/`^mut`, `new`, `via`/`infer`, `derive`, `clone`, provenance clauses.
- `T3`: First-class refinement types (`T |> Pred`), `where` clauses, `recur` loop invariants and structural/range termination, layered solver & invalidation/restoration.
- `T4`: Algebraic `eff` (`fn` & one-shot `ctl`), `with`, `defer` LIFO unwinding, `Panic::recover`, `!<T, E>` inspection, `linear` types.
- `T5`: Compile-time `meta` evaluation, `Type<T>`, `<T>`/`<tv>`, `typeof`, `Meta::*` reflection.
- `T6`: Packages (`ril.toml`), acyclic module DAG, `sub`/`Super::`, `opaque`/`opaque(pkg)`, separate compilation via `.rili`.
- `T7`: Full `std/` + doctests + `SPEC.md` snippets + real multi-package Ril applications and self-hosted repo tools (`tools/`).

## Differential Equivalence Gate

Running `just conformance --compiler <CUT_BIN> --diff <REF_BIN>` (powered by `tools/conformance_check`) executes the corpus on both compilers and compares only normative observables:

1. **Verdict equivalence**: `accept(REF, P) == accept(CUT, P)` with **zero unsound accepts** (`REF` rejects, `CUT` accepts).
2. **Diagnostic code equivalence**: rejected cases emit the expected `E0xxx` code at the expected line.
3. **Runtime equivalence**: exit class and `stdout` bytes match across compilers and enabled backends.
4. **Separate-compilation equivalence**: `.rili` consumer verdicts match source-level verdicts.
