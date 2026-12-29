# Repository guidance

## Project overview

Ril is a statically typed, expression-oriented language with static access modes (`ref`, `mut`, `^mut`, `new`, `via`), a 4-level declaration prefix ladder (`fn` / `ref fn` / `mut fn` / `^mut fn`), modular provenance tracking, one-shot algebraic effects (`eff`, `@ctl`, `Ctl<fn(...) -> ...>`, statement-level `with`), LIFO `defer`, constant-stack `return recur` tail jumps, must-consume `linear` types (`linear type nom` / `linear type sum`), pure GADT type-indexed sums, `type(sub)`/`type(pkg)` and `eff(sub)`/`eff(pkg)` visibility, compile-time `meta` evaluation and `meta[...]` metadata, zero-cost erased `type` / `type fn` refinements (including `-> type nom | sum` and mapped `<sum { ... }>`), `ffi(...)` boundary blocks, and uncolored mixing of automatic GC and `@no(gc)` code. The `ril` toolchain targets Cranelift JIT/AOT, strict C11, JS ESM, and Python 3, paired with Lean 4 formal proofs (`formal/`).

## Repository rules

- **Git workflow**: Work directly on `main` and commit changes there. Do not create or switch branches unless the user explicitly asks.
- **Commit messages** (`tools/commit_msg`): The first non-blank, non-comment line must start with an uppercase ASCII letter (`A`–`Z`), and **no line** (subject or body before the Git scissors line) may contain a colon `:`.
- **Pre-1.0 / no legacy compatibility**: Ril is pre-1.0. Do **not** add backward-compatibility shims, legacy deserialization fallbacks, migration error messages ("has been removed", "formerly", "legacy"), or version-bump ceremonies. Keep internal schema/cache versions at `1` (or omit versioning). Code, diagnostics, tests, and docs state directly what Ril **is** today.

## Verification gates

- **Fast inner loop**: `just ci-fast` (Rust/Ril formatting, Clippy, `ril lint`, crate unit tests, native Ril tests).
- **Docs & spec**: `just doc-check`, `just spec-audit`, `just verify-lang` (examples, stdlib doc tests, and `ril test --sync-spec-md --stage access` on `SPEC.md`, `PARADIGMS.md`, and `README.md`).
- **Full suites & proofs**: `just test-suites`, `just ci-compiler`, and `just formal-verify` (when changing access/Horn semantics).

## Repository structure

- `doc/` — [`doc/PARADIGMS.md`](doc/PARADIGMS.md) (concise Ril guide, Rust contrasts, core cheat sheet, state paradigms, and stdlib map), [`doc/SPEC.md`](doc/SPEC.md) (canonical language specification, targets/manifest, and 171-code diagnostic summary), [`doc/STD_GUIDELINES.md`](doc/STD_GUIDELINES.md) (normative standard-library design rules), and `doc/doc_check.toml`.
- `std/` — embedded standard library (35 modules in a strict acyclic DAG, plus `std/tests/`):
  - **Layer 0 (zero imports)**: `core`, `ctl`, `platform`.
  - **Prelude-reexported (13 modules → `prelude`)**: `core`, `ctl`, `meta`, `array`, `bytes`, `float`, `int`, `map`, `math`, `option`, `result`, `set`, `string` (`prelude` also defines `clone`).
  - **Opt-in collections**: `deque`, `heap`.
  - **Opt-in low-level, systems & concurrency**: `bits`, `endian`, `ffi`, `sys`, `parallel`, `sync`, `task`, `async_io`.
  - **Opt-in host/capability modules & testing**: `io`, `time`, `env`, `path`, `fs`, `net`, `process`, `random`, `os`, `test`.
- `crates/` — 21 workspace crates in pipeline order:
  - Core compiler: `lang-source` → `lang-abi` → `lang-std-embed` → `lang-syntax` → `lang-hir` → `lang-solver` → `lang-ty` → `lang-access` → `lang-mir`.
  - Backends & runtimes: `lang-cgen-native` (Cranelift), `lang-cgen-c` (C11), `lang-cgen-js` (ESM + `npm/`), `lang-cgen-py` (Python 3), `lang-rt-core` (`no_std` zero-GC runtime + `runtime/lang-rt-core-static`), `lang-rt` (Immix GC + `corosensei` + `runtime/lang-rt-static`).
  - Tooling & harness: `lang-session`, `lang-lint`, `lang-driver`, `lang-lsp` (+ `editors/vscode/`), `lang-cli` (`ril`), `lang-test`.
- `compiler/` (self-hosted Ril frontend), `packages/` (`cli`, `json`), `tests/` (`.ril` suites), `examples/` (`hello`, `json_meta`, `dag_check`), `formal/` (Lean 4 proofs & oracle), `tools/` (`commit_msg`, `doc_check`, `spec_audit`, `formal_check`, `bench`), `fuzz/` (7 libFuzzer targets), `benches/`, `ril.toml`, `justfile`, `prek.toml`.

## Ril is not Rust

Do not project Rust's ownership, borrowing, lifetime, move, or affine-`Drop` vocabulary onto Ril:

- **No ownership or lifetimes**: `ref`, `mut`, `^mut`, `new`, and `via` are static **access modes** (never pointer/reference types; no `*x`, no `'a`), `fn`/`ref fn`/`mut fn`/`^mut fn` declare a function's access role, `&up`/`&no(up)`/`&env`/`&detach`/`&..`/`@&` are static **state clauses**, and `-> new(...)`/`ref(...)`/`^mut(...)`/`via(...)` express return provenance (including `-> ref(...)` attenuation on immutable inputs and tuple/variant slot modes).
- **Snapshots, not moves**: Plain `let y = x` shares a deeply immutable snapshot without invalidating `x`; `!Writable` types are deeply immutable by default without `-> new`; `new` marks unbound newly created `Writable` objects (plus scope-exit promotion, including single-capturer closure exit promotion into `mut` slots), never mid-scope Rust moves.
- **No hidden `Drop`**: Neither GC nor `@no(gc)` runs destructors on reclamation. Deterministic cleanup uses `defer` paired with must-consume `linear` types (`linear type nom` / `linear type sum`, `E0625`).
- **Read [`doc/PARADIGMS.md`](doc/PARADIGMS.md) first** for the full Ril-vs-Rust table, core feature cheat sheet, and verified idioms; consult [`doc/SPEC.md`](doc/SPEC.md) for exact rules and error codes.
