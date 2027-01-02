# Repository guidance

## Project overview

Ril is a statically typed, expression-oriented language with static access modes (`ref`, `mut`, `^mut`, `new`, `via`), a 4-level declaration prefix ladder (`fn` / `ref fn` / `mut fn` / `^mut fn`), mandatory nominal `._` projection (`type nom` / `type(sub) nom`), one-shot algebraic effects (`eff`, `@ctl`, `Ctl<fn(...) -> ...>`, `with` / `with fn`), LIFO `defer` and guarded `defer?`, prefix `^` propagation, 3-pillar structured loops (`per` terminating iteration/fold, `loop` + `recur(...)` + `leave`, `return recur` tail jumps), must-consume `linear` types, pure GADT sums, compile-time `meta(expr)` / `meta { ... }` / `meta[...]`, hygienic `quote fn` templates and `macro(bits { ... })` layouts, erased `type` / `type fn` refinements, `ffi(...)` blocks, and uncolored mixing of GC and `@no(gc)` code. The `ril` toolchain targets Cranelift JIT/AOT, strict C11, JS ESM, and Python 3, paired with Lean 4 proofs (`formal/`).

## Repository rules

- **Git workflow**: Work directly on `main` and commit there. Never create or switch branches unless asked.
- **Commit messages** (`tools/commit_msg`): First non-blank, non-comment line starts with uppercase ASCII `A`–`Z`; **no line** before the Git scissors line may contain a colon `:`.
- **Pre-1.0 / no legacy compatibility**: Never add backward-compatibility shims, legacy deserialization fallbacks, migration error messages ("has been removed", "formerly", "legacy"), or version-bump ceremonies. State directly what Ril is today.

## AI quick workflow

- **API lookup**: After editing the compiler or embedded standard library, use `just _run-ril` to select a fresh binary. Run `ril doc std` (all stdlib modules), `ril doc std/<mod>`, `ril doc std --search <q>`, or `ril doc std/<mod> --no gc` instead of reading `std/*.ril` files directly.
- **Fast edit-check loop**: Run `ril check --with-lint <target>` (batched multi-stage errors + lints + fix hints in one command) and `ril fix <target>` (auto-fixes call modes, `fn` prefixes, imports, and safe lints, and prints remaining errors).
- **Range proofs** — Preserve the documented input domain. Derive bounds from lengths, widths or validated types. For a failed proof, isolate the missing fact and test the boundary. Never invent a cap, fallback, assertion or panic to satisfy the checker. Propagate real failures with `!<T, Error>` and test the error path. See [library bounds](doc/LIBRARIES.md#bounds-and-allocation).
- **Verification gates**: `just ci-fast` (fast inner loop), `just doc-check`, `just spec-audit`, `just verify-lang` (examples, doctests, `SPEC.md`/`PARADIGMS.md`/`README.md` sync), `just test-suites`, `just runtime-checks`, and `just formal-verify` (when changing access/Horn semantics).

## Repository structure

- `doc/` — [`PARADIGMS.md`](doc/PARADIGMS.md) (mental model, cheat sheet, paradigms), [`SPEC.md`](doc/SPEC.md) (canonical language spec & 143 `E0xxx` codes), [`TOOLCHAIN.md`](doc/TOOLCHAIN.md) (CLI, `ril.toml`, targets, FFI artifacts), [`LIBRARIES.md`](doc/LIBRARIES.md) (design rules for the standard library and official packages).
- `std/` — embedded stdlib modules (`ril doc std`) + `std/tests/`.
- `crates/` — 21 crates: `lang-source` → `lang-abi` → `lang-std-embed` → `lang-syntax` → `lang-hir` → `lang-solver` → `lang-ty` → `lang-access` → `lang-mir` → backends (`native`, `c`, `js`, `py`) & runtimes (`rt-core`, `rt`) → tooling (`session`, `lint`, `driver`, `lsp`, `cli`, `test`).
- `compiler/` (self-hosted frontend), `packages/` (official libraries), `tests/` (`.ril` suites), `examples/`, `formal/` (Lean 4 proofs), `tools/`, `fuzz/`, `benches/`.

## Ril is not Rust

- **Pipelines and joins** use one input. `x |> mut ^write(chunk)` calls `write(mut x, chunk)` and propagates one failure. `Task::join` and `Parallel::join` take a tuple, record or array of zero-argument functions. Ordinary calls keep tuple arguments intact.
- **Static arguments** keep simple arguments bare. Delimit a computation such as `Buffer<{ width * height }>` or a predicate such as `All<{\n: int -> n > 0}>` with braces.

- **Compile-time roles**. Use `meta fn` for static computation, `type fn` for types and predicates, and `quote fn` for templates. Construct structure with `quote(expr)` or `quote { ... }`, insert it with `quote[fragment]`, and expand with `macro(name(arguments))` or `macro { ... }`. In an expansion block, local `let` bindings compute static values before the final call or fragment. Strict inputs evaluate once, while `quote<T>` carries code subject to ordinary checks after insertion. Generate arms and variants with `Macro::each` from `std/macro`. Use `macro(bits { integer and {value} 255 })` for integer operations or `macro(bits(byte) { byte -> 1 | 3 | 4 })` for a layout. Compare lengths directly with `where Len<values> > index`.
- **Access modes, not ownership/lifetimes**: `ref`, `mut`, `^mut`, `new`, `via` are static authority modes (no `*x`, no `'a`); `fn`/`ref fn`/`mut fn`/`^mut fn` declare function access roles; `&up`/`&env`/`&no(up)`/`&detach`/`&..`/`@&` are state clauses; `-> new(...)`/`ref(...)`/`^mut(...)`/`via(...)` express return provenance.
- **Snapshots, not moves**: `let y = x` shares a deeply immutable snapshot without invalidating `x`. `!Writable` types are deeply immutable without `-> new`; `new` marks unbound newly created `Writable` values and scope-exit promotions.
- **Explicit `._` and `defer` + `linear`**: Nominal values always project payload via `._` (`x._.field`, `x._`). No hidden `Drop` destructors — cleanup uses LIFO `defer` + must-consume `linear` types (`E0625`). Read [`doc/PARADIGMS.md`](doc/PARADIGMS.md) first, [`doc/SPEC.md`](doc/SPEC.md) for exact rules.
