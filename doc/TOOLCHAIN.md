# Ril Toolchain, Manifest, and Targets

Operational reference for the `ril` CLI, package/workspace manifests (`ril.toml`), compilation targets, cross-compilation, and FFI companion artifacts. For the normative language specification, see [SPEC.md](SPEC.md); for core idioms and mental model, see [PARADIGMS.md](PARADIGMS.md).

---

## CLI commands (`ril`)

| Command | Purpose |
| :--- | :--- |
| `ril check [PATH] [--with-lint] [--stage parse\|hir\|type\|access\|mir]` | Fast static verification (batched multi-stage diagnostics; `--with-lint` combines compiler checks + lints in one pass) |
| `ril doc [std\|std/<mod>\|PATH] [--search Q] [--symbol S] [--no LIST] [--signatures-only] [--expand] [--format text\|json]` | Fast AST-based API reference for embedded stdlib modules and local packages (`--no gc` filters `@no(gc)`-compatible APIs; `--signatures-only` omits prose; `--expand` recursively expands `pub use`) |
| `ril fix [PATH] [--check\|--diff\|--dry-run] [--allow-api-change] [--fmt]` | Multi-pass semantic auto-fixer with default incremental cache and remaining-error reporting |
| `ril lint [PATH] [--strict] [--deny warnings] [--list-rules] [--message-format human\|compact\|json]` | Style, idiom, complexity, and proof-ergonomics linter |
| `ril fmt [PATH] [--check]` | Canonical self-hosted source formatter |
| `ril build [PATH] [--target native\|c\|js/node\|js/browser\|py] [--unit bin\|lib\|cdylib] [-O 0\|1\|2\|s] [--release]` | Build executable, static/shared library, C11, JS ESM, or Python 3 artifacts |
| `ril run [PATH]` | JIT-execute a Ril program or package |
| `ril test [PATH] [--doc] [--suite] [--sync-spec-md] [--workspace]` | Run native Ril tests, stdlib doc tests, compiler suites, or Markdown snippet verification |
| `ril inspect <std\|std/<mod>\|PATH> [--no LIST] [--symbols-only] [--pretty]` | Machine-readable JSON symbol, type, effect, and behavioral classification (`no_alloc` / `alloc` / `poly` / `gc`) |
| `ril target <check-rt\|build-rt> --triple <TRIPLE> [--rt-dir DIR]` | Verify or prebuild cross-compilation native runtime archives |
| `ril lsp` | Run the Language Server Protocol server over stdio |
| `ril emit-ir [PATH] --format mir\|clif\|horn` | Dump lowered MIR, Cranelift IR, or Horn access facts |

In `ril inspect`, `panic_inputs` lists the zero-based parameters whose invocation can contribute panic. An optional `until` identifies the operation that suspends execution and its zero-based position in the callback’s declared list of concrete effects. `returned_panic` describes callable payloads in the result, including values obtained on resumption. The compiler carries the same information across `.rili` boundaries.

Common workspace flags on `check`, `build`, `test`, `fmt`, `lint`, and `fix`:
- `--workspace`: operate across all members declared in `[workspace].members`.
- `-p <PKG>` / `--package <PKG>`: select specific workspace member(s).
- `--no <gc,alloc,ctl,block,io,panic,abort,diverge,all>`: enforce negative behavior/effect contracts.
- `--message-format human|compact|json`: switch diagnostic output format.
- `--incremental [DIR]` / `--no-incremental`: control disk cache (defaults to `target/ril-cache` inside a `ril.toml` repo).

---

## Package and workspace manifests (`ril.toml`)

A package manifest configures compilation metadata, dependencies, static assets, lints, tests, and per-target backends:

- **`[package]`**: `name` (valid `snake_case`; library packages resolve their root module automatically from `src/<name>.ril` via `use <dep>`), `entry` (optional custom executable entry only; defaults to `src/main.ril` for binaries and `src/<name>.ril` for libraries), `target` (`native`, `c`, `js/node`, `js/browser`, `py`), and `no` (built-in lowercase atoms only: `"gc"`, `"alloc"`, `"ctl"`, `"block"`, `"io"`, `"panic"`, `"abort"`, `"diverge"`, `"all"` — Ril `eff` aliases are rejected).
- **`[workspace]`**: `members = [...]` for multi-package, multi-target repositories (supports virtual workspaces and root+workspace hybrids; nested `[workspace]` manifests are rejected). Each member resolves relative `out_dir`, `sysroot`, and `rt_dir` against its own `ril.toml`.
- **`[dependencies]` / `[dev-dependencies]`**: local path dependencies mounted by dependency alias (`use dep`, `use dep/mod`), resolved transitively with canonical path deduplication for diamond dependencies.
- **`[resources]`**: `roots` (default `["assets"]`) for `Meta::embed_text` / `Meta::embed_bytes`.
- **`[targets]`**: `paths` and `exclude` for zero-argument `ril fmt`, `ril lint`, `ril fix`, and `ril test`.
- **`[test]`**: `timeout_ms`, `gc_stress` (rejected whenever `"gc"` is active in `no`), and `backend`.
- **`[lint]` / `[lint.options]`**: rule-level overrides (`allow`, `warn`, `deny`) and numeric thresholds.
- **`[target.native]`**: `triple`, `linker`, `sysroot`, `rt_dir`, `ldflags`, `out_dir`.
- **`[target.c]` / `[target."js/node"]` / `[target."js/browser"]` / `[target.py]`**: target-specific output directories and options.
- **`[[ffi.c]]`**: declarative transitive C source bundles (`module` optional submodule filter, `sources`, `include_dirs`, `defines`, allowlisted `cflags`, `libs`) compiled on demand only when the owning package/submodule has active `ffi(c)` declarations, deduplicated across diamond dependencies, cached in `target/ril-cache/ffi-c/`, and linked automatically across `native`, `c`, and `ril test`. See the [library rules for host capabilities and FFI](LIBRARIES.md#host-capabilities-and-ffi).

### Reviewing integer bounds

Two opt-in `[lint]` rules help review range proofs. `silent_range_fallback` flags simple guards that keep a checked integer on one branch and substitute a literal on the other. `unnamed_large_bound` flags decimal magnitudes above `U16_MAX` in type bounds, membership tests and ordering comparisons. This threshold prioritizes review. It imposes no limit on integer values.

The opt-in `explicit_panic` rule flags runtime references to `panic` and panicking `std/test` helpers outside tests, including aliases and nested handlers. The standard library and official packages deny it. Use `ril check --no panic` on concrete callers to check indirect behavior through callbacks and handlers.

These three rules have no automatic fix. Inline `allow` and `expect` directives require a trailing `-- reason`. See [library bounds](LIBRARIES.md#bounds-and-allocation).

---

## Compilation targets and `no` defaults

| Target | Default `no` | Emitted artifacts | Notes |
| :--- | :--- | :--- | :--- |
| `native` | `[]` | Cranelift JIT/AOT binaries, `.o`, `--unit lib` (`.a`/`.h`/`.rili`), `--unit cdylib` (`.so`/`.dylib`/`.dll` + `.h`/`.rili`) | Automatically strips GC runtime to `lang-rt-core` when `"gc"` is in `no` or `main` is GC-free. Supports 64-bit `--triple` cross-compilation (`x86_64`, `aarch64`, `riscv64`, `s390x`). |
| `c` | `["gc"]` | Strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) + tree-shaken `ril_core_rt.h`, `.h` exports (`--unit lib` / `cdylib`) | Supports `--freestanding` (zero OS headers, 32-bit-MCU-safe narrow integer lowering, `Sys::Mmio`, `Sys::Static`, `Sys::Interrupt`). GC runtime is disallowed on `c`. |
| `js/node`, `js/browser` | `[]` | Tree-shaken ESM `.mjs`, source maps, `.d.ts` declarations | `@Ffi::Async`, `@Net`, `@Time`, `@Task` bridge to JS `Promise`s; scalar `Sys::Buffer<T>` passes zero-copy as `TypedArray` with post-call detachment. |
| `py` | `[]` | Tree-shaken Python 3.12+ `.py` modules and `.pyi` stubs | Async effects bridge to `asyncio` (emits synchronous `_run_sync` when unused); scalar `Sys::Buffer<T>` passes zero-copy as `memoryview` released in `finally`. |

`"gc"` and `"alloc"` in `no` are valid only on `native` and `c`.

### Native cross-compilation

- **Cross-linker resolution**: `--linker` > `[target.native].linker` > `$CC_<triple>` > triple GCC / Clang / `zig cc` (never silently falls back to the host linker). Passes `-static` for `*-musl` executables.
- **Cross-archiver resolution**: `$AR_<triple>` > triple `ar` > `llvm-ar` > `zig ar`.
- **Prebuilt runtime discovery**: `RIL_RUNTIME*_ARCHIVE` > `--rt-dir` > `RIL_RT_DIR` > `<exe>/<triple>` & `<exe>/../lib/ril/rt/<triple>` before cached Cargo builds. Use `ril target check-rt --triple <T>` and `ril target build-rt --triple <T> --out-dir <DIR>` to verify or prebuild runtimes.

---

## FFI companion artifacts and `.rili` interfaces

- **`ffi(c)`**: emits `<stem>.decl.h` contract headers and links companion `<stem>.ffi.c` translation units (shared across `--target c` and `--target native`).
- **`ffi(js)` / `ffi(js/*)`**: validates foreign bindings against `*.decl.d.ts` declarations (or companion `<stem>.ffi.js` when no explicit module specifier is given).
- **`ffi(py)`**: validates foreign bindings against `*.decl.pyi` stubs (or companion `<stem>.ffi.py`).
- **Library exports & `.rili` compatibility**: library root `pub fn` exports accept optional `meta[Ffi::Symbol::("...")]` symbol names; `--unit cdylib` emits a stateless zero-GC shared library alongside `<stem>.h` and `<stem>.rili`. Verify binary interface compatibility with `ril check --emit-interface <out.rili>` and `ril check --verify-compat <baseline.rili>`.
