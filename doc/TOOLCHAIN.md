# Ril Toolchain, Manifest, and Targets

This guide documents the `ril` CLI, `ril.toml` package manifest, compilation targets, FFI artifacts, and static inspection workflows. For normative language rules, see the [Language Specification](SPEC.md); for compiler and runtime implementation details, see [Compiler Internals](INTERNALS.md).

---

## CLI Commands

| Command | Purpose |
| :--- | :--- |
| `ril check <path>` | Parse, type-check, and run access/provenance/refinement analysis (`--stage parse\|hir\|type\|access\|mir`, `--target`, `--no`, `--triple`, `--emit-interface`, `--verify-compat`, `--watch`). |
| `ril build <path>` | Build native binaries, C11 source/libraries/binaries, JS ESM packages, or Python modules (`-o`, `--out-dir`, `--unit bin\|lib\|cdylib`, `--target`, `--no`, `--triple`, `--release`, `-O 0\|1\|2\|s`, `--emit-obj`, `--emit-bin`, `--cc`, `--freestanding`, `--inline-runtime`). |
| `ril run <path> [-- args...]` | Compile and execute an executable root (`--backend jit\|aot`, `--target`, `--no`, `--cc`). |
| `ril test [path]` | Run native `#[test]` suites, `--doc` stdlib doc-tests, `--suite` compiler suites, or `--sync-spec-md` specification snippet checks (`--backend jit\|aot`, `--gc-stress`, `--pure-only`, `-f <filter>`, `-j <jobs>`). |
| `ril fmt [paths...]` | Format Ril source files canonically using the self-hosted formatter (`--check` for CI). |
| `ril lint [paths...]` | Run style, complexity, and safety lints (`--deny warnings`, `--strict`, `--pedantic`). |
| `ril fix [paths...]` | Apply compiler-verified automated fixes. |
| `ril inspect <path>` | Emit AI-friendly JSON static facts (types, effects, access modes, witnesses, proofs, fix hints). Supports `ril inspect std` and `ril inspect std/<module>` with `--no <list>` filtering (`--pretty`, `--symbol`, `--at`, `--include fix_hints,proofs`). |
| `ril lsp` | Start the Language Server Protocol (LSP) server over stdio (hover, inlay hints, completions with `[no(gc)]`/`[@gc]` indicators, go-to-definition, diagnostics, code actions). |
| `ril emit-ir <path>` | Print lowered MIR or Cranelift CLIF IR (`--format mir\|clif`). |

### Built-in `--no` Flags

`ril check`, `ril build`, `ril run`, and `ril inspect` accept `--no <list>` (comma-separated or repeated) over built-in lowercase behaviors and system effects:

- `gc` — forbid GC heap allocation and select the standalone zero-GC runtime (valid on `native` and `c` targets).
- `alloc` — forbid all dynamic allocation (implies `gc`; permits stack arrays, flat composites, and `Sys::Arena::fixed`).
- `ctl` — forbid unhandled delimited `ctl` suspension.
- `blocking` — forbid synchronous OS-thread-blocking host operations.
- `io` — forbid ambient host `@io`.
- `panic` — forbid reachable runtime panics.
- `abort` — forbid developer-controllable unrecoverable aborts.
- `diverge` — forbid unproved non-termination.
- `all` — shorthand for `gc,alloc,ctl,blocking,io,panic,abort,diverge`.

### Standard Library Inspection (`ril inspect std`)

When mixing GC and `@no(gc)` code (or targeting standalone zero-GC builds), `ril inspect std` provides a compiler-verified static catalog of every public standard-library function classified into four memory tiers (matching the positive `@gc` / `@alloc` annotations enforced in `std/` by `explicit_alloc_gc`):

- `no_alloc` — unconditionally zero-allocation and zero-GC (usable in `@no(alloc)` and freestanding targets).
- `alloc` — allocates manually on the OS heap without touching the GC runtime (annotated `@alloc` in `std/`, e.g. `Sys::Buf::alloc`, `Sys::Arena::scoped`, `Sync::Mutex::scoped`).
- `poly` — generic, effect-polymorphic, or callback-parameterized (runs zero-GC/zero-alloc when instantiated with flat types and zero-GC/zero-alloc callbacks).
- `gc` — unconditionally allocates on the GC heap (annotated `@gc` in `std/`, with the shortest root-cause `gc_witness`).

Examples:

```sh
ril inspect std/math --pretty
ril inspect std/numeric --no gc --pretty
ril inspect std --no gc,panic --pretty
```

---

## Package Manifest (`ril.toml`)

```toml
[package]
name = "firmware"
entry = "src/main.ril"
target = "native"                 # "native" | "c" | "js/node" | "js/browser" | "py"
no = ["gc", "panic", "diverge"]   # built-in lowercase atoms: "gc"|"alloc"|"ctl"|"blocking"|"io"|"panic"|"abort"|"diverge"|"all"

[dependencies]
protocol = "../protocol"

[resources]
roots = ["assets", "resources"]

[targets]
paths = ["src", "tests"]
exclude = ["target"]

[test]
timeout_ms = 30000
gc_stress = false                 # incompatible with "gc" in package.no
backend = "jit"                   # "jit" | "aot"

[lint]
# category or rule level overrides ("allow" | "warn" | "deny")

[lint.options]
max_args = 6
max_nesting = 4

[target.c]
out_dir = "dist"
cc = "cc"
cflags = []
ldflags = []
emit_bin = false
emit_header = true
inline_runtime = false
freestanding = false

[target."js/node"]
out_dir = "dist"
source_map = true
emit_dts = true
inline_runtime = false
```

- `package.no` accepts only built-in lowercase names (`"gc"`, `"alloc"`, `"ctl"`, `"blocking"`, `"io"`, `"panic"`, `"abort"`, `"diverge"`, `"all"`). User-defined `eff` aliases are valid in `.ril` source (`use @no(MyPolicy)`), not in `ril.toml`.
- Including `"gc"` in `package.no` (or setting `target = "c"`, which implies `"gc"`) automatically strips the GC runtime on native builds and forbids `test.gc_stress = true`.
- `[resources] roots` controls the allowlist for declarative `use "path" as NAME: str | bytes` embedding (per-file cap 4 MiB, per-package cap 32 MiB; `ril.toml`, `.git`, `.env*`, `*.ril`, `*.rili`, `*.pem`, `*.key`, `id_rsa`, `id_ed25519` are unconditionally denied).

---

## Compilation Targets and FFI Artifacts

| Target | `--target` value | Default `no` | Runtime & outputs |
| :--- | :--- | :--- | :--- |
| **Native (Cranelift)** | `native` | `[]` | JIT/AOT executable, object, static library (`--unit lib`, `.a`/`.h`/`.rili`), or shared library (`--unit cdylib`, `.so`/`.h`/`.rili`). Supports `--triple <arch>-<vendor>-<os>[-<env>]` 64-bit cross-compilation (binding `Platform::OS`/`ARCH`). Supports mixed GC and `@no(gc)` code in the same binary, linking the GC runtime (per-core TLAB Immix + multi-core GC `Par::join`, lock-free `Sync::SharedCell`, 3-pool M:N `corosensei` `std/conc` + POSIX `poll` reactor + blocking pool, Linux `io_uring` `std/ring`) only when GC features are reachable and automatically stripping to `lang-rt-core` when `"gc"` is in `no` or `main` is GC-free. |
| **Portable C11** | `c` | `["gc"]` | Strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) paired with on-demand tree-shaken `ril_core_rt.h` (standalone or `--inline-runtime`). Hosted builds link OS threading (`-lpthread` on Unix) for multi-core `Par::join`, `Sync::Mutex`, `Sync::Channel`, `<stdatomic.h>` `Sys::Atomic`, and zero-copy `Ring::with_host` (statically rejecting GC-only `Sync::SharedCell` and `std/conc` with `E0628`). Supports `--freestanding` (zero OS headers, 32-bit-MCU-safe; permits stack `Sys::Atomic`, `Array::with_split_mut`, and sequential `Par::join` while statically rejecting OS-dependent `Mutex`, `Channel`, `Ring`, `Par::available_parallelism`, and heap `Atomic::create_*`), `--unit lib` rich `.h` exports (flat records, `RilOpaque_*`, `RilSlice_*`/`RilMutSlice_*`, `Option`, `Result<T, Ffi::Fault>`), and `--unit cdylib` hot-reloadable shared libraries. |
| **JavaScript (Node / Browser)** | `js/node`, `js/browser` | `[]` | ESM `.mjs`, source maps, `.d.ts` declarations, and companion `*.decl.d.ts` FFI contracts (paired with `@ril/runtime` and `@ril/compiler` / `rilc` in `crates/lang-cgen-js/npm/`). Standalone bundles tree-shake runtime sections, `node:*` imports, `ffi.js`, and `devtools.js` on demand. Bridges `@Ffi::Async`, `@Net::Network`, `@Time::Timer`, and `@Conc` (`Conc::with_host` and deterministic `Conc::sim`) to JS `Promise` fibers with `cancelFiber` LIFO `defer` unwinding and `Sync::SharedCell`. |
| **Python 3** | `py` | `[]` | Python 3.10+ `.py` modules, `.pyi` stubs, and companion `*.decl.pyi` FFI contracts. Embedded runtimes tree-shake unused sections and stdlib imports on demand, emitting a synchronous `_run_sync` executable entrypoint without `asyncio` when no async features are used. Bridges `@Ffi::Async`, `@Net::Network`, `@Time::Timer`, and `@Conc` (`Conc::with_host` + `asyncio.to_thread` `Conc::blocking`, `CancelledError` LIFO `defer` unwinding, and deterministic `Conc::sim`) to `asyncio` with thread-safe `Sync::SharedCell` and zero-copy `bytes`/`memoryview`. |

### `decl` FFI Companion Files

- **`decl c`** (active on `c` and `native`): emits `<stem>.decl.h` declaring C ABI types (`RilSlice_*`, `RilMutSlice_*`, `RilStrView`, `RilSum_*`, `RilCb_*`, `RilCFn_*`, `RilFfiHandle`, `RilOwnedHandle`, `RilResult_*`) and links companion `<stem>.ffi.c` implementations. Native builds with GC support `str`, `bytes`, `[]T`, payload sums, callbacks, and zero-copy external `Sys::Buffer<T>` views; zero-GC / C targets support flat scalars, flat records, slices (with entry null and alignment checks), zero-capture `Ffi::Cfn` function pointers, `Ffi::Handle`, linear `Ffi::OwnedHandle<Tag>`, and `Ffi::Fault`. Library root `pub fn` exports on `native`, `c`, `js/*`, and `py` accept optional `meta(Ffi::Symbol::("..."))` custom export names.
- **`decl js` / `decl js/node` / `decl js/browser`**: validates against companion `*.decl.d.ts` and enforces runtime boundary validation, `ref`/`mut`/callback revocation, atomic `mut` rollback, and `^mut` validating proxies.
- **`decl py`**: validates against companion `*.decl.pyi` with equivalent boundary checks and `asyncio` suspension.

### `.rili` Separate Compilation and Hot-Reload Verification

- Emit a published binary or JSON interface with `ril check <pkg> --emit-interface <out.rili>` (or `--emit-interface-json <out.json>`).
- Verify backward compatibility of a revision against a published baseline with `ril check --verify-compat <baseline.rili> <revision>` (fails `E0552` on breaking signature, mode, effect, target, runtime ABI, or sealed-boundary changes).
- `--unit cdylib` emits a stateless zero-GC C11 shared library alongside `<stem>.h` and `<stem>.rili` for validated hot reload.
