# Ril Toolchain

Run `ril <command> --help` for flags. See the [language specification](SPEC.md), [examples and idioms](PARADIGMS.md) and [library design](LIBRARIES.md).

## Common tasks

| Task | Command |
| --- | --- |
| Check code and lints | `ril check --with-lint` |
| Preview fixes, apply and format | `ril fix --diff`, then `ril fix --fmt` |
| Check formatting or list lint rules | `ril fmt --check`, `ril lint --list-rules` |
| Find APIs | `ril doc std --search fold`, `ril doc std/array --no gc`, `ril doc . --expand` |
| Run or test | `ril run`, `ril test`, `ril test --doc` |
| Build for a target | `ril build --target native --release` |
| Trace behavior or inspect IR | `ril inspect . --pretty`, `ril emit-ir --format mir` |
| Start the editor server | `ril lsp` over stdio |

Use `--workspace` for all members or `-p NAME` for one. Incremental checks cache results in `target/ril-cache`. Use `--no-incremental` to bypass it.

`ril check --no panic,block` checks entry points or exports. `ril inspect` shows [conditional behaviors](SPEC.md#conditional-effects-and-behaviors). Positions start at zero. An empty `kinds` still records invocation. `when` lists alternative sets of required facts. Omitted `phase` means a full call. Missing `suspension.cleanup` keeps the producer's upper bound. An empty object rules out implicit cleanup behaviors. See `effect_conditions` for named effects.

### Inspecting macro calls

`ril inspect . --pretty` includes a `macros` array when a file expands macros. Each entry records the call location, the referenced name, the definition when available, and any enclosing expansion frames. Inputs follow source order. Only strict inputs receive an `evaluation_order`, starting at 1. A `quote` input carries syntax. Constructing it runs no host code. Each `quote[part]` places a fragment into the generated program, where ordinary control flow determines its execution count. Transparent forwarding preserves the original expression's source and position.

Use `ril inspect . --include expansions --symbol example` to include generated code. The output can contain source literals. Use `--file` or `--at` to narrow the report. Locations always refer to authored files.

In the language server, hover on a template or generator name for its signature and input modes. Completion, go to definition and find references use the macro namespace. Rename edits source identifiers and preserves explicit aliases, ordinary functions with the same spelling and literal text inside domain bodies.

## `ril.toml`

| Section | Settings |
| --- | --- |
| `[package]` | `name` in snake case, `target`, `no` and optional executable `entry`. Defaults are `src/main.ril` for executables and `src/<name>.ril` for libraries. |
| `[workspace]` | `members`. A workspace can have a root package. Members resolve paths against their own manifests. Workspaces cannot nest. |
| `[dependencies]`, `[dev-dependencies]` | Local paths mounted by alias, such as `use dep/mod`. Shared dependencies resolve once. |
| `[resources]`, `[targets]` | Embed `roots` default to `["assets"]`. Target `paths` and `exclude` select files for `fmt`, `lint`, `fix` and `test`. |
| `[test]` | `backend`, `timeout_ms`, `gc_stress`. Stress requires GC. |
| `[lint]`, `[lint.options]` | Rule levels and thresholds. |
| `[target.native]` | `triple`, `linker`, `sysroot`, `rt_dir`, `ldflags` and `out_dir`. Other targets have their own sections, such as `[target."js/node"]`. |

`no` and `--no` accept `gc`, `alloc`, `io`, `ctl`, `block`, `panic`, `abort`, `diverge` and `all`. Effect aliases belong in Ril source. Only `native` and `c` support excluding `gc` or `alloc`. C excludes `gc` by default. Other targets start with an empty set.

### Reviewing integer bounds

Enable `silent_range_fallback` to flag literal substitutions on failed guards and `unnamed_large_bound` to flag decimal bounds above `U16_MAX`. The threshold only selects code for review. `explicit_panic` flags runtime panic references and panicking test helpers outside tests. These rules have no automatic fix. Explain each inline `allow` or `expect` with a trailing `-- reason`. See [bounds and allocation](LIBRARIES.md#bounds-and-allocation).

## Targets and FFI

| Target | Output and host boundary |
| --- | --- |
| `native` | Cranelift JIT or AOT, objects, static and shared libraries. GC-free programs can use the core runtime. |
| `c` | Strict C11 and `ril_core_rt.h`. `--freestanding` supports embedded targets without OS headers. |
| `js/node`, `js/browser` | ESM `.mjs`, source maps and `.d.ts`. Async effects use promises. Companion files are `.decl.d.ts` and `.ffi.js`. |
| `py` | Python 3.12+ modules and `.pyi` stubs. Async effects use `asyncio`. Companions are `.decl.pyi` and `.ffi.py`. |

`ffi(c)` uses `.decl.h` and `.ffi.c`. For shared C sources, `[[ffi.c]]` accepts `module`, `sources`, `include_dirs`, `defines`, `cflags` and `libs`. Active bundles build once for native, C and tests. See [host capabilities and FFI](LIBRARIES.md#host-capabilities-and-ffi).

`Parallel::join` can use OS threads on native and hosted C11. Freestanding C11, JS and Python run the branches sequentially with the same result order. A dynamic array of jobs needs managed storage. Use a statically known group for C11. `Task::join` requires the task runtime and GC. JS and Python library exports that enter the task scheduler are asynchronous even when Ril handles the task effects locally. Await the returned `Promise` in JS or coroutine in Python. Check the generated `.d.ts` or `.pyi` for the calling convention of each export. See the [concurrency examples](PARADIGMS.md#4-systems-nogc-and-concurrency).

Native `--unit lib` and `--unit cdylib` publish `.h` and `.rili` files. Shared exports require stateless, GC-free code. Use `meta[Ffi::Symbol::("name")]` for a custom symbol. Save an interface with `ril check --emit-interface api.rili` and compare with `ril check --verify-compat api.rili`.

### Native cross-compilation

Pass `--triple T` for a 64-bit target. In environment names, replace hyphens in `T` with underscores.

| Tool | Search order |
| --- | --- |
| Linker | CLI override, manifest, `CC_T`, target GCC, Clang with sysroot, `zig cc`, target Clang. No host-linker fallback. |
| Archiver | `AR_T`, target `ar`, `llvm-ar`, `zig ar`, then host `ar` on Linux for supported ELF targets. |
| Runtime | `RIL_RUNTIME_CORE_ARCHIVE` or `RIL_RUNTIME_ARCHIVE`, `--rt-dir` or manifest, `RIL_RT_DIR`, `T/` and `../lib/ril/rt/T/` beside the executable, then the Cargo cache or build. |

Use `ril target check-rt --triple T` to check availability or `ril target build-rt --triple T --out-dir DIR` to prebuild.
