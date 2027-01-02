use std::process::ExitCode;

use clap::{Args, CommandFactory as _};

use crate::Cli;

const HELP_AFTER_LONG: &str = "\
Topics:
  manifest    ril.toml sections, dependencies, lint options, target settings, and `no` atoms
  targets     Compilation targets, FFI companion files, shared exports, and `.rili` interfaces

Examples:
  ril help manifest
  ril help targets
  ril help check
  ril help target check-rt";

const MANIFEST_TOPIC: &str = "\
ril.toml Manifest Reference

Sections:
  [package]
    name      Package name in snake_case (cannot be `pkg`, `super`, or `std`).
    entry     Optional executable entry path. Defaults to `src/main.ril` for executables
              and `src/<name>.ril` for libraries.
    target    Default compilation target (`native`, `c`, `js/node`, `js/browser`, `py`).
    no        Default forbidden behavior/effect atoms (array of strings; see below).

  [workspace]
    members   Relative paths to member packages. A workspace may also have a root package.
              Members resolve paths against their own manifests. Workspaces cannot nest.

  [dependencies], [dev-dependencies]
    alias = \"../path\"  or  alias = { path = \"../path\" }
              Local paths mounted by snake_case module alias (e.g. `use dep/mod`).
              Shared dependencies resolve once.

  [resources]
    roots     Resource directories for `Meta::embed_*` (defaults to `[\"assets\"]`).

  [targets]
    paths     Paths selected by `fmt`, `lint`, `fix`, and `test`.
    exclude   Paths excluded from discovery.

  [test]
    backend     Default test backend (`jit` or `aot`).
    timeout_ms  Per-test timeout in milliseconds.
    gc_stress   Enable GC stress testing (requires GC).

  [lint]
    <rule|category> = \"allow\" | \"warn\" | \"deny\"
              Run `ril lint --list-rules` to inspect all rule IDs and categories.

  [lint.options]
    max_args, max_nesting, max_lines, max_effects, max_match_arm_lines,
    max_cognitive_complexity, max_up_captures,
    proof_placement (\"signature\" | \"where_multi\" | \"any\")

  [target.native]
    triple, linker, sysroot, rt_dir, ldflags

  [target.c]
    out_dir, cc, cflags, ldflags, emit_bin, emit_header, inline_runtime, freestanding

  [target.\"js/node\"], [target.\"js/browser\"], [target.py]
    out_dir, source_map, emit_dts, inline_runtime

  [[ffi.c]]
    module, sources, include_dirs, defines, cflags, libs
              Shared C source bundles; active bundles build once for native, C, and tests.

Behavior exclusions (`no` and `--no`):
  Accepts: gc, alloc, io, ctl, block, panic, abort, diverge, all.
  Effect aliases (such as `Effect::Managed`) belong in Ril source, not manifests or CLI flags.
  Only `native` and `c` support excluding `gc` or `alloc`.
  Target `c` excludes `gc` by default; all other targets start with an empty set.";

const TARGETS_TOPIC: &str = "\
Ril Compilation Targets & FFI Reference

Targets:
  native                  Cranelift JIT/AOT executables, objects, static and shared libraries.
                          GC-free programs can link the core runtime (`liblrt_core.a`).
  c                       Strict C11 and `ril_core_rt.h` (excludes `gc` by default).
                          `--freestanding` supports embedded targets without OS headers.
  js/node, js/browser     ESM `.mjs`, source maps, and `.d.ts`. Async effects use `Promise`.
                          Companion files: `<stem>.decl.d.ts` and `<stem>.ffi.js`.
  py                      Python 3.12+ modules and `.pyi` stubs. Async effects use `asyncio`.
                          Companion files: `<stem>.decl.pyi` and `<stem>.ffi.py`.

Foreign blocks & companion files:
  ffi(c)                  Uses `<stem>.decl.h` and `<stem>.ffi.c`.
                          For shared C sources across modules, declare `[[ffi.c]]` in `ril.toml`
                          (see `ril help manifest`). Active bundles build once for native, C,
                          and tests.
  ffi(js) / ffi(py)       Defaults to `<stem>.ffi.js` / `<stem>.ffi.py`, or specify an explicit
                          module specifier such as `ffi(js: \"./host.mjs\")` / `ffi(py: \"math\")`.

Shared libraries & `.rili` interfaces:
  - Native `--unit lib` and `--unit cdylib` publish `.h` and `.rili` interface files.
  - Shared exports require stateless, GC-free code.
  - Use `meta[Ffi::Symbol::(\"name\")]` to export a custom symbol name.
  - Snapshot an interface:  `ril check --unit lib --emit-interface api.rili <path>`
  - Verify compatibility:   `ril check --unit lib --verify-compat api.rili <path>`

Cross-target concurrency:
  - `Parallel::join`: OS threads on native and hosted C11; sequential with identical result
    order on freestanding C11, JS, and Python. Dynamic job arrays need managed storage; use a
    statically known group for C11. See `ril doc std/parallel`.
  - `Task::join`: requires the task runtime and GC. JS and Python library exports that enter
    the task scheduler are async even when handled locally — await the returned `Promise` or
    coroutine and inspect the generated `.d.ts` / `.pyi`. See `ril doc std/task`.

Native cross-compilation:
  Run `ril target --help` for `--triple` linker, archiver, and runtime search order.";

#[derive(Args)]
#[command(after_long_help = HELP_AFTER_LONG)]
pub(crate) struct HelpArgs {
    /// Subcommand path (e.g. `check`, `target check-rt`) or topic (`manifest`, `targets`).
    pub(crate) topic: Vec<String>,
}

pub(crate) fn run(args: HelpArgs) -> Result<ExitCode, String> {
    if args.topic.is_empty() {
        let mut cmd = Cli::command();
        cmd.print_long_help().map_err(|e| e.to_string())?;
        return Ok(ExitCode::SUCCESS);
    }

    if let [single] = args.topic.as_slice() {
        match single.as_str() {
            "manifest" | "ril.toml" => {
                println!("{MANIFEST_TOPIC}");
                return Ok(ExitCode::SUCCESS);
            }
            "targets" | "ffi" => {
                println!("{TARGETS_TOPIC}");
                return Ok(ExitCode::SUCCESS);
            }
            _ => {}
        }
    }

    let mut root = Cli::command();
    let mut current = &mut root;
    for seg in &args.topic {
        let Some(next) = current.find_subcommand_mut(seg) else {
            return Err(format!(
                "unknown command or help topic `{}` (run `ril --help`, `ril help manifest`, or `ril help targets`)",
                args.topic.join(" ")
            ));
        };
        current = next;
    }
    current.print_long_help().map_err(|e| e.to_string())?;
    Ok(ExitCode::SUCCESS)
}
