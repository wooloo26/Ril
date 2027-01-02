//! Centralized mutable CLI help, manifest schema docs, target summaries, and macro builtin docs.
//!
//! Keeping user-facing documentation prose in `lang-driver` (above `lang-source` and `lang-syntax`,
//! below `lang-cli` and `lang-lsp`) gives editors a single file to update when syntax or CLI flags
//! evolve, without triggering workspace-wide rebuilds of lower crates. Structural invariants are
//! still enforced at compile time via exhaustive `match` expressions and bidirectional schema tests.

use std::fmt::Write as _;

use lang_source::target::{CompileTarget, NoProfile};
use lang_syntax::{
    lexer::{KEYWORDS, PRIMITIVES},
    macro_syntax::MacroPosition,
};

/// Verified language guide embedded directly from `doc/PARADIGMS.md` (checked by `just verify-lang`).
pub const EMBEDDED_GUIDE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../doc/PARADIGMS.md"
));

pub const ROOT_AFTER_HELP: &str = "\
Topics: `ril help guide` (syntax & paradigms), `ril help manifest` (ril.toml), `ril help targets` (targets & FFI).";

pub const ROOT_AFTER_LONG_HELP: &str = "\
Common workflow:
  ril doc std                         List all embedded stdlib modules
  ril doc std/array --signatures-only Compact public signatures for a module
  ril check --with-lint .             Check types, proofs, access modes, and lints (`--tests` includes tests)
  ril fix --diff .                    Preview safe auto-fixes (apply with `ril fix --fmt .`)
  ril test .                          Run `meta[Test::Case]` tests (`--doc` for stdlib doctests)

Workspaces & caching:
  Use `--workspace` for all members or `-p NAME` for one.
  Incremental analysis caches results in `target/ril-cache`; pass `--no-incremental` to bypass it.

Help topics:
  ril help guide                      Embedded language guide (`doc/PARADIGMS.md`) and reserved keywords
  ril help manifest                   `ril.toml` schema, test layout, lint options, and `no` atoms
  ril help targets                    Compilation targets, FFI companions, and `.rili` interfaces";

pub const LSP_LONG_ABOUT: &str = "\
Start the Ril Language Server Protocol server over stdio.

Hover on a template or generator name shows its signature and input modes.
Completion, go to definition, and find references resolve the macro namespace.
Rename edits source identifiers while preserving explicit aliases, ordinary functions
with the same spelling, and literal text inside domain bodies.";

pub const HELP_AFTER_LONG: &str = "\
Topics:
  guide       Embedded `doc/PARADIGMS.md` language guide plus live reserved keywords (alias: `syntax`)
  manifest    `ril.toml` schema rendered from the manifest parser, test layout, and `no` atoms
  targets     Compilation targets, FFI companion files, shared exports, and `.rili` interfaces

Examples:
  ril help guide
  ril help manifest
  ril help targets
  ril help check
  ril help target check-rt";

pub const CHECK_AFTER_LONG_HELP: &str = "\
Behavior exclusions (`--no`):
  `ril check --no panic,block` checks entry points or exports against forbidden behaviors.
  Accepts: gc, alloc, io, ctl, block, panic, abort, diverge, all.
  Effect aliases belong in Ril source. Only `native` and `c` support excluding `gc` or `alloc`.
  Target `c` excludes `gc` by default.

Tests, interfaces & compatibility:
  ril check --with-lint --tests .
  ril check --unit lib --emit-interface api.rili .
  ril check --unit lib --verify-compat api.rili .

See also: `ril help manifest`, `ril help targets`.";

pub const BUILD_AFTER_LONG_HELP: &str = "\
Targets & outputs:
  native                  Cranelift AOT binary, object, static lib, or cdylib (`.h` + `.rili`)
  c                       Strict C11 + `ril_core_rt.h` (excludes `gc` by default; `--freestanding` for embedded)
  js/node, js/browser     ESM `.mjs`, source maps, and `.d.ts`
  py                      Python 3.12+ modules and `.pyi` stubs

See `ril help targets` for FFI companion files and shared export rules,
`ril target --help` for `--triple` cross-compilation tool search order,
and `ril help manifest` for `[target.*]` settings in `ril.toml`.";

pub const DOC_AFTER_LONG_HELP: &str = "\
Note: Implicit `@gc` / `@alloc` annotations on `std/*` signatures are shown as trailing
`-- [gc]` / `-- [alloc]` tags so signatures can be copied directly into user packages
(where the compiler infers implicit behaviors automatically).

Examples:
  ril doc std                           Overview of all embedded stdlib modules
  ril doc std/prelude --expand          All names automatically in scope
  ril doc std/array --signatures-only   Compact signatures without doc prose
  ril doc std --search fold             Search across all stdlib modules
  ril doc std/sys --no gc               Filter `@no(gc)`-compatible APIs
  ril doc . --expand                    Document a local package and its re-exports";

pub const FIX_AFTER_LONG_HELP: &str = "\
Examples:
  ril fix --diff .                      Preview auto-fixes without modifying files
  ril fix --fmt .                       Apply safe fixes and format modified files
  ril fix --tests .                     Fix package sources as well as `src/*_test.ril` and `tests/*_test.ril`
  ril fix --only errors .               Apply compiler error fixes without lint rewrites
  ril fix --only sigs .                 Synchronize function signatures only
  ril fix --allow-api-change .          Also apply fixes that widen public signatures";

pub const INSPECT_AFTER_LONG_HELP: &str = "\
Conditional behaviors:
  `ril inspect` reports conditional behavior summaries per symbol. Positions start at zero.
  An empty `kinds` array still records invocation. `when` lists alternative sets of required
  facts. An omitted `phase` means a full call. A missing `suspension.cleanup` keeps the
  producer's upper bound, while an empty object rules out implicit cleanup behaviors.
  See `effect_conditions` for named effects.

Macro calls (`macros` array):
  Present whenever a file expands macros. Each entry records the call location, referenced
  name, definition when available, and any enclosing expansion frames. Inputs follow source
  order; only strict inputs receive an `evaluation_order` (starting at 1). A `quote` input
  carries syntax without running host code. Each `quote[part]` places a fragment into the
  generated program under ordinary control flow. Transparent forwarding preserves the
  original expression's source and position.

  Pass `--include expansions` to include generated code (may contain source literals).
  Narrow output with `--symbol`, `--file`, or `--at`. Locations always refer to authored files.";

pub const LINT_AFTER_LONG_HELP: &str = "\
Inline directives & reviewing integer bounds:
  Explain inline `-- lint: allow(rule)` or `-- lint: expect(rule)` directives with a trailing
  `-- <reason>`.

  Opt-in rules for reviewing range proofs and panic boundaries (no automatic fix):
    silent_range_fallback   Flags literal substitutions on failed range guards.
    unnamed_large_bound     Flags decimal bounds larger in magnitude than `U16_MAX` for review.
    explicit_panic          Flags runtime panic references and panicking helpers outside tests.

Run `ril lint --list-rules` for every rule ID, category, default level, and auto-fix safety.
See `ril help manifest` for `[lint]` and `[lint.options]` configuration in `ril.toml`.";

pub const TARGET_AFTER_LONG_HELP: &str = "\
Native cross-compilation (`--triple T`):
  Pass `--triple T` for a 64-bit native target. In environment variable names, replace
  hyphens in `T` with underscores (e.g. `CC_aarch64_unknown_linux_gnu`).

  Tool search order:
    Linker    CLI `--linker`, `[target.native].linker`, `CC_T`, target GCC, Clang with
              sysroot, `zig cc`, target Clang. No host-linker fallback.
    Archiver  `AR_T`, target `ar`, `llvm-ar`, `zig ar`, then host `ar` on Linux for
              supported ELF targets.
    Runtime   `RIL_RUNTIME_CORE_ARCHIVE` or `RIL_RUNTIME_ARCHIVE`, `--rt-dir` or manifest,
              `RIL_RT_DIR`, `<T>/` and `../lib/ril/rt/<T>/` beside `ril`, then Cargo cache
              or build.

Examples:
  ril target check-rt --triple aarch64-unknown-linux-gnu
  ril target build-rt --triple aarch64-unknown-linux-gnu --out-dir dist/rt";

pub const TEST_AFTER_LONG_HELP: &str = "\
Discovery layout:
  Package-level `ril test <dir>` discovers `src/*_test.ril` (whitebox; import via `use pkg as Name`)
  and `tests/*_test.ril` (blackbox; import via `use <package_name>`). Pass an explicit `.ril` file
  path to run `meta[Test::Case]` functions defined inside a non-test source file.

  For `--backend c` (`@no(gc)`), use `Test::assert` / `Test::fail` (which are `@no(alloc)`) rather
  than `@gc` helpers like `Test::assert_eq` or `Test::expect_ok`.

Examples:
  ril test .                          Run `meta[Test::Case]` tests in the current package
  ril test --doc std                  Run embedded standard-library doc tests
  ril test pkgs/cbor --backend all
                                      Run package tests across JIT, AOT, C11, JS, and Python
  ril test . --filter parse --gc-stress
                                      Run matching tests under GC stress mode";

/// Concise output and runtime boundary summary for a `CompileTarget`, rendered by `ril help targets`.
pub const fn target_doc_summary(target: CompileTarget) -> &'static str {
    match target {
        CompileTarget::Native => {
            "Cranelift JIT/AOT executables, objects, static and shared libraries; GC-free code links `liblrt_core.a`."
        }
        CompileTarget::C => {
            "Strict C11 and `ril_core_rt.h` (excludes `gc` by default); `--freestanding` omits OS headers."
        }
        CompileTarget::JsNode => {
            "Node.js/server ESM `.mjs`, source maps, and `.d.ts`; async effects use `Promise`. Companions: `<stem>.decl.d.ts`, `<stem>.ffi.js`."
        }
        CompileTarget::JsBrowser => {
            "Browser/WebWorker ESM `.mjs`, source maps, and `.d.ts` (no OS host bridges); async effects use `Promise`. Companions: `<stem>.decl.d.ts`, `<stem>.ffi.js`."
        }
        CompileTarget::Py => {
            "Python 3.12+ modules and `.pyi` stubs; async effects use `asyncio`. Companions: `<stem>.decl.pyi`, `<stem>.ffi.py`."
        }
    }
}

/// Documentation entry for a compiler-known builtin exposed in `ril doc std/macro`.
#[derive(Clone, Copy, Debug)]
pub struct MacroBuiltinDoc {
    pub kind: &'static str,
    pub name: &'static str,
    pub signature: &'static str,
    pub doc: &'static str,
}

/// Exhaustive documentation signature and summary for a `MacroPosition` fragment type.
pub const fn macro_position_doc(position: MacroPosition) -> (&'static str, &'static str) {
    match position {
        MacroPosition::MatchArms => (
            "pub type Arms<Subject, Result>",
            "Structural fragment of `match` arms matching `Subject` and producing `Result`.",
        ),
        MacroPosition::Variants => (
            "pub type Variants",
            "Structural fragment of `type sum` variant declarations.",
        ),
        MacroPosition::ForeignFunctions => (
            "pub type ForeignFunctions",
            "Structural fragment of `ffi(...)` foreign function declarations.",
        ),
        MacroPosition::Statements => (
            "pub type Statements",
            "Structural fragment of block statements.",
        ),
        MacroPosition::Declarations => (
            "pub type Declarations",
            "Structural fragment of module or `sub` top-level declarations.",
        ),
        MacroPosition::RecordFields => (
            "pub type RecordFields",
            "Structural fragment of record type fields.",
        ),
        MacroPosition::RecordValues => (
            "pub type RecordValues",
            "Structural fragment of record literal fields.",
        ),
        MacroPosition::TupleTypes => (
            "pub type TupleTypes",
            "Structural fragment of tuple type elements.",
        ),
        MacroPosition::TupleValues => (
            "pub type TupleValues",
            "Structural fragment of tuple literal elements.",
        ),
        MacroPosition::Type => (
            "pub type Type",
            "Structural fragment of a single type expression.",
        ),
        MacroPosition::Pattern => (
            "pub type Pattern",
            "Structural fragment of a single match or binding pattern.",
        ),
    }
}

/// All compiler-known `Macro::*` builtins merged into `ril doc std/macro`.
pub fn macro_builtin_docs() -> Vec<MacroBuiltinDoc> {
    let mut out = Vec::with_capacity(MacroPosition::ALL.len() + 6);
    out.push(MacroBuiltinDoc {
        kind: "type",
        name: "Body",
        signature: "pub type Body",
        doc: "Trailing domain macro body exposing `.text`, `.span`, and `.view`, and supporting `quote { ... }` pattern matching.",
    });
    out.push(MacroBuiltinDoc {
        kind: "type",
        name: "Text",
        signature: "pub type Text",
        doc: "Trailing domain macro body parameter receiving raw source text between braces.",
    });
    out.push(MacroBuiltinDoc {
        kind: "type",
        name: "Call",
        signature: "pub type Call",
        doc: "Open-argument / domain-macro invocation handle exposing `.body` and `.view`.",
    });
    for &position in MacroPosition::ALL {
        let (signature, doc) = macro_position_doc(position);
        out.push(MacroBuiltinDoc {
            kind: "type",
            name: position.type_name(),
            signature,
            doc,
        });
    }
    out.push(MacroBuiltinDoc {
        kind: "meta fn",
        name: "fresh",
        signature: "pub meta fn fresh() -> Identifier",
        doc: "Creates a unique hygienic identifier linking a binding to its references across fragments.",
    });
    out.push(MacroBuiltinDoc {
        kind: "meta fn",
        name: "identifier",
        signature: "pub meta fn identifier(name: str) -> Identifier",
        doc: "Constructs a syntax identifier from a static string for insertion via `quote[Macro::identifier(name)]`.",
    });
    out.push(MacroBuiltinDoc {
        kind: "meta fn",
        name: "input",
        signature: "pub meta fn input(site: Call, key: int | str) -> quote<T>",
        doc: "Selects a bound strict input from a `Macro::Call` by index or name (or `Macro::input(value)` on a strict parameter) without re-evaluating it.",
    });
    out
}

/// Documentation metadata for a single `ril.toml` key.
#[derive(Clone, Copy, Debug)]
pub struct ManifestKeyDoc {
    pub key: &'static str,
    pub summary: &'static str,
    /// Minimal valid TOML value snippet verified by unit tests against `parse_manifest`.
    pub sample_value: &'static str,
}

/// Documentation metadata for a `ril.toml` table section.
#[derive(Clone, Copy, Debug)]
pub struct ManifestSectionDoc {
    pub header: &'static str,
    /// Canonical parser section name matching `package::manifest::ACCEPTED_SECTION_KEYS`.
    pub parser_section: &'static str,
    /// Concrete TOML section header used by schema validation tests.
    pub sample_header: &'static str,
    pub notes: &'static str,
    pub keys: &'static [ManifestKeyDoc],
}

/// Authoritative `ril.toml` schema rendered by `ril help manifest` and bidirectionally verified
/// against `parse_manifest`.
pub const MANIFEST_SECTIONS: &[ManifestSectionDoc] = &[
    ManifestSectionDoc {
        header: "[package]",
        parser_section: "package",
        sample_header: "[package]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "name",
                summary: "Package name in snake_case (cannot be `pkg`, `super`, or `std`).",
                sample_value: "\"demo\"",
            },
            ManifestKeyDoc {
                key: "entry",
                summary: "Optional executable entry path (defaults to `src/main.ril` for executables, `src/<name>.ril` for libraries).",
                sample_value: "\"src/main.ril\"",
            },
            ManifestKeyDoc {
                key: "target",
                summary: "Default compilation target (`native`, `c`, `js/node`, `js/browser`, `py`).",
                sample_value: "\"native\"",
            },
            ManifestKeyDoc {
                key: "no",
                summary: "Default forbidden behavior/effect atoms (array of strings; see below).",
                sample_value: "[\"gc\"]",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[workspace]",
        parser_section: "workspace",
        sample_header: "[workspace]",
        notes: "A workspace may also have a root package. Members resolve paths against their own manifests. Workspaces cannot nest.",
        keys: &[ManifestKeyDoc {
            key: "members",
            summary: "Relative paths to member packages.",
            sample_value: "[\"core\"]",
        }],
    },
    ManifestSectionDoc {
        header: "[dependencies], [dev-dependencies]",
        parser_section: "dependencies",
        sample_header: "[dependencies]",
        notes: "Local paths mounted by snake_case module alias (`alias = \"../path\"` or `alias = { path = \"../path\" }`, imported via `use dep/mod`). Shared dependencies resolve once.",
        keys: &[],
    },
    ManifestSectionDoc {
        header: "[resources]",
        parser_section: "resources",
        sample_header: "[resources]",
        notes: "",
        keys: &[ManifestKeyDoc {
            key: "roots",
            summary: "Resource directories for `Meta::embed_*` (defaults to `[\"assets\"]`).",
            sample_value: "[\"assets\"]",
        }],
    },
    ManifestSectionDoc {
        header: "[targets]",
        parser_section: "targets",
        sample_header: "[targets]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "paths",
                summary: "Paths selected by `fmt`, `lint`, `fix`, and `test`.",
                sample_value: "[\"src\"]",
            },
            ManifestKeyDoc {
                key: "exclude",
                summary: "Paths excluded from discovery.",
                sample_value: "[\"target\"]",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[test]",
        parser_section: "test",
        sample_header: "[test]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "backend",
                summary: "Default test backend (`jit` or `aot`).",
                sample_value: "\"jit\"",
            },
            ManifestKeyDoc {
                key: "timeout_ms",
                summary: "Per-test timeout in milliseconds.",
                sample_value: "5000",
            },
            ManifestKeyDoc {
                key: "gc_stress",
                summary: "Enable GC stress testing (requires GC).",
                sample_value: "false",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[lint]",
        parser_section: "lint",
        sample_header: "[lint]",
        notes: "`<rule|category> = \"allow\" | \"warn\" | \"deny\"` (run `ril lint --list-rules` for all rule IDs and categories).",
        keys: &[],
    },
    ManifestSectionDoc {
        header: "[lint.options]",
        parser_section: "lint.options",
        sample_header: "[lint.options]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "max_args",
                summary: "Maximum function parameter count before complexity lint warns.",
                sample_value: "8",
            },
            ManifestKeyDoc {
                key: "max_nesting",
                summary: "Maximum block nesting depth.",
                sample_value: "5",
            },
            ManifestKeyDoc {
                key: "max_lines",
                summary: "Maximum function line count.",
                sample_value: "120",
            },
            ManifestKeyDoc {
                key: "max_effects",
                summary: "Maximum distinct named effects on one function.",
                sample_value: "4",
            },
            ManifestKeyDoc {
                key: "max_match_arm_lines",
                summary: "Maximum lines per `match` arm.",
                sample_value: "40",
            },
            ManifestKeyDoc {
                key: "max_cognitive_complexity",
                summary: "Maximum function cognitive complexity score.",
                sample_value: "25",
            },
            ManifestKeyDoc {
                key: "max_up_captures",
                summary: "Maximum `&up(...)` captures on one closure.",
                sample_value: "4",
            },
            ManifestKeyDoc {
                key: "proof_placement",
                summary: "Preferred refinement placement (`\"signature\"` | `\"where_multi\"` | `\"any\"`).",
                sample_value: "\"any\"",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[target.native]",
        parser_section: "target.native",
        sample_header: "[target.native]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "triple",
                summary: "64-bit cross-compilation target triple.",
                sample_value: "\"aarch64-unknown-linux-gnu\"",
            },
            ManifestKeyDoc {
                key: "linker",
                summary: "Override native linker command.",
                sample_value: "\"cc\"",
            },
            ManifestKeyDoc {
                key: "sysroot",
                summary: "Target sysroot directory.",
                sample_value: "\"sysroot\"",
            },
            ManifestKeyDoc {
                key: "rt_dir",
                summary: "Directory containing prebuilt `liblrt.a` / `liblrt_core.a`.",
                sample_value: "\"rt\"",
            },
            ManifestKeyDoc {
                key: "ldflags",
                summary: "Extra native linker flags.",
                sample_value: "[\"-Wl,-s\"]",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[target.c]",
        parser_section: "target.c",
        sample_header: "[target.c]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "out_dir",
                summary: "Output directory for generated C11 files.",
                sample_value: "\"dist/c\"",
            },
            ManifestKeyDoc {
                key: "cc",
                summary: "Override C compiler.",
                sample_value: "\"cc\"",
            },
            ManifestKeyDoc {
                key: "cflags",
                summary: "Extra C compiler flags.",
                sample_value: "[\"-O2\"]",
            },
            ManifestKeyDoc {
                key: "ldflags",
                summary: "Extra linker flags when emitting a binary.",
                sample_value: "[]",
            },
            ManifestKeyDoc {
                key: "emit_bin",
                summary: "Compile emitted C11 into a host executable.",
                sample_value: "false",
            },
            ManifestKeyDoc {
                key: "emit_header",
                summary: "Emit companion C header file.",
                sample_value: "true",
            },
            ManifestKeyDoc {
                key: "inline_runtime",
                summary: "Inline `ril_core_rt.h` into generated output.",
                sample_value: "false",
            },
            ManifestKeyDoc {
                key: "freestanding",
                summary: "Emit freestanding C11 without OS headers.",
                sample_value: "false",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[target.\"js/node\"], [target.\"js/browser\"], [target.py]",
        parser_section: "target.js_py",
        sample_header: "[target.\"js/node\"]",
        notes: "",
        keys: &[
            ManifestKeyDoc {
                key: "out_dir",
                summary: "Output directory for emitted JS/Python files.",
                sample_value: "\"dist/js\"",
            },
            ManifestKeyDoc {
                key: "source_map",
                summary: "Emit JS source maps.",
                sample_value: "true",
            },
            ManifestKeyDoc {
                key: "emit_dts",
                summary: "Emit `.d.ts` declarations (JS targets).",
                sample_value: "true",
            },
            ManifestKeyDoc {
                key: "inline_runtime",
                summary: "Inline target runtime helpers.",
                sample_value: "false",
            },
        ],
    },
    ManifestSectionDoc {
        header: "[[ffi.c]]",
        parser_section: "ffi.c",
        sample_header: "[[ffi.c]]",
        notes: "Shared C source bundles; active bundles build once for native, C, and tests.",
        keys: &[
            ManifestKeyDoc {
                key: "module",
                summary: "Optional module path scoping this C bundle (e.g. `\"sub/codec\"`).",
                sample_value: "\"codec\"",
            },
            ManifestKeyDoc {
                key: "sources",
                summary: "Relative `.c` source files.",
                sample_value: "[\"vendor/a.c\"]",
            },
            ManifestKeyDoc {
                key: "include_dirs",
                summary: "Relative C include directories.",
                sample_value: "[\"vendor/include\"]",
            },
            ManifestKeyDoc {
                key: "defines",
                summary: "Preprocessor macro definitions (`NAME` or `NAME=VALUE`).",
                sample_value: "[\"NDEBUG\"]",
            },
            ManifestKeyDoc {
                key: "cflags",
                summary: "Allowed C compiler flags for this bundle.",
                sample_value: "[\"-O2\"]",
            },
            ManifestKeyDoc {
                key: "libs",
                summary: "Libraries to link (e.g. `[\"m\"]`; disallowed with `freestanding = true`).",
                sample_value: "[\"m\"]",
            },
        ],
    },
];

/// Renders `ril help guide` (`doc/PARADIGMS.md` + live lexer keywords and primitive types).
pub fn render_guide_topic() -> String {
    let mut out = String::with_capacity(EMBEDDED_GUIDE.len() + 512);
    out.push_str(EMBEDDED_GUIDE.trim_end());
    out.push_str("\n\n---\n\n## Reserved keywords and primitive types\n\n");
    let _ = writeln!(
        out,
        "Reserved keywords ({}, cannot be identifiers or field labels — E0113):",
        KEYWORDS.len()
    );
    let _ = writeln!(out, "  {}", KEYWORDS.join(" "));
    out.push('\n');
    let _ = writeln!(
        out,
        "Protected primitive types ({}, cannot be identifiers or field labels — E0113):",
        PRIMITIVES.len()
    );
    let _ = writeln!(out, "  {}", PRIMITIVES.join(" "));
    out
}

/// Renders `ril help manifest` from `MANIFEST_SECTIONS` and `NoProfile::ATOM_NAMES`.
pub fn render_manifest_topic() -> String {
    let mut out = String::from("ril.toml Manifest Reference\n\nSections:\n");
    for section in MANIFEST_SECTIONS {
        let _ = writeln!(out, "  {}", section.header);
        if !section.notes.is_empty() {
            let _ = writeln!(out, "    {}", section.notes);
        }
        for key in section.keys {
            let _ = writeln!(out, "    {:<26} {}", key.key, key.summary);
        }
        out.push('\n');
    }
    out.push_str(concat!(
        "Package test layout (`ril test <pkg_dir>`):\n",
        "  src/*_test.ril     Whitebox unit tests; import package root with `use pkg as Name`.\n",
        "  tests/*_test.ril   Blackbox integration tests; import by `[package].name`\n",
        "                     (e.g. `use my_pkg as MyPkg`).\n",
        "  Non-test `src/*.ril` files are not scanned by package-level `ril test <dir>` (pass the file\n",
        "  path directly to run inline tests). Use `ril check --with-lint --tests <dir>` or\n",
        "  `ril fix --tests <dir>` to check and fix package test targets alongside `src/`.\n\n",
    ));
    out.push_str("Behavior exclusions (`no` and `--no`):\n");
    let _ = writeln!(out, "  Accepts: {}.", NoProfile::ATOM_NAMES.join(", "));
    out.push_str(concat!(
        "  Effect aliases (such as `Effect::Managed`) belong in Ril source, not manifests or CLI flags.\n",
        "  Only `native` and `c` support excluding `gc` or `alloc`.\n",
        "  Target `c` excludes `gc` by default; all other targets start with an empty set.",
    ));
    out
}

/// Renders `ril help targets` from `CompileTarget::ALL` and `target_doc_summary`.
pub fn render_targets_topic() -> String {
    let mut out = String::from("Ril Compilation Targets & FFI Reference\n\nTargets:\n");
    for &target in CompileTarget::ALL {
        let _ = writeln!(
            out,
            "  {:<12} {}",
            target.as_str(),
            target_doc_summary(target)
        );
    }
    out.push_str(concat!(
        "\nForeign blocks & companion files:\n",
        "  ffi(c)       Uses `<stem>.decl.h` and `<stem>.ffi.c`. For shared C sources across modules,\n",
        "               declare `[[ffi.c]]` in `ril.toml` (`ril help manifest`). Active bundles build\n",
        "               once for native, C, and tests.\n",
        "  ffi(js/py)   Defaults to `<stem>.ffi.js` / `<stem>.ffi.py`, or pass a module specifier\n",
        "               such as `ffi(js: \"./host.mjs\")` or `ffi(py: \"math\")`.\n\n",
        "Shared libraries & `.rili` interfaces:\n",
        "  - Native `--unit lib` and `--unit cdylib` publish `.h` and `.rili` interface files.\n",
        "  - Shared exports require stateless, GC-free code.\n",
        "  - Use `meta[Ffi::Symbol::(\"name\")]` to export a custom symbol name.\n",
        "  - Snapshot an interface:  `ril check --unit lib --emit-interface api.rili <path>`\n",
        "  - Verify compatibility:   `ril check --unit lib --verify-compat api.rili <path>`\n\n",
        "Cross-target concurrency:\n",
        "  Run `ril doc std/parallel` and `ril doc std/task` for `Parallel::join` / `Task::join`\n",
        "  target threading, freestanding C11, and JS/Python async export conventions.\n\n",
        "Native cross-compilation:\n",
        "  Run `ril target --help` for `--triple` linker, archiver, and runtime search order.",
    ));
    out
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use lang_source::target::CompileTarget;
    use lang_syntax::macro_syntax::MacroPosition;

    use super::{
        MANIFEST_SECTIONS, macro_builtin_docs, macro_position_doc, render_guide_topic,
        render_manifest_topic, render_targets_topic, target_doc_summary,
    };
    use crate::package::{ACCEPTED_SECTION_KEYS, parse_manifest};

    /// Internal manifest keys intentionally omitted from user-facing `ril help manifest`.
    const INTERNAL_MANIFEST_KEYS: &[(&str, &str)] = &[("package", "stdlib")];

    #[test]
    fn manifest_docs_and_parser_keys_match_bidirectionally() {
        // 1. Forward check: every documented key is accepted by `parse_manifest`.
        let mut documented: BTreeSet<(&str, &str)> = BTreeSet::new();
        for section in MANIFEST_SECTIONS {
            for key_doc in section.keys {
                assert!(
                    documented.insert((section.parser_section, key_doc.key)),
                    "duplicate documented manifest key `{}.{}`",
                    section.parser_section,
                    key_doc.key
                );
                let toml = format!(
                    "{}\n{} = {}\n",
                    section.sample_header, key_doc.key, key_doc.sample_value
                );
                let parsed = parse_manifest(&toml);
                assert!(
                    parsed.is_ok(),
                    "documented ril.toml key `{}.{}` rejected by parser: {:?}\n{toml}",
                    section.sample_header,
                    key_doc.key,
                    parsed.err()
                );
            }
        }

        // 2. Reverse check: every canonical parser key (except internal keys) is documented,
        // and no documented key is missing from `ACCEPTED_SECTION_KEYS`.
        let internal: BTreeSet<(&str, &str)> = INTERNAL_MANIFEST_KEYS.iter().copied().collect();
        let mut parser_keys: BTreeSet<(&str, &str)> = BTreeSet::new();
        for &(section, keys) in ACCEPTED_SECTION_KEYS {
            for &key in keys {
                assert!(
                    parser_keys.insert((section, key)),
                    "duplicate parser key entry `{section}.{key}`"
                );
                if !internal.contains(&(section, key)) {
                    assert!(
                        documented.contains(&(section, key)),
                        "manifest parser key `{section}.{key}` is missing from MANIFEST_SECTIONS"
                    );
                }
            }
        }
        for &(section, key) in &documented {
            assert!(
                parser_keys.contains(&(section, key)),
                "documented key `{section}.{key}` is not listed in ACCEPTED_SECTION_KEYS"
            );
        }
    }

    #[test]
    fn target_and_macro_help_tables_cover_all_variants() {
        for &target in CompileTarget::ALL {
            assert!(
                !target_doc_summary(target).is_empty(),
                "empty doc summary for {target:?}"
            );
        }
        for &position in MacroPosition::ALL {
            let (sig, summary) = macro_position_doc(position);
            assert!(
                sig.contains(position.type_name()),
                "signature `{sig}` missing type name `{}`",
                position.type_name()
            );
            assert!(!summary.is_empty(), "empty doc summary for {position:?}");
        }
        let builtins = macro_builtin_docs();
        assert_eq!(builtins.len(), MacroPosition::ALL.len() + 6);
        assert!(render_guide_topic().contains("Reserved keywords"));
        assert!(render_manifest_topic().contains("Behavior exclusions"));
        assert!(render_targets_topic().contains("Native cross-compilation"));
    }
}
