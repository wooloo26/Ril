#![forbid(unsafe_code)]

//! MIR-to-JavaScript (ESM) transpiler, TypeScript declaration generator (`.d.ts` and
//! `*.decl.d.ts`), and Source Map v3 emitter for Ril's `js/node` and `js/browser` targets.

mod dts;
mod emit;
mod ffi;
mod runtime;
mod sourcemap;

use lang_mir::Program;
use lang_source::diag::Diagnostic;

/// Code generation options controlling ESM JS, Source Map v3, `.d.ts`, and runtime packaging.
#[derive(Clone, Debug)]
pub struct JsEmitOptions {
    /// Emit a Source Map v3 JSON document (with `x_google_ignoreList`).
    pub emit_source_map: bool,
    /// Emit TypeScript `.d.ts` declarations for public exports.
    pub emit_dts: bool,
    /// Inline `@ril/runtime` directly into the generated `.mjs` bundle so it executes standalone
    /// without external `node_modules` resolution.
    pub inline_runtime: bool,
    /// Emit executable entry bootstrap (`runAsync` + exit code handling) instead of library exports.
    pub is_executable: bool,
    /// Output JS file basename (used in `//# sourceMappingURL=` and Source Map `file`).
    pub output_file_name: String,
    /// Optional base directory path used to compute relative companion `*.ffi.js` import specifiers.
    pub ffi_module_base: Option<String>,
    /// Emit a single-process `__TEST_BATCH` runner entrypoint alongside single-test dispatch.
    pub test_batch: bool,
}

impl Default for JsEmitOptions {
    fn default() -> Self {
        Self {
            emit_source_map: true,
            emit_dts: true,
            inline_runtime: false,
            is_executable: true,
            output_file_name: "index.mjs".to_owned(),
            ffi_module_base: None,
            test_batch: false,
        }
    }
}

/// Generated JavaScript compilation artifacts for a single Ril program or library package.
#[derive(Clone, Debug)]
pub struct JsOutput {
    /// Emitted ES module JavaScript source.
    pub js: String,
    /// Optional Source Map v3 JSON (`*.js.map`).
    pub source_map: Option<String>,
    /// Optional TypeScript declaration file (`*.d.ts`) for library exports.
    pub dts: Option<String>,
    /// Companion TypeScript contract files `(filename, content)` for every `decl` host module.
    pub ffi_contracts: Vec<(String, String)>,
}

/// Compiles a lowered MIR `Program` into JavaScript ESM, optional Source Map v3, `.d.ts`,
/// and companion `*.decl.d.ts` files.
pub fn emit(program: &Program, options: &JsEmitOptions) -> Result<JsOutput, Diagnostic> {
    emit::emit_program(program, options)
}

/// Emits the tree-shaken inlined JS runtime (including conditional `node:*` imports) for `target`
/// and `features`, used by tests to syntax-check every feature combination independently.
pub fn slice_inlined_runtime(
    target: lang_source::target::CompileTarget,
    features: lang_mir::RuntimeFeatures,
) -> String {
    emit::slice_inlined_runtime(target, features.close_deps())
}
