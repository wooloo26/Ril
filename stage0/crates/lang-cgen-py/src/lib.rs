#![forbid(unsafe_code)]

//! MIR-to-Python 3.12+ transpiler, `.pyi` typing stub generator (library `.pyi` and companion
//! `*.decl.pyi` `Protocol` contracts), and modular fiber-isolated generator-trampoline runtime
//! for Ril's `--target py` backend.

mod emit;
mod ffi;
mod runtime;

use lang_mir::Program;
use lang_source::diag::Diagnostic;

/// Code generation options controlling emitted `.py` and `.pyi` typing stubs.
#[derive(Clone, Debug)]
pub struct PyEmitOptions {
    /// Emit `.pyi` typing stubs for public exports (`--unit lib`).
    pub emit_pyi: bool,
    /// Emit executable entry bootstrap (`if __name__ == "__main__":`) instead of library exports.
    pub is_executable: bool,
    /// Output Python file basename (e.g. `main.py`).
    pub output_file_name: String,
    /// Emit a single-process `__TEST_BATCH` runner entrypoint alongside single-test dispatch.
    pub test_batch: bool,
}

impl Default for PyEmitOptions {
    fn default() -> Self {
        Self {
            emit_pyi: true,
            is_executable: true,
            output_file_name: "main.py".to_owned(),
            test_batch: false,
        }
    }
}

/// Generated Python compilation artifacts for a single Ril program or library package.
#[derive(Clone, Debug)]
pub struct PyOutput {
    /// Emitted standalone Python 3.12+ module source (including assembled runtime).
    pub py: String,
    /// Optional `.pyi` typing stub for library exports (`--unit lib`).
    pub pyi: Option<String>,
    /// Companion `*.decl.pyi` contract files `(filename, content)` for every `use py ... as Name` block.
    pub ffi_contracts: Vec<(String, String)>,
}

/// Compiles a lowered MIR `Program` into Python 3.12+ source, optional `.pyi` library stub,
/// and companion `*.decl.pyi` contracts.
pub fn emit(program: &Program, options: &PyEmitOptions) -> Result<PyOutput, Diagnostic> {
    emit::emit_program(program, options)
}

/// Assembles the modular Python 3.12+ runtime down to `features`, used by tests to verify syntax
/// and import cleanliness across every feature bit.
pub fn slice_runtime(features: lang_mir::RuntimeFeatures) -> String {
    runtime::assemble_runtime(features)
}
