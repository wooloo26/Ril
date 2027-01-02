//! Portable C11 zero-GC backend (`--target c`) for Ril.
//!
//! Emits strict, warning-free C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) targeting the
//! zero-GC `no = ["gc"]` profile, paired with the embedded single-header runtime
//! `ril_core_rt.h` and optional public C11 library headers (`--unit lib`).

#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

mod emit;
pub mod ffi;
pub mod header;
mod runtime;
mod validate;

use lang_mir as mir;
use lang_source::diag::Diagnostic;

/// Assembles the full pure-C11 zero-GC runtime header (`ril_core_rt.h`) with every subsystem.
pub fn full_runtime_header() -> String {
    runtime::assemble_runtime_header(mir::RuntimeFeatures::ALL)
}

/// Slices and assembles the modular C11 runtime headers down to the exact `features` bitmask.
pub fn slice_runtime_header(features: mir::RuntimeFeatures) -> String {
    runtime::assemble_runtime_header(features)
}

/// Configuration controlling C11 code emission.
#[derive(Clone, Debug)]
pub struct CEmitOptions {
    /// Emit `int main(void)` executable entry wrapper.
    pub is_executable: bool,
    /// Emit a public `.h` library header when `--unit lib` exports functions.
    pub emit_header: bool,
    /// Inline `ril_core_rt.h` directly inside the emitted `.c` file instead of `#include "ril_core_rt.h"`.
    pub inline_runtime: bool,
    /// Emit bare-metal freestanding C11 (`#define RIL_FREESTANDING 1`, zero OS headers/libc).
    pub freestanding: bool,
    /// Base module/package stem used for C header include guards and exported symbol prefixes.
    pub module_stem: String,
}

impl Default for CEmitOptions {
    fn default() -> Self {
        Self {
            is_executable: true,
            emit_header: true,
            inline_runtime: false,
            freestanding: false,
            module_stem: "ril_module".to_owned(),
        }
    }
}

/// All generated C11 artifacts for a single compilation unit.
#[derive(Clone, Debug)]
pub struct COutput {
    /// Generated C11 translation unit source (`<stem>.c`).
    pub c_source: String,
    /// Optional public library header (`<stem>.h`) when `emit_header` is true and exports exist.
    pub header: Option<String>,
    /// Standalone `ril_core_rt.h` content when `inline_runtime` is false.
    pub runtime_header: Option<String>,
    /// Generated `*.decl.h` C FFI contract headers for `ffi(c) Name { ... }` blocks (filename, contents).
    pub decl_headers: Vec<(String, String)>,
}

/// Validates and lowers a zero-GC MIR `Program` into portable C11 source and headers.
pub fn emit(program: &mir::Program, options: &CEmitOptions) -> Result<COutput, Diagnostic> {
    let analysis = mir::ProgramAnalysis::compute(program);
    validate::validate_program(program, &analysis.reachable, options.freestanding)?;
    let sliced_rt = slice_runtime_header(analysis.features);
    let decl_headers = ffi::emit_decl_headers(program)?;
    let (c_source, header) = emit::emit_program(
        program,
        &analysis.reachable,
        &decl_headers,
        &sliced_rt,
        options,
    )?;
    let runtime_header = if options.inline_runtime {
        None
    } else {
        Some(sliced_rt)
    };
    Ok(COutput {
        c_source,
        header,
        runtime_header,
        decl_headers,
    })
}
