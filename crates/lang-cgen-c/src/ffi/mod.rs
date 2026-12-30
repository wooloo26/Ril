//! Safe zero-shortcut `ffi(c)` FFI contract header (`*.decl.h`) generator and boundary guard emitter.
//!
//! Powers BOTH:
//! - `--target c` (`emit_decl_headers` + `emit_c_target_wrappers`), and
//! - Cranelift `--target native` (`emit_native_decl_c_artifacts` generating `*.decl.h` +
//!   `__ril_decl_thunk.c` linked alongside companion `*.ffi.c` translation units).

mod decl_header;
mod marshal;
mod native_thunk;
mod types;
mod wrappers;

pub(crate) use decl_header::COMMON_DECL_PRELUDE;
pub use decl_header::emit_decl_headers;
pub(crate) use native_thunk::emit_c_target_wrappers;
pub use native_thunk::emit_native_decl_c_artifacts;
pub(crate) use types::{CTypeRegistry, buffer_elem_is_raw_c, int_c_type, sanitize_ident};

use std::path::Path;

use lang_mir::{FfiSchema, ForeignFn, Program};

pub(super) const SMALL_INT_MIN: i64 = -(1i64 << 62);
pub(super) const SMALL_INT_MAX: i64 = (1i64 << 62) - 1;

/// Returns the companion C11 contract header filename for an `ffi(c)` function (e.g. `crypto.decl.h`).
pub fn decl_header_file_name(ffn: &ForeignFn) -> String {
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    format!("{stem}.decl.h")
}

/// Returns `true` if `program` contains any `ffi(c)` foreign functions.
pub fn has_c_foreign_fns(program: &Program) -> bool {
    program.foreign_fns.iter().any(|f| f.decl_target == "c")
}

/// Returns the C wrapper function symbol called by `--target c` emitted functions.
pub(crate) fn c_wrapper_symbol(ffn: &ForeignFn) -> String {
    format!("ril_ffi_call_{}", ffn.id.0)
}

/// Returns `true` if `ffn` returns an unboxed `double` directly in the `--target c` ABI.
pub(crate) fn c_wrapper_returns_f64(ffn: &ForeignFn) -> bool {
    matches!(ffn.result, FfiSchema::F64 { .. })
}
