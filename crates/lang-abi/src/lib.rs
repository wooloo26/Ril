//! Shared ABI contract between `lang-mir`, `lang-cgen-native`, and `lang-rt`.
//!
//! All tagged-value bit encodings, heap object kinds/flags, `#[repr(C)]` struct field
//! offsets, effect handler arm codes, and typed `lrt_*` runtime symbols live here as
//! the single source of truth. `lang-rt` verifies every offset and symbol at compile
//! time and in unit tests.

#![cfg_attr(not(test), no_std)]
#![forbid(unsafe_code)]

pub mod ctl;
pub mod features;
pub mod heap;
pub mod layout;
pub mod ops;
pub mod value;
