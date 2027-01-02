//! Embedded Ril standard library sources (`std/src/**/*.ril`).
//!
//! Isolated in its own leaf crate so editing `std/src/**/*.ril` only recompiles this tiny
//! static-data crate instead of invalidating `lang-hir`, `lang-ty`, `lang-access`,
//! `lang-mir`, and all downstream crates.

#![forbid(unsafe_code)]

include!(concat!(env!("OUT_DIR"), "/std_sources.rs"));
