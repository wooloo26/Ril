#![forbid(unsafe_code)]

pub mod access;
pub mod behavior;
pub mod iface;
pub mod tests;
pub mod ty;
pub use lang_hir as hir;
pub use lang_syntax::syntax;
