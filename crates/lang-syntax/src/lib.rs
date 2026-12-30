#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

pub mod directive;
pub mod doc;
pub mod lexer;
pub mod parser;
pub mod syntax;
pub mod visit;
