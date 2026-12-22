#![forbid(unsafe_code)]
#![deny(clippy::indexing_slicing)]

pub mod diag;
pub mod fix;
pub mod span;
pub mod symbol;
pub mod target;

/// Directory names skipped during recursive repository / source discovery.
pub fn is_ignored_dir_name(name: &str) -> bool {
    matches!(
        name,
        ".git" | "target" | ".local" | ".ril-cache" | "node_modules" | ".lake"
    )
}

#[macro_export]
macro_rules! ice {
    ($($arg:tt)*) => {{
        #[allow(clippy::panic, reason = "report a violated compiler invariant")]
        {
            panic!("internal compiler error: {}", format_args!($($arg)*))
        }
    }};
}
