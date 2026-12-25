//! Effect handler arm codes and runtime unwind discriminants.

/// Encoded handler arm kind passed in dynamic handler frame descriptors.
pub const ARM_FN: i64 = 0;
pub const ARM_CTL_CORO: i64 = 1;
pub const ARM_CTL_TAIL: i64 = 2;
pub const ARM_CTL_ABORT: i64 = 3;
pub const ARM_CTL_TAIL_DIRECT0: i64 = 4;
pub const ARM_CTL_TAIL_DIRECT1: i64 = 5;
pub const ARM_CTL_TAIL_DIRECT2: i64 = 6;

/// `Runtime.unwinding` byte discriminants.
pub const UNWIND_NONE: u8 = 0;
pub const UNWIND_PANIC: u8 = 1;
pub const UNWIND_ABORT: u8 = 2;
pub const UNWIND_CTL_ABORT: u8 = 3;
pub const UNWIND_EXIT: u8 = 4;
pub const UNWIND_OOM: u8 = 5;
