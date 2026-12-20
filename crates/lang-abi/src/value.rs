//! Tagged 64-bit `Value` bit patterns and reserved sum tag IDs.

/// Low-bit mask for immediate value tags.
pub const IMM_TAG_MASK: u64 = 0b111;

/// Immediate bit pattern for `()`.
pub const TAG_UNIT: u64 = 0;

/// Immediate bit pattern for `false`.
pub const TAG_FALSE: u64 = 0b010;

/// Immediate bit pattern for `true`.
pub const TAG_TRUE: u64 = 0b110;

/// Low-bit tag for 63-bit signed SmallInt immediates (`(n << 1) | 1`).
pub const SMALL_INT_TAG: u64 = 0b001;

/// Minimum signed integer representable as an unboxed 63-bit `SmallInt`.
pub const SMALL_INT_MIN: i64 = i64::MIN >> 1;

/// Maximum signed integer representable as an unboxed 63-bit `SmallInt`.
pub const SMALL_INT_MAX: i64 = i64::MAX >> 1;

/// Low-3-bit tag for unit sum variants (`(tag_id << 3) | 0b100`).
pub const UNIT_TAG_BITS: u64 = 0b100;

/// Reserved runtime tag IDs registered ahead of user-defined variants.
pub const TAG_NONE: u32 = 0;
pub const TAG_SOME: u32 = 1;
pub const TAG_OK: u32 = 2;
pub const TAG_ERR: u32 = 3;
pub const TAG_SET: u32 = 4;

/// Names corresponding to `TAG_NONE..=TAG_SET`.
pub const RESERVED_TAG_NAMES: &[&str] = &["None", "Some", "Ok", "Err", "Set"];
