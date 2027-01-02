//! Tagged 64-bit `Value` bit patterns and reserved sum tag IDs.

/// Low-bit mask for immediate value tags.
pub const IMM_TAG_MASK: u64 = 0b111;

/// Immediate bit pattern for `()`.
pub const TAG_UNIT: u64 = 0;

/// Immediate bit pattern for `false`.
pub const TAG_FALSE: u64 = 0b010;

/// Immediate bit pattern for `true`.
pub const TAG_TRUE: u64 = 0b110;

/// Low-32-bit immediate tag for IEEE-754 binary32 `f32` (`(f32_bits << 32) | 0b1010`).
///
/// Shares low-3-bit pattern `0b010` with `TAG_FALSE`, so `is_immediate()` is always `true`,
/// while bit 3 (`1`) makes it strictly disjoint from `TAG_UNIT` (`0`), `TAG_FALSE` (`2`),
/// `TAG_TRUE` (`6`), `SmallInt` (odd), `UNIT_TAG_BITS` (`0b100`), and 8-byte heap pointers.
pub const TAG_F32: u64 = 0b1010;

/// Low-32-bit mask for identifying immediate `f32` values (`(v & TAG_F32_MASK) == TAG_F32`).
pub const TAG_F32_MASK: u64 = 0xFFFF_FFFF;

/// Encodes an IEEE-754 binary32 bit pattern as a tagged 64-bit immediate `Value`.
#[inline]
pub const fn tag_f32(bits: u32) -> u64 {
    ((bits as u64) << 32) | TAG_F32
}

/// Reports whether a 64-bit `Value` bit pattern holds an immediate `f32`.
#[inline]
pub const fn is_f32_value(raw: u64) -> bool {
    (raw & TAG_F32_MASK) == TAG_F32
}

/// Extracts the IEEE-754 binary32 bit pattern from a tagged immediate `f32` `Value`.
#[inline]
pub const fn untag_f32(raw: u64) -> u32 {
    (raw >> 32) as u32
}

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
