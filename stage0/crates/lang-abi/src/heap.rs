//! Heap object kind discriminants and GC header flag bits.

pub const KIND_TAG1: u8 = 1;
pub const KIND_TAG2: u8 = 2;
pub const KIND_F64: u8 = 3;
pub const KIND_RECORD: u8 = 4;
pub const KIND_ARRAY: u8 = 5;
pub const KIND_FLOAT_ARRAY: u8 = 6;
pub const KIND_BOXED: u8 = 7;
pub const KIND_CLOSURE: u8 = 8;
pub const KIND_TUPLE: u8 = 9;
pub const KIND_TAG_N: u8 = 10;
pub const KIND_STATIC_BYTES: u8 = 11;
pub const KIND_PACKED_ARRAY: u8 = 12;
/// Static rodata UTF-8 string (`StaticBytes` layout; `header.aux` caches Unicode scalar count, or `u32::MAX` if >= `u32::MAX`).
pub const KIND_STATIC_STR: u8 = 13;

/// Element kind stored in `GcHeader::aux` for `KIND_PACKED_ARRAY`.
pub const PACKED_U64: u32 = 1;
pub const PACKED_I64: u32 = 2;
pub const PACKED_U8: u32 = 3;
pub const PACKED_I8: u32 = 4;
pub const PACKED_U16: u32 = 5;
pub const PACKED_I16: u32 = 6;
pub const PACKED_U32: u32 = 7;
pub const PACKED_I32: u32 = 8;
pub const PACKED_F32: u32 = 9;

/// Element byte size for a `KIND_PACKED_ARRAY` `GcHeader::aux` tag.
pub const fn packed_elem_size(kind: u32) -> usize {
    match kind {
        PACKED_U8 | PACKED_I8 => 1,
        PACKED_U16 | PACKED_I16 => 2,
        PACKED_U32 | PACKED_I32 | PACKED_F32 => 4,
        _ => 8,
    }
}

/// Header flag bits shared between `lang-rt` and Cranelift inline write barriers:
/// - Bit 0 (`0x01`): Major GC flip-bit mark parity.
/// - Bit 1 (`0x02`): Object lives in the young nursery generation.
/// - Bit 2 (`0x04`): Object is allocated inside an Immix 64 KiB block (POD, no Drop).
/// - Bit 3 (`0x08`): Old-Gen object is already queued in `GcRuntime.remembered_set`.
/// - Bit 4 (`0x10`): Non-GC object (scope-owned malloc or bump arena; ignored by GC trace/write barrier).
/// - Bit 5 (`0x20`): Object lives in a bump `Sys::Arena` arena (`header.next` points to owning arena).
pub const FLAG_MARK_MASK: u8 = 0x01;
pub const FLAG_YOUNG: u8 = 0x02;
pub const FLAG_IMMIX: u8 = 0x04;
pub const FLAG_REMEMBERED: u8 = 0x08;
pub const FLAG_UNMANAGED: u8 = 0x10;
pub const FLAG_ARENA: u8 = 0x20;
/// Non-GC stack composite has an 8-byte `ptr_mask` stored at `ptr - 8` listing nested pointer fields.
pub const FLAG_HAS_NESTED_PTRS: u8 = 0x40;
/// Non-owning disjoint slice view created by `Array::split_mut` (fixed capacity, zero-copy).
pub const FLAG_SLICE_VIEW: u8 = 0x80;
