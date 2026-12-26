use lang_abi::heap::{
    FLAG_HAS_NESTED_PTRS, FLAG_UNMANAGED, KIND_F64, KIND_RECORD, KIND_TAG_N, KIND_TAG1, KIND_TAG2,
    KIND_TUPLE,
};

use crate::{ObjHeader, ObjSeqHeader, ObjTag1, ObjTag2};

/// Deep-copies a flat `FLAG_UNMANAGED` stack composite graph into a caller-allocated `sret` buffer.
///
/// Immediate scalars, unit tags, and GC-managed pointers are returned unchanged.
/// Nested composite pointers are identified strictly via `FLAG_HAS_NESTED_PTRS` + the `ptr_mask`
/// word stored at `val - 8`, so unboxed `f64` fields are never misinterpreted as pointers.
///
/// # Safety
/// `dst_buf` must be null or point to an 8-byte aligned writable buffer large enough to hold
/// the flat composite layout computed by `TypedProgram::flat_sret_bytes`.
#[allow(
    unsafe_code,
    reason = "copies flat FLAG_UNMANAGED composite graph into caller stack sret buffer"
)]
pub unsafe fn sret_copy(dst_buf: *mut u8, val: u64) -> u64 {
    if dst_buf.is_null() || val == 0 || (val & 7) != 0 {
        return val;
    }
    let dst_addr = dst_buf as u64;
    if val == dst_addr || val == dst_addr.wrapping_add(8) {
        return val;
    }
    let mut cursor = 0usize;
    // SAFETY: `val` is a live 8-byte aligned object pointer and `dst_buf` is valid.
    unsafe { sret_copy_inner(dst_buf, &mut cursor, val) }
}

#[allow(unsafe_code, reason = "recursive helper for sret_copy")]
unsafe fn sret_copy_inner(dst_buf: *mut u8, cursor: &mut usize, val: u64) -> u64 {
    if val == 0 || (val & 7) != 0 {
        return val;
    }
    // SAFETY: aligned non-null pointer has valid `ObjHeader`.
    let hdr = unsafe { &*(val as *const ObjHeader) };
    if (hdr.flags & FLAG_UNMANAGED) == 0 {
        return val;
    }
    let has_nested = (hdr.flags & FLAG_HAS_NESTED_PTRS) != 0;
    let ptr_mask = if has_nested {
        // SAFETY: `FLAG_HAS_NESTED_PTRS` guarantees an 8-byte `ptr_mask` immediately before header.
        unsafe { (val as *const u8).sub(8).cast::<u64>().read() }
    } else {
        0
    };
    let (node_bytes, fields_off, field_count) = match hdr.kind {
        KIND_TAG1 => (
            core::mem::size_of::<ObjTag1>(),
            lang_abi::layout::TAG_PAYLOAD_OFF,
            1usize,
        ),
        KIND_TAG2 => (
            core::mem::size_of::<ObjTag2>(),
            lang_abi::layout::TAG2_A_OFF,
            2usize,
        ),
        KIND_F64 => (24usize, 0usize, 0usize),
        KIND_RECORD | KIND_TUPLE | KIND_TAG_N => {
            // SAFETY: `ObjSeqHeader` layout matches `KIND_RECORD`/`KIND_TUPLE`/`KIND_TAG_N`.
            let len = unsafe { (*(val as *const ObjSeqHeader)).len };
            (
                core::mem::size_of::<ObjSeqHeader>() + len * 8,
                lang_abi::layout::SEQ_ITEMS_OFF,
                len,
            )
        }
        _ => return val,
    };
    if has_nested {
        // SAFETY: reserve 8 bytes before copied node header to preserve `ptr_mask`.
        unsafe {
            dst_buf.add(*cursor).cast::<u64>().write(ptr_mask);
        }
        *cursor += 8;
    }
    // SAFETY: `dst_buf + *cursor` has at least `node_bytes` bytes.
    let dst_node = unsafe { dst_buf.add(*cursor) };
    *cursor += node_bytes;
    // SAFETY: source and destination do not overlap (callee stack -> caller sret buf).
    unsafe {
        core::ptr::copy_nonoverlapping(val as *const u8, dst_node, node_bytes);
    }
    // Clear `FLAG_ARENA` on copied stack node so it is treated as a pure stack composite.
    // SAFETY: `dst_node` begins with `ObjHeader`.
    unsafe {
        (*dst_node.cast::<ObjHeader>()).flags = FLAG_UNMANAGED | (hdr.flags & FLAG_HAS_NESTED_PTRS);
        (*dst_node.cast::<ObjHeader>()).next = core::ptr::null_mut();
    }
    if ptr_mask != 0 && field_count > 0 {
        // SAFETY: `dst_node + fields_off` holds `field_count` 64-bit words.
        let fields_ptr = unsafe { dst_node.add(fields_off).cast::<u64>() };
        for i in 0..field_count.min(64) {
            if ((ptr_mask >> i) & 1) != 0 {
                // SAFETY: `i < field_count`.
                let child = unsafe { fields_ptr.add(i).read() };
                // SAFETY: recursive copy into remaining `dst_buf` tail.
                let copied = unsafe { sret_copy_inner(dst_buf, cursor, child) };
                // SAFETY: `i < field_count`.
                unsafe {
                    fields_ptr.add(i).write(copied);
                }
            }
        }
    }
    dst_node as u64
}
