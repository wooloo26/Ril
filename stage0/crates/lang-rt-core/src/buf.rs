use core::alloc::Layout;

use lang_abi::value::{TAG_FALSE, TAG_TRUE, TAG_UNIT, is_f32_value, tag_f32, untag_f32};

use crate::{
    SYS_BUF_FLAG_EXTERNAL, SysBufHeader, decode_handle, encode_handle,
    os::{alloc, dealloc, realloc_mem},
    tag_small_int, untag_small_int,
};

#[inline]
fn buf_data_layout(elem_size: u32, len: usize) -> Option<Layout> {
    match elem_size {
        1 => Layout::array::<u8>(len).ok(),
        2 => Layout::array::<u16>(len).ok(),
        4 => Layout::array::<u32>(len).ok(),
        8 => Layout::array::<u64>(len).ok(),
        es if es >= 8 && es.is_multiple_of(8) => {
            let total = (es as usize).checked_mul(len)?;
            Layout::from_size_align(total, 8).ok()
        }
        _ => None,
    }
}

#[allow(
    unsafe_code,
    reason = "manual non-GC packed heap buffer allocation via std::alloc::alloc"
)]
pub fn sys_buf_alloc(count_val: u64, init: u64, elem_size_val: u64, elem_kind_val: u64) -> u64 {
    let Some(count) = untag_small_int(count_val) else {
        return tag_small_int(0);
    };
    if count < 0 {
        return tag_small_int(0);
    }
    let raw_size = untag_small_int(elem_size_val).unwrap_or(8);
    let raw_kind = untag_small_int(elem_kind_val).unwrap_or(0);
    if raw_size <= 0 || !(0..=6).contains(&raw_kind) {
        return tag_small_int(0);
    }
    let elem_size = raw_size as u32;
    let elem_kind = raw_kind as u16;
    if elem_kind == 3 {
        if elem_size < 8 || !elem_size.is_multiple_of(8) || elem_size > 512 {
            return tag_small_int(0);
        }
    } else if !matches!(elem_size, 1 | 2 | 4 | 8) {
        return tag_small_int(0);
    }
    let len = count as usize;
    let hdr_layout = Layout::new::<SysBufHeader>();
    if len == 0 {
        // SAFETY: `SysBufHeader` has non-zero size (24B) and 8-byte alignment; 0 data malloc.
        let hdr_ptr = unsafe { alloc(hdr_layout) }.cast::<SysBufHeader>();
        if hdr_ptr.is_null() {
            return tag_small_int(0);
        }
        // SAFETY: `hdr_ptr` is newly allocated and aligned for `SysBufHeader`.
        unsafe {
            hdr_ptr.write(SysBufHeader {
                ptr: core::ptr::null_mut(),
                len: 0,
                elem_size,
                elem_kind,
                flags: 0,
            });
        }
        return encode_handle(hdr_ptr);
    }
    let Some(data_layout) = buf_data_layout(elem_size, len) else {
        return tag_small_int(0);
    };
    // SAFETY: `len > 0` guarantees non-zero layout size.
    let data_ptr = unsafe { alloc(data_layout) };
    if data_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `data_ptr` is aligned and sized for `len` elements of `elem_size` bytes.
    unsafe {
        if elem_kind == 3 {
            let src = (init as *const u8).add(lang_abi::layout::REC_FIELDS_OFF);
            let stride = elem_size as usize;
            for i in 0..len {
                core::ptr::copy_nonoverlapping(src, data_ptr.add(i * stride), stride);
            }
        } else {
            match elem_size {
                1 => {
                    let raw = untag_small_int(init).unwrap_or(0) as u8;
                    data_ptr.write_bytes(raw, len);
                }
                2 => {
                    let raw = untag_small_int(init).unwrap_or(0) as u16;
                    let dst = data_ptr.cast::<u16>();
                    for i in 0..len {
                        dst.add(i).write(raw);
                    }
                }
                4 => {
                    let raw = if elem_kind == 6 {
                        untag_f32(init)
                    } else {
                        untag_small_int(init).unwrap_or(0) as u32
                    };
                    let dst = data_ptr.cast::<u32>();
                    for i in 0..len {
                        dst.add(i).write(raw);
                    }
                }
                _ => {
                    let dst = data_ptr.cast::<u64>();
                    for i in 0..len {
                        dst.add(i).write(init);
                    }
                }
            }
        }
    }
    // SAFETY: `SysBufHeader` has non-zero size and 8-byte alignment.
    let hdr_ptr = unsafe { alloc(hdr_layout) }.cast::<SysBufHeader>();
    if hdr_ptr.is_null() {
        // SAFETY: `data_ptr` was allocated with `data_layout`.
        unsafe { dealloc(data_ptr, data_layout) };
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is newly allocated and aligned for `SysBufHeader`.
    unsafe {
        hdr_ptr.write(SysBufHeader {
            ptr: data_ptr,
            len,
            elem_size,
            elem_kind,
            flags: 0,
        });
    }
    encode_handle(hdr_ptr)
}

#[allow(
    unsafe_code,
    reason = "manual non-GC heap buffer deallocation via std::alloc::dealloc"
)]
pub fn sys_buf_free(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` was allocated by `sys_buf_alloc` and linear ownership guarantees single free.
    unsafe {
        let hdr = hdr_ptr.read();
        if (hdr.flags & SYS_BUF_FLAG_EXTERNAL) != 0 {
            return TAG_UNIT;
        }
        if hdr.len > 0
            && !hdr.ptr.is_null()
            && let Some(data_layout) = buf_data_layout(hdr.elem_size, hdr.len)
        {
            dealloc(hdr.ptr, data_layout);
        }
        dealloc(hdr_ptr.cast::<u8>(), Layout::new::<SysBufHeader>());
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "reads length field of live linear Sys::Buf header"
)]
pub fn sys_buf_len(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed via `ref`/`mut`.
    let len = unsafe { (*hdr_ptr).len };
    tag_small_int(len as i64)
}

#[allow(
    unsafe_code,
    reason = "reads packed element of live linear Sys::Buf within bounds"
)]
pub fn sys_buf_get(handle: u64, idx_val: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return TAG_UNIT;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` and index is bounds-checked below.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        if i >= hdr.len {
            return TAG_UNIT;
        }
        match hdr.elem_size {
            1 => {
                let raw = hdr.ptr.add(i).read();
                let n = if hdr.elem_kind == 1 {
                    i64::from(raw as i8)
                } else {
                    i64::from(raw)
                };
                tag_small_int(n)
            }
            2 => {
                let raw = hdr.ptr.cast::<u16>().add(i).read();
                let n = if hdr.elem_kind == 1 {
                    i64::from(raw as i16)
                } else {
                    i64::from(raw)
                };
                tag_small_int(n)
            }
            4 => {
                let raw = hdr.ptr.cast::<u32>().add(i).read();
                if hdr.elem_kind == 6 {
                    return tag_f32(raw);
                }
                let n = if hdr.elem_kind == 1 {
                    i64::from(raw as i32)
                } else {
                    i64::from(raw)
                };
                tag_small_int(n)
            }
            _ => hdr.ptr.cast::<u64>().add(i).read(),
        }
    }
}

#[allow(
    unsafe_code,
    reason = "writes packed element of live exclusively borrowed linear Sys::Buf within bounds"
)]
pub fn sys_buf_set(handle: u64, idx_val: u64, val: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return TAG_UNIT;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut` and index is bounds-checked below.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        if i < hdr.len {
            if hdr.elem_kind == 3 {
                let src = (val as *const u8).add(lang_abi::layout::REC_FIELDS_OFF);
                let stride = hdr.elem_size as usize;
                core::ptr::copy_nonoverlapping(src, hdr.ptr.add(i * stride), stride);
            } else {
                match hdr.elem_size {
                    1 => {
                        let raw = untag_small_int(val).unwrap_or(0) as u8;
                        hdr.ptr.add(i).write(raw);
                    }
                    2 => {
                        let raw = untag_small_int(val).unwrap_or(0) as u16;
                        hdr.ptr.cast::<u16>().add(i).write(raw);
                    }
                    4 => {
                        let raw = if hdr.elem_kind == 6 {
                            untag_f32(val)
                        } else {
                            untag_small_int(val).unwrap_or(0) as u32
                        };
                        hdr.ptr.cast::<u32>().add(i).write(raw);
                    }
                    _ => {
                        hdr.ptr.cast::<u64>().add(i).write(val);
                    }
                }
            }
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "reads a single u64 field word from a flat-record Sys::Buf element within bounds"
)]
pub fn sys_buf_get_word(handle: u64, idx_val: u64, word_idx: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return 0;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return 0;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` and element/word indices are bounds-checked.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        let w = word_idx as usize;
        let words = (hdr.elem_size as usize) / 8;
        if i >= hdr.len || w >= words {
            return 0;
        }
        let slot = hdr.ptr.add(i * hdr.elem_size as usize).cast::<u64>();
        slot.add(w).read()
    }
}

pub fn sys_buf_get_word_f64(handle: u64, idx_val: u64, word_idx: u64) -> f64 {
    f64::from_bits(sys_buf_get_word(handle, idx_val, word_idx))
}

#[allow(
    unsafe_code,
    reason = "writes a single u64 field word into a flat-record Sys::Buf element within bounds"
)]
pub fn sys_buf_set_word(handle: u64, idx_val: u64, word_idx: u64, val: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return TAG_UNIT;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut` and indices are bounds-checked.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        let w = word_idx as usize;
        let words = (hdr.elem_size as usize) / 8;
        if i < hdr.len && w < words {
            let slot = hdr.ptr.add(i * hdr.elem_size as usize).cast::<u64>();
            slot.add(w).write(val);
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "manual non-GC unboxed f64 heap buffer allocation via std::alloc::alloc"
)]
pub fn sys_buf_alloc_f64(count_val: u64, init: f64) -> u64 {
    let Some(count) = untag_small_int(count_val) else {
        return tag_small_int(0);
    };
    if count < 0 {
        return tag_small_int(0);
    }
    let len = count as usize;
    let hdr_layout = Layout::new::<SysBufHeader>();
    if len == 0 {
        // SAFETY: `SysBufHeader` has non-zero size (24B) and 8-byte alignment; 0 data malloc.
        let hdr_ptr = unsafe { alloc(hdr_layout) }.cast::<SysBufHeader>();
        if hdr_ptr.is_null() {
            return tag_small_int(0);
        }
        // SAFETY: `hdr_ptr` is newly allocated and aligned for `SysBufHeader`.
        unsafe {
            hdr_ptr.write(SysBufHeader {
                ptr: core::ptr::null_mut(),
                len: 0,
                elem_size: 8,
                elem_kind: 2,
                flags: 0,
            });
        }
        return encode_handle(hdr_ptr);
    }
    let Some(data_layout) = buf_data_layout(8, len) else {
        return tag_small_int(0);
    };
    // SAFETY: `len > 0` guarantees non-zero layout size.
    let data_ptr = unsafe { alloc(data_layout) };
    if data_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `data_ptr` is 8-byte aligned and sized for `len` `f64` values.
    unsafe {
        let dst = data_ptr.cast::<f64>();
        for i in 0..len {
            dst.add(i).write(init);
        }
    }
    // SAFETY: `SysBufHeader` has non-zero size and 8-byte alignment.
    let hdr_ptr = unsafe { alloc(hdr_layout) }.cast::<SysBufHeader>();
    if hdr_ptr.is_null() {
        // SAFETY: `data_ptr` was allocated with `data_layout`.
        unsafe { dealloc(data_ptr, data_layout) };
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is newly allocated and aligned for `SysBufHeader`.
    unsafe {
        hdr_ptr.write(SysBufHeader {
            ptr: data_ptr,
            len,
            elem_size: 8,
            elem_kind: 2,
            flags: 0,
        });
    }
    encode_handle(hdr_ptr)
}

#[allow(
    unsafe_code,
    reason = "reads unboxed f64 element of live linear Sys::Buf within bounds"
)]
pub fn sys_buf_get_f64(handle: u64, idx_val: u64) -> f64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return 0.0;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return 0.0;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` and index is bounds-checked below.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        if i >= hdr.len {
            return 0.0;
        }
        hdr.ptr.cast::<f64>().add(i).read()
    }
}

#[allow(
    unsafe_code,
    reason = "writes unboxed f64 element of live exclusively borrowed linear Sys::Buf within bounds"
)]
pub fn sys_buf_set_f64(handle: u64, idx_val: u64, val: f64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(idx) = untag_small_int(idx_val) else {
        return TAG_UNIT;
    };
    if hdr_ptr.is_null() || idx < 0 {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut` and index is bounds-checked below.
    unsafe {
        let hdr = &*hdr_ptr;
        let i = idx as usize;
        if i < hdr.len {
            hdr.ptr.cast::<f64>().add(i).write(val);
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "fills live exclusively borrowed linear Sys::Buf with scalar value"
)]
pub fn sys_buf_fill(handle: u64, val: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut`.
    unsafe {
        let hdr = &*hdr_ptr;
        if hdr.len == 0 || hdr.ptr.is_null() {
            return TAG_UNIT;
        }
        if hdr.elem_kind == 3 {
            let src = (val as *const u8).add(lang_abi::layout::REC_FIELDS_OFF);
            let stride = hdr.elem_size as usize;
            for i in 0..hdr.len {
                core::ptr::copy_nonoverlapping(src, hdr.ptr.add(i * stride), stride);
            }
        } else {
            match hdr.elem_size {
                1 => {
                    let raw = untag_small_int(val).unwrap_or(0) as u8;
                    hdr.ptr.write_bytes(raw, hdr.len);
                }
                2 => {
                    let raw = untag_small_int(val).unwrap_or(0) as u16;
                    let dst = hdr.ptr.cast::<u16>();
                    for i in 0..hdr.len {
                        dst.add(i).write(raw);
                    }
                }
                4 => {
                    let raw = if hdr.elem_kind == 6 {
                        untag_f32(val)
                    } else {
                        untag_small_int(val).unwrap_or(0) as u32
                    };
                    let dst = hdr.ptr.cast::<u32>();
                    for i in 0..hdr.len {
                        dst.add(i).write(raw);
                    }
                }
                _ => {
                    let dst = hdr.ptr.cast::<u64>();
                    for i in 0..hdr.len {
                        dst.add(i).write(val);
                    }
                }
            }
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "fills live exclusively borrowed linear Sys::Buf<f64> with unboxed f64"
)]
pub fn sys_buf_fill_f64(handle: u64, val: f64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut`.
    unsafe {
        let hdr = &*hdr_ptr;
        if hdr.len == 0 || hdr.ptr.is_null() {
            return TAG_UNIT;
        }
        let dst = hdr.ptr.cast::<f64>();
        for i in 0..hdr.len {
            dst.add(i).write(val);
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "bounds-checked bulk element copy between live Sys::Buf instances"
)]
pub fn sys_buf_copy_from(
    dst_handle: u64,
    dst_off_val: u64,
    src_handle: u64,
    src_off_val: u64,
    count_val: u64,
) -> u64 {
    let dst_ptr = decode_handle::<SysBufHeader>(dst_handle);
    let src_ptr = decode_handle::<SysBufHeader>(src_handle);
    let (Some(dst_off), Some(src_off), Some(count)) = (
        untag_small_int(dst_off_val),
        untag_small_int(src_off_val),
        untag_small_int(count_val),
    ) else {
        return TAG_FALSE;
    };
    if dst_ptr.is_null() || src_ptr.is_null() || dst_off < 0 || src_off < 0 || count < 0 {
        return TAG_FALSE;
    }
    // SAFETY: both handles are live `SysBufHeader`s; bounds and element sizes are verified below.
    unsafe {
        let dst = &*dst_ptr;
        let src = &*src_ptr;
        if dst.elem_size != src.elem_size || dst.elem_kind != src.elem_kind {
            return TAG_FALSE;
        }
        let d_off = dst_off as usize;
        let s_off = src_off as usize;
        let n = count as usize;
        if d_off > dst.len || n > dst.len - d_off || s_off > src.len || n > src.len - s_off {
            return TAG_FALSE;
        }
        if n > 0 {
            let es = dst.elem_size as usize;
            core::ptr::copy(src.ptr.add(s_off * es), dst.ptr.add(d_off * es), n * es);
        }
    }
    TAG_TRUE
}

#[allow(
    unsafe_code,
    reason = "bounds-checked overlapping memmove within live exclusively borrowed Sys::Buf"
)]
pub fn sys_buf_copy_within(handle: u64, src_off_val: u64, dst_off_val: u64, count_val: u64) -> u64 {
    sys_buf_copy_from(handle, dst_off_val, handle, src_off_val, count_val)
}

#[allow(
    unsafe_code,
    reason = "compares two live Sys::Buf instances for element-wise equality"
)]
pub fn sys_buf_equal(a_handle: u64, b_handle: u64, f64_mask: u64) -> u64 {
    let a_ptr = decode_handle::<SysBufHeader>(a_handle);
    let b_ptr = decode_handle::<SysBufHeader>(b_handle);
    if a_ptr.is_null() || b_ptr.is_null() {
        return TAG_FALSE;
    }
    // SAFETY: both handles are live `SysBufHeader`s.
    unsafe {
        let a = &*a_ptr;
        let b = &*b_ptr;
        if a.len != b.len || a.elem_size != b.elem_size || a.elem_kind != b.elem_kind {
            return TAG_FALSE;
        }
        if a.len == 0 {
            return TAG_TRUE;
        }
        if a.elem_kind == 2 {
            let sa = core::slice::from_raw_parts(a.ptr.cast::<f64>(), a.len);
            let sb = core::slice::from_raw_parts(b.ptr.cast::<f64>(), b.len);
            return if sa == sb { TAG_TRUE } else { TAG_FALSE };
        }
        if a.elem_kind == 6 {
            let sa = core::slice::from_raw_parts(a.ptr.cast::<f32>(), a.len);
            let sb = core::slice::from_raw_parts(b.ptr.cast::<f32>(), b.len);
            return if sa == sb { TAG_TRUE } else { TAG_FALSE };
        }
        if a.elem_kind == 3 {
            let words = (a.elem_size as usize) / 8;
            let total_words = a.len * words;
            let wa = core::slice::from_raw_parts(a.ptr.cast::<u64>(), total_words);
            let wb = core::slice::from_raw_parts(b.ptr.cast::<u64>(), total_words);
            for (ra, rb) in wa.chunks_exact(words).zip(wb.chunks_exact(words)) {
                for (w, (&va, &vb)) in ra.iter().zip(rb.iter()).enumerate() {
                    if w < 64 && ((f64_mask >> w) & 1) != 0 {
                        if f64::from_bits(va) != f64::from_bits(vb) {
                            return TAG_FALSE;
                        }
                    } else if is_f32_value(va) && is_f32_value(vb) {
                        if f32::from_bits(untag_f32(va)) != f32::from_bits(untag_f32(vb)) {
                            return TAG_FALSE;
                        }
                    } else if va != vb {
                        return TAG_FALSE;
                    }
                }
            }
            return TAG_TRUE;
        }
        let bytes = a.len * a.elem_size as usize;
        let sa = core::slice::from_raw_parts(a.ptr, bytes);
        let sb = core::slice::from_raw_parts(b.ptr, bytes);
        if sa == sb { TAG_TRUE } else { TAG_FALSE }
    }
}

#[allow(
    unsafe_code,
    reason = "reallocates live exclusively borrowed Sys::Buf preserving existing elements"
)]
pub fn sys_buf_resize(handle: u64, new_len_val: u64, fill: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(new_len_i) = untag_small_int(new_len_val) else {
        return TAG_FALSE;
    };
    if hdr_ptr.is_null() || new_len_i < 0 {
        return TAG_FALSE;
    }
    let new_len = new_len_i as usize;
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut`.
    unsafe {
        let hdr = &mut *hdr_ptr;
        if (hdr.flags & SYS_BUF_FLAG_EXTERNAL) != 0 {
            return TAG_FALSE;
        }
        let old_len = hdr.len;
        if new_len == old_len {
            return TAG_TRUE;
        }
        if new_len == 0 {
            if old_len > 0
                && !hdr.ptr.is_null()
                && let Some(old_layout) = buf_data_layout(hdr.elem_size, old_len)
            {
                dealloc(hdr.ptr, old_layout);
            }
            hdr.ptr = core::ptr::null_mut();
            hdr.len = 0;
            return TAG_TRUE;
        }
        let Some(new_layout) = buf_data_layout(hdr.elem_size, new_len) else {
            return TAG_FALSE;
        };
        let new_ptr = if old_len == 0 || hdr.ptr.is_null() {
            alloc(new_layout)
        } else {
            let Some(old_layout) = buf_data_layout(hdr.elem_size, old_len) else {
                return TAG_FALSE;
            };
            realloc_mem(hdr.ptr, old_layout, new_layout.size())
        };
        if new_ptr.is_null() {
            return TAG_FALSE;
        }
        hdr.ptr = new_ptr;
        hdr.len = new_len;
        if new_len > old_len {
            let extra = new_len - old_len;
            if hdr.elem_kind == 3 {
                let src = (fill as *const u8).add(lang_abi::layout::REC_FIELDS_OFF);
                let stride = hdr.elem_size as usize;
                for i in old_len..new_len {
                    core::ptr::copy_nonoverlapping(src, new_ptr.add(i * stride), stride);
                }
            } else {
                match hdr.elem_size {
                    1 => {
                        let raw = untag_small_int(fill).unwrap_or(0) as u8;
                        new_ptr.add(old_len).write_bytes(raw, extra);
                    }
                    2 => {
                        let raw = untag_small_int(fill).unwrap_or(0) as u16;
                        let dst = new_ptr.cast::<u16>();
                        for i in old_len..new_len {
                            dst.add(i).write(raw);
                        }
                    }
                    4 => {
                        let raw = if hdr.elem_kind == 6 {
                            untag_f32(fill)
                        } else {
                            untag_small_int(fill).unwrap_or(0) as u32
                        };
                        let dst = new_ptr.cast::<u32>();
                        for i in old_len..new_len {
                            dst.add(i).write(raw);
                        }
                    }
                    _ => {
                        let dst = new_ptr.cast::<u64>();
                        for i in old_len..new_len {
                            dst.add(i).write(fill);
                        }
                    }
                }
            }
        }
    }
    TAG_TRUE
}

#[allow(
    unsafe_code,
    reason = "reallocates live exclusively borrowed Sys::Buf<f64> preserving existing elements"
)]
pub fn sys_buf_resize_f64(handle: u64, new_len_val: u64, fill: f64) -> u64 {
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    let Some(new_len_i) = untag_small_int(new_len_val) else {
        return TAG_FALSE;
    };
    if hdr_ptr.is_null() || new_len_i < 0 {
        return TAG_FALSE;
    }
    let new_len = new_len_i as usize;
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed `mut`.
    unsafe {
        let hdr = &mut *hdr_ptr;
        if (hdr.flags & SYS_BUF_FLAG_EXTERNAL) != 0 {
            return TAG_FALSE;
        }
        let old_len = hdr.len;
        if new_len == old_len {
            return TAG_TRUE;
        }
        if new_len == 0 {
            if old_len > 0
                && !hdr.ptr.is_null()
                && let Some(old_layout) = buf_data_layout(8, old_len)
            {
                dealloc(hdr.ptr, old_layout);
            }
            hdr.ptr = core::ptr::null_mut();
            hdr.len = 0;
            return TAG_TRUE;
        }
        let Some(new_layout) = buf_data_layout(8, new_len) else {
            return TAG_FALSE;
        };
        let new_ptr = if old_len == 0 || hdr.ptr.is_null() {
            alloc(new_layout)
        } else {
            let Some(old_layout) = buf_data_layout(8, old_len) else {
                return TAG_FALSE;
            };
            realloc_mem(hdr.ptr, old_layout, new_layout.size())
        };
        if new_ptr.is_null() {
            return TAG_FALSE;
        }
        hdr.ptr = new_ptr;
        hdr.len = new_len;
        if new_len > old_len {
            let dst = new_ptr.cast::<f64>();
            for i in old_len..new_len {
                dst.add(i).write(fill);
            }
        }
    }
    TAG_TRUE
}

#[allow(
    unsafe_code,
    reason = "initializes stack-resident zero-copy disjoint view header into live Sys::Buffer backing"
)]
pub fn sys_buf_split_view(handle: u64, offset_val: u64, len_val: u64, dst_buf: u64) -> u64 {
    let src_ptr = decode_handle::<SysBufHeader>(handle);
    if src_ptr.is_null() || dst_buf == 0 {
        return tag_small_int(0);
    }
    let off_i = untag_small_int(offset_val).unwrap_or(0);
    let sub_i = untag_small_int(len_val).unwrap_or(0);
    let mut off = if off_i > 0 { off_i as usize } else { 0 };
    let mut sub_len = if sub_i > 0 { sub_i as usize } else { 0 };
    // SAFETY: `src_ptr` is a live `SysBufHeader` exclusively borrowed via `mut`, and `dst_buf` is
    // an 8-byte aligned stack slot of `SYS_BUF_HDR_SIZE` bytes owned by the enclosing `split_mut` frame.
    unsafe {
        let src = &*src_ptr;
        if off > src.len {
            off = src.len;
        }
        if sub_len > src.len - off {
            sub_len = src.len - off;
        }
        let view_ptr = if sub_len == 0 || src.ptr.is_null() {
            src.ptr
        } else {
            src.ptr.add(off * src.elem_size as usize)
        };
        let dst = dst_buf as *mut SysBufHeader;
        dst.write(SysBufHeader {
            ptr: view_ptr,
            len: sub_len,
            elem_size: src.elem_size,
            elem_kind: src.elem_kind,
            flags: SYS_BUF_FLAG_EXTERNAL,
        });
        encode_handle(dst)
    }
}

pub fn sys_buf_split_commit(_parent: u64, _view: u64, _offset: u64) {}
