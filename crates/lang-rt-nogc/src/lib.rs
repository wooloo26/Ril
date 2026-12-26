//! Minimal zero-GC system runtime for Ril (`runtime = "nogc"`).
//!
//! Contains ZERO garbage collector, ZERO `num-bigint`, and ZERO `corosensei` dependencies.
//! Pure core functions operate on raw tagged 64-bit ABI words (`u64`) and are shared with
//! `lang-rt` (for JIT & GC-mode execution of `std/sys`), while the `c-abi` feature exports
//! standalone `#[unsafe(no_mangle)]` symbols for `runtime/lang-rt-nogc-static` (`liblrt_nogc.a`).

#![cfg_attr(all(feature = "no-std", unix), no_std)]

mod os;
pub mod ring;
pub mod sync;

pub use os::os_abort;
pub use sync::visit_sync_roots;

use core::{alloc::Layout, ffi::c_void};
use os::{alloc, dealloc, realloc_mem};

#[cfg(feature = "c-abi")]
use lang_abi::ctl::{UNWIND_NONE, UNWIND_OOM};
#[cfg(feature = "c-abi")]
use lang_abi::heap::{
    PACKED_F32, PACKED_I8, PACKED_I16, PACKED_I32, PACKED_I64, PACKED_U16, PACKED_U32, PACKED_U64,
};
use lang_abi::{
    heap::{
        FLAG_ARENA, FLAG_HAS_NESTED_PTRS, FLAG_NON_GC, KIND_ARRAY, KIND_F64, KIND_FLOAT_ARRAY,
        KIND_PACKED_ARRAY, KIND_RECORD, KIND_STATIC_BYTES, KIND_TAG_N, KIND_TAG1, KIND_TAG2,
        KIND_TUPLE, PACKED_U8, packed_elem_size,
    },
    value::{
        SMALL_INT_MAX, SMALL_INT_MIN, SMALL_INT_TAG, TAG_FALSE, TAG_TRUE, TAG_UNIT, UNIT_TAG_BITS,
        tag_f32, untag_f32,
    },
};

/// Minimal stack-allocated runtime state for `runtime = "nogc"` executables (`56` bytes, 0 heap allocs).
///
/// Shares the exact `#[repr(C)]` header prefix (`unwinding`, `top_frame`, `has_drafts`, `active_arena`)
/// with `lang_rt::Runtime`, verified by `const _` assertions against `lang_abi::layout`.
#[repr(C)]
pub struct NogcRuntime {
    pub unwinding: u8,
    pub saved_unwind: [u8; 7],
    pub top_frame: usize,
    pub has_drafts: u8,
    pub _pad1: [u8; 7],
    pub active_arena: usize,
    pub cleanup_depth: u32,
    pub exit_code: i32,
    pub panic_ptr: *const u8,
    pub panic_len: usize,
}

impl Default for NogcRuntime {
    fn default() -> Self {
        Self {
            unwinding: 0,
            saved_unwind: [0; 7],
            top_frame: 0,
            has_drafts: 0,
            _pad1: [0; 7],
            active_arena: 0,
            cleanup_depth: 0,
            exit_code: 0,
            panic_ptr: core::ptr::null(),
            panic_len: 0,
        }
    }
}

const _: () = {
    use lang_abi::layout;
    assert!(core::mem::offset_of!(NogcRuntime, unwinding) == layout::RT_UNWINDING_OFF);
    assert!(core::mem::offset_of!(NogcRuntime, top_frame) == layout::RT_TOP_FRAME_OFF);
    assert!(core::mem::offset_of!(NogcRuntime, has_drafts) == layout::RT_HAS_DRAFTS_OFF);
    assert!(core::mem::offset_of!(NogcRuntime, active_arena) == layout::RT_ACTIVE_ARENA_OFF);
    assert!(core::mem::size_of::<NogcRuntime>() == layout::NOGC_RT_SIZE);
};

const SYS_BUF_FLAG_EXTERNAL: u16 = 1;

#[repr(C, align(8))]
struct SysBufHeader {
    ptr: *mut u8,
    len: usize,
    elem_size: u32,
    /// `0` = unsigned/word, `1` = signed int, `2` = unboxed f64, `3` = flat record, `4` = raw u64, `5` = raw i64.
    elem_kind: u16,
    flags: u16,
}

const _: () = {
    use lang_abi::layout;
    assert!(core::mem::size_of::<SysBufHeader>() == layout::SYS_BUF_HDR_SIZE);
    assert!(core::mem::offset_of!(SysBufHeader, ptr) == layout::SYS_BUF_PTR_OFF);
    assert!(core::mem::offset_of!(SysBufHeader, len) == layout::SYS_BUF_LEN_OFF);
    assert!(core::mem::offset_of!(SysBufHeader, elem_size) == layout::SYS_BUF_ELEM_SIZE_OFF);
    assert!(core::mem::offset_of!(SysBufHeader, elem_kind) == layout::SYS_BUF_ELEM_KIND_OFF);
    assert!(core::mem::offset_of!(SysBufHeader, flags) == layout::SYS_BUF_FLAGS_OFF);
};

#[repr(C, align(8))]
struct ArenaChunk {
    prev: *mut ArenaChunk,
    ptr: *mut u8,
    cap: usize,
    pos: usize,
    is_static: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
pub struct SysArenaHeader {
    cur: *mut ArenaChunk,
    prev_used: usize,
    total_cap: usize,
    is_fixed: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
struct ArenaScopeFrame {
    prev_active_arena: usize,
    arena_hdr: *mut SysArenaHeader,
    saved_cur: *mut ArenaChunk,
    saved_pos: usize,
    saved_prev_used: usize,
    saved_total_cap: usize,
    free_on_abort: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
struct ArenaFixedState {
    header: SysArenaHeader,
    chunk: ArenaChunk,
    frame: ArenaScopeFrame,
}

const _: () = {
    assert!(core::mem::size_of::<ArenaFixedState>() <= 160);
};

#[repr(C, align(8))]
struct NogcHeader {
    next: *mut u8,
    kind: u8,
    flags: u8,
    age: u8,
    _pad: u8,
    aux: u32,
}

#[repr(C, align(8))]
struct NogcRawVec<T> {
    header: NogcHeader,
    ptr: *mut T,
    len: usize,
    cap: usize,
}

#[repr(C, align(8))]
struct NogcSeqHeader {
    header: NogcHeader,
    len: usize,
}

#[repr(C, align(8))]
struct NogcTag1 {
    header: NogcHeader,
    payload: u64,
}

#[repr(C, align(8))]
struct NogcTag2 {
    header: NogcHeader,
    a: u64,
    b: u64,
}

#[repr(C, align(8))]
struct NogcStaticBytes {
    header: NogcHeader,
    ptr: *const u8,
    len: usize,
}

const _: () = {
    use lang_abi::layout;
    assert!(core::mem::size_of::<NogcHeader>() == layout::HDR_SIZE);
    assert!(core::mem::offset_of!(NogcHeader, next) == layout::HDR_NEXT_OFF);
    assert!(core::mem::offset_of!(NogcHeader, kind) == layout::HDR_KIND_OFF);
    assert!(core::mem::offset_of!(NogcHeader, flags) == layout::HDR_FLAGS_OFF);
    assert!(core::mem::offset_of!(NogcHeader, aux) == layout::HDR_AUX_OFF);
    assert!(core::mem::offset_of!(NogcRawVec<u64>, ptr) == layout::ARR_PTR_OFF);
    assert!(core::mem::offset_of!(NogcRawVec<u64>, len) == layout::ARR_LEN_OFF);
    assert!(core::mem::offset_of!(NogcRawVec<u64>, cap) == layout::ARR_CAP_OFF);
    assert!(core::mem::offset_of!(NogcSeqHeader, len) == layout::REC_LEN_OFF);
    assert!(core::mem::size_of::<NogcSeqHeader>() == lang_abi::layout::REC_FIELDS_OFF);
    assert!(core::mem::offset_of!(NogcTag1, payload) == layout::TAG_PAYLOAD_OFF);
    assert!(core::mem::offset_of!(NogcTag2, a) == layout::TAG2_A_OFF);
    assert!(core::mem::offset_of!(NogcTag2, b) == layout::TAG2_B_OFF);
};

#[inline]
const fn tag_small_int(n: i64) -> u64 {
    if n >= SMALL_INT_MIN && n <= SMALL_INT_MAX {
        ((n as u64) << 1) | SMALL_INT_TAG
    } else {
        TAG_UNIT
    }
}

#[inline]
const fn untag_small_int(raw: u64) -> Option<i64> {
    if (raw & SMALL_INT_TAG) != 0 {
        Some((raw as i64) >> 1)
    } else {
        None
    }
}

#[inline]
fn encode_handle<T>(ptr: *mut T) -> u64 {
    if ptr.is_null() {
        return tag_small_int(0);
    }
    let addr = ptr as usize;
    debug_assert_eq!(addr & 7, 0, "Sys handle must be 8-byte aligned");
    tag_small_int((addr >> 3) as i64)
}

#[inline]
fn decode_handle<T>(handle: u64) -> *mut T {
    let Some(shifted) = untag_small_int(handle) else {
        return core::ptr::null_mut();
    };
    if shifted <= 0 {
        return core::ptr::null_mut();
    }
    ((shifted as usize) << 3) as *mut T
}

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
pub fn sys_buf_equal(a_handle: u64, b_handle: u64) -> u64 {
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
    reason = "allocates a single chunk for chunked bump arena"
)]
unsafe fn alloc_arena_chunk(cap: usize, prev: *mut ArenaChunk) -> *mut ArenaChunk {
    let cap = cap.max(64);
    let Ok(data_layout) = Layout::from_size_align(cap, 8) else {
        return core::ptr::null_mut();
    };
    // SAFETY: `cap >= 64` guarantees non-zero layout.
    let ptr = unsafe { alloc(data_layout) };
    if ptr.is_null() {
        return core::ptr::null_mut();
    }
    // SAFETY: `ArenaChunk` has non-zero size and 8-byte alignment.
    let chunk_ptr = unsafe { alloc(Layout::new::<ArenaChunk>()) }.cast::<ArenaChunk>();
    if chunk_ptr.is_null() {
        // SAFETY: `ptr` was allocated with `data_layout`.
        unsafe { dealloc(ptr, data_layout) };
        return core::ptr::null_mut();
    }
    // SAFETY: `chunk_ptr` is newly allocated and aligned.
    unsafe {
        chunk_ptr.write(ArenaChunk {
            prev,
            ptr,
            cap,
            pos: 0,
            is_static: 0,
            _pad: [0; 7],
        });
    }
    chunk_ptr
}

#[allow(
    unsafe_code,
    reason = "frees a single ArenaChunk and its backing storage"
)]
unsafe fn free_arena_chunk(chunk_ptr: *mut ArenaChunk) {
    if chunk_ptr.is_null() {
        return;
    }
    // SAFETY: `chunk_ptr` was allocated by `alloc_arena_chunk` when `is_static == 0`.
    unsafe {
        let chunk = chunk_ptr.read();
        if chunk.is_static != 0 {
            return;
        }
        if let Ok(data_layout) = Layout::from_size_align(chunk.cap, 8)
            && !chunk.ptr.is_null()
        {
            dealloc(chunk.ptr, data_layout);
        }
        dealloc(chunk_ptr.cast::<u8>(), Layout::new::<ArenaChunk>());
    }
}

/// # Safety
/// `hdr` must be null or point to a live `SysArenaHeader` exclusively owned by the current thread.
/// Returns `null_mut()` on OOM (fixed-capacity exhaustion or OS allocator failure).
#[allow(
    unsafe_code,
    reason = "bump-allocates aligned bytes from a live SysArenaHeader, returning null on OOM"
)]
pub unsafe fn arena_alloc_aligned(hdr: *mut SysArenaHeader, size: usize, align: usize) -> *mut u8 {
    if hdr.is_null() || size == 0 {
        return core::ptr::null_mut();
    }
    let align = align.max(8);
    // SAFETY: `hdr` is a live `SysArenaHeader` with a non-null `cur` chunk.
    unsafe {
        let h = &mut *hdr;
        if h.cur.is_null() {
            return core::ptr::null_mut();
        }
        let cur = &mut *h.cur;
        let mask = align - 1;
        let Some(aligned) = cur.pos.checked_add(mask).map(|v| v & !mask) else {
            return core::ptr::null_mut();
        };
        if let Some(end) = aligned.checked_add(size)
            && end <= cur.cap
        {
            cur.pos = end;
            return cur.ptr.add(aligned);
        }
        if h.is_fixed != 0 {
            return core::ptr::null_mut();
        }
        let next_cap = cur.cap.saturating_mul(2).max(size.saturating_add(align));
        let new_chunk = alloc_arena_chunk(next_cap, h.cur);
        if new_chunk.is_null() {
            return core::ptr::null_mut();
        }
        h.prev_used = h.prev_used.saturating_add(cur.pos);
        h.total_cap = h.total_cap.saturating_add((*new_chunk).cap);
        h.cur = new_chunk;
        (*new_chunk).pos = size;
        (*new_chunk).ptr
    }
}

#[allow(
    unsafe_code,
    reason = "manual non-GC chunked bump arena allocation via std::alloc::alloc"
)]
pub fn sys_arena_new(cap_val: u64) -> u64 {
    let Some(cap) = untag_small_int(cap_val) else {
        return tag_small_int(0);
    };
    if cap <= 0 {
        return tag_small_int(0);
    }
    let cap = cap as usize;
    // SAFETY: allocates base chunk and header.
    let base_chunk = unsafe { alloc_arena_chunk(cap, core::ptr::null_mut()) };
    if base_chunk.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `SysArenaHeader` has non-zero size and 8-byte alignment.
    let hdr_ptr = unsafe { alloc(Layout::new::<SysArenaHeader>()) }.cast::<SysArenaHeader>();
    if hdr_ptr.is_null() {
        // SAFETY: `base_chunk` was just allocated above.
        unsafe { free_arena_chunk(base_chunk) };
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` and `base_chunk` are valid.
    unsafe {
        let actual_cap = (*base_chunk).cap;
        hdr_ptr.write(SysArenaHeader {
            cur: base_chunk,
            prev_used: 0,
            total_cap: actual_cap,
            is_fixed: 0,
            _pad: [0; 7],
        });
    }
    encode_handle(hdr_ptr)
}

#[allow(unsafe_code, reason = "reads bump cursor of borrowed Sys::Arena")]
pub fn sys_arena_used(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if hdr_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is a live `SysArenaHeader`.
    let used = unsafe {
        let h = &*hdr_ptr;
        h.prev_used
            .saturating_add(if h.cur.is_null() { 0 } else { (*h.cur).pos })
    };
    tag_small_int(used as i64)
}

#[allow(unsafe_code, reason = "reads capacity of borrowed Sys::Arena")]
pub fn sys_arena_cap(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if hdr_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is a live `SysArenaHeader`.
    let cap = unsafe { (*hdr_ptr).total_cap };
    tag_small_int(cap as i64)
}

#[allow(
    unsafe_code,
    reason = "manual non-GC bump arena deallocation via std::alloc::dealloc"
)]
pub fn sys_arena_free(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if hdr_ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` was allocated by `sys_arena_new` and linear ownership guarantees single free.
    unsafe {
        let hdr = hdr_ptr.read();
        let mut cur = hdr.cur;
        while !cur.is_null() {
            let prev = (*cur).prev;
            free_arena_chunk(cur);
            cur = prev;
        }
        dealloc(hdr_ptr.cast::<u8>(), Layout::new::<SysArenaHeader>());
    }
    TAG_UNIT
}

/// Extracts raw mutable byte slice `(ptr, len)` from a `MutByteSeq` (`Buffer<U8>`, `[N]U8`, `[]U8`).
///
/// # Safety
/// `backing` must be a valid live Ril `MutByteSeq` value exclusively borrowed via `mut`.
#[allow(
    unsafe_code,
    reason = "extracts raw backing byte slice for Arena::fixed"
)]
unsafe fn extract_mut_byte_slice(backing: u64) -> (*mut u8, usize) {
    if (backing & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(backing);
        if hdr_ptr.is_null() {
            return (core::ptr::null_mut(), 0);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &*hdr_ptr };
        if hdr.elem_size == 1 && !hdr.ptr.is_null() {
            return (hdr.ptr, hdr.len);
        }
        return (core::ptr::null_mut(), 0);
    }
    if backing == 0 || (backing & 7) != 0 {
        return (core::ptr::null_mut(), 0);
    }
    // SAFETY: `backing` is an 8-byte aligned non-null object pointer with `NogcHeader`.
    let hdr = unsafe { &*(backing as *const NogcHeader) };
    match hdr.kind {
        KIND_PACKED_ARRAY if hdr.aux == PACKED_U8 => {
            // SAFETY: `KIND_PACKED_ARRAY` guarantees `NogcRawVec<u8>`.
            let vec = unsafe { &*(backing as *const NogcRawVec<u8>) };
            if vec.len == 0 || vec.ptr.is_null() {
                (core::ptr::null_mut(), 0)
            } else {
                (vec.ptr, vec.len)
            }
        }
        KIND_ARRAY => {
            // SAFETY: `KIND_ARRAY` guarantees `NogcRawVec<u64>`.
            let vec = unsafe { &*(backing as *const NogcRawVec<u64>) };
            if vec.len == 0 || vec.ptr.is_null() {
                (core::ptr::null_mut(), 0)
            } else {
                (vec.ptr.cast::<u8>(), vec.len.saturating_mul(8))
            }
        }
        _ => (core::ptr::null_mut(), 0),
    }
}

/// Enters a zero-malloc `Arena::fixed(mut backing)` using a stack-resident `ArenaFixedState`.
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field and `state_buf` must
/// point to an 8-byte aligned stack slot of at least `size_of::<ArenaFixedState>()` bytes.
#[allow(
    unsafe_code,
    reason = "initializes stack-resident fixed bump arena over caller MutByteSeq backing"
)]
pub unsafe fn arena_fixed_enter(
    active_arena_slot: *mut usize,
    state_buf: u64,
    backing: u64,
) -> u64 {
    if active_arena_slot.is_null() || state_buf == 0 || (state_buf & 7) != 0 {
        return 0;
    }
    // SAFETY: `backing` is exclusively borrowed via `mut` for the duration of `Arena::fixed`.
    let (raw_ptr, raw_len) = unsafe { extract_mut_byte_slice(backing) };
    let (aligned_ptr, usable) = if raw_ptr.is_null() || raw_len == 0 {
        (core::ptr::null_mut(), 0)
    } else {
        let addr = raw_ptr as usize;
        let aligned = (addr.saturating_add(7)) & !7usize;
        let skew = aligned.saturating_sub(addr);
        if raw_len > skew {
            (aligned as *mut u8, raw_len - skew)
        } else {
            (core::ptr::null_mut(), 0)
        }
    };
    // SAFETY: `state_buf` is an 8-byte aligned stack slot sized >= `size_of::<ArenaFixedState>()`.
    unsafe {
        let st = state_buf as *mut ArenaFixedState;
        let prev_active_arena = *active_arena_slot;
        let chunk_ptr = &raw mut (*st).chunk;
        let hdr_ptr = &raw mut (*st).header;
        let frame_ptr = &raw mut (*st).frame;
        chunk_ptr.write(ArenaChunk {
            prev: core::ptr::null_mut(),
            ptr: aligned_ptr,
            cap: usable,
            pos: 0,
            is_static: 1,
            _pad: [0; 7],
        });
        hdr_ptr.write(SysArenaHeader {
            cur: chunk_ptr,
            prev_used: 0,
            total_cap: usable,
            is_fixed: 1,
            _pad: [0; 7],
        });
        frame_ptr.write(ArenaScopeFrame {
            prev_active_arena,
            arena_hdr: hdr_ptr,
            saved_cur: chunk_ptr,
            saved_pos: 0,
            saved_prev_used: 0,
            saved_total_cap: usable,
            free_on_abort: 0,
            _pad: [0; 7],
        });
        *active_arena_slot = hdr_ptr as usize;
        encode_handle(frame_ptr)
    }
}

/// Enters a lexical `Arena::frame(mut arena)` saving the previous active arena & bump mark.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena_slot` must point to the live `active_arena` field of the current runtime.
#[allow(
    unsafe_code,
    reason = "installs active arena pointer and records bump-allocator mark"
)]
pub unsafe fn arena_scope_enter(active_arena_slot: *mut usize, arena_handle: u64) -> u64 {
    // SAFETY: forwards to `arena_scope_enter_ex`.
    unsafe { arena_scope_enter_ex(active_arena_slot, arena_handle, 0) }
}

/// Enters a freshly allocated temporary `Arena::scoped(cap)` freed automatically on abort/exit.
/// Returns `0` on OOM or zero/negative capacity.
///
/// # Safety
/// `active_arena_slot` must point to the live `active_arena` field of the current runtime.
#[allow(
    unsafe_code,
    reason = "allocates and enters a temporary scoped bump arena"
)]
pub unsafe fn arena_scoped_enter(active_arena_slot: *mut usize, cap_val: u64) -> u64 {
    let arena_handle = sys_arena_new(cap_val);
    if arena_handle == tag_small_int(0) {
        return 0;
    }
    // SAFETY: `arena_handle` is freshly allocated and exclusively owned by this scope.
    let token = unsafe { arena_scope_enter_ex(active_arena_slot, arena_handle, 1) };
    if token == 0 {
        sys_arena_free(arena_handle);
    }
    token
}

#[allow(
    unsafe_code,
    reason = "installs active arena pointer and records bump-allocator mark"
)]
unsafe fn arena_scope_enter_ex(
    active_arena_slot: *mut usize,
    arena_handle: u64,
    free_on_abort: u8,
) -> u64 {
    let hdr = decode_handle::<SysArenaHeader>(arena_handle);
    if hdr.is_null() || active_arena_slot.is_null() {
        return 0;
    }
    // SAFETY: `hdr` and `active_arena_slot` are valid live pointers.
    unsafe {
        let prev_active_arena = *active_arena_slot;
        let saved_cur = (*hdr).cur;
        let saved_pos = (*saved_cur).pos;
        let saved_prev_used = (*hdr).prev_used;
        let saved_total_cap = (*hdr).total_cap;
        let raw = arena_alloc_aligned(hdr, core::mem::size_of::<ArenaScopeFrame>(), 8);
        if raw.is_null() {
            return 0;
        }
        let frame_ptr = raw.cast::<ArenaScopeFrame>();
        frame_ptr.write(ArenaScopeFrame {
            prev_active_arena,
            arena_hdr: hdr,
            saved_cur,
            saved_pos,
            saved_prev_used,
            saved_total_cap,
            free_on_abort,
            _pad: [0; 7],
        });
        *active_arena_slot = hdr as usize;
        encode_handle(frame_ptr)
    }
}

/// Returns the currently active arena encoded as a `RegionToken` (`0` for GC/none).
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field.
#[allow(unsafe_code, reason = "reads active_arena handle")]
pub unsafe fn arena_current(active_arena_slot: *const usize) -> u64 {
    if active_arena_slot.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `active_arena_slot` is valid.
    let active = unsafe { *active_arena_slot };
    encode_handle(active as *mut SysArenaHeader)
}

/// Switches `active_arena` to `token` and returns the previous encoded handle.
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field.
#[allow(unsafe_code, reason = "switches active_arena to lexical RegionToken")]
pub unsafe fn arena_in_region_enter(active_arena_slot: *mut usize, token: u64) -> u64 {
    if active_arena_slot.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `active_arena_slot` is valid.
    unsafe {
        let prev = *active_arena_slot;
        let next = decode_handle::<SysArenaHeader>(token) as usize;
        *active_arena_slot = next;
        encode_handle(prev as *mut SysArenaHeader)
    }
}

/// Restores `active_arena` to `saved_prev` from `arena_in_region_enter`.
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field.
#[allow(unsafe_code, reason = "restores previous active_arena after in_region")]
pub unsafe fn arena_in_region_exit(active_arena_slot: *mut usize, saved_prev: u64) -> u64 {
    if !active_arena_slot.is_null() {
        // SAFETY: `active_arena_slot` is valid.
        unsafe {
            *active_arena_slot = decode_handle::<SysArenaHeader>(saved_prev) as usize;
        }
    }
    TAG_UNIT
}

/// Returns `(exiting_arena_hdr, prev_active_arena)` for a live arena scope token.
///
/// # Safety
/// `token` must be `0` or a live token returned by `arena_scope_enter` not yet aborted.
#[allow(unsafe_code, reason = "reads saved ArenaScopeFrame before rewind")]
pub unsafe fn arena_scope_peek(token: u64) -> Option<(*mut SysArenaHeader, usize)> {
    let ptr = decode_handle::<ArenaScopeFrame>(token);
    if ptr.is_null() {
        return None;
    }
    // SAFETY: `ptr` points to a live `ArenaScopeFrame` inside the arena.
    let frame = unsafe { &*ptr };
    Some((frame.arena_hdr, frame.prev_active_arena))
}

/// Returns `true` if `val` is a `FLAG_ARENA` pointer owned by `arena_hdr`.
///
/// Checks that `val` lies inside the allocated byte range of one of `arena_hdr`'s live chunks
/// BEFORE dereferencing the header, so raw `f64`/`u64` record fields can never cause a segfault.
///
/// # Safety
/// `arena_hdr` must be null or a live `SysArenaHeader`.
#[allow(unsafe_code, reason = "checks arena chunk bounds and GcHeader flags")]
pub unsafe fn is_owned_by_arena(val: u64, arena_hdr: *mut SysArenaHeader) -> bool {
    if val == 0 || (val & 7) != 0 || arena_hdr.is_null() {
        return false;
    }
    let addr = val as usize;
    let hdr_size = core::mem::size_of::<NogcHeader>();
    let mut in_chunk = false;
    // SAFETY: `arena_hdr` and its chunk chain are live.
    let mut cur = unsafe { (*arena_hdr).cur };
    while !cur.is_null() {
        // SAFETY: `cur` is a live `ArenaChunk` in `arena_hdr`.
        let chunk = unsafe { &*cur };
        if !chunk.ptr.is_null() && chunk.pos >= hdr_size {
            let start = chunk.ptr as usize;
            if let Some(end) = start.checked_add(chunk.pos)
                && addr >= start
                && addr.checked_add(hdr_size).is_some_and(|hi| hi <= end)
            {
                in_chunk = true;
                break;
            }
        }
        cur = chunk.prev;
    }
    if !in_chunk {
        return false;
    }
    // SAFETY: `addr` lies within `[chunk.ptr, chunk.ptr + chunk.pos)` of a live arena chunk.
    let hdr = unsafe { &*(addr as *const NogcHeader) };
    (hdr.flags & FLAG_ARENA) != 0 && hdr.next.cast::<SysArenaHeader>() == arena_hdr
}

/// Deep-copies a flat composite value from an exiting arena into `dst_arena`.
/// Returns `None` if `dst_arena` runs out of memory during evacuation.
///
/// # Safety
/// `src_arena` and `dst_arena` must be live `SysArenaHeader` pointers, and `val` must be a valid Ril ABI word.
#[allow(
    unsafe_code,
    reason = "evacuates returned flat composite into enclosing bump arena before rewind"
)]
pub unsafe fn arena_evacuate_to_arena(
    val: u64,
    src_arena: *mut SysArenaHeader,
    dst_arena: *mut SysArenaHeader,
) -> Option<u64> {
    // SAFETY: caller guarantees `val` is a valid ABI word and `src_arena` is live.
    if !unsafe { is_owned_by_arena(val, src_arena) } {
        return Some(val);
    }
    // SAFETY: `val` is a valid `FLAG_ARENA` object in `src_arena`.
    unsafe {
        let hdr = &*(val as *const NogcHeader);
        match hdr.kind {
            KIND_F64 => {
                let bits = (val as *const u8)
                    .add(lang_abi::layout::F64_BITS_OFF)
                    .cast::<u64>()
                    .read();
                let raw = arena_alloc_aligned(dst_arena, 24, 8);
                if raw.is_null() {
                    return None;
                }
                raw.cast::<NogcHeader>().write(NogcHeader {
                    next: dst_arena.cast::<u8>(),
                    kind: KIND_F64,
                    flags: FLAG_NON_GC | FLAG_ARENA,
                    age: 0,
                    _pad: 0,
                    aux: 0,
                });
                raw.add(lang_abi::layout::F64_BITS_OFF)
                    .cast::<u64>()
                    .write(bits);
                Some(raw as u64)
            }
            KIND_TAG1 => {
                let src = &*(val as *const NogcTag1);
                let payload = arena_evacuate_to_arena(src.payload, src_arena, dst_arena)?;
                let raw = arena_alloc_aligned(dst_arena, core::mem::size_of::<NogcTag1>(), 8);
                if raw.is_null() {
                    return None;
                }
                let dst = raw.cast::<NogcTag1>();
                dst.write(NogcTag1 {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: KIND_TAG1,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    payload,
                });
                Some(dst as u64)
            }
            KIND_TAG2 => {
                let src = &*(val as *const NogcTag2);
                let a = arena_evacuate_to_arena(src.a, src_arena, dst_arena)?;
                let b = arena_evacuate_to_arena(src.b, src_arena, dst_arena)?;
                let raw = arena_alloc_aligned(dst_arena, core::mem::size_of::<NogcTag2>(), 8);
                if raw.is_null() {
                    return None;
                }
                let dst = raw.cast::<NogcTag2>();
                dst.write(NogcTag2 {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: KIND_TAG2,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    a,
                    b,
                });
                Some(dst as u64)
            }
            KIND_RECORD | KIND_TUPLE | KIND_TAG_N => {
                let src = &*(val as *const NogcSeqHeader);
                let len = src.len;
                let total = core::mem::size_of::<NogcSeqHeader>() + len * 8;
                let dst = arena_alloc_aligned(dst_arena, total, 8);
                if dst.is_null() {
                    return None;
                }
                dst.cast::<NogcSeqHeader>().write(NogcSeqHeader {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: src.header.kind,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    len,
                });
                let src_items = (val as *const u8)
                    .add(lang_abi::layout::REC_FIELDS_OFF)
                    .cast::<u64>();
                let dst_items = dst.add(lang_abi::layout::REC_FIELDS_OFF).cast::<u64>();
                for i in 0..len {
                    let elem = src_items.add(i).read();
                    dst_items
                        .add(i)
                        .write(arena_evacuate_to_arena(elem, src_arena, dst_arena)?);
                }
                Some(dst as u64)
            }
            KIND_ARRAY => {
                let src = &*(val as *const NogcRawVec<u64>);
                let len = src.len;
                let dst_hdr =
                    arena_alloc_aligned(dst_arena, core::mem::size_of::<NogcRawVec<u64>>(), 8)
                        .cast::<NogcRawVec<u64>>();
                if dst_hdr.is_null() {
                    return None;
                }
                let dst_data = if len == 0 {
                    core::ptr::null_mut()
                } else {
                    let bytes = len.checked_mul(8)?;
                    let raw = arena_alloc_aligned(dst_arena, bytes, 8).cast::<u64>();
                    if raw.is_null() {
                        return None;
                    }
                    for i in 0..len {
                        let elem = src.ptr.add(i).read();
                        raw.add(i)
                            .write(arena_evacuate_to_arena(elem, src_arena, dst_arena)?);
                    }
                    raw
                };
                dst_hdr.write(NogcRawVec {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: KIND_ARRAY,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    ptr: dst_data,
                    len,
                    cap: len,
                });
                Some(dst_hdr as u64)
            }
            KIND_FLOAT_ARRAY => {
                let src = &*(val as *const NogcRawVec<f64>);
                let len = src.len;
                let dst_hdr =
                    arena_alloc_aligned(dst_arena, core::mem::size_of::<NogcRawVec<f64>>(), 8)
                        .cast::<NogcRawVec<f64>>();
                if dst_hdr.is_null() {
                    return None;
                }
                let dst_data = if len == 0 {
                    core::ptr::null_mut()
                } else {
                    let bytes = len.checked_mul(8)?;
                    let raw = arena_alloc_aligned(dst_arena, bytes, 8).cast::<f64>();
                    if raw.is_null() {
                        return None;
                    }
                    core::ptr::copy_nonoverlapping(src.ptr, raw, len);
                    raw
                };
                dst_hdr.write(NogcRawVec {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: KIND_FLOAT_ARRAY,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    ptr: dst_data,
                    len,
                    cap: len,
                });
                Some(dst_hdr as u64)
            }
            KIND_PACKED_ARRAY => {
                let src = &*(val as *const NogcRawVec<u8>);
                let len = src.len;
                let es = packed_elem_size(src.header.aux);
                let dst_hdr =
                    arena_alloc_aligned(dst_arena, core::mem::size_of::<NogcRawVec<u8>>(), 8)
                        .cast::<NogcRawVec<u8>>();
                if dst_hdr.is_null() {
                    return None;
                }
                let dst_data = if len == 0 {
                    core::ptr::null_mut()
                } else {
                    let bytes = len.checked_mul(es)?;
                    let raw = arena_alloc_aligned(dst_arena, bytes, 8);
                    if raw.is_null() {
                        return None;
                    }
                    core::ptr::copy_nonoverlapping(src.ptr, raw, bytes);
                    raw
                };
                dst_hdr.write(NogcRawVec {
                    header: NogcHeader {
                        next: dst_arena.cast::<u8>(),
                        kind: KIND_PACKED_ARRAY,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux: src.header.aux,
                    },
                    ptr: dst_data,
                    len,
                    cap: len,
                });
                Some(dst_hdr as u64)
            }
            _ => Some(val),
        }
    }
}

/// Restores `active_arena` and rewinds (or frees if scoped) the bump arena.
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field and `token` must come from `arena_scope_enter`/`arena_fixed_enter`/`arena_scoped_enter`.
#[allow(
    unsafe_code,
    reason = "rewinds or frees bump arena and restores active_arena pointer"
)]
pub unsafe fn arena_scope_abort(active_arena_slot: *mut usize, token: u64) -> u64 {
    let ptr = decode_handle::<ArenaScopeFrame>(token);
    if ptr.is_null() || active_arena_slot.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: copy `ArenaScopeFrame` onto the stack BEFORE rewinding/freeing the chunk that holds it.
    unsafe {
        let frame = ptr.read();
        *active_arena_slot = frame.prev_active_arena;
        let h = &mut *frame.arena_hdr;
        while !h.cur.is_null() && h.cur != frame.saved_cur {
            let overflow = h.cur;
            h.cur = (*overflow).prev;
            free_arena_chunk(overflow);
        }
        if !frame.saved_cur.is_null() {
            (*frame.saved_cur).pos = frame.saved_pos;
        }
        h.prev_used = frame.saved_prev_used;
        h.total_cap = frame.saved_total_cap;
        if frame.free_on_abort != 0 {
            sys_arena_free(encode_handle(frame.arena_hdr));
        }
    }
    TAG_UNIT
}

/// Exits a lexical arena scope in `nogc` mode, evacuating `ret_val` into `prev_active_arena` if nested.
/// Returns `None` if evacuation into the outer arena OOMs (after still aborting the inner arena).
///
/// # Safety
/// `active_arena_slot` must point to the runtime's `active_arena` field and `token` must come from `arena_scope_enter`.
#[allow(
    unsafe_code,
    reason = "evacuates composite return value and rewinds arena"
)]
pub unsafe fn arena_scope_exit_nogc(
    active_arena_slot: *mut usize,
    token: u64,
    ret_val: u64,
) -> Option<u64> {
    let mut out = Some(ret_val);
    // SAFETY: `token` points to a live `ArenaScopeFrame`.
    unsafe {
        if let Some((src_arena, prev_active)) = arena_scope_peek(token)
            && prev_active != 0
            && is_owned_by_arena(ret_val, src_arena)
        {
            out = arena_evacuate_to_arena(ret_val, src_arena, prev_active as *mut SysArenaHeader);
        }
        arena_scope_abort(active_arena_slot, token);
    }
    out
}

/// Bump-allocates a `GcArray` (`FLAG_NON_GC | FLAG_ARENA`) in `active_arena` with `cap` slots.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(unsafe_code, reason = "bump-allocates GcArray inside active arena")]
pub unsafe fn arena_array_with_capacity(active_arena: usize, cap: usize) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let data_ptr = if cap > 0 {
            let Some(bytes) = cap.checked_mul(8) else {
                return 0;
            };
            let raw = arena_alloc_aligned(arena, bytes, 8);
            if raw.is_null() {
                return 0;
            }
            raw.cast::<u64>()
        } else {
            core::ptr::NonNull::dangling().as_ptr()
        };
        let raw_hdr = arena_alloc_aligned(arena, core::mem::size_of::<NogcRawVec<u64>>(), 8);
        if raw_hdr.is_null() {
            return 0;
        }
        let ptr = raw_hdr.cast::<NogcRawVec<u64>>();
        ptr.write(NogcRawVec {
            header: NogcHeader {
                next: arena.cast::<u8>(),
                kind: KIND_ARRAY,
                flags: FLAG_NON_GC | FLAG_ARENA,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            ptr: data_ptr,
            len: 0,
            cap,
        });
        ptr as u64
    }
}

/// Bump-allocates a `GcArray` (`FLAG_NON_GC | FLAG_ARENA`) in `active_arena`.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(unsafe_code, reason = "bump-allocates GcArray inside active arena")]
pub unsafe fn arena_array_new(active_arena: usize) -> u64 {
    // SAFETY: forwards to `arena_array_with_capacity`.
    unsafe { arena_array_with_capacity(active_arena, 0) }
}

/// Bump-allocates a `GcFloatArray` (`FLAG_NON_GC | FLAG_ARENA`) in `active_arena` with `cap` slots.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(
    unsafe_code,
    reason = "bump-allocates GcFloatArray inside active arena"
)]
pub unsafe fn arena_f64_array_with_capacity(active_arena: usize, cap: usize) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let data_ptr = if cap > 0 {
            let Some(bytes) = cap.checked_mul(8) else {
                return 0;
            };
            let raw = arena_alloc_aligned(arena, bytes, 8);
            if raw.is_null() {
                return 0;
            }
            raw.cast::<f64>()
        } else {
            core::ptr::NonNull::dangling().as_ptr()
        };
        let raw_hdr = arena_alloc_aligned(arena, core::mem::size_of::<NogcRawVec<f64>>(), 8);
        if raw_hdr.is_null() {
            return 0;
        }
        let ptr = raw_hdr.cast::<NogcRawVec<f64>>();
        ptr.write(NogcRawVec {
            header: NogcHeader {
                next: arena.cast::<u8>(),
                kind: KIND_FLOAT_ARRAY,
                flags: FLAG_NON_GC | FLAG_ARENA,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            ptr: data_ptr,
            len: 0,
            cap,
        });
        ptr as u64
    }
}

/// Bump-allocates a `GcFloatArray` (`FLAG_NON_GC | FLAG_ARENA`) in `active_arena`.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(
    unsafe_code,
    reason = "bump-allocates GcFloatArray inside active arena"
)]
pub unsafe fn arena_f64_array_new(active_arena: usize) -> u64 {
    // SAFETY: forwards to `arena_f64_array_with_capacity`.
    unsafe { arena_f64_array_with_capacity(active_arena, 0) }
}

/// Bump-allocates a `GcRaw64Array` (`KIND_PACKED_ARRAY`, `FLAG_NON_GC | FLAG_ARENA`) with `cap` elements.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(
    unsafe_code,
    reason = "bump-allocates GcRaw64Array inside active arena"
)]
pub unsafe fn arena_raw64_array_with_capacity(
    active_arena: usize,
    elem_kind: u32,
    cap: usize,
) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let es = packed_elem_size(elem_kind);
        let data_ptr = if cap > 0 {
            let Some(bytes) = cap.checked_mul(es) else {
                return 0;
            };
            let raw = arena_alloc_aligned(arena, bytes, 8);
            if raw.is_null() {
                return 0;
            }
            raw.cast::<u64>()
        } else {
            core::ptr::NonNull::dangling().as_ptr()
        };
        let raw_hdr = arena_alloc_aligned(arena, core::mem::size_of::<NogcRawVec<u64>>(), 8);
        if raw_hdr.is_null() {
            return 0;
        }
        let ptr = raw_hdr.cast::<NogcRawVec<u64>>();
        ptr.write(NogcRawVec {
            header: NogcHeader {
                next: arena.cast::<u8>(),
                kind: KIND_PACKED_ARRAY,
                flags: FLAG_NON_GC | FLAG_ARENA,
                age: 0,
                _pad: 0,
                aux: elem_kind,
            },
            ptr: data_ptr,
            len: 0,
            cap,
        });
        ptr as u64
    }
}

/// Bump-allocates a `GcRaw64Array` (`KIND_PACKED_ARRAY`, `FLAG_NON_GC | FLAG_ARENA`) in `active_arena`.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(
    unsafe_code,
    reason = "bump-allocates GcRaw64Array inside active arena"
)]
pub unsafe fn arena_raw64_array_new(active_arena: usize, elem_kind: u32) -> u64 {
    // SAFETY: forwards to `arena_raw64_array_with_capacity`.
    unsafe { arena_raw64_array_with_capacity(active_arena, elem_kind, 0) }
}

/// Bump-allocates a `GcRecordHeader` + `len` zeroed slots inside `active_arena`.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(unsafe_code, reason = "bump-allocates GcRecord inside active arena")]
pub unsafe fn arena_record_new(active_arena: usize, shape: u64, len: u64) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    let len = usize::try_from(len).unwrap_or(0);
    let total = core::mem::size_of::<NogcSeqHeader>() + len * 8;
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let raw = arena_alloc_aligned(arena, total, 8);
        if raw.is_null() {
            return 0;
        }
        raw.cast::<NogcSeqHeader>().write(NogcSeqHeader {
            header: NogcHeader {
                next: arena.cast::<u8>(),
                kind: KIND_RECORD,
                flags: FLAG_NON_GC | FLAG_ARENA,
                age: 0,
                _pad: 0,
                aux: u32::try_from(shape).unwrap_or(0),
            },
            len,
        });
        let fields = raw.add(lang_abi::layout::REC_FIELDS_OFF).cast::<u64>();
        for i in 0..len {
            fields.add(i).write(TAG_UNIT);
        }
        raw as u64
    }
}

/// Bump-allocates a `GcSeqHeader` (`KIND_TUPLE`) + `len` zeroed slots inside `active_arena`.
/// Returns `0` on OOM.
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(unsafe_code, reason = "bump-allocates GcTuple inside active arena")]
pub unsafe fn arena_tuple_new(active_arena: usize, len: u64) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    let len = usize::try_from(len).unwrap_or(0);
    let total = core::mem::size_of::<NogcSeqHeader>() + len * 8;
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let raw = arena_alloc_aligned(arena, total, 8);
        if raw.is_null() {
            return 0;
        }
        raw.cast::<NogcSeqHeader>().write(NogcSeqHeader {
            header: NogcHeader {
                next: arena.cast::<u8>(),
                kind: KIND_TUPLE,
                flags: FLAG_NON_GC | FLAG_ARENA,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            len,
        });
        let items = raw.add(lang_abi::layout::SEQ_ITEMS_OFF).cast::<u64>();
        for i in 0..len {
            items.add(i).write(TAG_UNIT);
        }
        raw as u64
    }
}

/// Bump-allocates a `GcTag1` / `GcTag2` / `GcSeqHeader` (`KIND_TAG_N`) inside `active_arena`.
/// Returns `0` on OOM (when `len > 0`).
///
/// # Safety
/// `active_arena` must be `0` or a live `*mut SysArenaHeader` address.
#[allow(unsafe_code, reason = "bump-allocates sum tag inside active arena")]
pub unsafe fn arena_tag_new(active_arena: usize, tag_id: u64, len: u64) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    let aux = u32::try_from(tag_id).unwrap_or(0);
    let len = usize::try_from(len).unwrap_or(0);
    if len == 0 {
        return ((u64::from(aux)) << 3) | UNIT_TAG_BITS;
    }
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        match len {
            1 => {
                let raw = arena_alloc_aligned(arena, core::mem::size_of::<NogcTag1>(), 8);
                if raw.is_null() {
                    return 0;
                }
                let ptr = raw.cast::<NogcTag1>();
                ptr.write(NogcTag1 {
                    header: NogcHeader {
                        next: arena.cast::<u8>(),
                        kind: KIND_TAG1,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    payload: TAG_UNIT,
                });
                ptr as u64
            }
            2 => {
                let raw = arena_alloc_aligned(arena, core::mem::size_of::<NogcTag2>(), 8);
                if raw.is_null() {
                    return 0;
                }
                let ptr = raw.cast::<NogcTag2>();
                ptr.write(NogcTag2 {
                    header: NogcHeader {
                        next: arena.cast::<u8>(),
                        kind: KIND_TAG2,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    a: TAG_UNIT,
                    b: TAG_UNIT,
                });
                ptr as u64
            }
            _ => {
                let total = core::mem::size_of::<NogcSeqHeader>() + len * 8;
                let raw = arena_alloc_aligned(arena, total, 8);
                if raw.is_null() {
                    return 0;
                }
                raw.cast::<NogcSeqHeader>().write(NogcSeqHeader {
                    header: NogcHeader {
                        next: arena.cast::<u8>(),
                        kind: KIND_TAG_N,
                        flags: FLAG_NON_GC | FLAG_ARENA,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    len,
                });
                let items = raw.add(lang_abi::layout::SEQ_ITEMS_OFF).cast::<u64>();
                for i in 0..len {
                    items.add(i).write(TAG_UNIT);
                }
                raw as u64
            }
        }
    }
}

/// Pushes a 64-bit word into a `FLAG_ARENA` `GcRawVec<u64>`, growing inside its owning arena (`header.next`).
/// Returns `false` on OOM.
///
/// # Safety
/// `arr_ptr` must be null or point to a live `FLAG_ARENA` `NogcRawVec<u64>`.
#[allow(
    unsafe_code,
    reason = "grows arena-backed GcRawVec in its owning bump arena"
)]
pub unsafe fn arena_vec_push_u64(arr_ptr: *mut u8, val: u64) -> bool {
    if arr_ptr.is_null() {
        return true;
    }
    // SAFETY: `arr_ptr` points to a live `FLAG_ARENA` `NogcRawVec<u64>`.
    unsafe {
        let arr = &mut *arr_ptr.cast::<NogcRawVec<u64>>();
        if arr.len == arr.cap {
            let new_cap = arr.cap.saturating_mul(2).max(4);
            let owner = arr.header.next.cast::<SysArenaHeader>();
            let Some(bytes) = new_cap.checked_mul(8) else {
                return false;
            };
            let raw = arena_alloc_aligned(owner, bytes, 8);
            if raw.is_null() {
                return false;
            }
            let new_ptr = raw.cast::<u64>();
            if arr.len > 0 {
                core::ptr::copy_nonoverlapping(arr.ptr, new_ptr, arr.len);
            }
            arr.ptr = new_ptr;
            arr.cap = new_cap;
        }
        arr.ptr.add(arr.len).write(val);
        arr.len += 1;
        true
    }
}

/// Pushes an `f64` into a `FLAG_ARENA` `GcRawVec<f64>`, growing inside its owning arena (`header.next`).
/// Returns `false` on OOM.
///
/// # Safety
/// `arr_ptr` must be null or point to a live `FLAG_ARENA` `NogcRawVec<f64>`.
#[allow(
    unsafe_code,
    reason = "grows arena-backed GcRawVec<f64> in its owning bump arena"
)]
pub unsafe fn arena_vec_push_f64(arr_ptr: *mut u8, val: f64) -> bool {
    if arr_ptr.is_null() {
        return true;
    }
    // SAFETY: `arr_ptr` points to a live `FLAG_ARENA` `NogcRawVec<f64>`.
    unsafe {
        let arr = &mut *arr_ptr.cast::<NogcRawVec<f64>>();
        if arr.len == arr.cap {
            let new_cap = arr.cap.saturating_mul(2).max(4);
            let owner = arr.header.next.cast::<SysArenaHeader>();
            let Some(bytes) = new_cap.checked_mul(8) else {
                return false;
            };
            let raw = arena_alloc_aligned(owner, bytes, 8);
            if raw.is_null() {
                return false;
            }
            let new_ptr = raw.cast::<f64>();
            if arr.len > 0 {
                core::ptr::copy_nonoverlapping(arr.ptr, new_ptr, arr.len);
            }
            arr.ptr = new_ptr;
            arr.cap = new_cap;
        }
        arr.ptr.add(arr.len).write(val);
        arr.len += 1;
        true
    }
}

/// Normalizes a raw OS errno into Ril's portable negative `Sys::IoErr` wire code:
/// `-1` NotFound, `-2` PermissionDenied, `-3` AlreadyExists, `-4` BrokenPipe,
/// `-5` Interrupted, `-6` WouldBlock, `-7` InvalidFd, `-8` InvalidInput,
/// `-9` Unsupported, `-100 - errno` OsError(errno).
#[must_use]
pub const fn normalize_sys_io_errno(err: i32) -> i64 {
    #[cfg(target_os = "macos")]
    {
        match err {
            2 => -1,       // ENOENT
            1 | 13 => -2,  // EPERM / EACCES
            17 => -3,      // EEXIST
            32 => -4,      // EPIPE
            4 => -5,       // EINTR
            35 => -6,      // EAGAIN / EWOULDBLOCK
            9 => -7,       // EBADF
            22 => -8,      // EINVAL
            45 | 78 => -9, // EOPNOTSUPP / ENOSYS
            other => -100 - if other > 0 { other as i64 } else { 0 },
        }
    }
    #[cfg(not(target_os = "macos"))]
    {
        match err {
            2 => -1,       // ENOENT
            1 | 13 => -2,  // EPERM / EACCES
            17 => -3,      // EEXIST
            32 => -4,      // EPIPE
            4 => -5,       // EINTR
            11 => -6,      // EAGAIN / EWOULDBLOCK
            9 => -7,       // EBADF
            22 => -8,      // EINVAL
            38 | 95 => -9, // ENOSYS / EOPNOTSUPP
            other => -100 - if other > 0 { other as i64 } else { 0 },
        }
    }
}

/// Writes `bytes` completely to `fd`, returning bytes written or a normalized negative `Sys::IoErr` code.
pub fn sys_write_raw_slice(fd: i32, bytes: &[u8]) -> i64 {
    let mut written_total = 0usize;
    while written_total < bytes.len() {
        let Some(rem) = bytes.get(written_total..) else {
            break;
        };
        match os::write_fd(fd, rem) {
            Ok(0) => break,
            Ok(w) => written_total += w,
            Err(code) => return normalize_sys_io_errno(code),
        }
    }
    written_total as i64
}

/// Reads into `dst` from `fd`, returning bytes read or a normalized negative `Sys::IoErr` code.
pub fn sys_read_raw_slice(fd: i32, dst: &mut [u8]) -> i64 {
    if dst.is_empty() {
        return 0;
    }
    match os::read_fd(fd, dst) {
        Ok(n) => n as i64,
        Err(code) => normalize_sys_io_errno(code),
    }
}

/// Opens a file path given as raw UTF-8 bytes (no NUL terminator required).
#[allow(unsafe_code, reason = "POSIX open for Sys::Io::Fd from raw byte slice")]
pub fn sys_fd_open_raw_slice(path_bytes: &[u8], flags: i64, mode: i64) -> i64 {
    if path_bytes.is_empty() || path_bytes.contains(&0) {
        return -8;
    }
    #[cfg(unix)]
    {
        let mut stack_cpath = [0u8; 512];
        let mut heap_cpath: *mut u8 = core::ptr::null_mut();
        let mut heap_layout = Layout::new::<u8>();
        let cpath_ptr: *const u8 = if path_bytes.len() < stack_cpath.len()
            && let Some(dst) = stack_cpath.get_mut(..path_bytes.len())
        {
            dst.copy_from_slice(path_bytes);
            if let Some(nul) = stack_cpath.get_mut(path_bytes.len()) {
                *nul = 0;
            }
            stack_cpath.as_ptr()
        } else {
            let Some(n) = path_bytes.len().checked_add(1) else {
                return -22;
            };
            let Ok(lay) = Layout::from_size_align(n, 1) else {
                return -12;
            };
            // SAFETY: allocates NUL-terminated path copy.
            let p = unsafe { alloc(lay) };
            if p.is_null() {
                return -12;
            }
            // SAFETY: `p` has `n` bytes.
            unsafe {
                core::ptr::copy_nonoverlapping(path_bytes.as_ptr(), p, path_bytes.len());
                p.add(path_bytes.len()).write(0);
            }
            heap_cpath = p;
            heap_layout = lay;
            p.cast_const()
        };
        let mut os_flags = flags & 3;
        #[cfg(target_os = "macos")]
        {
            if (flags & 64) != 0 {
                os_flags |= 0x0200;
            }
            if (flags & 512) != 0 {
                os_flags |= 0x0400;
            }
            if (flags & 2048) != 0 {
                os_flags |= 0x0004;
            }
        }
        #[cfg(not(target_os = "macos"))]
        {
            os_flags |= flags & (64 | 512 | 2048);
        }
        // SAFETY: `cpath_ptr` is NUL-terminated.
        let fd = unsafe { unix_fd::open(cpath_ptr, os_flags as i32, mode as u32) };
        let err = if fd < 0 { os::last_os_error(5) } else { 0 };
        if !heap_cpath.is_null() {
            // SAFETY: `heap_cpath` was allocated with `heap_layout`.
            unsafe { dealloc(heap_cpath, heap_layout) };
        }
        if fd < 0 {
            normalize_sys_io_errno(err)
        } else {
            i64::from(fd)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (path_bytes, flags, mode);
        -138
    }
}

#[allow(
    unsafe_code,
    reason = "zero-copy slice write from ByteSeq (Buffer<U8>, bytes, []U8, [N]U8) to fd"
)]
pub fn sys_write_buf(fd_val: u64, seq_val: u64, off_val: u64, count_val: u64) -> u64 {
    let (Some(fd), Some(off), Some(count)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-8);
    };
    if off < 0 || count < 0 {
        return tag_small_int(-8);
    }
    let off = off as usize;
    let count = count as usize;
    if (seq_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(seq_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`; bounds are checked against `hdr.len`.
        let hdr = unsafe { &*hdr_ptr };
        if off.saturating_add(count) > hdr.len {
            return tag_small_int(-8);
        }
        if count == 0 {
            return tag_small_int(0);
        }
        if hdr.elem_size == 1 {
            // SAFETY: `off + count <= hdr.len` and `elem_size == 1` stores contiguous raw bytes.
            let bytes = unsafe { core::slice::from_raw_parts(hdr.ptr.add(off), count) };
            return tag_small_int(sys_write_raw_slice(fd as i32, bytes));
        }
        let mut stack_chunk = [0u8; 4096];
        let mut written_total = 0usize;
        while written_total < count {
            let n = (count - written_total).min(stack_chunk.len());
            let Some(chunk) = stack_chunk.get_mut(..n) else {
                break;
            };
            for (i, slot) in chunk.iter_mut().enumerate() {
                // SAFETY: `off + written_total + i < hdr.len`.
                let v = unsafe { hdr.ptr.cast::<u64>().add(off + written_total + i).read() };
                *slot = untag_small_int(v).unwrap_or(0) as u8;
            }
            match os::write_fd(fd as i32, chunk) {
                Ok(0) => break,
                Ok(w) => written_total += w,
                Err(code) => return tag_small_int(normalize_sys_io_errno(code)),
            }
        }
        return tag_small_int(written_total as i64);
    }
    if seq_val == 0 || (seq_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `NogcHeader`.
    let kind = unsafe { (*(seq_val as *const NogcHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `NogcStaticBytes`.
            let sb = unsafe { &*(seq_val as *const NogcStaticBytes) };
            if off.saturating_add(count) > sb.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= sb.len`.
            let bytes = unsafe { core::slice::from_raw_parts(sb.ptr.add(off), count) };
            tag_small_int(sys_write_raw_slice(fd as i32, bytes))
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `NogcRawVec<u8>` header.
            let vec = unsafe { &*(seq_val as *const NogcRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= vec.len` and `PACKED_U8` stores contiguous `u8`s.
            let bytes = unsafe { core::slice::from_raw_parts(vec.ptr.add(off), count) };
            tag_small_int(sys_write_raw_slice(fd as i32, bytes))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `NogcRawVec<u64>`.
            let vec = unsafe { &*(seq_val as *const NogcRawVec<u64>) };
            if off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            let mut stack_chunk = [0u8; 4096];
            let mut written_total = 0usize;
            while written_total < count {
                let n = (count - written_total).min(stack_chunk.len());
                let Some(chunk) = stack_chunk.get_mut(..n) else {
                    break;
                };
                for (i, slot) in chunk.iter_mut().enumerate() {
                    // SAFETY: `off + written_total + i < vec.len`.
                    let v = unsafe { vec.ptr.add(off + written_total + i).read() };
                    *slot = untag_small_int(v).unwrap_or(0) as u8;
                }
                match os::write_fd(fd as i32, chunk) {
                    Ok(0) => break,
                    Ok(w) => written_total += w,
                    Err(code) => return tag_small_int(normalize_sys_io_errno(code)),
                }
            }
            tag_small_int(written_total as i64)
        }
        _ => tag_small_int(-8),
    }
}

#[allow(
    unsafe_code,
    reason = "zero-copy slice read from fd into MutByteSeq (Buffer<U8>, []U8, [N]U8)"
)]
pub fn sys_read_buf(fd_val: u64, seq_val: u64, off_val: u64, count_val: u64) -> u64 {
    let (Some(fd), Some(off), Some(count)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-8);
    };
    if off < 0 || count < 0 {
        return tag_small_int(-8);
    }
    if fd < 0 || fd == 1 || fd == 2 {
        return tag_small_int(-7);
    }
    let off = off as usize;
    let count = count as usize;
    if (seq_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(seq_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`; bounds are checked below.
        let hdr = unsafe { &*hdr_ptr };
        if off.saturating_add(count) > hdr.len {
            return tag_small_int(-8);
        }
        if count == 0 {
            return tag_small_int(0);
        }
        if hdr.elem_size == 1 {
            // SAFETY: `off + count <= hdr.len` and `hdr` is exclusively borrowed via `mut`.
            let slice = unsafe { core::slice::from_raw_parts_mut(hdr.ptr.add(off), count) };
            return tag_small_int(sys_read_raw_slice(fd as i32, slice));
        }
        let mut stack_chunk = [0u8; 4096];
        let to_read = count.min(stack_chunk.len());
        let Some(read_buf) = stack_chunk.get_mut(..to_read) else {
            return tag_small_int(0);
        };
        return match os::read_fd(fd as i32, read_buf) {
            Ok(n) => {
                if let Some(filled) = read_buf.get(..n) {
                    for (i, &byte) in filled.iter().enumerate() {
                        let v = tag_small_int(i64::from(byte));
                        // SAFETY: `off + i < hdr.len`.
                        unsafe {
                            hdr.ptr.cast::<u64>().add(off + i).write(v);
                        }
                    }
                }
                tag_small_int(n as i64)
            }
            Err(code) => tag_small_int(normalize_sys_io_errno(code)),
        };
    }
    if seq_val == 0 || (seq_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `NogcHeader`.
    let kind = unsafe { (*(seq_val as *const NogcHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `NogcRawVec<u8>`.
            let vec = unsafe { &mut *(seq_val as *mut NogcRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= vec.len` and exclusively borrowed via `mut`.
            let slice = unsafe { core::slice::from_raw_parts_mut(vec.ptr.add(off), count) };
            tag_small_int(sys_read_raw_slice(fd as i32, slice))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `NogcRawVec<u64>`.
            let vec = unsafe { &mut *(seq_val as *mut NogcRawVec<u64>) };
            if off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            let mut stack_chunk = [0u8; 4096];
            let to_read = count.min(stack_chunk.len());
            let Some(read_buf) = stack_chunk.get_mut(..to_read) else {
                return tag_small_int(0);
            };
            match os::read_fd(fd as i32, read_buf) {
                Ok(n) => {
                    if let Some(filled) = read_buf.get(..n) {
                        for (i, &byte) in filled.iter().enumerate() {
                            let v = tag_small_int(i64::from(byte));
                            // SAFETY: `off + i < vec.len`.
                            unsafe {
                                vec.ptr.add(off + i).write(v);
                            }
                        }
                    }
                    tag_small_int(n as i64)
                }
                Err(code) => tag_small_int(normalize_sys_io_errno(code)),
            }
        }
        _ => tag_small_int(-8),
    }
}

#[cfg(unix)]
#[allow(unsafe_code, reason = "POSIX raw fd syscall wrappers for Sys::Io::Fd")]
mod unix_fd {
    #[repr(C)]
    pub(super) struct PollFd {
        pub(super) fd: i32,
        pub(super) events: i16,
        pub(super) revents: i16,
    }

    unsafe extern "C" {
        pub(super) fn open(path: *const u8, oflag: i32, ...) -> i32;
        pub(super) fn close(fd: i32) -> i32;
        pub(super) fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
        pub(super) fn ioctl(fd: i32, request: u64, ...) -> i32;
    }
}

#[allow(
    unsafe_code,
    reason = "POSIX open for Sys::Io::Fd from ByteSeq (Buffer<U8>, bytes, []U8, [N]U8)"
)]
pub fn sys_fd_open(path_val: u64, flags_val: u64, mode_val: u64) -> u64 {
    let (Some(flags), Some(mode)) = (untag_small_int(flags_val), untag_small_int(mode_val)) else {
        return tag_small_int(-8);
    };
    if (path_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(path_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader` borrowed via `ref`.
        let hdr = unsafe { &*hdr_ptr };
        if hdr.elem_size != 1 || hdr.len == 0 || hdr.ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr.ptr` holds `hdr.len` bytes.
        let path_bytes = unsafe { core::slice::from_raw_parts(hdr.ptr, hdr.len) };
        return tag_small_int(sys_fd_open_raw_slice(path_bytes, flags, mode));
    }
    if path_val == 0 || (path_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `path_val` is an 8-byte aligned non-null object pointer with `NogcHeader`.
    let kind = unsafe { (*(path_val as *const NogcHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `NogcStaticBytes`.
            let sb = unsafe { &*(path_val as *const NogcStaticBytes) };
            let slice = if sb.len == 0 {
                &[]
            } else {
                // SAFETY: `sb.ptr` holds `sb.len` bytes.
                unsafe { core::slice::from_raw_parts(sb.ptr, sb.len) }
            };
            tag_small_int(sys_fd_open_raw_slice(slice, flags, mode))
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `NogcRawVec<u8>`.
            let vec = unsafe { &*(path_val as *const NogcRawVec<u8>) };
            if vec.header.aux != PACKED_U8 {
                return tag_small_int(-22);
            }
            let slice = if vec.len == 0 {
                &[]
            } else {
                // SAFETY: `vec.ptr` holds `vec.len` bytes.
                unsafe { core::slice::from_raw_parts(vec.ptr, vec.len) }
            };
            tag_small_int(sys_fd_open_raw_slice(slice, flags, mode))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `NogcRawVec<u64>`.
            let vec = unsafe { &*(path_val as *const NogcRawVec<u64>) };
            let mut stack_buf = [0u8; 512];
            if vec.len <= stack_buf.len()
                && let Some(dst) = stack_buf.get_mut(..vec.len)
            {
                for (i, slot) in dst.iter_mut().enumerate() {
                    // SAFETY: `i < vec.len`.
                    let v = unsafe { vec.ptr.add(i).read() };
                    *slot = untag_small_int(v).unwrap_or(0) as u8;
                }
                tag_small_int(sys_fd_open_raw_slice(dst, flags, mode))
            } else {
                let Ok(lay) = Layout::from_size_align(vec.len, 1) else {
                    return tag_small_int(-12);
                };
                // SAFETY: allocates temporary byte buffer for long path.
                let p = unsafe { alloc(lay) };
                if p.is_null() {
                    return tag_small_int(-12);
                }
                // SAFETY: `p` has `vec.len` bytes.
                let slice = unsafe {
                    for i in 0..vec.len {
                        let v = vec.ptr.add(i).read();
                        p.add(i).write(untag_small_int(v).unwrap_or(0) as u8);
                    }
                    core::slice::from_raw_parts(p, vec.len)
                };
                let rc = sys_fd_open_raw_slice(slice, flags, mode);
                // SAFETY: `p` was allocated with `lay`.
                unsafe { dealloc(p, lay) };
                tag_small_int(rc)
            }
        }
        _ => tag_small_int(-22),
    }
}

#[allow(unsafe_code, reason = "POSIX close for linear Sys::Io::Fd")]
pub fn sys_fd_close(fd_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-22);
    };
    if fd < 3 {
        return tag_small_int(-9);
    }
    #[cfg(unix)]
    {
        // SAFETY: linear `Fd` guarantees single close on an opened fd >= 3.
        let rc = unsafe { unix_fd::close(fd as i32) };
        if rc < 0 {
            let code = os::last_os_error(9);
            tag_small_int(-i64::from(code))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(not(unix))]
    {
        tag_small_int(-38)
    }
}

#[allow(unsafe_code, reason = "POSIX poll for single Sys::Io::Fd")]
pub fn sys_fd_poll(fd_val: u64, events_val: u64, timeout_val: u64) -> u64 {
    let (Some(fd), Some(events), Some(timeout_ms)) = (
        untag_small_int(fd_val),
        untag_small_int(events_val),
        untag_small_int(timeout_val),
    ) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    #[cfg(unix)]
    {
        let mut pfd = unix_fd::PollFd {
            fd: fd as i32,
            events: events as i16,
            revents: 0,
        };
        // SAFETY: `pfd` is a valid stack `pollfd` struct with nfds = 1.
        let rc = unsafe { unix_fd::poll(&raw mut pfd, 1, timeout_ms as i32) };
        if rc < 0 {
            let code = os::last_os_error(5);
            tag_small_int(normalize_sys_io_errno(code))
        } else if rc == 0 {
            tag_small_int(0)
        } else {
            tag_small_int(i64::from(pfd.revents))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (events, timeout_ms);
        tag_small_int(-9)
    }
}

#[allow(unsafe_code, reason = "POSIX ioctl for Sys::Io::Fd device control")]
pub fn sys_fd_ioctl(fd_val: u64, req_val: u64, arg_val: u64) -> u64 {
    let (Some(fd), Some(req), Some(arg)) = (
        untag_small_int(fd_val),
        untag_small_int(req_val),
        untag_small_int(arg_val),
    ) else {
        return tag_small_int(-22);
    };
    if fd < 0 {
        return tag_small_int(-9);
    }
    #[cfg(unix)]
    {
        // SAFETY: integer ioctl on live opened fd.
        let rc = unsafe { unix_fd::ioctl(fd as i32, req as u64, arg as usize) };
        if rc < 0 {
            let code = os::last_os_error(22);
            tag_small_int(-i64::from(code))
        } else {
            tag_small_int(i64::from(rc))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (req, arg);
        tag_small_int(-38)
    }
}

pub fn sys_clz_u32(val: u64) -> u64 {
    let x = untag_small_int(val).unwrap_or(0) as u32;
    tag_small_int(i64::from(x.leading_zeros()))
}

pub fn sys_ctz_u32(val: u64) -> u64 {
    let x = untag_small_int(val).unwrap_or(0) as u32;
    tag_small_int(i64::from(x.trailing_zeros()))
}

pub fn sys_popcount_u32(val: u64) -> u64 {
    let x = untag_small_int(val).unwrap_or(0) as u32;
    tag_small_int(i64::from(x.count_ones()))
}

pub fn sys_exit(code_val: u64) -> u64 {
    let code = untag_small_int(code_val).unwrap_or(1) as i32;
    os::os_exit(code);
}

#[cfg(feature = "c-abi")]
#[allow(
    unsafe_code,
    reason = "standalone C-ABI entrypoints exported by liblrt_nogc.a"
)]
pub mod c_abi {
    use lang_abi::value::{IMM_TAG_MASK, TAG_FALSE, TAG_TRUE};

    use super::*;

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_nogc_finish(rt: *mut NogcRuntime, _value: u64) -> i32 {
        if rt.is_null() {
            return 0;
        }
        // SAFETY: `rt` points to the stack-allocated `NogcRuntime` in generated `main`.
        let r = unsafe { &*rt };
        if r.unwinding != 0 { 101 } else { r.exit_code }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_nogc_panic(
        rt: *mut NogcRuntime,
        ptr: *const u8,
        len: usize,
    ) -> u64 {
        if !ptr.is_null() && len > 0 {
            // SAFETY: caller passes static rodata slice.
            let bytes = unsafe { core::slice::from_raw_parts(ptr, len) };
            os::write_stderr_all(b"[RT_PANIC] ");
            os::write_stderr_all(bytes);
            os::write_stderr_all(b"\n");
        }
        if !rt.is_null() {
            // SAFETY: `rt` is valid for the duration of `main`.
            let r = unsafe { &mut *rt };
            if r.cleanup_depth > 0 {
                os::os_abort();
            }
            r.unwinding = 1;
            r.panic_ptr = ptr;
            r.panic_len = len;
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_cleanup_enter(rt: *mut NogcRuntime) -> u64 {
        if !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe {
                let r = &mut *rt;
                let depth = r.cleanup_depth as usize;
                if let Some(slot) = r.saved_unwind.get_mut(depth) {
                    *slot = r.unwinding;
                }
                r.unwinding = UNWIND_NONE;
                r.cleanup_depth = r.cleanup_depth.saturating_add(1);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_cleanup_leave(rt: *mut NogcRuntime) -> u64 {
        if !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe {
                let r = &mut *rt;
                r.cleanup_depth = r.cleanup_depth.saturating_sub(1);
                let depth = r.cleanup_depth as usize;
                if r.unwinding == UNWIND_NONE
                    && let Some(&saved) = r.saved_unwind.get(depth)
                {
                    r.unwinding = saved;
                }
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_write_barrier(_rt: *mut NogcRuntime, _parent: u64) {}

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_scope_enter(rt: *mut NogcRuntime, arena: u64) -> u64 {
        if rt.is_null() {
            return 0;
        }
        // SAFETY: `rt` is valid for the duration of the call.
        let tok = unsafe { arena_scope_enter(&raw mut (*rt).active_arena, arena) };
        if tok == 0 {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
        }
        tok
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_fixed_enter(
        rt: *mut NogcRuntime,
        state_buf: u64,
        backing: u64,
    ) -> u64 {
        if rt.is_null() {
            return 0;
        }
        // SAFETY: `rt` and `state_buf` are valid.
        unsafe { arena_fixed_enter(&raw mut (*rt).active_arena, state_buf, backing) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_scoped_enter(rt: *mut NogcRuntime, cap: u64) -> u64 {
        if rt.is_null() {
            return 0;
        }
        // SAFETY: `rt` is valid.
        let tok = unsafe { arena_scoped_enter(&raw mut (*rt).active_arena, cap) };
        if tok == 0 {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
        }
        tok
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_scope_exit(
        rt: *mut NogcRuntime,
        token: u64,
        ret_val: u64,
    ) -> u64 {
        if rt.is_null() {
            return ret_val;
        }
        // SAFETY: `rt` is valid and `token` came from `lrt_arena_scope_enter`.
        match unsafe { arena_scope_exit_nogc(&raw mut (*rt).active_arena, token, ret_val) } {
            Some(out) => out,
            None => {
                // SAFETY: `rt` is valid.
                unsafe { (*rt).unwinding = UNWIND_OOM };
                TAG_UNIT
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_scope_abort(rt: *mut NogcRuntime, token: u64) -> u64 {
        if rt.is_null() {
            return TAG_UNIT;
        }
        // SAFETY: `rt` is valid and `token` came from `lrt_arena_scope_enter`.
        unsafe { arena_scope_abort(&raw mut (*rt).active_arena, token) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_current(rt: *mut NogcRuntime) -> u64 {
        if rt.is_null() {
            return tag_small_int(0);
        }
        // SAFETY: `rt` is valid.
        unsafe { arena_current(&raw const (*rt).active_arena) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_in_region_enter(rt: *mut NogcRuntime, token: u64) -> u64 {
        if rt.is_null() {
            return tag_small_int(0);
        }
        // SAFETY: `rt` is valid.
        unsafe { arena_in_region_enter(&raw mut (*rt).active_arena, token) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_in_region_exit(
        rt: *mut NogcRuntime,
        saved_prev: u64,
    ) -> u64 {
        if rt.is_null() {
            return TAG_UNIT;
        }
        // SAFETY: `rt` is valid.
        unsafe { arena_in_region_exit(&raw mut (*rt).active_arena, saved_prev) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_take_oom(rt: *mut NogcRuntime) -> u64 {
        if rt.is_null() {
            return TAG_FALSE;
        }
        // SAFETY: `rt` is valid.
        unsafe {
            if (*rt).unwinding == UNWIND_OOM {
                (*rt).unwinding = UNWIND_NONE;
                TAG_TRUE
            } else {
                TAG_FALSE
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_array_new(rt: *mut NogcRuntime) -> u64 {
        // SAFETY: forwards to `lrt_arena_array_with_capacity`.
        unsafe { lrt_arena_array_with_capacity(rt, tag_small_int(0)) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_array_with_capacity(
        rt: *mut NogcRuntime,
        cap_val: u64,
    ) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        let cap = untag_small_int(cap_val).unwrap_or(0).max(0) as usize;
        // SAFETY: `active` is either 0 or a live `SysArenaHeader`.
        let out = unsafe { arena_array_with_capacity(active, cap) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_f64_array_new(rt: *mut NogcRuntime) -> u64 {
        // SAFETY: forwards to `lrt_arena_f64_array_with_capacity`.
        unsafe { lrt_arena_f64_array_with_capacity(rt, tag_small_int(0)) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_f64_array_with_capacity(
        rt: *mut NogcRuntime,
        cap_val: u64,
    ) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        let cap = untag_small_int(cap_val).unwrap_or(0).max(0) as usize;
        // SAFETY: `active` is either 0 or a live `SysArenaHeader`.
        let out = unsafe { arena_f64_array_with_capacity(active, cap) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_raw64_array_new(
        rt: *mut NogcRuntime,
        elem_kind: u64,
    ) -> u64 {
        // SAFETY: forwards to `lrt_arena_raw64_array_with_capacity`.
        unsafe { lrt_arena_raw64_array_with_capacity(rt, elem_kind, tag_small_int(0)) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_raw64_array_with_capacity(
        rt: *mut NogcRuntime,
        elem_kind: u64,
        cap_val: u64,
    ) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        let cap = untag_small_int(cap_val).unwrap_or(0).max(0) as usize;
        // SAFETY: `active` is either 0 or a live `SysArenaHeader`.
        let out = unsafe { arena_raw64_array_with_capacity(active, elem_kind as u32, cap) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_record_new(
        rt: *mut NogcRuntime,
        shape: u64,
        len: u64,
    ) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        // SAFETY: `active` is a live `SysArenaHeader`.
        let out = unsafe { arena_record_new(active, shape, len) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_tuple_new(rt: *mut NogcRuntime, len: u64) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        // SAFETY: `active` is a live `SysArenaHeader`.
        let out = unsafe { arena_tuple_new(active, len) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_arena_tag_new(rt: *mut NogcRuntime, tag_id: u64, len: u64) -> u64 {
        let active = if rt.is_null() {
            0
        } else {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).active_arena }
        };
        // SAFETY: `active` is a live `SysArenaHeader`.
        let out = unsafe { arena_tag_new(active, tag_id, len) };
        if out == 0 && len > 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_sret_copy(_rt: *mut NogcRuntime, dst_buf: u64, val: u64) -> u64 {
        // SAFETY: caller provides an 8-byte aligned `dst_buf` sized by `flat_sret_bytes`.
        unsafe { sret_copy(dst_buf as *mut u8, val) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_out_buf_read(_rt: *mut NogcRuntime, buf: u64) -> u64 {
        unsafe { sync::out_buf_read(buf) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_split_view(
        _rt: *mut NogcRuntime,
        arr: u64,
        offset: u64,
        len: u64,
        dst_buf: u64,
    ) -> u64 {
        unsafe { sync::array_split_view(arr, offset, len, dst_buf) }
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_array_split_commit(
        _rt: *mut NogcRuntime,
        arr: u64,
        view: u64,
        offset: u64,
    ) {
        sync::array_split_commit(arr, view, offset);
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sync_fence(_rt: *mut NogcRuntime) -> u64 {
        sync::sync_fence()
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_init_stack(
        _rt: *mut NogcRuntime,
        slot_buf: u64,
        raw_init: u64,
    ) -> u64 {
        unsafe { sync::atomic_init_stack(slot_buf, raw_init) }
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_atomic_alloc(_rt: *mut NogcRuntime, raw_init: u64) -> u64 {
        sync::atomic_alloc(raw_init)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_free(_rt: *mut NogcRuntime, handle: u64) {
        unsafe { sync::atomic_free(handle) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_load(_rt: *mut NogcRuntime, handle: u64, ord: u64) -> u64 {
        unsafe { sync::atomic_load(handle, ord) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_store(
        _rt: *mut NogcRuntime,
        handle: u64,
        val: u64,
        ord: u64,
    ) {
        unsafe { sync::atomic_store(handle, val, ord) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_swap(
        _rt: *mut NogcRuntime,
        handle: u64,
        val: u64,
        ord: u64,
    ) -> u64 {
        unsafe { sync::atomic_swap(handle, val, ord) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_fetch_add(
        _rt: *mut NogcRuntime,
        handle: u64,
        delta: u64,
        ord: u64,
    ) -> u64 {
        unsafe { sync::atomic_fetch_add(handle, delta, ord) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_fetch_sub(
        _rt: *mut NogcRuntime,
        handle: u64,
        delta: u64,
        ord: u64,
    ) -> u64 {
        unsafe { sync::atomic_fetch_sub(handle, delta, ord) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_atomic_cas(
        _rt: *mut NogcRuntime,
        handle: u64,
        expected: u64,
        desired: u64,
        packed_orders: u64,
        out_prev: u64,
    ) -> u64 {
        unsafe { sync::atomic_cas(handle, expected, desired, packed_orders, out_prev) }
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_atomic_fence(_rt: *mut NogcRuntime, ord: u64) {
        sync::atomic_fence(ord);
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_par_available(_rt: *mut NogcRuntime) -> u64 {
        sync::par_available()
    }

    #[unsafe(no_mangle)]
    #[allow(clippy::too_many_arguments)]
    pub unsafe extern "C" fn lrt_par_join(
        rt: *mut NogcRuntime,
        left_fn: u64,
        left_env: u64,
        left_buf: u64,
        right_fn: u64,
        right_env: u64,
        right_buf: u64,
        flags: u64,
    ) -> u64 {
        unsafe {
            sync::par_join_nogc(
                rt, left_fn, left_env, left_buf, right_fn, right_env, right_buf, flags,
            )
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_new(
        _rt: *mut NogcRuntime,
        init_val: u64,
        payload_bytes: u64,
    ) -> u64 {
        unsafe { sync::mutex_new(init_val, payload_bytes) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_lock(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        unsafe { sync::mutex_lock(handle) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_try_lock(
        _rt: *mut NogcRuntime,
        handle: u64,
        out_val: u64,
    ) -> u64 {
        unsafe { sync::mutex_try_lock(handle, out_val) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_unlock(_rt: *mut NogcRuntime, handle: u64) {
        unsafe { sync::mutex_unlock(handle) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_set(_rt: *mut NogcRuntime, handle: u64, val: u64) {
        unsafe { sync::mutex_set(handle, val) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_mutex_free(_rt: *mut NogcRuntime, handle: u64) {
        unsafe { sync::mutex_free(handle) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_chan_new(
        _rt: *mut NogcRuntime,
        cap_val: u64,
        elem_bytes: u64,
    ) -> u64 {
        unsafe { sync::chan_new(cap_val, elem_bytes) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_chan_send(
        _rt: *mut NogcRuntime,
        handle: u64,
        val: u64,
        mode_flags: u64,
    ) -> u64 {
        unsafe { sync::chan_send(handle, val, mode_flags) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_chan_recv(
        _rt: *mut NogcRuntime,
        handle: u64,
        out_buf: u64,
        mode_flags: u64,
    ) -> u64 {
        unsafe { sync::chan_recv_raw(handle, out_buf, mode_flags).0 }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_chan_close_tx(_rt: *mut NogcRuntime, handle: u64) {
        unsafe { sync::chan_close_tx(handle) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_chan_close_rx(_rt: *mut NogcRuntime, handle: u64) {
        unsafe { sync::chan_close_rx(handle) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_ring_submit_read(_rt: *mut NogcRuntime, fd: u64, buf: u64) -> u64 {
        ring::ring_submit_read(fd, buf)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_ring_submit_write(
        _rt: *mut NogcRuntime,
        fd: u64,
        buf: u64,
    ) -> u64 {
        ring::ring_submit_write(fd, buf)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_ring_wait(_rt: *mut NogcRuntime, op_id: u64) -> u64 {
        ring::ring_wait(op_id)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_ring_finish(
        _rt: *mut NogcRuntime,
        op_id: u64,
        out_buf: u64,
    ) -> u64 {
        unsafe { ring::ring_finish(op_id, out_buf) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_ring_cancel(_rt: *mut NogcRuntime, op_id: u64) {
        ring::ring_cancel(op_id);
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_len(_rt: *mut NogcRuntime, obj: u64) -> u64 {
        if obj == 0 || (obj & 7) != 0 {
            return tag_small_int(0);
        }
        // SAFETY: `obj` is a valid non-GC object header.
        unsafe {
            let hdr = &*(obj as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY | KIND_PACKED_ARRAY => {
                    tag_small_int((*(obj as *const NogcRawVec<u64>)).len as i64)
                }
                KIND_FLOAT_ARRAY => tag_small_int((*(obj as *const NogcRawVec<f64>)).len as i64),
                KIND_TUPLE | KIND_RECORD | KIND_TAG_N => {
                    tag_small_int((*(obj as *const NogcSeqHeader)).len as i64)
                }
                KIND_STATIC_BYTES => tag_small_int((*(obj as *const NogcStaticBytes)).len as i64),
                _ => tag_small_int(0),
            }
        }
    }

    unsafe fn packed_read_tagged(vec: &NogcRawVec<u8>, idx: usize) -> u64 {
        // SAFETY: `idx < vec.len` and `vec.ptr` is 8-byte aligned.
        unsafe {
            match vec.header.aux {
                PACKED_U8 => tag_small_int(i64::from(vec.ptr.add(idx).read())),
                PACKED_I8 => tag_small_int(i64::from(vec.ptr.add(idx).read() as i8)),
                PACKED_U16 => tag_small_int(i64::from(vec.ptr.cast::<u16>().add(idx).read())),
                PACKED_I16 => tag_small_int(i64::from(vec.ptr.cast::<i16>().add(idx).read())),
                PACKED_U32 => tag_small_int(i64::from(vec.ptr.cast::<u32>().add(idx).read())),
                PACKED_I32 => tag_small_int(i64::from(vec.ptr.cast::<i32>().add(idx).read())),
                PACKED_F32 => tag_f32(vec.ptr.cast::<u32>().add(idx).read()),
                PACKED_I64 => tag_small_int(vec.ptr.cast::<i64>().add(idx).read()),
                _ => tag_small_int(vec.ptr.cast::<u64>().add(idx).read() as i64),
            }
        }
    }

    unsafe fn packed_write_tagged(vec: &NogcRawVec<u8>, idx: usize, val: u64) {
        if vec.header.aux == PACKED_F32 {
            // SAFETY: `idx < vec.len` and `vec.ptr` is 8-byte aligned.
            unsafe { vec.ptr.cast::<u32>().add(idx).write(untag_f32(val)) };
            return;
        }
        let raw = untag_small_int(val).unwrap_or(0);
        // SAFETY: `idx < vec.len` and `vec.ptr` is 8-byte aligned.
        unsafe {
            match vec.header.aux {
                PACKED_U8 | PACKED_I8 => vec.ptr.add(idx).write(raw as u8),
                PACKED_U16 | PACKED_I16 => vec.ptr.cast::<u16>().add(idx).write(raw as u16),
                PACKED_U32 | PACKED_I32 => vec.ptr.cast::<u32>().add(idx).write(raw as u32),
                _ => vec.ptr.cast::<u64>().add(idx).write(raw as u64),
            }
        }
    }

    unsafe fn arena_packed_push_tagged(arr_ptr: *mut u8, val: u64) -> bool {
        // SAFETY: `arr_ptr` is a live `FLAG_ARENA` `NogcRawVec<u8>` with `KIND_PACKED_ARRAY`.
        unsafe {
            let arr = &mut *arr_ptr.cast::<NogcRawVec<u8>>();
            let es = packed_elem_size(arr.header.aux);
            if arr.len >= arr.cap {
                let new_cap = arr.cap.saturating_mul(2).max(4);
                let owner = arr.header.next.cast::<SysArenaHeader>();
                let Some(bytes) = new_cap.checked_mul(es) else {
                    return false;
                };
                let new_ptr = arena_alloc_aligned(owner, bytes, 8);
                if new_ptr.is_null() {
                    return false;
                }
                if arr.len > 0 && !arr.ptr.is_null() {
                    core::ptr::copy_nonoverlapping(arr.ptr, new_ptr, arr.len * es);
                }
                arr.ptr = new_ptr;
                arr.cap = new_cap;
            }
            let idx = arr.len;
            arr.len += 1;
            packed_write_tagged(arr, idx, val);
            true
        }
    }

    unsafe fn heap_packed_push_tagged(arr: &mut NogcRawVec<u8>, val: u64) {
        let es = packed_elem_size(arr.header.aux);
        if arr.len >= arr.cap {
            let new_cap = if arr.cap == 0 {
                4
            } else {
                arr.cap.saturating_mul(2)
            };
            let Some(new_bytes) = new_cap.checked_mul(es) else {
                os::os_exit(12);
            };
            let old_bytes = arr.cap.saturating_mul(es);
            let Ok(new_layout) = Layout::from_size_align(new_bytes, 8) else {
                os::os_exit(12);
            };
            let new_ptr = if arr.cap == 0 {
                // SAFETY: allocates 8-byte aligned backing for packed array.
                unsafe { alloc(new_layout) }
            } else {
                let Ok(old_layout) = Layout::from_size_align(old_bytes.max(1), 8) else {
                    os::os_exit(12);
                };
                // SAFETY: grows existing 8-byte aligned packed array backing.
                unsafe { realloc_mem(arr.ptr, old_layout, new_bytes) }
            };
            if new_ptr.is_null() {
                os::os_exit(12);
            }
            arr.ptr = new_ptr;
            arr.cap = new_cap;
        }
        let idx = arr.len;
        arr.len += 1;
        // SAFETY: `idx < arr.len <= arr.cap`.
        unsafe { packed_write_tagged(arr, idx, val) };
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_append(rt: *mut NogcRuntime, target: u64, val: u64) -> u64 {
        if target == 0 || (target & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `target` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(target as *const NogcHeader);
            if (hdr.flags & lang_abi::heap::FLAG_SLICE_VIEW) != 0 {
                if !rt.is_null() {
                    const MSG: &[u8] = b"cannot resize a fixed split slice view";
                    (*rt).unwinding = lang_abi::ctl::UNWIND_PANIC;
                    (*rt).panic_ptr = MSG.as_ptr();
                    (*rt).panic_len = MSG.len();
                }
                return TAG_UNIT;
            }
            match hdr.kind {
                KIND_ARRAY => {
                    if (hdr.flags & FLAG_ARENA) != 0 {
                        if !arena_vec_push_u64(target as *mut u8, val) && !rt.is_null() {
                            (*rt).unwinding = UNWIND_OOM;
                        }
                    } else {
                        let arr = &mut *(target as *mut NogcRawVec<u64>);
                        raw_vec_push(arr, val);
                    }
                }
                KIND_PACKED_ARRAY => {
                    if (hdr.flags & FLAG_ARENA) != 0 {
                        if !arena_packed_push_tagged(target as *mut u8, val) && !rt.is_null() {
                            (*rt).unwinding = UNWIND_OOM;
                        }
                    } else {
                        let arr = &mut *(target as *mut NogcRawVec<u8>);
                        heap_packed_push_tagged(arr, val);
                    }
                }
                _ => {}
            }
        }
        TAG_UNIT
    }

    unsafe fn raw_vec_push<T: Copy>(arr: &mut NogcRawVec<T>, val: T) {
        if arr.len >= arr.cap {
            let new_cap = if arr.cap == 0 {
                4
            } else {
                arr.cap.saturating_mul(2)
            };
            let Some(new_bytes) = new_cap.checked_mul(core::mem::size_of::<T>()) else {
                os::os_exit(12);
            };
            let old_bytes = arr.cap.saturating_mul(core::mem::size_of::<T>());
            let Ok(old_layout) =
                Layout::from_size_align(old_bytes.max(1), core::mem::align_of::<T>())
            else {
                os::os_exit(12);
            };
            let new_ptr = if arr.cap == 0 {
                let Ok(new_layout) = Layout::from_size_align(new_bytes, core::mem::align_of::<T>())
                else {
                    os::os_exit(12);
                };
                // SAFETY: allocates backing buffer for `NogcRawVec`.
                unsafe { alloc(new_layout).cast::<T>() }
            } else {
                // SAFETY: grows existing backing buffer for `NogcRawVec`.
                unsafe { realloc_mem(arr.ptr.cast::<u8>(), old_layout, new_bytes).cast::<T>() }
            };
            if new_ptr.is_null() {
                os::os_exit(12);
            }
            arr.ptr = new_ptr;
            arr.cap = new_cap;
        }
        // SAFETY: `arr.len < arr.cap`.
        unsafe {
            arr.ptr.add(arr.len).write(val);
        }
        arr.len += 1;
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_f64_array_push(
        rt: *mut NogcRuntime,
        target: u64,
        val: f64,
    ) -> u64 {
        if target == 0 || (target & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `target` is a live `NogcRawVec<f64>`.
        unsafe {
            let hdr = &*(target as *const NogcHeader);
            if hdr.kind != KIND_FLOAT_ARRAY {
                return TAG_UNIT;
            }
            if (hdr.flags & FLAG_ARENA) != 0 {
                if !arena_vec_push_f64(target as *mut u8, val) && !rt.is_null() {
                    (*rt).unwinding = UNWIND_OOM;
                }
            } else {
                let arr = &mut *(target as *mut NogcRawVec<f64>);
                raw_vec_push(arr, val);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_raw64_array_push(
        rt: *mut NogcRuntime,
        target: u64,
        val: u64,
    ) -> u64 {
        if target == 0 || (target & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `target` is a live `NogcRawVec<u64>`.
        unsafe {
            let hdr = &*(target as *const NogcHeader);
            if hdr.kind != KIND_PACKED_ARRAY {
                return TAG_UNIT;
            }
            if (hdr.flags & FLAG_ARENA) != 0 {
                if !arena_vec_push_u64(target as *mut u8, val) && !rt.is_null() {
                    (*rt).unwinding = UNWIND_OOM;
                }
            } else {
                let arr = &mut *(target as *mut NogcRawVec<u64>);
                raw_vec_push(arr, val);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_raw64_array_get(rt: *mut NogcRuntime, arr: u64, key: u64) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
            return 0;
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
            return 0;
        }
        // SAFETY: `arr` is a live `NogcRawVec<u64>`.
        unsafe {
            let vec = &*(arr as *const NogcRawVec<u64>);
            let i = idx as usize;
            if i >= vec.len {
                let msg = b"index out of bounds";
                lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                return 0;
            }
            vec.ptr.add(i).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_raw64_array_set(
        rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        }
        // SAFETY: `arr` is a live `NogcRawVec<u64>`.
        unsafe {
            let vec = &*(arr as *const NogcRawVec<u64>);
            let i = idx as usize;
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
            }
            vec.ptr.add(i).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_raw64_array_get_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return 0;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return 0;
        }
        // SAFETY: `arr` is a live `NogcRawVec<u64>` and `idx` is statically proved in bounds.
        unsafe {
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*const u64>()
                .read();
            ptr.add(idx as usize).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_raw64_array_set_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `NogcRawVec<u64>` and `idx` is statically proved in bounds.
        unsafe {
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*mut u64>()
                .read();
            ptr.add(idx as usize).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_unbox_u64(_rt: *mut NogcRuntime, val: u64) -> u64 {
        untag_small_int(val).map_or(0, |n| n as u64)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_unbox_i64(_rt: *mut NogcRuntime, val: u64) -> i64 {
        untag_small_int(val).unwrap_or(0)
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_get(rt: *mut NogcRuntime, arr: u64, key: u64) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        }
        // SAFETY: `arr` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            let i = idx as usize;
            if hdr.kind == KIND_PACKED_ARRAY {
                let vec = &*(arr as *const NogcRawVec<u8>);
                if i >= vec.len {
                    let msg = b"index out of bounds";
                    return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                }
                return packed_read_tagged(vec, i);
            }
            let vec = &*(arr as *const NogcRawVec<u64>);
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
            }
            vec.ptr.add(i).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_set(
        rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        }
        // SAFETY: `arr` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            let i = idx as usize;
            if hdr.kind == KIND_PACKED_ARRAY {
                let vec = &*(arr as *const NogcRawVec<u8>);
                if i >= vec.len {
                    let msg = b"index out of bounds";
                    return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                }
                packed_write_tagged(vec, i, val);
                return TAG_UNIT;
            }
            let vec = &*(arr as *const NogcRawVec<u64>);
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
            }
            vec.ptr.add(i).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_f64_array_get(rt: *mut NogcRuntime, arr: u64, key: u64) -> f64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
            return 0.0;
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
            return 0.0;
        }
        // SAFETY: `arr` is a live `NogcRawVec<f64>`.
        unsafe {
            let vec = &*(arr as *const NogcRawVec<f64>);
            let i = idx as usize;
            if i >= vec.len {
                let msg = b"index out of bounds";
                lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                return 0.0;
            }
            vec.ptr.add(i).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_f64_array_set(
        rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: f64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        };
        if arr == 0 || (arr & 7) != 0 || idx < 0 {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        }
        // SAFETY: `arr` is a live `NogcRawVec<f64>`.
        unsafe {
            let vec = &*(arr as *const NogcRawVec<f64>);
            let i = idx as usize;
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
            }
            vec.ptr.add(i).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_swap(
        rt: *mut NogcRuntime,
        arr: u64,
        i_val: u64,
        j_val: u64,
    ) -> u64 {
        let (Some(i), Some(j)) = (untag_small_int(i_val), untag_small_int(j_val)) else {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        };
        if arr == 0 || (arr & 7) != 0 || i < 0 || j < 0 {
            let msg = b"index out of bounds";
            return unsafe { lrt_nogc_panic(rt, msg.as_ptr(), msg.len()) };
        }
        let (i, j) = (i as usize, j as usize);
        // SAFETY: `arr` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u64>);
                    if i >= vec.len || j >= vec.len {
                        let msg = b"index out of bounds";
                        return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                    }
                    core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
                }
                KIND_PACKED_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u8>);
                    if i >= vec.len || j >= vec.len {
                        let msg = b"index out of bounds";
                        return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                    }
                    match hdr.aux {
                        PACKED_U8 | PACKED_I8 => {
                            core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
                        }
                        PACKED_U16 | PACKED_I16 => {
                            core::slice::from_raw_parts_mut(vec.ptr.cast::<u16>(), vec.len)
                                .swap(i, j);
                        }
                        PACKED_U32 | PACKED_I32 | PACKED_F32 => {
                            core::slice::from_raw_parts_mut(vec.ptr.cast::<u32>(), vec.len)
                                .swap(i, j);
                        }
                        _ => {
                            core::slice::from_raw_parts_mut(vec.ptr.cast::<u64>(), vec.len)
                                .swap(i, j);
                        }
                    }
                }
                KIND_FLOAT_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<f64>);
                    if i >= vec.len || j >= vec.len {
                        let msg = b"index out of bounds";
                        return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                    }
                    core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
                }
                _ => {}
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_reverse(_rt: *mut NogcRuntime, arr: u64) -> u64 {
        if arr == 0 || (arr & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u64>);
                    if vec.len > 1 {
                        core::slice::from_raw_parts_mut(vec.ptr, vec.len).reverse();
                    }
                }
                KIND_PACKED_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u8>);
                    if vec.len > 1 {
                        match hdr.aux {
                            PACKED_U8 | PACKED_I8 => {
                                core::slice::from_raw_parts_mut(vec.ptr, vec.len).reverse();
                            }
                            PACKED_U16 | PACKED_I16 => {
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<u16>(), vec.len)
                                    .reverse();
                            }
                            PACKED_U32 | PACKED_I32 | PACKED_F32 => {
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<u32>(), vec.len)
                                    .reverse();
                            }
                            _ => {
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<u64>(), vec.len)
                                    .reverse();
                            }
                        }
                    }
                }
                KIND_FLOAT_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<f64>);
                    if vec.len > 1 {
                        core::slice::from_raw_parts_mut(vec.ptr, vec.len).reverse();
                    }
                }
                _ => {}
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_sort(_rt: *mut NogcRuntime, arr: u64) -> u64 {
        if arr == 0 || (arr & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `NogcRawVec`.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u64>);
                    if vec.len > 1 {
                        os::heapsort_by(
                            core::slice::from_raw_parts_mut(vec.ptr, vec.len),
                            |&a, &b| {
                                let ia = (a as i64) >> 1;
                                let ib = (b as i64) >> 1;
                                ia.cmp(&ib)
                            },
                        );
                    }
                }
                KIND_PACKED_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<u8>);
                    if vec.len > 1 {
                        match hdr.aux {
                            PACKED_U8 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr, vec.len),
                                Ord::cmp,
                            ),
                            PACKED_I8 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<i8>(), vec.len),
                                Ord::cmp,
                            ),
                            PACKED_U16 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<u16>(), vec.len),
                                Ord::cmp,
                            ),
                            PACKED_I16 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<i16>(), vec.len),
                                Ord::cmp,
                            ),
                            PACKED_U32 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<u32>(), vec.len),
                                Ord::cmp,
                            ),
                            PACKED_I32 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<i32>(), vec.len),
                                Ord::cmp,
                            ),
                            PACKED_F32 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<f32>(), vec.len),
                                f32::total_cmp,
                            ),
                            PACKED_I64 => os::heapsort_by(
                                core::slice::from_raw_parts_mut(vec.ptr.cast::<i64>(), vec.len),
                                Ord::cmp,
                            ),
                            _ => {
                                let _ = PACKED_U64;
                                os::heapsort_by(
                                    core::slice::from_raw_parts_mut(vec.ptr.cast::<u64>(), vec.len),
                                    Ord::cmp,
                                );
                            }
                        }
                    }
                }
                KIND_FLOAT_ARRAY => {
                    let vec = &*(arr as *const NogcRawVec<f64>);
                    if vec.len > 1 {
                        os::heapsort_by(
                            core::slice::from_raw_parts_mut(vec.ptr, vec.len),
                            f64::total_cmp,
                        );
                    }
                }
                _ => {}
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_record_get(_rt: *mut NogcRuntime, target: u64, idx: u64) -> u64 {
        if target == 0 || (target & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `target` is a live `NogcSeqHeader` (`KIND_RECORD`).
        unsafe {
            let rec = &*(target as *const NogcSeqHeader);
            let i = idx as usize;
            if i >= rec.len {
                return TAG_UNIT;
            }
            (target as *const u8)
                .add(lang_abi::layout::REC_FIELDS_OFF)
                .cast::<u64>()
                .add(i)
                .read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_record_set(
        _rt: *mut NogcRuntime,
        target: u64,
        idx: u64,
        val: u64,
    ) -> u64 {
        if target == 0 || (target & 7) != 0 {
            return TAG_UNIT;
        }
        // SAFETY: `target` is a live `NogcSeqHeader` (`KIND_RECORD`).
        unsafe {
            let rec = &*(target as *const NogcSeqHeader);
            let i = idx as usize;
            if i < rec.len {
                (target as *mut u8)
                    .add(lang_abi::layout::REC_FIELDS_OFF)
                    .cast::<u64>()
                    .add(i)
                    .write(val);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_record_get_f64(
        _rt: *mut NogcRuntime,
        target: u64,
        idx: u64,
    ) -> f64 {
        f64::from_bits(unsafe { lrt_record_get(_rt, target, idx) })
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_record_set_f64(
        _rt: *mut NogcRuntime,
        target: u64,
        idx: u64,
        val: f64,
    ) -> u64 {
        unsafe { lrt_record_set(_rt, target, idx, val.to_bits()) }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_load(rt: *mut NogcRuntime, obj: u64, key: u64) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        if obj == 0 || (obj & 7) != 0 || idx < 0 {
            return TAG_UNIT;
        }
        let i = idx as usize;
        // SAFETY: `obj` is a valid non-GC heap object.
        unsafe {
            let hdr = &*(obj as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY | KIND_PACKED_ARRAY => lrt_array_get(rt, obj, key),
                KIND_TAG1 if i == 0 => (*(obj as *const NogcTag1)).payload,
                KIND_TAG2 if i == 0 => (*(obj as *const NogcTag2)).a,
                KIND_TAG2 if i == 1 => (*(obj as *const NogcTag2)).b,
                KIND_TUPLE | KIND_TAG_N | KIND_RECORD => {
                    let seq = &*(obj as *const NogcSeqHeader);
                    if i >= seq.len {
                        return TAG_UNIT;
                    }
                    (obj as *const u8)
                        .add(lang_abi::layout::SEQ_ITEMS_OFF)
                        .cast::<u64>()
                        .add(i)
                        .read()
                }
                KIND_STATIC_BYTES => {
                    let sb = &*(obj as *const NogcStaticBytes);
                    if i >= sb.len {
                        let msg = b"index out of bounds";
                        return lrt_nogc_panic(rt, msg.as_ptr(), msg.len());
                    }
                    tag_small_int(i64::from(*sb.ptr.add(i)))
                }
                _ => TAG_UNIT,
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_store(rt: *mut NogcRuntime, obj: u64, key: u64, val: u64) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        if obj == 0 || (obj & 7) != 0 || idx < 0 {
            return TAG_UNIT;
        }
        let i = idx as usize;
        // SAFETY: `obj` is a valid non-GC heap object.
        unsafe {
            let hdr = &*(obj as *const NogcHeader);
            match hdr.kind {
                KIND_ARRAY | KIND_PACKED_ARRAY => lrt_array_set(rt, obj, key, val),
                KIND_TAG1 if i == 0 => {
                    (*(obj as *mut NogcTag1)).payload = val;
                    TAG_UNIT
                }
                KIND_TAG2 if i == 0 => {
                    (*(obj as *mut NogcTag2)).a = val;
                    TAG_UNIT
                }
                KIND_TAG2 if i == 1 => {
                    (*(obj as *mut NogcTag2)).b = val;
                    TAG_UNIT
                }
                KIND_TUPLE | KIND_TAG_N | KIND_RECORD => {
                    let seq = &*(obj as *const NogcSeqHeader);
                    if i < seq.len {
                        (obj as *mut u8)
                            .add(lang_abi::layout::SEQ_ITEMS_OFF)
                            .cast::<u64>()
                            .add(i)
                            .write(val);
                    }
                    TAG_UNIT
                }
                _ => TAG_UNIT,
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_is_tag_id(_rt: *mut NogcRuntime, obj: u64, expected: u64) -> u64 {
        if (obj & IMM_TAG_MASK) == UNIT_TAG_BITS {
            return if (obj >> 3) == expected {
                TAG_TRUE
            } else {
                TAG_FALSE
            };
        }
        if obj == 0 || (obj & 7) != 0 {
            return TAG_FALSE;
        }
        // SAFETY: `obj` is a valid non-GC heap object.
        unsafe {
            let hdr = &*(obj as *const NogcHeader);
            if matches!(hdr.kind, KIND_TAG1 | KIND_TAG2 | KIND_TAG_N)
                && u64::from(hdr.aux) == expected
            {
                TAG_TRUE
            } else {
                TAG_FALSE
            }
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_get_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `NogcRawVec` and `idx` is statically proved in bounds.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            if hdr.kind == KIND_PACKED_ARRAY {
                let vec = &*(arr as *const NogcRawVec<u8>);
                return packed_read_tagged(vec, idx as usize);
            }
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*const u64>()
                .read();
            ptr.add(idx as usize).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_array_set_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: u64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `NogcRawVec` and `idx` is statically proved in bounds.
        unsafe {
            let hdr = &*(arr as *const NogcHeader);
            if hdr.kind == KIND_PACKED_ARRAY {
                let vec = &*(arr as *const NogcRawVec<u8>);
                packed_write_tagged(vec, idx as usize, val);
                return TAG_UNIT;
            }
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*mut u64>()
                .read();
            ptr.add(idx as usize).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_f64_array_get_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
    ) -> f64 {
        let Some(idx) = untag_small_int(key) else {
            return 0.0;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return 0.0;
        }
        // SAFETY: `arr` is a live `GcRawVec<f64>` and `idx` is statically proved in bounds.
        unsafe {
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*const f64>()
                .read();
            ptr.add(idx as usize).read()
        }
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_f64_array_set_proved(
        _rt: *mut NogcRuntime,
        arr: u64,
        key: u64,
        val: f64,
    ) -> u64 {
        let Some(idx) = untag_small_int(key) else {
            return TAG_UNIT;
        };
        let base = arr as *const u8;
        if base.is_null() || idx < 0 {
            return TAG_UNIT;
        }
        // SAFETY: `arr` is a live `GcRawVec<f64>` and `idx` is statically proved in bounds.
        unsafe {
            let ptr = base
                .add(lang_abi::layout::ARR_PTR_OFF)
                .cast::<*mut f64>()
                .read();
            ptr.add(idx as usize).write(val);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_alloc(
        _rt: *mut NogcRuntime,
        count: u64,
        init: u64,
        elem_size: u64,
        elem_kind: u64,
    ) -> u64 {
        sys_buf_alloc(count, init, elem_size, elem_kind)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_free(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_buf_free(handle)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_len(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_buf_len(handle)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_get(_rt: *mut NogcRuntime, handle: u64, idx: u64) -> u64 {
        sys_buf_get(handle, idx)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_set(
        _rt: *mut NogcRuntime,
        handle: u64,
        idx: u64,
        val: u64,
    ) -> u64 {
        sys_buf_set(handle, idx, val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_alloc_f64(_rt: *mut NogcRuntime, count: u64, init: f64) -> u64 {
        sys_buf_alloc_f64(count, init)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_get_f64(_rt: *mut NogcRuntime, handle: u64, idx: u64) -> f64 {
        sys_buf_get_f64(handle, idx)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_set_f64(
        _rt: *mut NogcRuntime,
        handle: u64,
        idx: u64,
        val: f64,
    ) -> u64 {
        sys_buf_set_f64(handle, idx, val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_get_word(
        _rt: *mut NogcRuntime,
        handle: u64,
        idx: u64,
        word_idx: u64,
    ) -> u64 {
        sys_buf_get_word(handle, idx, word_idx)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_get_word_f64(
        _rt: *mut NogcRuntime,
        handle: u64,
        idx: u64,
        word_idx: u64,
    ) -> f64 {
        sys_buf_get_word_f64(handle, idx, word_idx)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_set_word(
        _rt: *mut NogcRuntime,
        handle: u64,
        idx: u64,
        word_idx: u64,
        val: u64,
    ) -> u64 {
        sys_buf_set_word(handle, idx, word_idx, val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_fill(_rt: *mut NogcRuntime, handle: u64, val: u64) -> u64 {
        sys_buf_fill(handle, val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_fill_f64(_rt: *mut NogcRuntime, handle: u64, val: f64) -> u64 {
        sys_buf_fill_f64(handle, val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_copy_from(
        _rt: *mut NogcRuntime,
        dst: u64,
        dst_off: u64,
        src: u64,
        src_off: u64,
        count: u64,
    ) -> u64 {
        sys_buf_copy_from(dst, dst_off, src, src_off, count)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_copy_within(
        _rt: *mut NogcRuntime,
        handle: u64,
        src_off: u64,
        dst_off: u64,
        count: u64,
    ) -> u64 {
        sys_buf_copy_within(handle, src_off, dst_off, count)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_equal(_rt: *mut NogcRuntime, a: u64, b: u64) -> u64 {
        sys_buf_equal(a, b)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_resize(
        _rt: *mut NogcRuntime,
        handle: u64,
        new_len: u64,
        fill: u64,
    ) -> u64 {
        sys_buf_resize(handle, new_len, fill)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_resize_f64(
        _rt: *mut NogcRuntime,
        handle: u64,
        new_len: u64,
        fill: f64,
    ) -> u64 {
        sys_buf_resize_f64(handle, new_len, fill)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_arena_new(_rt: *mut NogcRuntime, cap: u64) -> u64 {
        sys_arena_new(cap)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_arena_used(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_arena_used(handle)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_arena_cap(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_arena_cap(handle)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_arena_free(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_arena_free(handle)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_write_buf(
        _rt: *mut NogcRuntime,
        fd: u64,
        handle: u64,
        off: u64,
        count: u64,
    ) -> u64 {
        sys_write_buf(fd, handle, off, count)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_read_buf(
        _rt: *mut NogcRuntime,
        fd: u64,
        handle: u64,
        off: u64,
        count: u64,
    ) -> u64 {
        sys_read_buf(fd, handle, off, count)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_fd_open(
        _rt: *mut NogcRuntime,
        path_handle: u64,
        flags: u64,
        mode: u64,
    ) -> u64 {
        sys_fd_open(path_handle, flags, mode)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_fd_close(_rt: *mut NogcRuntime, fd: u64) -> u64 {
        sys_fd_close(fd)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_fd_poll(
        _rt: *mut NogcRuntime,
        fd: u64,
        events: u64,
        timeout_ms: u64,
    ) -> u64 {
        sys_fd_poll(fd, events, timeout_ms)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_fd_ioctl(
        _rt: *mut NogcRuntime,
        fd: u64,
        request: u64,
        arg: u64,
    ) -> u64 {
        sys_fd_ioctl(fd, request, arg)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_clz_u32(_rt: *mut NogcRuntime, val: u64) -> u64 {
        sys_clz_u32(val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_ctz_u32(_rt: *mut NogcRuntime, val: u64) -> u64 {
        sys_ctz_u32(val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_popcount_u32(_rt: *mut NogcRuntime, val: u64) -> u64 {
        sys_popcount_u32(val)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_exit(_rt: *mut NogcRuntime, code: u64) -> u64 {
        sys_exit(code)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_time_now_ms(_rt: *mut NogcRuntime) -> u64 {
        let elapsed = os::monotonic_now_ns() / 1_000_000u128;
        let clamped = elapsed.min(4_611_686_018_427_387_903u128) as i64;
        tag_small_int(clamped)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_time_now_ns(_rt: *mut NogcRuntime) -> u64 {
        let elapsed = os::monotonic_now_ns();
        let clamped = elapsed.min(4_611_686_018_427_387_903u128) as i64;
        tag_small_int(clamped)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_time_sleep_ms(_rt: *mut NogcRuntime, ms_val: u64) -> u64 {
        if let Some(ms) = untag_small_int(ms_val)
            && ms > 0
        {
            os::sleep_ms(ms as u64);
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_f64_rem_raw(_rt: *mut NogcRuntime, a: f64, b: f64) -> f64 {
        a % b
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_f32_rem_raw(_rt: *mut NogcRuntime, a: f32, b: f32) -> f32 {
        a % b
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_to_f32_raw(_rt: *mut NogcRuntime, val: u64) -> f32 {
        untag_small_int(val).unwrap_or(0) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_to_f32(_rt: *mut NogcRuntime, val: u64) -> u64 {
        tag_f32((untag_small_int(val).unwrap_or(0) as f32).to_bits())
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_round_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_round(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_pow_raw(_rt: *mut NogcRuntime, a: f64, b: f64) -> f64 {
        os::math_pow(a, b)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_exp_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_exp(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_ln_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_ln(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_sin_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_sin(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_cos_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_cos(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_tan_raw(_rt: *mut NogcRuntime, a: f64) -> f64 {
        os::math_tan(a)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_atan2_raw(_rt: *mut NogcRuntime, y: f64, x: f64) -> f64 {
        os::math_atan2(y, x)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_round_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_round(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_pow_f32_raw(_rt: *mut NogcRuntime, a: f32, b: f32) -> f32 {
        os::math_pow(f64::from(a), f64::from(b)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_exp_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_exp(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_ln_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_ln(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_sin_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_sin(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_cos_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_cos(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_tan_f32_raw(_rt: *mut NogcRuntime, a: f32) -> f32 {
        os::math_tan(f64::from(a)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_atan2_f32_raw(_rt: *mut NogcRuntime, y: f32, x: f32) -> f32 {
        os::math_atan2(f64::from(y), f64::from(x)) as f32
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_ffi_same_handle(_rt: *mut NogcRuntime, a: u64, b: u64) -> u64 {
        sys_ffi_same_handle(a, b)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_handle_alloc(_rt: *mut c_void, ptr: *mut c_void, type_tag: u32) -> u64 {
        sys_handle_alloc(ptr, type_tag)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_handle_get(
        _rt: *const c_void,
        packed: u64,
        expected_tag: u32,
    ) -> *mut c_void {
        sys_handle_get(packed, expected_tag)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_handle_take(
        _rt: *mut c_void,
        packed: u64,
        expected_tag: u32,
    ) -> *mut c_void {
        sys_handle_take(packed, expected_tag)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_arena_box_f64(rt: *mut NogcRuntime, val: f64) -> u64 {
        // SAFETY: `rt` is a valid live `NogcRuntime`.
        let arena = unsafe { (*rt).active_arena };
        // SAFETY: `arena` is null or a live `SysArenaHeader`.
        let out = unsafe { arena_box_f64(arena, val) };
        if out == 0 && !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe { (*rt).unwinding = UNWIND_OOM };
            return TAG_UNIT;
        }
        out
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_f64_unbox(rt: *mut NogcRuntime, val: u64) -> f64 {
        if val != 0 && (val & 7) == 0 {
            // SAFETY: `val` is a non-null aligned heap/stack/arena pointer with `NogcHeader`.
            unsafe {
                let hdr = &*(val as *const NogcHeader);
                if hdr.kind == KIND_F64 {
                    let bits = (val as *const u8)
                        .add(lang_abi::layout::F64_BITS_OFF)
                        .cast::<u64>()
                        .read();
                    return f64::from_bits(bits);
                }
            }
        }
        if !rt.is_null() {
            // SAFETY: `rt` is a live `NogcRuntime`.
            unsafe {
                (*rt).unwinding = 1;
            }
        }
        0.0
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_panic(rt: *mut NogcRuntime, msg: u64) -> u64 {
        if !rt.is_null() {
            // SAFETY: `rt` is a live `NogcRuntime`.
            unsafe {
                (*rt).unwinding = 1;
            }
        }
        let mut hex = [0u8; 16];
        let digits = os::fmt_hex_u64(msg, &mut hex);
        os::write_stderr_all(b"panic (0x");
        os::write_stderr_all(digits);
        os::write_stderr_all(b")\n");
        TAG_UNIT
    }
}

/// Deep-copies a flat `FLAG_NON_GC` stack composite graph into a caller-allocated `sret` buffer.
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
    reason = "copies flat FLAG_NON_GC composite graph into caller stack sret buffer"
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
    // SAFETY: aligned non-null pointer has valid `NogcHeader`.
    let hdr = unsafe { &*(val as *const NogcHeader) };
    if (hdr.flags & FLAG_NON_GC) == 0 {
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
            core::mem::size_of::<NogcTag1>(),
            lang_abi::layout::TAG_PAYLOAD_OFF,
            1usize,
        ),
        KIND_TAG2 => (
            core::mem::size_of::<NogcTag2>(),
            lang_abi::layout::TAG2_A_OFF,
            2usize,
        ),
        KIND_F64 => (24usize, 0usize, 0usize),
        KIND_RECORD | KIND_TUPLE | KIND_TAG_N => {
            // SAFETY: `NogcSeqHeader` layout matches `KIND_RECORD`/`KIND_TUPLE`/`KIND_TAG_N`.
            let len = unsafe { (*(val as *const NogcSeqHeader)).len };
            (
                core::mem::size_of::<NogcSeqHeader>() + len * 8,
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
    // SAFETY: `dst_node` begins with `NogcHeader`.
    unsafe {
        (*dst_node.cast::<NogcHeader>()).flags = FLAG_NON_GC | (hdr.flags & FLAG_HAS_NESTED_PTRS);
        (*dst_node.cast::<NogcHeader>()).next = core::ptr::null_mut();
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

/// Allocates a boxed `KIND_F64` object inside the active bump arena.
///
/// # Safety
/// `active_arena` must be a live `SysArenaHeader` pointer.
#[allow(unsafe_code, reason = "allocates boxed KIND_F64 in bump arena")]
pub unsafe fn arena_box_f64(active_arena: usize, val: f64) -> u64 {
    let arena = active_arena as *mut SysArenaHeader;
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` is a live `SysArenaHeader`.
    unsafe {
        let raw = arena_alloc_aligned(arena, 24, 8);
        if raw.is_null() {
            return 0;
        }
        raw.cast::<NogcHeader>().write(NogcHeader {
            next: arena.cast::<u8>(),
            kind: KIND_F64,
            flags: FLAG_NON_GC | FLAG_ARENA,
            age: 0,
            _pad: 0,
            aux: 0,
        });
        raw.add(lang_abi::layout::F64_BITS_OFF)
            .cast::<u64>()
            .write(val.to_bits());
        raw as u64
    }
}

#[derive(Clone, Copy)]
struct HandleEntry {
    ptr: usize,
    generation: u32,
    type_tag: u32,
    occupied: bool,
}

#[allow(
    unsafe_code,
    reason = "no_std spinlock-guarded global FFI handle table"
)]
mod handle_store {
    use core::alloc::Layout;
    use core::sync::atomic::{AtomicBool, Ordering};

    use super::{HandleEntry, alloc, realloc_mem};

    struct HandleTable {
        ptr: *mut HandleEntry,
        len: usize,
        cap: usize,
    }

    static LOCK: AtomicBool = AtomicBool::new(false);
    static mut TABLE: HandleTable = HandleTable {
        ptr: core::ptr::null_mut(),
        len: 0,
        cap: 0,
    };

    pub(super) fn with_table<R>(f: impl FnOnce(&mut [HandleEntry], &mut HandleTableRaw) -> R) -> R {
        while LOCK
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        // SAFETY: guarded by `LOCK`.
        let res = unsafe {
            let tbl_ptr = &raw mut TABLE;
            let tbl = &mut *tbl_ptr;
            let mut raw = HandleTableRaw { tbl: tbl_ptr };
            let slice = if tbl.len == 0 {
                &mut [][..]
            } else {
                core::slice::from_raw_parts_mut(tbl.ptr, tbl.len)
            };
            f(slice, &mut raw)
        };
        LOCK.store(false, Ordering::Release);
        res
    }

    pub(super) struct HandleTableRaw {
        tbl: *mut HandleTable,
    }

    impl HandleTableRaw {
        pub(super) fn push(&mut self, entry: HandleEntry) -> Option<u32> {
            // SAFETY: caller holds `LOCK`.
            unsafe {
                let tbl = &mut *self.tbl;
                if tbl.len >= tbl.cap {
                    let new_cap = if tbl.cap == 0 {
                        16
                    } else {
                        tbl.cap.checked_mul(2)?
                    };
                    let new_bytes = new_cap.checked_mul(core::mem::size_of::<HandleEntry>())?;
                    let align = core::mem::align_of::<HandleEntry>();
                    let new_ptr = if tbl.cap == 0 {
                        let lay = Layout::from_size_align(new_bytes, align).ok()?;
                        alloc(lay).cast::<HandleEntry>()
                    } else {
                        let old_bytes = tbl.cap.checked_mul(core::mem::size_of::<HandleEntry>())?;
                        let old_lay = Layout::from_size_align(old_bytes, align).ok()?;
                        realloc_mem(tbl.ptr.cast::<u8>(), old_lay, new_bytes).cast::<HandleEntry>()
                    };
                    if new_ptr.is_null() {
                        return None;
                    }
                    tbl.ptr = new_ptr;
                    tbl.cap = new_cap;
                }
                let slot = u32::try_from(tbl.len).ok()?;
                tbl.ptr.add(tbl.len).write(entry);
                tbl.len += 1;
                Some(slot)
            }
        }
    }
}

/// Registers an opaque host pointer in the generation-checked handle table.
/// Returns `((generation as u64) << 32) | (slot as u64)`, or `0` on null/failure.
pub fn sys_handle_alloc(ptr: *mut c_void, type_tag: u32) -> u64 {
    if ptr.is_null() {
        return 0;
    }
    let addr = ptr as usize;
    handle_store::with_table(|slice, raw| {
        for (i, entry) in slice.iter_mut().enumerate() {
            if !entry.occupied {
                let mut next_gen = entry.generation.wrapping_add(1);
                if next_gen == 0 {
                    next_gen = 1;
                }
                entry.ptr = addr;
                entry.generation = next_gen;
                entry.type_tag = type_tag;
                entry.occupied = true;
                let Ok(slot) = u32::try_from(i) else {
                    return 0;
                };
                return (u64::from(next_gen) << 32) | u64::from(slot);
            }
        }
        let Some(slot) = raw.push(HandleEntry {
            ptr: addr,
            generation: 1,
            type_tag,
            occupied: true,
        }) else {
            return 0;
        };
        (1u64 << 32) | u64::from(slot)
    })
}

/// Validates `(slot, generation, expected_tag)` and returns the live host pointer (or null).
pub fn sys_handle_get(packed: u64, expected_tag: u32) -> *mut c_void {
    let slot = (packed & 0xFFFF_FFFF) as usize;
    let generation = (packed >> 32) as u32;
    if generation == 0 {
        return core::ptr::null_mut();
    }
    handle_store::with_table(|slice, _| {
        let Some(entry) = slice.get(slot) else {
            return core::ptr::null_mut();
        };
        if !entry.occupied
            || entry.generation != generation
            || (expected_tag != 0 && entry.type_tag != expected_tag)
        {
            return core::ptr::null_mut();
        }
        entry.ptr as *mut c_void
    })
}

/// Validates and removes `(slot, generation, expected_tag)` from the handle table (preventing double-free).
pub fn sys_handle_take(packed: u64, expected_tag: u32) -> *mut c_void {
    let slot = (packed & 0xFFFF_FFFF) as usize;
    let generation = (packed >> 32) as u32;
    if generation == 0 {
        return core::ptr::null_mut();
    }
    handle_store::with_table(|slice, _| {
        let Some(entry) = slice.get_mut(slot) else {
            return core::ptr::null_mut();
        };
        if !entry.occupied
            || entry.generation != generation
            || (expected_tag != 0 && entry.type_tag != expected_tag)
        {
            return core::ptr::null_mut();
        }
        let addr = entry.ptr;
        entry.ptr = 0;
        entry.occupied = false;
        addr as *mut c_void
    })
}

/// Compares two `Ffi::Handle` values by identity or `(slot, gen)` record fields.
#[allow(
    unsafe_code,
    reason = "inspects two-field KIND_RECORD layout shared between GC and nogc runtimes"
)]
pub fn sys_ffi_same_handle(a: u64, b: u64) -> u64 {
    if a == b {
        return TAG_TRUE;
    }
    if a == 0 || b == 0 || (a & 7) != 0 || (b & 7) != 0 {
        return TAG_FALSE;
    }
    // SAFETY: non-zero 8-byte aligned ABI words point to live objects with `NogcHeader` prefix.
    unsafe {
        let sa = &*(a as *const NogcSeqHeader);
        let sb = &*(b as *const NogcSeqHeader);
        if sa.header.kind != KIND_RECORD || sb.header.kind != KIND_RECORD {
            return TAG_FALSE;
        }
        if sa.len != 2 || sb.len != 2 {
            return TAG_FALSE;
        }
        let fa = (a as *const u8)
            .add(core::mem::size_of::<NogcSeqHeader>())
            .cast::<u64>();
        let fb = (b as *const u8)
            .add(core::mem::size_of::<NogcSeqHeader>())
            .cast::<u64>();
        if *fa == *fb && *fa.add(1) == *fb.add(1) {
            TAG_TRUE
        } else {
            TAG_FALSE
        }
    }
}
