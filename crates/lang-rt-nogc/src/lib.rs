//! Minimal zero-GC system runtime for Ril (`runtime = "nogc"`).
//!
//! Contains ZERO garbage collector, ZERO `num-bigint`, and ZERO `corosensei` dependencies.
//! Pure core functions operate on raw tagged 64-bit ABI words (`u64`) and are shared with
//! `lang-rt` (for JIT & GC-mode execution of `std/sys`), while the `c-abi` feature exports
//! standalone `#[unsafe(no_mangle)]` symbols for `runtime/lang-rt-nogc-static` (`liblrt_nogc.a`).

use std::{
    alloc::{Layout, alloc, dealloc},
    io::{Read as _, Write as _},
};

use lang_abi::value::{SMALL_INT_MAX, SMALL_INT_MIN, SMALL_INT_TAG, TAG_UNIT};

/// Minimal stack-allocated runtime state for `runtime = "nogc"` executables (32 bytes, 0 heap allocs).
#[repr(C)]
#[derive(Default)]
pub struct NogcRuntime {
    pub unwinding: u8,
    pub _pad: [u8; 3],
    pub cleanup_depth: u32,
    pub exit_code: i32,
    pub _reserved: u32,
    pub panic_ptr: *const u8,
    pub panic_len: usize,
}

#[repr(C)]
struct SysBufHeader {
    ptr: *mut i64,
    len: usize,
}

#[repr(C)]
struct SysArenaHeader {
    ptr: *mut u8,
    cap: usize,
    pos: usize,
}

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
        return std::ptr::null_mut();
    };
    if shifted <= 0 {
        return std::ptr::null_mut();
    }
    ((shifted as usize) << 3) as *mut T
}

#[allow(
    unsafe_code,
    reason = "manual non-GC heap buffer allocation via std::alloc::alloc"
)]
pub fn sys_buf_alloc(count_val: u64, init: u64) -> u64 {
    let Some(count) = untag_small_int(count_val) else {
        return tag_small_int(0);
    };
    if count <= 0 {
        return tag_small_int(0);
    }
    let len = count as usize;
    let Ok(data_layout) = Layout::array::<i64>(len) else {
        return tag_small_int(0);
    };
    let hdr_layout = Layout::new::<SysBufHeader>();
    // SAFETY: `len > 0` guarantees non-zero layout size.
    let data_ptr = unsafe { alloc(data_layout) }.cast::<i64>();
    if data_ptr.is_null() {
        return tag_small_int(0);
    }
    let raw_init = init as i64;
    // SAFETY: `data_ptr` points to `len` valid writable `i64` slots.
    unsafe {
        for i in 0..len {
            data_ptr.add(i).write(raw_init);
        }
    }
    // SAFETY: `SysBufHeader` has non-zero size and 8-byte alignment.
    let hdr_ptr = unsafe { alloc(hdr_layout) }.cast::<SysBufHeader>();
    if hdr_ptr.is_null() {
        // SAFETY: `data_ptr` was allocated with `data_layout`.
        unsafe { dealloc(data_ptr.cast::<u8>(), data_layout) };
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is newly allocated and aligned for `SysBufHeader`.
    unsafe {
        hdr_ptr.write(SysBufHeader { ptr: data_ptr, len });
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
        if let Ok(data_layout) = Layout::array::<i64>(hdr.len)
            && !hdr.ptr.is_null()
        {
            dealloc(hdr.ptr.cast::<u8>(), data_layout);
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
    reason = "reads element of live linear Sys::Buf within bounds"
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
        hdr.ptr.add(i).read() as u64
    }
}

#[allow(
    unsafe_code,
    reason = "writes element of live exclusively borrowed linear Sys::Buf within bounds"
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
            hdr.ptr.add(i).write(val as i64);
        }
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "manual non-GC bump arena allocation via std::alloc::alloc"
)]
pub fn sys_arena_new(cap_val: u64) -> u64 {
    let Some(cap) = untag_small_int(cap_val) else {
        return tag_small_int(0);
    };
    if cap <= 0 {
        return tag_small_int(0);
    }
    let cap = cap as usize;
    let Ok(data_layout) = Layout::from_size_align(cap, 8) else {
        return tag_small_int(0);
    };
    // SAFETY: `cap > 0` guarantees non-zero layout.
    let ptr = unsafe { alloc(data_layout) };
    if ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `SysArenaHeader` has non-zero size and 8-byte alignment.
    let hdr_ptr = unsafe { alloc(Layout::new::<SysArenaHeader>()) }.cast::<SysArenaHeader>();
    if hdr_ptr.is_null() {
        // SAFETY: `ptr` was allocated with `data_layout`.
        unsafe { dealloc(ptr, data_layout) };
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is newly allocated and aligned.
    unsafe {
        hdr_ptr.write(SysArenaHeader { ptr, cap, pos: 0 });
    }
    encode_handle(hdr_ptr)
}

#[allow(
    unsafe_code,
    reason = "resets bump cursor of exclusively borrowed Sys::Arena"
)]
pub fn sys_arena_reset(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if !hdr_ptr.is_null() {
        // SAFETY: `hdr_ptr` is a live exclusively borrowed `SysArenaHeader`.
        unsafe {
            (*hdr_ptr).pos = 0;
        }
    }
    TAG_UNIT
}

#[allow(unsafe_code, reason = "reads bump cursor of borrowed Sys::Arena")]
pub fn sys_arena_used(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if hdr_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is a live `SysArenaHeader`.
    let pos = unsafe { (*hdr_ptr).pos };
    tag_small_int(pos as i64)
}

#[allow(unsafe_code, reason = "reads capacity of borrowed Sys::Arena")]
pub fn sys_arena_cap(handle: u64) -> u64 {
    let hdr_ptr = decode_handle::<SysArenaHeader>(handle);
    if hdr_ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: `hdr_ptr` is a live `SysArenaHeader`.
    let cap = unsafe { (*hdr_ptr).cap };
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
        if let Ok(data_layout) = Layout::from_size_align(hdr.cap, 8)
            && !hdr.ptr.is_null()
        {
            dealloc(hdr.ptr, data_layout);
        }
        dealloc(hdr_ptr.cast::<u8>(), Layout::new::<SysArenaHeader>());
    }
    TAG_UNIT
}

#[allow(
    unsafe_code,
    reason = "reads bytes from live Sys::Buf<U8> into stack chunk for zero-GC fd write"
)]
pub fn sys_write_buf(fd_val: u64, handle: u64, off_val: u64, count_val: u64) -> u64 {
    let (Some(fd), Some(off), Some(count)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-22);
    };
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() || off < 0 || count < 0 {
        return tag_small_int(-22);
    }
    let off = off as usize;
    let count = count as usize;
    let mut stack_chunk = [0u8; 4096];
    let mut written_total = 0usize;
    // SAFETY: `hdr_ptr` is a live `SysBufHeader`; bounds are checked against `hdr.len`.
    let hdr = unsafe { &*hdr_ptr };
    if off.saturating_add(count) > hdr.len {
        return tag_small_int(-22);
    }
    while written_total < count {
        let n = (count - written_total).min(stack_chunk.len());
        let Some(chunk) = stack_chunk.get_mut(..n) else {
            break;
        };
        for (i, slot) in chunk.iter_mut().enumerate() {
            // SAFETY: `off + written_total + i < hdr.len`.
            let v = unsafe { hdr.ptr.add(off + written_total + i).read() } as u64;
            *slot = untag_small_int(v).unwrap_or(0) as u8;
        }
        let res = match fd {
            1 => std::io::stdout().write(chunk),
            2 => std::io::stderr().write(chunk),
            _ => return tag_small_int(-9),
        };
        match res {
            Ok(0) => break,
            Ok(w) => written_total += w,
            Err(e) => {
                let code = e.raw_os_error().unwrap_or(5);
                return tag_small_int(-i64::from(code));
            }
        }
    }
    tag_small_int(written_total as i64)
}

#[allow(
    unsafe_code,
    reason = "writes bytes read from stdin into live Sys::Buf<U8>"
)]
pub fn sys_read_buf(fd_val: u64, handle: u64, off_val: u64, count_val: u64) -> u64 {
    let (Some(fd), Some(off), Some(count)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-22);
    };
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() || off < 0 || count < 0 || fd != 0 {
        return tag_small_int(-9);
    }
    let off = off as usize;
    let count = count as usize;
    // SAFETY: `hdr_ptr` is a live `SysBufHeader`; bounds are checked below.
    let hdr = unsafe { &*hdr_ptr };
    if off.saturating_add(count) > hdr.len {
        return tag_small_int(-22);
    }
    let mut stack_chunk = [0u8; 4096];
    let to_read = count.min(stack_chunk.len());
    let Some(read_buf) = stack_chunk.get_mut(..to_read) else {
        return tag_small_int(0);
    };
    match std::io::stdin().read(read_buf) {
        Ok(n) => {
            if let Some(filled) = read_buf.get(..n) {
                for (i, &byte) in filled.iter().enumerate() {
                    let v = tag_small_int(i64::from(byte));
                    // SAFETY: `off + i < hdr.len`.
                    unsafe {
                        hdr.ptr.add(off + i).write(v as i64);
                    }
                }
            }
            tag_small_int(n as i64)
        }
        Err(e) => {
            let code = e.raw_os_error().unwrap_or(5);
            tag_small_int(-i64::from(code))
        }
    }
}

pub fn sys_write_byte(fd_val: u64, byte_val: u64) -> u64 {
    let (Some(fd), Some(b)) = (untag_small_int(fd_val), untag_small_int(byte_val)) else {
        return tag_small_int(-22);
    };
    let buf = [b as u8];
    let res = match fd {
        1 => std::io::stdout().write(&buf),
        2 => std::io::stderr().write(&buf),
        _ => return tag_small_int(-9),
    };
    match res {
        Ok(w) => tag_small_int(w as i64),
        Err(e) => {
            let code = e.raw_os_error().unwrap_or(5);
            tag_small_int(-i64::from(code))
        }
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
    std::process::exit(code);
}

#[cfg(feature = "c-abi")]
#[allow(
    unsafe_code,
    reason = "standalone C-ABI entrypoints exported by liblrt_nogc.a"
)]
pub mod c_abi {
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
            let bytes = unsafe { std::slice::from_raw_parts(ptr, len) };
            let _ = std::io::stderr().write_all(b"[RT_PANIC] ");
            let _ = std::io::stderr().write_all(bytes);
            let _ = std::io::stderr().write_all(b"\n");
        }
        if !rt.is_null() {
            // SAFETY: `rt` is valid for the duration of `main`.
            let r = unsafe { &mut *rt };
            if r.cleanup_depth > 0 {
                std::process::abort();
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
                (*rt).cleanup_depth = (*rt).cleanup_depth.saturating_add(1);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn lrt_cleanup_leave(rt: *mut NogcRuntime) -> u64 {
        if !rt.is_null() {
            // SAFETY: `rt` is valid.
            unsafe {
                (*rt).cleanup_depth = (*rt).cleanup_depth.saturating_sub(1);
            }
        }
        TAG_UNIT
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_buf_alloc(_rt: *mut NogcRuntime, count: u64, init: u64) -> u64 {
        sys_buf_alloc(count, init)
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
    pub extern "C" fn lrt_sys_arena_new(_rt: *mut NogcRuntime, cap: u64) -> u64 {
        sys_arena_new(cap)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_sys_arena_reset(_rt: *mut NogcRuntime, handle: u64) -> u64 {
        sys_arena_reset(handle)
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
    pub extern "C" fn lrt_sys_write_byte(_rt: *mut NogcRuntime, fd: u64, byte: u64) -> u64 {
        sys_write_byte(fd, byte)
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
    pub extern "C" fn lrt_f64_rem_raw(_rt: *mut NogcRuntime, a: f64, b: f64) -> f64 {
        a % b
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_pow(_rt: *mut NogcRuntime, a: f64, b: f64) -> f64 {
        a.powf(b)
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_exp(_rt: *mut NogcRuntime, a: f64) -> f64 {
        a.exp()
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_ln(_rt: *mut NogcRuntime, a: f64) -> f64 {
        a.ln()
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_sin(_rt: *mut NogcRuntime, a: f64) -> f64 {
        a.sin()
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_cos(_rt: *mut NogcRuntime, a: f64) -> f64 {
        a.cos()
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_tan(_rt: *mut NogcRuntime, a: f64) -> f64 {
        a.tan()
    }

    #[unsafe(no_mangle)]
    pub extern "C" fn lrt_math_atan2(_rt: *mut NogcRuntime, y: f64, x: f64) -> f64 {
        y.atan2(x)
    }
}
