mod arena;
mod collections;
mod str_ops;
mod sync;

pub use arena::*;
pub use collections::*;
pub use str_ops::*;
pub use sync::*;

use core::ffi::c_void;

use lang_abi::{
    ctl::UNWIND_NONE,
    heap::KIND_F64,
    value::{TAG_UNIT, tag_f32},
};

use crate::{
    CoreRuntime, ObjHeader, os, sret_copy, sync as rt_sync, sys_arena_cap, sys_arena_free,
    sys_arena_new, sys_arena_used, sys_buf_alloc, sys_buf_alloc_f64, sys_buf_copy_from,
    sys_buf_copy_within, sys_buf_equal, sys_buf_fill, sys_buf_fill_f64, sys_buf_free, sys_buf_get,
    sys_buf_get_f64, sys_buf_get_word, sys_buf_get_word_f64, sys_buf_len, sys_buf_resize,
    sys_buf_resize_f64, sys_buf_set, sys_buf_set_f64, sys_buf_set_word, sys_buf_split_commit,
    sys_buf_split_view, sys_bytes_copy_slice, sys_clz_u32, sys_ctz_u32, sys_exit, sys_fd_close,
    sys_fd_datasync, sys_fd_ioctl, sys_fd_ioctl_bytes, sys_fd_open, sys_fd_poll, sys_fd_poll_many,
    sys_fd_read_at, sys_fd_seek, sys_fd_set_nonblocking, sys_fd_size, sys_fd_sync, sys_fd_truncate,
    sys_fd_write_at, sys_ffi_same_handle, sys_format_f32, sys_format_f64, sys_handle_alloc,
    sys_handle_get, sys_handle_take, sys_mmap_fd, sys_mmap_len, sys_mmap_read_into,
    sys_mmap_write_from, sys_mmio_read_u8, sys_mmio_read_u16, sys_mmio_read_u32, sys_mmio_write_u8,
    sys_mmio_write_u16, sys_mmio_write_u32, sys_munmap, sys_popcount_u32, sys_random_fill,
    sys_read_buf, sys_str_copy_bytes, sys_write_buf, tag_small_int, untag_small_int,
};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_core_finish(rt: *mut CoreRuntime, _value: u64) -> i32 {
    if rt.is_null() {
        return 0;
    }
    // SAFETY: `rt` points to the stack-allocated `CoreRuntime` in generated `main`.
    let r = unsafe { &*rt };
    if r.unwinding != 0 { 101 } else { r.exit_code }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_core_panic(rt: *mut CoreRuntime, ptr: *const u8, len: usize) -> u64 {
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
pub unsafe extern "C" fn lrt_cleanup_enter(rt: *mut CoreRuntime) -> u64 {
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
pub unsafe extern "C" fn lrt_cleanup_leave(rt: *mut CoreRuntime) -> u64 {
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
pub extern "C" fn lrt_write_barrier(_rt: *mut CoreRuntime, _parent: u64) {}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sret_copy(_rt: *mut CoreRuntime, dst_buf: u64, val: u64) -> u64 {
    // SAFETY: caller provides an 8-byte aligned `dst_buf` sized by `flat_sret_bytes`.
    unsafe { sret_copy(dst_buf as *mut u8, val) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_out_buf_read(_rt: *mut CoreRuntime, buf: u64) -> u64 {
    unsafe { rt_sync::out_buf_read(buf) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_alloc(
    _rt: *mut CoreRuntime,
    count: u64,
    init: u64,
    elem_size: u64,
    elem_kind: u64,
) -> u64 {
    sys_buf_alloc(count, init, elem_size, elem_kind)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_free(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    sys_buf_free(handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_len(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    sys_buf_len(handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_get(_rt: *mut CoreRuntime, handle: u64, idx: u64) -> u64 {
    sys_buf_get(handle, idx)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_set(_rt: *mut CoreRuntime, handle: u64, idx: u64, val: u64) -> u64 {
    sys_buf_set(handle, idx, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_alloc_f64(_rt: *mut CoreRuntime, count: u64, init: f64) -> u64 {
    sys_buf_alloc_f64(count, init)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_get_f64(_rt: *mut CoreRuntime, handle: u64, idx: u64) -> f64 {
    sys_buf_get_f64(handle, idx)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_set_f64(
    _rt: *mut CoreRuntime,
    handle: u64,
    idx: u64,
    val: f64,
) -> u64 {
    sys_buf_set_f64(handle, idx, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_get_word(
    _rt: *mut CoreRuntime,
    handle: u64,
    idx: u64,
    word_idx: u64,
) -> u64 {
    sys_buf_get_word(handle, idx, word_idx)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_get_word_f64(
    _rt: *mut CoreRuntime,
    handle: u64,
    idx: u64,
    word_idx: u64,
) -> f64 {
    sys_buf_get_word_f64(handle, idx, word_idx)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_set_word(
    _rt: *mut CoreRuntime,
    handle: u64,
    idx: u64,
    word_idx: u64,
    val: u64,
) -> u64 {
    sys_buf_set_word(handle, idx, word_idx, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_fill(_rt: *mut CoreRuntime, handle: u64, val: u64) -> u64 {
    sys_buf_fill(handle, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_fill_f64(_rt: *mut CoreRuntime, handle: u64, val: f64) -> u64 {
    sys_buf_fill_f64(handle, val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_copy_from(
    _rt: *mut CoreRuntime,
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
    _rt: *mut CoreRuntime,
    handle: u64,
    src_off: u64,
    dst_off: u64,
    count: u64,
) -> u64 {
    sys_buf_copy_within(handle, src_off, dst_off, count)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_equal(_rt: *mut CoreRuntime, a: u64, b: u64, f64_mask: u64) -> u64 {
    sys_buf_equal(a, b, f64_mask)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_resize(
    _rt: *mut CoreRuntime,
    handle: u64,
    new_len: u64,
    fill: u64,
) -> u64 {
    sys_buf_resize(handle, new_len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_resize_f64(
    _rt: *mut CoreRuntime,
    handle: u64,
    new_len: u64,
    fill: f64,
) -> u64 {
    sys_buf_resize_f64(handle, new_len, fill)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_split_view(
    _rt: *mut CoreRuntime,
    handle: u64,
    offset: u64,
    len: u64,
    dst_buf: u64,
) -> u64 {
    sys_buf_split_view(handle, offset, len, dst_buf)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_buf_split_commit(
    _rt: *mut CoreRuntime,
    parent: u64,
    view: u64,
    offset: u64,
) {
    sys_buf_split_commit(parent, view, offset);
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_arena_new(_rt: *mut CoreRuntime, cap: u64) -> u64 {
    sys_arena_new(cap)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_arena_used(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    sys_arena_used(handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_arena_cap(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    sys_arena_cap(handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_arena_free(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    sys_arena_free(handle)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_write_buf(
    _rt: *mut CoreRuntime,
    fd: u64,
    handle: u64,
    off: u64,
    count: u64,
) -> u64 {
    sys_write_buf(fd, handle, off, count)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_read_buf(
    _rt: *mut CoreRuntime,
    fd: u64,
    handle: u64,
    off: u64,
    count: u64,
) -> u64 {
    sys_read_buf(fd, handle, off, count)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_open(
    _rt: *mut CoreRuntime,
    path_handle: u64,
    flags: u64,
    mode: u64,
) -> u64 {
    sys_fd_open(path_handle, flags, mode)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_close(_rt: *mut CoreRuntime, fd: u64) -> u64 {
    sys_fd_close(fd)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_poll(
    _rt: *mut CoreRuntime,
    fd: u64,
    events: u64,
    timeout_ms: u64,
) -> u64 {
    sys_fd_poll(fd, events, timeout_ms)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_set_nonblocking(_rt: *mut CoreRuntime, fd: u64, enabled: u64) -> u64 {
    sys_fd_set_nonblocking(fd, enabled)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_poll_many(_rt: *mut CoreRuntime, fds: u64, timeout_ms: u64) -> u64 {
    sys_fd_poll_many(fds, timeout_ms)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_ioctl(_rt: *mut CoreRuntime, fd: u64, request: u64, arg: u64) -> u64 {
    sys_fd_ioctl(fd, request, arg)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_sync(_rt: *mut CoreRuntime, fd: u64) -> u64 {
    sys_fd_sync(fd)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_datasync(_rt: *mut CoreRuntime, fd: u64) -> u64 {
    sys_fd_datasync(fd)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_ioctl_bytes(
    _rt: *mut CoreRuntime,
    fd: u64,
    request: u64,
    buf: u64,
) -> u64 {
    sys_fd_ioctl_bytes(fd, request, buf)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_seek(_rt: *mut CoreRuntime, fd: u64, offset: u64, whence: u64) -> u64 {
    sys_fd_seek(fd, offset, whence)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_read_at(
    _rt: *mut CoreRuntime,
    fd: u64,
    seq: u64,
    off: u64,
    count: u64,
    file_off: u64,
) -> u64 {
    sys_fd_read_at(fd, seq, off, count, file_off)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_write_at(
    _rt: *mut CoreRuntime,
    fd: u64,
    seq: u64,
    off: u64,
    count: u64,
    file_off: u64,
) -> u64 {
    sys_fd_write_at(fd, seq, off, count, file_off)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_truncate(_rt: *mut CoreRuntime, fd: u64, size: u64) -> u64 {
    sys_fd_truncate(fd, size)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_fd_size(_rt: *mut CoreRuntime, fd: u64) -> u64 {
    sys_fd_size(fd)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_mmap_fd(
    _rt: *mut CoreRuntime,
    fd: u64,
    offset: u64,
    len: u64,
    writable: u64,
) -> u64 {
    sys_mmap_fd(fd, offset, len, writable)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_munmap(_rt: *mut CoreRuntime, id: u64) -> u64 {
    sys_munmap(id)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_mmap_len(_rt: *mut CoreRuntime, id: u64) -> u64 {
    sys_mmap_len(id)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_mmap_read_into(
    _rt: *mut CoreRuntime,
    id: u64,
    off: u64,
    dst: u64,
    count: u64,
) -> u64 {
    sys_mmap_read_into(id, off, dst, count)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_mmap_write_from(
    _rt: *mut CoreRuntime,
    id: u64,
    off: u64,
    src: u64,
    count: u64,
) -> u64 {
    sys_mmap_write_from(id, off, src, count)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_random_fill(_rt: *mut CoreRuntime, dst: u64) -> u64 {
    sys_random_fill(dst)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_str_copy_bytes(_rt: *mut CoreRuntime, dst: u64, text: u64) -> u64 {
    sys_str_copy_bytes(dst, text)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_format_f64(_rt: *mut CoreRuntime, dst: u64, x: f64) -> u64 {
    sys_format_f64(dst, x)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_format_f32(_rt: *mut CoreRuntime, dst: u64, x: f32) -> u64 {
    sys_format_f32(dst, x)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_clz_u32(_rt: *mut CoreRuntime, val: u64) -> u64 {
    sys_clz_u32(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_ctz_u32(_rt: *mut CoreRuntime, val: u64) -> u64 {
    sys_ctz_u32(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_popcount_u32(_rt: *mut CoreRuntime, val: u64) -> u64 {
    sys_popcount_u32(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sys_exit(_rt: *mut CoreRuntime, code: u64) -> u64 {
    sys_exit(code)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_read_u8(_rt: *mut CoreRuntime, addr: u64) -> u64 {
    unsafe { sys_mmio_read_u8(addr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_write_u8(_rt: *mut CoreRuntime, addr: u64, val: u64) {
    unsafe { sys_mmio_write_u8(addr, val) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_read_u16(_rt: *mut CoreRuntime, addr: u64) -> u64 {
    unsafe { sys_mmio_read_u16(addr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_write_u16(_rt: *mut CoreRuntime, addr: u64, val: u64) {
    unsafe { sys_mmio_write_u16(addr, val) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_read_u32(_rt: *mut CoreRuntime, addr: u64) -> u64 {
    unsafe { sys_mmio_read_u32(addr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_sys_mmio_write_u32(_rt: *mut CoreRuntime, addr: u64, val: u64) {
    unsafe { sys_mmio_write_u32(addr, val) };
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_now_ms(_rt: *mut CoreRuntime) -> u64 {
    let elapsed = os::monotonic_now_ns() / 1_000_000u128;
    let clamped = elapsed.min(4_611_686_018_427_387_903u128) as i64;
    tag_small_int(clamped)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_now_ns(_rt: *mut CoreRuntime) -> u64 {
    let elapsed = os::monotonic_now_ns();
    let clamped = elapsed.min(4_611_686_018_427_387_903u128) as i64;
    tag_small_int(clamped)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_unix_ms(_rt: *mut CoreRuntime) -> u64 {
    let ms = os::unix_now_ns().div_euclid(1_000_000i128);
    let clamped = ms.clamp(
        i128::from(lang_abi::value::SMALL_INT_MIN),
        i128::from(lang_abi::value::SMALL_INT_MAX),
    ) as i64;
    tag_small_int(clamped)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_unix_ns(_rt: *mut CoreRuntime) -> u64 {
    let ns = os::unix_now_ns();
    let clamped = ns.clamp(
        i128::from(lang_abi::value::SMALL_INT_MIN),
        i128::from(lang_abi::value::SMALL_INT_MAX),
    ) as i64;
    tag_small_int(clamped)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_local_offset_sec(_rt: *mut CoreRuntime, unix_seconds: i64) -> u64 {
    let val = os::local_offset_seconds(unix_seconds).map_or(i64::from(i32::MIN), i64::from);
    tag_small_int(val)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_bytes_copy_slice(
    rt: *mut CoreRuntime,
    dst: u64,
    dst_off: u64,
    src: u64,
    src_off: u64,
    count: u64,
) -> u64 {
    if !sys_bytes_copy_slice(dst, dst_off, src, src_off, count) {
        let msg = b"Bytes::copy_slice out of bounds";
        // SAFETY: `msg` is static UTF-8 bytes; `rt` is the active `CoreRuntime`.
        unsafe {
            lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_time_sleep_ms(_rt: *mut CoreRuntime, ms_val: u64) -> u64 {
    if let Some(ms) = untag_small_int(ms_val)
        && ms > 0
    {
        os::sleep_ms(ms as u64);
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_f64_rem_raw(_rt: *mut CoreRuntime, a: f64, b: f64) -> f64 {
    a % b
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_f32_rem_raw(_rt: *mut CoreRuntime, a: f32, b: f32) -> f32 {
    a % b
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_to_f32_raw(_rt: *mut CoreRuntime, val: u64) -> f32 {
    untag_small_int(val).unwrap_or(0) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_to_f32(_rt: *mut CoreRuntime, val: u64) -> u64 {
    tag_f32((untag_small_int(val).unwrap_or(0) as f32).to_bits())
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_round_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_round(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_pow_raw(_rt: *mut CoreRuntime, a: f64, b: f64) -> f64 {
    os::math_pow(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_exp_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_exp(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_ln_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_ln(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_sin_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_sin(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_cos_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_cos(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_tan_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_tan(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_atan2_raw(_rt: *mut CoreRuntime, y: f64, x: f64) -> f64 {
    os::math_atan2(y, x)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_asin_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_asin(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_acos_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_acos(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_atan_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_atan(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_log2_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_log2(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_log10_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_log10(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_hypot_raw(_rt: *mut CoreRuntime, a: f64, b: f64) -> f64 {
    os::math_hypot(a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_sinh_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_sinh(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_cosh_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_cosh(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_tanh_raw(_rt: *mut CoreRuntime, a: f64) -> f64 {
    os::math_tanh(a)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_fma_raw(_rt: *mut CoreRuntime, a: f64, b: f64, c: f64) -> f64 {
    os::math_fma(a, b, c)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_round_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_round(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_pow_f32_raw(_rt: *mut CoreRuntime, a: f32, b: f32) -> f32 {
    os::math_pow(f64::from(a), f64::from(b)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_exp_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_exp(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_ln_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_ln(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_sin_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_sin(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_cos_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_cos(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_tan_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_tan(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_atan2_f32_raw(_rt: *mut CoreRuntime, y: f32, x: f32) -> f32 {
    os::math_atan2(f64::from(y), f64::from(x)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_asin_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_asin(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_acos_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_acos(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_atan_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_atan(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_log2_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_log2(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_log10_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_log10(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_hypot_f32_raw(_rt: *mut CoreRuntime, a: f32, b: f32) -> f32 {
    os::math_hypot(f64::from(a), f64::from(b)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_sinh_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_sinh(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_cosh_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_cosh(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_tanh_f32_raw(_rt: *mut CoreRuntime, a: f32) -> f32 {
    os::math_tanh(f64::from(a)) as f32
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_math_fma_f32_raw(_rt: *mut CoreRuntime, a: f32, b: f32, c: f32) -> f32 {
    os::math_fma_f32(a, b, c)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_test_index(_rt: *mut CoreRuntime) -> u64 {
    tag_small_int(os::env_test_index())
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_ffi_same_handle(_rt: *mut CoreRuntime, a: u64, b: u64) -> u64 {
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
pub extern "C" fn lrt_handle_take(_rt: *mut c_void, packed: u64, expected_tag: u32) -> *mut c_void {
    sys_handle_take(packed, expected_tag)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_f64_unbox(rt: *mut CoreRuntime, val: u64) -> f64 {
    if val != 0 && (val & 7) == 0 {
        // SAFETY: `val` is a non-null aligned heap/stack/arena pointer with `ObjHeader`.
        unsafe {
            let hdr = &*(val as *const ObjHeader);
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
        // SAFETY: `rt` is a live `CoreRuntime`.
        unsafe {
            (*rt).unwinding = 1;
        }
    }
    0.0
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_panic(rt: *mut CoreRuntime, msg: u64) -> u64 {
    if !rt.is_null() {
        // SAFETY: `rt` is a live `CoreRuntime`.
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
