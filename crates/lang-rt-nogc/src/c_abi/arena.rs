use lang_abi::{
    ctl::{UNWIND_NONE, UNWIND_OOM},
    value::{TAG_FALSE, TAG_TRUE, TAG_UNIT},
};

use crate::{
    NogcRuntime, arena_array_with_capacity, arena_box_f64, arena_current,
    arena_f64_array_with_capacity, arena_fixed_enter, arena_in_region_enter, arena_in_region_exit,
    arena_raw64_array_with_capacity, arena_record_new, arena_scope_abort, arena_scope_enter,
    arena_scope_exit_nogc, arena_scoped_enter, arena_tag_new, arena_tuple_new, tag_small_int,
    untag_small_int,
};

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
pub unsafe extern "C" fn lrt_arena_in_region_exit(rt: *mut NogcRuntime, saved_prev: u64) -> u64 {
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
pub unsafe extern "C" fn lrt_arena_array_with_capacity(rt: *mut NogcRuntime, cap_val: u64) -> u64 {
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
pub unsafe extern "C" fn lrt_arena_raw64_array_new(rt: *mut NogcRuntime, elem_kind: u64) -> u64 {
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
pub unsafe extern "C" fn lrt_arena_record_new(rt: *mut NogcRuntime, shape: u64, len: u64) -> u64 {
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
