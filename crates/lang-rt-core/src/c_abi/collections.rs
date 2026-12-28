use core::alloc::Layout;

use lang_abi::{
    ctl::UNWIND_OOM,
    heap::{
        FLAG_ARENA, FLAG_SLICE_VIEW, KIND_ARRAY, KIND_FLOAT_ARRAY, KIND_PACKED_ARRAY, KIND_RECORD,
        KIND_STATIC_BYTES, KIND_STATIC_STR, KIND_TAG_N, KIND_TAG1, KIND_TAG2, KIND_TUPLE,
        PACKED_F32, PACKED_I8, PACKED_I16, PACKED_I32, PACKED_I64, PACKED_U8, PACKED_U16,
        PACKED_U32, PACKED_U64, packed_elem_size,
    },
    value::{IMM_TAG_MASK, TAG_FALSE, TAG_TRUE, TAG_UNIT, UNIT_TAG_BITS, tag_f32, untag_f32},
};

use super::lrt_core_panic;
use crate::{
    CoreRuntime, ObjHeader, ObjRawVec, ObjSeqHeader, ObjTag1, ObjTag2, StaticBytes, SysArenaHeader,
    arena_alloc_aligned, arena_vec_push_f64, arena_vec_push_u64,
    os::{self, alloc, realloc_mem},
    tag_small_int, untag_small_int,
};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_len(_rt: *mut CoreRuntime, obj: u64) -> u64 {
    if obj == 0 || (obj & 7) != 0 {
        return tag_small_int(0);
    }
    // SAFETY: `obj` is a valid non-GC object header.
    unsafe {
        let hdr = &*(obj as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY | KIND_PACKED_ARRAY => {
                tag_small_int((*(obj as *const ObjRawVec<u64>)).len as i64)
            }
            KIND_FLOAT_ARRAY => tag_small_int((*(obj as *const ObjRawVec<f64>)).len as i64),
            KIND_TUPLE | KIND_RECORD | KIND_TAG_N => {
                tag_small_int((*(obj as *const ObjSeqHeader)).len as i64)
            }
            KIND_STATIC_BYTES => tag_small_int((*(obj as *const StaticBytes)).len as i64),
            KIND_STATIC_STR => {
                let sb = &*(obj as *const StaticBytes);
                let count = if hdr.aux != u32::MAX {
                    hdr.aux as usize
                } else if sb.len == 0 || sb.ptr.is_null() {
                    0
                } else {
                    let bytes = core::slice::from_raw_parts(sb.ptr, sb.len);
                    bytes.iter().filter(|&&b| (b & 0xC0) != 0x80).count()
                };
                tag_small_int(count as i64)
            }
            _ => tag_small_int(0),
        }
    }
}

unsafe fn packed_read_tagged(vec: &ObjRawVec<u8>, idx: usize) -> u64 {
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

unsafe fn packed_write_tagged(vec: &ObjRawVec<u8>, idx: usize, val: u64) {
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
    // SAFETY: `arr_ptr` is a live `FLAG_ARENA` `ObjRawVec<u8>` with `KIND_PACKED_ARRAY`.
    unsafe {
        let arr = &mut *arr_ptr.cast::<ObjRawVec<u8>>();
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

unsafe fn heap_packed_push_tagged(arr: &mut ObjRawVec<u8>, val: u64) {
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
pub unsafe extern "C" fn lrt_append(rt: *mut CoreRuntime, target: u64, val: u64) -> u64 {
    if target == 0 || (target & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `target` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(target as *const ObjHeader);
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
                    let arr = &mut *(target as *mut ObjRawVec<u64>);
                    raw_vec_push(arr, val);
                }
            }
            KIND_PACKED_ARRAY => {
                if (hdr.flags & FLAG_ARENA) != 0 {
                    if !arena_packed_push_tagged(target as *mut u8, val) && !rt.is_null() {
                        (*rt).unwinding = UNWIND_OOM;
                    }
                } else {
                    let arr = &mut *(target as *mut ObjRawVec<u8>);
                    heap_packed_push_tagged(arr, val);
                }
            }
            _ => {}
        }
    }
    TAG_UNIT
}

unsafe fn raw_vec_push<T: Copy>(arr: &mut ObjRawVec<T>, val: T) {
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
        let Ok(old_layout) = Layout::from_size_align(old_bytes.max(1), core::mem::align_of::<T>())
        else {
            os::os_exit(12);
        };
        let new_ptr = if arr.cap == 0 {
            let Ok(new_layout) = Layout::from_size_align(new_bytes, core::mem::align_of::<T>())
            else {
                os::os_exit(12);
            };
            // SAFETY: allocates backing buffer for `ObjRawVec`.
            unsafe { alloc(new_layout).cast::<T>() }
        } else {
            // SAFETY: grows existing backing buffer for `ObjRawVec`.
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
pub unsafe extern "C" fn lrt_f64_array_push(rt: *mut CoreRuntime, target: u64, val: f64) -> u64 {
    if target == 0 || (target & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `target` is a live `ObjRawVec<f64>`.
    unsafe {
        let hdr = &*(target as *const ObjHeader);
        if hdr.kind != KIND_FLOAT_ARRAY {
            return TAG_UNIT;
        }
        if (hdr.flags & FLAG_ARENA) != 0 {
            if !arena_vec_push_f64(target as *mut u8, val) && !rt.is_null() {
                (*rt).unwinding = UNWIND_OOM;
            }
        } else {
            let arr = &mut *(target as *mut ObjRawVec<f64>);
            raw_vec_push(arr, val);
        }
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_raw64_array_push(rt: *mut CoreRuntime, target: u64, val: u64) -> u64 {
    if target == 0 || (target & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `target` is a live `ObjRawVec<u64>`.
    unsafe {
        let hdr = &*(target as *const ObjHeader);
        if hdr.kind != KIND_PACKED_ARRAY {
            return TAG_UNIT;
        }
        if (hdr.flags & FLAG_ARENA) != 0 {
            if !arena_vec_push_u64(target as *mut u8, val) && !rt.is_null() {
                (*rt).unwinding = UNWIND_OOM;
            }
        } else {
            let arr = &mut *(target as *mut ObjRawVec<u64>);
            raw_vec_push(arr, val);
        }
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_raw64_array_get(rt: *mut CoreRuntime, arr: u64, key: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return 0;
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return 0;
    }
    // SAFETY: `arr` is a live `ObjRawVec<u64>`.
    unsafe {
        let vec = &*(arr as *const ObjRawVec<u64>);
        let i = idx as usize;
        if i >= vec.len {
            let msg = b"index out of bounds";
            lrt_core_panic(rt, msg.as_ptr(), msg.len());
            return 0;
        }
        vec.ptr.add(i).read()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_raw64_array_set(
    rt: *mut CoreRuntime,
    arr: u64,
    key: u64,
    val: u64,
) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    // SAFETY: `arr` is a live `ObjRawVec<u64>`.
    unsafe {
        let vec = &*(arr as *const ObjRawVec<u64>);
        let i = idx as usize;
        if i >= vec.len {
            let msg = b"index out of bounds";
            return lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
        vec.ptr.add(i).write(val);
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_raw64_array_get_proved(
    _rt: *mut CoreRuntime,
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
    // SAFETY: `arr` is a live `ObjRawVec<u64>` and `idx` is statically proved in bounds.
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
    _rt: *mut CoreRuntime,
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
    // SAFETY: `arr` is a live `ObjRawVec<u64>` and `idx` is statically proved in bounds.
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
pub extern "C" fn lrt_unbox_u64(_rt: *mut CoreRuntime, val: u64) -> u64 {
    untag_small_int(val).map_or(0, |n| n as u64)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_unbox_i64(_rt: *mut CoreRuntime, val: u64) -> i64 {
    untag_small_int(val).unwrap_or(0)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_get(rt: *mut CoreRuntime, arr: u64, key: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        let i = idx as usize;
        if hdr.kind == KIND_PACKED_ARRAY {
            let vec = &*(arr as *const ObjRawVec<u8>);
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_core_panic(rt, msg.as_ptr(), msg.len());
            }
            return packed_read_tagged(vec, i);
        }
        let vec = &*(arr as *const ObjRawVec<u64>);
        if i >= vec.len {
            let msg = b"index out of bounds";
            return lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
        vec.ptr.add(i).read()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_set(rt: *mut CoreRuntime, arr: u64, key: u64, val: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        let i = idx as usize;
        if hdr.kind == KIND_PACKED_ARRAY {
            let vec = &*(arr as *const ObjRawVec<u8>);
            if i >= vec.len {
                let msg = b"index out of bounds";
                return lrt_core_panic(rt, msg.as_ptr(), msg.len());
            }
            packed_write_tagged(vec, i, val);
            return TAG_UNIT;
        }
        let vec = &*(arr as *const ObjRawVec<u64>);
        if i >= vec.len {
            let msg = b"index out of bounds";
            return lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
        vec.ptr.add(i).write(val);
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_f64_array_get(rt: *mut CoreRuntime, arr: u64, key: u64) -> f64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return 0.0;
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return 0.0;
    }
    // SAFETY: `arr` is a live `ObjRawVec<f64>`.
    unsafe {
        let vec = &*(arr as *const ObjRawVec<f64>);
        let i = idx as usize;
        if i >= vec.len {
            let msg = b"index out of bounds";
            lrt_core_panic(rt, msg.as_ptr(), msg.len());
            return 0.0;
        }
        vec.ptr.add(i).read()
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_f64_array_set(
    rt: *mut CoreRuntime,
    arr: u64,
    key: u64,
    val: f64,
) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if arr == 0 || (arr & 7) != 0 || idx < 0 {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    // SAFETY: `arr` is a live `ObjRawVec<f64>`.
    unsafe {
        let vec = &*(arr as *const ObjRawVec<f64>);
        let i = idx as usize;
        if i >= vec.len {
            let msg = b"index out of bounds";
            return lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
        vec.ptr.add(i).write(val);
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_truncate(rt: *mut CoreRuntime, arr: u64, new_len: u64) -> u64 {
    if arr == 0 || (arr & 7) != 0 {
        return TAG_UNIT;
    }
    let Some(limit) = untag_small_int(new_len) else {
        return TAG_UNIT;
    };
    if limit < 0 {
        return TAG_UNIT;
    }
    let limit = limit as usize;
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        if (hdr.flags & FLAG_SLICE_VIEW) != 0 {
            let msg = b"cannot resize a fixed split slice view";
            return lrt_core_panic(rt, msg.as_ptr(), msg.len());
        }
        match hdr.kind {
            KIND_ARRAY | KIND_PACKED_ARRAY => {
                let vec = &mut *(arr as *mut ObjRawVec<u64>);
                if limit < vec.len {
                    vec.len = limit;
                }
            }
            KIND_FLOAT_ARRAY => {
                let vec = &mut *(arr as *mut ObjRawVec<f64>);
                if limit < vec.len {
                    vec.len = limit;
                }
            }
            _ => {}
        }
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_swap(
    rt: *mut CoreRuntime,
    arr: u64,
    i_val: u64,
    j_val: u64,
) -> u64 {
    let (Some(i), Some(j)) = (untag_small_int(i_val), untag_small_int(j_val)) else {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if arr == 0 || (arr & 7) != 0 || i < 0 || j < 0 {
        let msg = b"index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    let (i, j) = (i as usize, j as usize);
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<u64>);
                if i >= vec.len || j >= vec.len {
                    let msg = b"index out of bounds";
                    return lrt_core_panic(rt, msg.as_ptr(), msg.len());
                }
                core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
            }
            KIND_PACKED_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<u8>);
                if i >= vec.len || j >= vec.len {
                    let msg = b"index out of bounds";
                    return lrt_core_panic(rt, msg.as_ptr(), msg.len());
                }
                match hdr.aux {
                    PACKED_U8 | PACKED_I8 => {
                        core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
                    }
                    PACKED_U16 | PACKED_I16 => {
                        core::slice::from_raw_parts_mut(vec.ptr.cast::<u16>(), vec.len).swap(i, j);
                    }
                    PACKED_U32 | PACKED_I32 | PACKED_F32 => {
                        core::slice::from_raw_parts_mut(vec.ptr.cast::<u32>(), vec.len).swap(i, j);
                    }
                    _ => {
                        core::slice::from_raw_parts_mut(vec.ptr.cast::<u64>(), vec.len).swap(i, j);
                    }
                }
            }
            KIND_FLOAT_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<f64>);
                if i >= vec.len || j >= vec.len {
                    let msg = b"index out of bounds";
                    return lrt_core_panic(rt, msg.as_ptr(), msg.len());
                }
                core::slice::from_raw_parts_mut(vec.ptr, vec.len).swap(i, j);
            }
            _ => {}
        }
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_reverse(_rt: *mut CoreRuntime, arr: u64) -> u64 {
    if arr == 0 || (arr & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<u64>);
                if vec.len > 1 {
                    core::slice::from_raw_parts_mut(vec.ptr, vec.len).reverse();
                }
            }
            KIND_PACKED_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<u8>);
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
                let vec = &*(arr as *const ObjRawVec<f64>);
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
pub unsafe extern "C" fn lrt_array_sort(_rt: *mut CoreRuntime, arr: u64) -> u64 {
    if arr == 0 || (arr & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `arr` is a live `ObjRawVec`.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY => {
                let vec = &*(arr as *const ObjRawVec<u64>);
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
                let vec = &*(arr as *const ObjRawVec<u8>);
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
                let vec = &*(arr as *const ObjRawVec<f64>);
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
pub unsafe extern "C" fn lrt_record_get(_rt: *mut CoreRuntime, target: u64, idx: u64) -> u64 {
    if target == 0 || (target & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `target` is a live `ObjSeqHeader` (`KIND_RECORD`).
    unsafe {
        let rec = &*(target as *const ObjSeqHeader);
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
    _rt: *mut CoreRuntime,
    target: u64,
    idx: u64,
    val: u64,
) -> u64 {
    if target == 0 || (target & 7) != 0 {
        return TAG_UNIT;
    }
    // SAFETY: `target` is a live `ObjSeqHeader` (`KIND_RECORD`).
    unsafe {
        let rec = &*(target as *const ObjSeqHeader);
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
pub unsafe extern "C" fn lrt_record_get_f64(_rt: *mut CoreRuntime, target: u64, idx: u64) -> f64 {
    f64::from_bits(unsafe { lrt_record_get(_rt, target, idx) })
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_record_set_f64(
    _rt: *mut CoreRuntime,
    target: u64,
    idx: u64,
    val: f64,
) -> u64 {
    unsafe { lrt_record_set(_rt, target, idx, val.to_bits()) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_load(rt: *mut CoreRuntime, obj: u64, key: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        return TAG_UNIT;
    };
    if obj == 0 || (obj & 7) != 0 || idx < 0 {
        return TAG_UNIT;
    }
    let i = idx as usize;
    // SAFETY: `obj` is a valid non-GC heap object.
    unsafe {
        let hdr = &*(obj as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY | KIND_PACKED_ARRAY => lrt_array_get(rt, obj, key),
            KIND_TAG1 if i == 0 => (*(obj as *const ObjTag1)).payload,
            KIND_TAG2 if i == 0 => (*(obj as *const ObjTag2)).a,
            KIND_TAG2 if i == 1 => (*(obj as *const ObjTag2)).b,
            KIND_TUPLE | KIND_TAG_N | KIND_RECORD => {
                let seq = &*(obj as *const ObjSeqHeader);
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
                let sb = &*(obj as *const StaticBytes);
                if i >= sb.len {
                    let msg = b"index out of bounds";
                    return lrt_core_panic(rt, msg.as_ptr(), msg.len());
                }
                tag_small_int(i64::from(*sb.ptr.add(i)))
            }
            _ => TAG_UNIT,
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_store(rt: *mut CoreRuntime, obj: u64, key: u64, val: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        return TAG_UNIT;
    };
    if obj == 0 || (obj & 7) != 0 || idx < 0 {
        return TAG_UNIT;
    }
    let i = idx as usize;
    // SAFETY: `obj` is a valid non-GC heap object.
    unsafe {
        let hdr = &*(obj as *const ObjHeader);
        match hdr.kind {
            KIND_ARRAY | KIND_PACKED_ARRAY => lrt_array_set(rt, obj, key, val),
            KIND_TAG1 if i == 0 => {
                (*(obj as *mut ObjTag1)).payload = val;
                TAG_UNIT
            }
            KIND_TAG2 if i == 0 => {
                (*(obj as *mut ObjTag2)).a = val;
                TAG_UNIT
            }
            KIND_TAG2 if i == 1 => {
                (*(obj as *mut ObjTag2)).b = val;
                TAG_UNIT
            }
            KIND_TUPLE | KIND_TAG_N | KIND_RECORD => {
                let seq = &*(obj as *const ObjSeqHeader);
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
pub unsafe extern "C" fn lrt_is_tag_id(_rt: *mut CoreRuntime, obj: u64, expected: u64) -> u64 {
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
        let hdr = &*(obj as *const ObjHeader);
        if matches!(hdr.kind, KIND_TAG1 | KIND_TAG2 | KIND_TAG_N) && u64::from(hdr.aux) == expected
        {
            TAG_TRUE
        } else {
            TAG_FALSE
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_get_proved(_rt: *mut CoreRuntime, arr: u64, key: u64) -> u64 {
    let Some(idx) = untag_small_int(key) else {
        return TAG_UNIT;
    };
    let base = arr as *const u8;
    if base.is_null() || idx < 0 {
        return TAG_UNIT;
    }
    // SAFETY: `arr` is a live `ObjRawVec` and `idx` is statically proved in bounds.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        if hdr.kind == KIND_PACKED_ARRAY {
            let vec = &*(arr as *const ObjRawVec<u8>);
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
    _rt: *mut CoreRuntime,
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
    // SAFETY: `arr` is a live `ObjRawVec` and `idx` is statically proved in bounds.
    unsafe {
        let hdr = &*(arr as *const ObjHeader);
        if hdr.kind == KIND_PACKED_ARRAY {
            let vec = &*(arr as *const ObjRawVec<u8>);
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
    _rt: *mut CoreRuntime,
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
    _rt: *mut CoreRuntime,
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
