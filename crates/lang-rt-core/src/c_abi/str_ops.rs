use lang_abi::{
    heap::{KIND_STATIC_BYTES, KIND_STATIC_STR},
    value::{TAG_FALSE, TAG_TRUE, TAG_UNIT},
};

use super::lrt_core_panic;
use crate::{CoreRuntime, ObjHeader, StaticBytes, os, tag_small_int, untag_small_int};

unsafe fn static_raw_bytes<'a>(obj: u64) -> Option<(u8, &'a [u8])> {
    if obj == 0 || (obj & 7) != 0 {
        return None;
    }
    // SAFETY: caller passes a valid non-GC static text/bytes object.
    unsafe {
        let hdr = &*(obj as *const ObjHeader);
        if hdr.kind != KIND_STATIC_STR && hdr.kind != KIND_STATIC_BYTES {
            return None;
        }
        let sb = &*(obj as *const StaticBytes);
        let bytes = if sb.len == 0 || sb.ptr.is_null() {
            &[]
        } else {
            core::slice::from_raw_parts(sb.ptr, sb.len)
        };
        Some((hdr.kind, bytes))
    }
}

unsafe fn static_str_slice<'a>(obj: u64) -> Option<&'a str> {
    let (_, bytes) = unsafe { static_raw_bytes(obj) }?;
    core::str::from_utf8(bytes).ok()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_bytes_eq(_rt: *mut CoreRuntime, left: u64, right: u64) -> u64 {
    if left == right {
        return TAG_TRUE;
    }
    let (Some((ka, a)), Some((kb, b))) = (unsafe { static_raw_bytes(left) }, unsafe {
        static_raw_bytes(right)
    }) else {
        return TAG_FALSE;
    };
    if ka == kb && a == b {
        TAG_TRUE
    } else {
        TAG_FALSE
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_bytes_cmp(_rt: *mut CoreRuntime, left: u64, right: u64) -> u64 {
    if left == right {
        return tag_small_int(0);
    }
    let (Some((_, a)), Some((_, b))) = (unsafe { static_raw_bytes(left) }, unsafe {
        static_raw_bytes(right)
    }) else {
        return tag_small_int(0);
    };
    let ord = match a.cmp(b) {
        core::cmp::Ordering::Less => -1,
        core::cmp::Ordering::Equal => 0,
        core::cmp::Ordering::Greater => 1,
    };
    tag_small_int(ord)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_print(_rt: *mut CoreRuntime, value: u64) -> u64 {
    if let Some(s) = unsafe { static_str_slice(value) } {
        os::write_stdout_all(s.as_bytes());
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_eprint(_rt: *mut CoreRuntime, value: u64) -> u64 {
    if let Some(s) = unsafe { static_str_slice(value) } {
        os::write_stderr_all(s.as_bytes());
    }
    TAG_UNIT
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_starts_with(rt: *mut CoreRuntime, value: u64, prefix: u64) -> u64 {
    let (Some(text), Some(pre)) = (unsafe { static_str_slice(value) }, unsafe {
        static_str_slice(prefix)
    }) else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if text.starts_with(pre) {
        TAG_TRUE
    } else {
        TAG_FALSE
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_ends_with(rt: *mut CoreRuntime, value: u64, suffix: u64) -> u64 {
    let (Some(text), Some(suf)) = (unsafe { static_str_slice(value) }, unsafe {
        static_str_slice(suffix)
    }) else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if text.ends_with(suf) {
        TAG_TRUE
    } else {
        TAG_FALSE
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_contains(rt: *mut CoreRuntime, value: u64, needle: u64) -> u64 {
    let (Some(text), Some(pat)) = (unsafe { static_str_slice(value) }, unsafe {
        static_str_slice(needle)
    }) else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if text.contains(pat) {
        TAG_TRUE
    } else {
        TAG_FALSE
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_at(rt: *mut CoreRuntime, value: u64, index: u64) -> u64 {
    let (Some(text), Some(idx)) = (unsafe { static_str_slice(value) }, untag_small_int(index))
    else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    if idx < 0 {
        let msg = b"string index out of bounds";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    }
    let idx = idx as usize;
    let ch = if text.is_ascii() {
        text.as_bytes().get(idx).map(|&b| u32::from(b))
    } else {
        text.chars().nth(idx).map(u32::from)
    };
    match ch {
        Some(cp) => tag_small_int(i64::from(cp)),
        None => {
            let msg = b"string index out of bounds";
            unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) }
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_index_of_raw(
    rt: *mut CoreRuntime,
    value: u64,
    needle: u64,
) -> u64 {
    let (Some(text), Some(pat)) = (unsafe { static_str_slice(value) }, unsafe {
        static_str_slice(needle)
    }) else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    let found = text.find(pat).map(|byte_idx| {
        if text.is_ascii() {
            byte_idx
        } else {
            text.get(..byte_idx).map_or(0, |pre| pre.chars().count())
        }
    });
    tag_small_int(found.map_or(-1, |idx| idx as i64))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_str_last_index_of_raw(
    rt: *mut CoreRuntime,
    value: u64,
    needle: u64,
) -> u64 {
    let (Some(text), Some(pat)) = (unsafe { static_str_slice(value) }, unsafe {
        static_str_slice(needle)
    }) else {
        let msg = b"expected str";
        return unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
    };
    let found = text.rfind(pat).map(|byte_idx| {
        if text.is_ascii() {
            byte_idx
        } else {
            text.get(..byte_idx).map_or(0, |pre| pre.chars().count())
        }
    });
    tag_small_int(found.map_or(-1, |idx| idx as i64))
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_parse_f64_raw(rt: *mut CoreRuntime, value: u64) -> f64 {
    let Some(s) = (unsafe { static_str_slice(value) }) else {
        let msg = b"Float::parse requires str";
        let _ = unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return f64::NAN;
    };
    if s.is_empty() || s.as_bytes().iter().any(u8::is_ascii_whitespace) {
        return f64::NAN;
    }
    s.parse::<f64>()
        .ok()
        .filter(|v| v.is_finite())
        .unwrap_or(f64::NAN)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_parse_f32_raw(rt: *mut CoreRuntime, value: u64) -> f32 {
    let Some(s) = (unsafe { static_str_slice(value) }) else {
        let msg = b"Float::parse requires str";
        let _ = unsafe { lrt_core_panic(rt, msg.as_ptr(), msg.len()) };
        return f32::NAN;
    };
    if s.is_empty() || s.as_bytes().iter().any(u8::is_ascii_whitespace) {
        return f32::NAN;
    }
    s.parse::<f32>()
        .ok()
        .filter(|v| v.is_finite())
        .unwrap_or(f32::NAN)
}
