//! Minimal zero-GC system runtime for Ril (`runtime = "nogc"`).
//!
//! Contains ZERO garbage collector, ZERO `num-bigint`, and ZERO `corosensei` dependencies.
//! Pure core functions operate on raw tagged 64-bit ABI words (`u64`) and are shared with
//! `lang-rt` (for JIT & GC-mode execution of `std/sys`), while the `c-abi` feature exports
//! standalone `#[unsafe(no_mangle)]` symbols for `runtime/lang-rt-nogc-static` (`liblrt_nogc.a`).

#![cfg_attr(all(feature = "no-std", unix), no_std)]

mod arena;
mod buf;
#[cfg(feature = "c-abi")]
#[allow(
    unsafe_code,
    reason = "standalone C-ABI entrypoints exported by liblrt_nogc.a"
)]
pub mod c_abi;
mod handles;
mod os;
pub mod ring;
mod sret;
pub mod sync;
mod sys_ops;

pub use arena::*;
pub use buf::*;
pub use handles::*;
pub use os::os_abort;
pub use sret::*;
pub use sync::visit_sync_roots;
pub use sys_ops::*;

use lang_abi::value::{SMALL_INT_MAX, SMALL_INT_MIN, SMALL_INT_TAG, TAG_UNIT};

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

pub(crate) const SYS_BUF_FLAG_EXTERNAL: u16 = 1;

#[repr(C, align(8))]
pub(crate) struct SysBufHeader {
    pub(crate) ptr: *mut u8,
    pub(crate) len: usize,
    pub(crate) elem_size: u32,
    /// `0` = unsigned/word, `1` = signed int, `2` = unboxed f64, `3` = flat record, `4` = raw u64, `5` = raw i64.
    pub(crate) elem_kind: u16,
    pub(crate) flags: u16,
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
pub(crate) struct ArenaChunk {
    pub(crate) prev: *mut ArenaChunk,
    pub(crate) ptr: *mut u8,
    pub(crate) cap: usize,
    pub(crate) pos: usize,
    is_static: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
pub struct SysArenaHeader {
    pub(crate) cur: *mut ArenaChunk,
    prev_used: usize,
    pub(crate) total_cap: usize,
    is_fixed: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
pub(crate) struct ArenaScopeFrame {
    prev_active_arena: usize,
    arena_hdr: *mut SysArenaHeader,
    pub(crate) saved_cur: *mut ArenaChunk,
    pub(crate) saved_pos: usize,
    saved_prev_used: usize,
    saved_total_cap: usize,
    free_on_abort: u8,
    _pad: [u8; 7],
}

#[repr(C, align(8))]
pub(crate) struct ArenaFixedState {
    pub(crate) header: SysArenaHeader,
    pub(crate) chunk: ArenaChunk,
    pub(crate) frame: ArenaScopeFrame,
}

const _: () = {
    assert!(core::mem::size_of::<ArenaFixedState>() <= 160);
};

#[repr(C, align(8))]
pub(crate) struct NogcHeader {
    pub(crate) next: *mut u8,
    pub(crate) kind: u8,
    pub(crate) flags: u8,
    pub(crate) age: u8,
    pub(crate) _pad: u8,
    pub(crate) aux: u32,
}

#[repr(C, align(8))]
pub(crate) struct NogcRawVec<T> {
    pub(crate) header: NogcHeader,
    pub(crate) ptr: *mut T,
    pub(crate) len: usize,
    pub(crate) cap: usize,
}

#[repr(C, align(8))]
pub(crate) struct NogcSeqHeader {
    pub(crate) header: NogcHeader,
    pub(crate) len: usize,
}

#[repr(C, align(8))]
pub(crate) struct NogcTag1 {
    pub(crate) header: NogcHeader,
    pub(crate) payload: u64,
}

#[repr(C, align(8))]
pub(crate) struct NogcTag2 {
    pub(crate) header: NogcHeader,
    pub(crate) a: u64,
    pub(crate) b: u64,
}

#[repr(C, align(8))]
pub(crate) struct NogcStaticBytes {
    pub(crate) header: NogcHeader,
    pub(crate) ptr: *const u8,
    pub(crate) len: usize,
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
pub(crate) const fn tag_small_int(n: i64) -> u64 {
    if n >= SMALL_INT_MIN && n <= SMALL_INT_MAX {
        ((n as u64) << 1) | SMALL_INT_TAG
    } else {
        TAG_UNIT
    }
}

#[inline]
pub(crate) const fn untag_small_int(raw: u64) -> Option<i64> {
    if (raw & SMALL_INT_TAG) != 0 {
        Some((raw as i64) >> 1)
    } else {
        None
    }
}

#[inline]
pub(crate) fn encode_handle<T>(ptr: *mut T) -> u64 {
    if ptr.is_null() {
        return tag_small_int(0);
    }
    let addr = ptr as usize;
    debug_assert_eq!(addr & 7, 0, "Sys handle must be 8-byte aligned");
    tag_small_int((addr >> 3) as i64)
}

#[inline]
pub(crate) fn decode_handle<T>(handle: u64) -> *mut T {
    let Some(shifted) = untag_small_int(handle) else {
        return core::ptr::null_mut();
    };
    if shifted <= 0 {
        return core::ptr::null_mut();
    }
    ((shifted as usize) << 3) as *mut T
}
