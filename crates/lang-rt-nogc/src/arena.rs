use core::alloc::Layout;

use lang_abi::{
    heap::{
        FLAG_ARENA, FLAG_NON_GC, KIND_ARRAY, KIND_F64, KIND_FLOAT_ARRAY, KIND_PACKED_ARRAY,
        KIND_RECORD, KIND_TAG_N, KIND_TAG1, KIND_TAG2, KIND_TUPLE, PACKED_U8, packed_elem_size,
    },
    value::{SMALL_INT_TAG, TAG_UNIT, UNIT_TAG_BITS},
};

use crate::{
    ArenaChunk, ArenaFixedState, ArenaScopeFrame, NogcHeader, NogcRawVec, NogcSeqHeader, NogcTag1,
    NogcTag2, SysArenaHeader, SysBufHeader, decode_handle, encode_handle,
    os::{alloc, dealloc},
    tag_small_int, untag_small_int,
};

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
