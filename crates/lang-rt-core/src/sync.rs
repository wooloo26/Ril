//! Concurrency, parallelism, atomic, mutex, bounded channel, and disjoint array-view
//! primitives shared between `lang-rt-core` (`#![no_std]` zero-GC AOT) and `lang-rt` (JIT/GC).

#![allow(
    unsafe_code,
    clippy::missing_safety_doc,
    clippy::undocumented_unsafe_blocks,
    reason = "low-level concurrency primitives manipulate raw ABI pointers and OS sync handles"
)]

use core::{
    alloc::Layout,
    ffi::c_void,
    sync::atomic::{AtomicBool, AtomicU8, AtomicU32, AtomicU64, AtomicUsize, Ordering, fence},
};

use lang_abi::{
    ctl::UNWIND_NONE,
    heap::{
        FLAG_SLICE_VIEW, FLAG_UNMANAGED, KIND_ARRAY, KIND_FLOAT_ARRAY, KIND_PACKED_ARRAY,
        KIND_STATIC_BYTES, PACKED_F32, PACKED_I8, PACKED_I16, PACKED_I32, PACKED_I64, PACKED_U8,
        PACKED_U16, PACKED_U32, PACKED_U64, packed_elem_size,
    },
    value::{TAG_FALSE, TAG_TRUE, TAG_UNIT},
};

use crate::{
    CoreRuntime, ObjHeader, ObjRawVec, ObjSeqHeader, StaticBytes, SysBufHeader, decode_handle,
    encode_handle,
    os::{self, OsCondvar, OsMutex, alloc, dealloc},
    sret_copy, tag_small_int, untag_small_int,
};

/// Reads the 64-bit value written into a stack out-buffer (`StackSretBuf`).
pub unsafe fn out_buf_read(buf: u64) -> u64 {
    if buf == 0 {
        return TAG_UNIT;
    }
    // SAFETY: `buf` is an 8-byte aligned stack slot produced by `StackSretBuf`.
    unsafe { *(buf as *const u64) }
}

/// Initializes a zero-copy non-owning disjoint slice view of `arr[offset..offset + len]`
/// inside caller-provided `dst_buf` (`StackSretBuf(48)`).
pub unsafe fn array_split_view(arr: u64, offset: u64, len: u64, dst_buf: u64) -> u64 {
    if arr == 0 || (arr & 7) != 0 || dst_buf == 0 {
        return TAG_UNIT;
    }
    let off = untag_small_int(offset).unwrap_or(0).max(0) as usize;
    let sub_len = untag_small_int(len).unwrap_or(0).max(0) as usize;
    // SAFETY: `arr` is a live `ObjRawVec` / `GcArray` / `GcFloatArray` / `GcPackedArray`.
    let src = unsafe { &*(arr as *const ObjRawVec<u8>) };
    let elem_bytes = match src.header.kind {
        KIND_ARRAY | KIND_FLOAT_ARRAY => 8usize,
        KIND_PACKED_ARRAY => packed_elem_size(src.header.aux),
        _ => return arr,
    };
    let clamped_off = off.min(src.len);
    let clamped_len = sub_len.min(src.len.saturating_sub(clamped_off));
    let ptr = if clamped_len == 0 || src.ptr.is_null() {
        src.ptr
    } else {
        // SAFETY: `clamped_off <= src.len` and `elem_bytes` matches `src.header.kind`.
        unsafe { src.ptr.add(clamped_off.saturating_mul(elem_bytes)) }
    };
    let parent_hdr = if (src.header.flags & FLAG_SLICE_VIEW) != 0 {
        src.header.next
    } else if (src.header.flags & FLAG_UNMANAGED) != 0 {
        core::ptr::null_mut()
    } else {
        arr as *mut u8
    };
    let view = ObjRawVec::<u8> {
        header: ObjHeader {
            next: parent_hdr,
            kind: src.header.kind,
            flags: FLAG_UNMANAGED | FLAG_SLICE_VIEW,
            age: 0,
            _pad: 0,
            aux: src.header.aux,
        },
        ptr,
        len: clamped_len,
        cap: clamped_len,
    };
    // SAFETY: `dst_buf` is an 8-byte aligned 48-byte `StackSretBuf`.
    unsafe {
        (dst_buf as *mut ObjRawVec<u8>).write(view);
    }
    dst_buf
}

/// Commits a split view back to its source array (no-op on native/C11 in-place views).
pub fn array_split_commit(_arr: u64, _view: u64, _offset: u64) {}

/// Initializes a zero-copy non-owning read-only `ObjRawVec<u8>` (`PACKED_U8`) slice view
/// over static `bytes` (`KIND_STATIC_BYTES`) inside caller-provided `dst_buf` (`StackSretBuf(48)`).
pub unsafe fn slice_view_from_bytes(bytes_val: u64, dst_buf: u64) -> u64 {
    if bytes_val == 0 || (bytes_val & 7) != 0 || dst_buf == 0 {
        return TAG_UNIT;
    }
    // SAFETY: `bytes_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let hdr = unsafe { &*(bytes_val as *const ObjHeader) };
    if hdr.kind != KIND_STATIC_BYTES {
        return bytes_val;
    }
    // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
    let sb = unsafe { &*(bytes_val as *const StaticBytes) };
    let view = ObjRawVec::<u8> {
        header: ObjHeader {
            next: core::ptr::null_mut(),
            kind: KIND_PACKED_ARRAY,
            flags: FLAG_UNMANAGED | FLAG_SLICE_VIEW,
            age: 0,
            _pad: 0,
            aux: PACKED_U8,
        },
        ptr: sb.ptr.cast_mut(),
        len: sb.len,
        cap: sb.len,
    };
    // SAFETY: `dst_buf` is an 8-byte aligned 48-byte `StackSretBuf`.
    unsafe {
        (dst_buf as *mut ObjRawVec<u8>).write(view);
    }
    dst_buf
}

/// Initializes a zero-copy non-owning `ObjRawVec` slice view over a scalar `Sys::Buffer<T>`
/// inside caller-provided `dst_buf` (`StackSretBuf(48)`).
pub unsafe fn slice_view_from_sys_buf(handle: u64, dst_buf: u64) -> u64 {
    if dst_buf == 0 {
        return TAG_UNIT;
    }
    let hdr_ptr = decode_handle::<SysBufHeader>(handle);
    if hdr_ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
    let hdr = unsafe { &*hdr_ptr };
    let (kind, aux) = match (hdr.elem_size, hdr.elem_kind) {
        (1, 0) => (KIND_PACKED_ARRAY, PACKED_U8),
        (1, 1) => (KIND_PACKED_ARRAY, PACKED_I8),
        (2, 0) => (KIND_PACKED_ARRAY, PACKED_U16),
        (2, 1) => (KIND_PACKED_ARRAY, PACKED_I16),
        (4, 0) => (KIND_PACKED_ARRAY, PACKED_U32),
        (4, 1) => (KIND_PACKED_ARRAY, PACKED_I32),
        (4, 6) => (KIND_PACKED_ARRAY, PACKED_F32),
        (8, 2) => (KIND_FLOAT_ARRAY, 0),
        (8, 4) => (KIND_PACKED_ARRAY, PACKED_U64),
        (8, 5) => (KIND_PACKED_ARRAY, PACKED_I64),
        (8, 0) => (KIND_ARRAY, 0),
        _ => return TAG_UNIT,
    };
    let view = ObjRawVec::<u8> {
        header: ObjHeader {
            next: core::ptr::null_mut(),
            kind,
            flags: FLAG_UNMANAGED | FLAG_SLICE_VIEW,
            age: 0,
            _pad: 0,
            aux,
        },
        ptr: hdr.ptr,
        len: hdr.len,
        cap: hdr.len,
    };
    // SAFETY: `dst_buf` is an 8-byte aligned 48-byte `StackSretBuf`.
    unsafe {
        (dst_buf as *mut ObjRawVec<u8>).write(view);
    }
    dst_buf
}

/// Hardware memory barrier backing `@Sync` host synchronization.
pub fn sync_fence() -> u64 {
    fence(Ordering::SeqCst);
    TAG_UNIT
}

// ---------------------------------------------------------------------------
// Hardware atomics (`std/sys::Atomic`)
// ---------------------------------------------------------------------------

const fn rmw_ordering(code: u64) -> Ordering {
    match code {
        0 => Ordering::Relaxed,
        1 => Ordering::Acquire,
        2 => Ordering::Release,
        3 => Ordering::AcqRel,
        _ => Ordering::SeqCst,
    }
}

const fn load_ordering(code: u64) -> Ordering {
    match code {
        0 => Ordering::Relaxed,
        1 => Ordering::Acquire,
        _ => Ordering::SeqCst,
    }
}

const fn store_ordering(code: u64) -> Ordering {
    match code {
        0 => Ordering::Relaxed,
        2 => Ordering::Release,
        _ => Ordering::SeqCst,
    }
}

const ATOMIC_SLOT_LAYOUT: Layout = match Layout::from_size_align(8, 8) {
    Ok(l) => l,
    Err(_) => unreachable!(),
};

macro_rules! impl_width_atomics {
    ($bits:ident, $ty:ty, $prim:ty, $init_stack:ident, $alloc_fn:ident, $load_fn:ident, $store_fn:ident, $swap_fn:ident, $fadd_fn:ident, $fsub_fn:ident, $cas_fn:ident) => {
        #[allow(trivial_numeric_casts)]
        pub unsafe fn $init_stack(slot_buf: u64, raw_init: u64) -> u64 {
            if slot_buf == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `slot_buf` is an 8-byte aligned `StackSretBuf(8)`.
            unsafe {
                *(slot_buf as *mut u64) = 0;
                (slot_buf as *mut $ty).write(<$ty>::new(raw_init as $prim));
            }
            encode_handle(slot_buf as *mut $ty)
        }

        #[allow(trivial_numeric_casts)]
        pub fn $alloc_fn(raw_init: u64) -> u64 {
            // SAFETY: uniform 8-byte, 8-byte-aligned slot so `atomic_free` and `addr >> 3` are sound.
            let raw = unsafe { alloc(ATOMIC_SLOT_LAYOUT) };
            if raw.is_null() {
                return tag_small_int(0);
            }
            let ptr = raw.cast::<$ty>();
            // SAFETY: freshly allocated 8-byte aligned storage.
            unsafe {
                *(raw.cast::<u64>()) = 0;
                ptr.write(<$ty>::new(raw_init as $prim));
            }
            encode_handle(ptr)
        }

        pub unsafe fn $load_fn(handle: u64, ord: u64) -> u64 {
            let ptr = decode_handle::<$ty>(handle);
            if ptr.is_null() {
                return 0;
            }
            // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
            u64::from(unsafe { (*ptr).load(load_ordering(ord)) })
        }

        #[allow(trivial_numeric_casts)]
        pub unsafe fn $store_fn(handle: u64, raw_val: u64, ord: u64) {
            let ptr = decode_handle::<$ty>(handle);
            if !ptr.is_null() {
                // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
                unsafe { (*ptr).store(raw_val as $prim, store_ordering(ord)) };
            }
        }

        #[allow(trivial_numeric_casts)]
        pub unsafe fn $swap_fn(handle: u64, raw_val: u64, ord: u64) -> u64 {
            let ptr = decode_handle::<$ty>(handle);
            if ptr.is_null() {
                return 0;
            }
            // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
            u64::from(unsafe { (*ptr).swap(raw_val as $prim, rmw_ordering(ord)) })
        }

        #[allow(trivial_numeric_casts)]
        pub unsafe fn $fadd_fn(handle: u64, raw_delta: u64, ord: u64) -> u64 {
            let ptr = decode_handle::<$ty>(handle);
            if ptr.is_null() {
                return 0;
            }
            // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
            u64::from(unsafe { (*ptr).fetch_add(raw_delta as $prim, rmw_ordering(ord)) })
        }

        #[allow(trivial_numeric_casts)]
        pub unsafe fn $fsub_fn(handle: u64, raw_delta: u64, ord: u64) -> u64 {
            let ptr = decode_handle::<$ty>(handle);
            if ptr.is_null() {
                return 0;
            }
            // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
            u64::from(unsafe { (*ptr).fetch_sub(raw_delta as $prim, rmw_ordering(ord)) })
        }

        #[allow(trivial_numeric_casts)]
        pub unsafe fn $cas_fn(
            handle: u64,
            expected: u64,
            desired: u64,
            packed_orders: u64,
            out_prev: u64,
        ) -> u64 {
            let ptr = decode_handle::<$ty>(handle);
            if ptr.is_null() {
                if out_prev != 0 {
                    // SAFETY: caller-provided 8-byte out slot.
                    unsafe { *(out_prev as *mut u64) = 0 };
                }
                return TAG_FALSE;
            }
            let succ = rmw_ordering(packed_orders & 0xFF);
            let fail = load_ordering((packed_orders >> 8) & 0xFF);
            // SAFETY: `ptr` points to a live atomic cell of width `$prim`.
            match unsafe {
                (*ptr).compare_exchange(expected as $prim, desired as $prim, succ, fail)
            } {
                Ok(prev) => {
                    if out_prev != 0 {
                        // SAFETY: caller-provided 8-byte out slot.
                        unsafe { *(out_prev as *mut u64) = u64::from(prev) };
                    }
                    TAG_TRUE
                }
                Err(actual) => {
                    if out_prev != 0 {
                        // SAFETY: caller-provided 8-byte out slot.
                        unsafe { *(out_prev as *mut u64) = u64::from(actual) };
                    }
                    TAG_FALSE
                }
            }
        }
    };
}

impl_width_atomics!(
    b8,
    AtomicU8,
    u8,
    atomic_init_stack_8,
    atomic_alloc_8,
    atomic_load_8,
    atomic_store_8,
    atomic_swap_8,
    atomic_fetch_add_8,
    atomic_fetch_sub_8,
    atomic_cas_8
);
impl_width_atomics!(
    b32,
    AtomicU32,
    u32,
    atomic_init_stack_32,
    atomic_alloc_32,
    atomic_load_32,
    atomic_store_32,
    atomic_swap_32,
    atomic_fetch_add_32,
    atomic_fetch_sub_32,
    atomic_cas_32
);
impl_width_atomics!(
    b64,
    AtomicU64,
    u64,
    atomic_init_stack_64,
    atomic_alloc_64,
    atomic_load_64,
    atomic_store_64,
    atomic_swap_64,
    atomic_fetch_add_64,
    atomic_fetch_sub_64,
    atomic_cas_64
);

pub unsafe fn atomic_free(handle: u64) {
    let ptr = decode_handle::<u8>(handle);
    if !ptr.is_null() {
        // SAFETY: `ptr` was allocated with `ATOMIC_SLOT_LAYOUT`.
        unsafe { dealloc(ptr, ATOMIC_SLOT_LAYOUT) };
    }
}

pub fn atomic_fence(ord: u64) {
    fence(rmw_ordering(ord));
}

// ---------------------------------------------------------------------------
// Controlled `.bss` static critical sections & IRQ-safe byte rings (`std/sys::Static`)
// ---------------------------------------------------------------------------

static STATIC_IRQ_INIT: AtomicU8 = AtomicU8::new(0);
static mut STATIC_IRQ_LOCK: OsMutex = OsMutex::uninit();
static STATIC_IRQ_OWNER: AtomicUsize = AtomicUsize::new(0);
static STATIC_IRQ_DEPTH: AtomicU32 = AtomicU32::new(0);

fn ensure_static_irq_lock() {
    if STATIC_IRQ_INIT.load(Ordering::Acquire) == 2 {
        return;
    }
    if STATIC_IRQ_INIT
        .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    {
        // SAFETY: one-time initialization guarded by `STATIC_IRQ_INIT`.
        unsafe {
            let lock = &raw mut STATIC_IRQ_LOCK;
            (*lock).init();
        }
        STATIC_IRQ_INIT.store(2, Ordering::Release);
    } else {
        while STATIC_IRQ_INIT.load(Ordering::Acquire) != 2 {
            core::hint::spin_loop();
        }
    }
}

pub unsafe fn static_irq_enter() -> u64 {
    let tid = os::current_thread_id();
    if STATIC_IRQ_OWNER.load(Ordering::Relaxed) == tid {
        STATIC_IRQ_DEPTH.fetch_add(1, Ordering::Relaxed);
        return tag_small_int(1);
    }
    ensure_static_irq_lock();
    // SAFETY: `STATIC_IRQ_LOCK` is initialized.
    unsafe {
        let lock = &raw mut STATIC_IRQ_LOCK;
        (*lock).lock();
    }
    STATIC_IRQ_OWNER.store(tid, Ordering::Relaxed);
    STATIC_IRQ_DEPTH.store(1, Ordering::Relaxed);
    tag_small_int(0)
}

pub unsafe fn static_irq_exit(state: u64) {
    let was_nested = untag_small_int(state).unwrap_or(0) != 0;
    let prev = STATIC_IRQ_DEPTH.fetch_sub(1, Ordering::Relaxed);
    if !was_nested || prev <= 1 {
        STATIC_IRQ_OWNER.store(0, Ordering::Relaxed);
        // SAFETY: caller holds `STATIC_IRQ_LOCK`.
        unsafe {
            let lock = &raw mut STATIC_IRQ_LOCK;
            (*lock).unlock();
        }
    }
}

pub fn static_critical_addr(cell: u64) -> u64 {
    let ptr = decode_handle::<u8>(cell);
    if ptr.is_null() {
        TAG_UNIT
    } else {
        ptr as usize as u64
    }
}

pub unsafe fn static_critical_get(cell: u64, out_buf: u64) -> u64 {
    let ptr = decode_handle::<u8>(cell);
    if ptr.is_null() {
        return TAG_UNIT;
    }
    // SAFETY: acquires global reentrant critical section.
    let st = unsafe { static_irq_enter() };
    let out = if out_buf == 0 {
        // SAFETY: scalar `.bss` slot stores one 64-bit word.
        unsafe { *(ptr as *const u64) }
    } else {
        // SAFETY: flat-record `.bss` slot starts with `ObjSeqHeader` and `out_buf` is sized by `flat_sret_bytes`.
        unsafe { sret_copy(out_buf as *mut u8, ptr as usize as u64) }
    };
    // SAFETY: releases matching critical section.
    unsafe { static_irq_exit(st) };
    out
}

pub unsafe fn static_critical_set(cell: u64, val: u64, is_record: u64) {
    let ptr = decode_handle::<u8>(cell);
    if ptr.is_null() {
        return;
    }
    // SAFETY: acquires global reentrant critical section.
    let st = unsafe { static_irq_enter() };
    if is_record == 0 {
        // SAFETY: scalar `.bss` slot stores one 64-bit word.
        unsafe {
            *(ptr as *mut u64) = val;
        }
    } else if val != 0 && (val & 7) == 0 {
        // SAFETY: both `ptr` and `val` are `ObjSeqHeader` records of identical field count.
        unsafe {
            let dst_hdr = &*(ptr as *const ObjSeqHeader);
            let src_hdr = &*(val as *const ObjSeqHeader);
            let count = dst_hdr.len.min(src_hdr.len);
            let dst_fields = ptr.add(core::mem::size_of::<ObjSeqHeader>()).cast::<u64>();
            let src_fields = (val as *const u8)
                .add(core::mem::size_of::<ObjSeqHeader>())
                .cast::<u64>();
            core::ptr::copy_nonoverlapping(src_fields, dst_fields, count);
        }
    }
    // SAFETY: releases matching critical section.
    unsafe { static_irq_exit(st) };
}

#[repr(C, align(8))]
pub(crate) struct StaticIrqRing {
    pub(crate) data: *mut u8,
    pub(crate) cap: u32,
    pub(crate) head: u32,
    pub(crate) tail: u32,
    pub(crate) len: u32,
}

pub unsafe fn static_ring_push(ring_h: u64, byte_v: u64) -> u64 {
    let ptr = decode_handle::<StaticIrqRing>(ring_h);
    if ptr.is_null() {
        return TAG_FALSE;
    }
    let b = untag_small_int(byte_v).unwrap_or(0) as u8;
    // SAFETY: acquires critical section protecting `StaticIrqRing`.
    let st = unsafe { static_irq_enter() };
    let pushed = unsafe {
        let r = &mut *ptr;
        if r.data.is_null() || r.cap == 0 || r.len >= r.cap {
            false
        } else {
            r.data.add(r.tail as usize).write(b);
            let next = r.tail + 1;
            r.tail = if next == r.cap { 0 } else { next };
            r.len += 1;
            true
        }
    };
    // SAFETY: releases critical section.
    unsafe { static_irq_exit(st) };
    if pushed { TAG_TRUE } else { TAG_FALSE }
}

pub unsafe fn static_ring_pop(ring_h: u64) -> u64 {
    let ptr = decode_handle::<StaticIrqRing>(ring_h);
    if ptr.is_null() {
        return tag_small_int(-1);
    }
    // SAFETY: acquires critical section protecting `StaticIrqRing`.
    let st = unsafe { static_irq_enter() };
    let out = unsafe {
        let r = &mut *ptr;
        if r.data.is_null() || r.cap == 0 || r.len == 0 {
            -1i64
        } else {
            let b = r.data.add(r.head as usize).read();
            let next = r.head + 1;
            r.head = if next == r.cap { 0 } else { next };
            r.len -= 1;
            i64::from(b)
        }
    };
    // SAFETY: releases critical section.
    unsafe { static_irq_exit(st) };
    tag_small_int(out)
}

pub unsafe fn static_ring_len(ring_h: u64) -> u64 {
    let ptr = decode_handle::<StaticIrqRing>(ring_h);
    if ptr.is_null() {
        return tag_small_int(0);
    }
    // SAFETY: acquires critical section protecting `StaticIrqRing`.
    let st = unsafe { static_irq_enter() };
    let n = unsafe { (*ptr).len };
    // SAFETY: releases critical section.
    unsafe { static_irq_exit(st) };
    tag_small_int(i64::from(n))
}

// ---------------------------------------------------------------------------
// Fork-join OS worker pool (`Parallel::join`)
// ---------------------------------------------------------------------------

pub fn par_available() -> u64 {
    tag_small_int(os::available_parallelism().max(1) as i64)
}

const TASK_QUEUED: u8 = 0;
const TASK_CLAIMED: u8 = 1;
const TASK_DONE: u8 = 2;

#[repr(C)]
struct ParTask {
    fn_ptr: u64,
    env: u64,
    out_buf: u64,
    sret_flag: bool,
    is_thunk: bool,
    state: AtomicU8,
    done_mu: OsMutex,
    done_cv: OsCondvar,
    unwinding: u8,
    panic_ptr: *const u8,
    panic_len: usize,
}

/// Invoke a single compiled branch with the existing binary fork ABI.
///
/// # Safety
/// `rt` must point to the branch's exclusive runtime. The exposed code
/// address must implement the indicated ABI for `R`, with a live `env`.
/// A nonzero output address must point to a distinct, aligned parent slot,
/// including the full trailing return buffer when `sret_flag` is set.
#[inline]
pub unsafe fn run_par_branch<R>(
    rt: *mut R,
    fn_ptr: u64,
    env: u64,
    out_buf: u64,
    sret_flag: bool,
    is_thunk: bool,
) {
    type Thunk<R> = unsafe extern "C" fn(*mut R, u64, u64) -> u64;
    type Zero<R> = unsafe extern "C" fn(*mut R, u64) -> u64;
    let code = core::ptr::with_exposed_provenance::<()>(fn_ptr as usize);
    let val = if is_thunk {
        let sret = if sret_flag {
            out_buf.wrapping_add(8)
        } else {
            0
        };
        // SAFETY: the thunk flag identifies the three-argument ABI.
        let run = unsafe { core::mem::transmute::<*const (), Thunk<R>>(code) };
        // SAFETY: the caller supplies the environment and return buffer.
        unsafe { run(rt, env, sret) }
    } else {
        // SAFETY: without the thunk flag the code takes just runtime and environment.
        let run = unsafe { core::mem::transmute::<*const (), Zero<R>>(code) };
        // SAFETY: the same exclusive-runtime and environment contract applies.
        unsafe { run(rt, env) }
    };
    if out_buf != 0 {
        let output = core::ptr::with_exposed_provenance_mut::<u64>(out_buf as usize);
        // SAFETY: the caller reserved at least one aligned return word.
        unsafe { output.write(val) };
    }
}

const POOL_CAP: usize = 256;

struct ParPool {
    mu: OsMutex,
    cv: OsCondvar,
    ring: [*mut ParTask; POOL_CAP],
    head: usize,
    tail: usize,
    len: usize,
    workers: usize,
}

static POOL_INIT: AtomicU8 = AtomicU8::new(0); // 0 = uninit, 1 = initializing, 2 = ready
static mut POOL: ParPool = ParPool {
    mu: OsMutex::uninit(),
    cv: OsCondvar::uninit(),
    ring: [core::ptr::null_mut(); POOL_CAP],
    head: 0,
    tail: 0,
    len: 0,
    workers: 0,
};

#[inline]
unsafe fn pool_mut() -> &'static mut ParPool {
    let p = core::ptr::addr_of_mut!(POOL);
    unsafe { &mut *p }
}

#[inline]
unsafe fn pool_ref() -> &'static ParPool {
    let p = core::ptr::addr_of!(POOL);
    unsafe { &*p }
}

unsafe extern "C" fn par_worker_loop(_arg: *mut c_void) -> *mut c_void {
    loop {
        let task_ptr = unsafe {
            let pool = core::ptr::addr_of_mut!(POOL);
            (*pool).mu.lock();
            #[allow(
                clippy::while_immutable_condition,
                reason = "condition is mutated by producer threads while condvar wait releases the lock"
            )]
            while (*pool).len == 0 {
                (*pool).cv.wait(&(*pool).mu);
            }
            let head = (*pool).head;
            let ptr = (*pool)
                .ring
                .get_mut(head)
                .map_or(core::ptr::null_mut(), |slot| {
                    core::mem::replace(slot, core::ptr::null_mut())
                });
            (*pool).head = (head + 1) % POOL_CAP;
            (*pool).len -= 1;
            if !ptr.is_null() {
                (*ptr).state.store(TASK_CLAIMED, Ordering::Release);
            }
            (*pool).mu.unlock();
            ptr
        };
        if task_ptr.is_null() {
            continue;
        }
        // SAFETY: `task_ptr` was uniquely popped under `pool.mu`, so parent MUST wait for `TASK_DONE`.
        let task = unsafe { &mut *task_ptr };
        let mut worker_rt = CoreRuntime::default();
        // SAFETY: `task` fields remain valid until we set `TASK_DONE` and signal.
        unsafe {
            run_par_branch(
                &raw mut worker_rt,
                task.fn_ptr,
                task.env,
                task.out_buf,
                task.sret_flag,
                task.is_thunk,
            );
        }
        task.unwinding = worker_rt.unwinding;
        task.panic_ptr = worker_rt.panic_ptr;
        task.panic_len = worker_rt.panic_len;
        unsafe {
            task.done_mu.lock();
            task.state.store(TASK_DONE, Ordering::Release);
            task.done_cv.signal();
            task.done_mu.unlock();
        }
    }
}

fn ensure_pool() -> usize {
    if POOL_INIT.load(Ordering::Acquire) == 2 {
        // SAFETY: initialized once before `POOL_INIT` transitions to 2.
        return unsafe { pool_ref().workers };
    }
    if POOL_INIT
        .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
        .is_ok()
    {
        // SAFETY: exclusive initializer.
        unsafe {
            let pool = pool_mut();
            pool.mu.init();
            pool.cv.init();
            let target = os::available_parallelism().saturating_sub(1).clamp(1, 15);
            let mut spawned = 0usize;
            for _ in 0..target {
                if os::spawn_detached(par_worker_loop, core::ptr::null_mut()) {
                    spawned += 1;
                }
            }
            pool.workers = spawned;
        }
        POOL_INIT.store(2, Ordering::Release);
    } else {
        while POOL_INIT.load(Ordering::Acquire) != 2 {
            core::hint::spin_loop();
        }
    }
    // SAFETY: initialized once before `POOL_INIT == 2`.
    unsafe { pool_ref().workers }
}

/// Executes `left` and `right` in parallel on the OS worker pool (with work-stealing inline
/// fallback on queue saturation), always waiting for both branches to exit before returning
/// or propagating any panic/OOM unwind.
#[allow(clippy::too_many_arguments)]
pub unsafe fn par_join_nogc(
    rt: *mut CoreRuntime,
    left_fn: u64,
    left_env: u64,
    left_buf: u64,
    right_fn: u64,
    right_env: u64,
    right_buf: u64,
    flags: u64,
) -> u64 {
    let l_sret = (flags & 1) != 0;
    let r_sret = (flags & 2) != 0;
    let l_thunk = (flags & 4) != 0;
    let r_thunk = (flags & 8) != 0;

    let workers = ensure_pool();
    if workers > 0 {
        let mut task = ParTask {
            fn_ptr: right_fn,
            env: right_env,
            out_buf: right_buf,
            sret_flag: r_sret,
            is_thunk: r_thunk,
            state: AtomicU8::new(TASK_QUEUED),
            done_mu: OsMutex::uninit(),
            done_cv: OsCondvar::uninit(),
            unwinding: UNWIND_NONE,
            panic_ptr: core::ptr::null(),
            panic_len: 0,
        };
        // SAFETY: initialize task sync primitives on stack before publishing pointer.
        unsafe {
            task.done_mu.init();
            task.done_cv.init();
        }
        let task_ptr = &raw mut task;
        let queued = unsafe {
            let pool = pool_mut();
            pool.mu.lock();
            let ok = if pool.len < POOL_CAP
                && let Some(slot) = pool.ring.get_mut(pool.tail)
            {
                *slot = task_ptr;
                pool.tail = (pool.tail + 1) % POOL_CAP;
                pool.len += 1;
                pool.cv.signal();
                true
            } else {
                false
            };
            pool.mu.unlock();
            ok
        };
        if queued {
            // Run `left` on the calling thread while a worker runs `right`.
            // SAFETY: caller provides valid `rt`, `left_fn`, `left_env`, `left_buf`.
            unsafe {
                run_par_branch(rt, left_fn, left_env, left_buf, l_sret, l_thunk);
            }
            // Atomically check under `pool.mu` whether `task_ptr` is still unclaimed in `pool.ring`.
            // If so, remove it under `pool.mu` so no worker can ever observe `task_ptr`, and run
            // `right` inline (work-stealing fallback that prevents pool deadlock on deep recursion).
            let stolen = unsafe {
                let pool = pool_mut();
                pool.mu.lock();
                let mut found = false;
                for i in 0..pool.len {
                    let idx = (pool.head + i) % POOL_CAP;
                    if let Some(slot) = pool.ring.get_mut(idx)
                        && *slot == task_ptr
                    {
                        *slot = core::ptr::null_mut();
                        found = true;
                        break;
                    }
                }
                pool.mu.unlock();
                found
            };
            if stolen {
                let mut right_rt = CoreRuntime::default();
                unsafe {
                    run_par_branch(
                        &raw mut right_rt,
                        right_fn,
                        right_env,
                        right_buf,
                        r_sret,
                        r_thunk,
                    );
                }
                if !rt.is_null()
                    && unsafe { (*rt).unwinding == UNWIND_NONE }
                    && right_rt.unwinding != UNWIND_NONE
                {
                    unsafe {
                        (*rt).unwinding = right_rt.unwinding;
                        (*rt).panic_ptr = right_rt.panic_ptr;
                        (*rt).panic_len = right_rt.panic_len;
                    }
                }
            } else {
                // A worker popped `task_ptr`: MUST wait until `TASK_DONE` even if `left` panicked!
                unsafe {
                    task.done_mu.lock();
                    while task.state.load(Ordering::Acquire) != TASK_DONE {
                        task.done_cv.wait(&task.done_mu);
                    }
                    task.done_mu.unlock();
                }
                if !rt.is_null()
                    && unsafe { (*rt).unwinding == UNWIND_NONE }
                    && task.unwinding != UNWIND_NONE
                {
                    unsafe {
                        (*rt).unwinding = task.unwinding;
                        (*rt).panic_ptr = task.panic_ptr;
                        (*rt).panic_len = task.panic_len;
                    }
                }
            }
            unsafe {
                task.done_cv.destroy();
                task.done_mu.destroy();
            }
            return TAG_UNIT;
        }
        unsafe {
            task.done_cv.destroy();
            task.done_mu.destroy();
        }
    }

    // Sequential fallback (queue saturated or thread spawn unavailable): still runs both
    // branches to completion and preserves `left`'s unwind if both unwind.
    unsafe {
        run_par_branch(rt, left_fn, left_env, left_buf, l_sret, l_thunk);
    }
    let mut right_rt = CoreRuntime::default();
    unsafe {
        run_par_branch(
            &raw mut right_rt,
            right_fn,
            right_env,
            right_buf,
            r_sret,
            r_thunk,
        );
    }
    if !rt.is_null()
        && unsafe { (*rt).unwinding == UNWIND_NONE }
        && right_rt.unwinding != UNWIND_NONE
    {
        unsafe {
            (*rt).unwinding = right_rt.unwinding;
            (*rt).panic_ptr = right_rt.panic_ptr;
            (*rt).panic_len = right_rt.panic_len;
        }
    }
    TAG_UNIT
}

// ---------------------------------------------------------------------------
// Global sync object registry (so `lang-rt` GC marks values stored in Mutex/Channel)
// ---------------------------------------------------------------------------

static REGISTRY_LOCK: AtomicBool = AtomicBool::new(false);
static mut MUTEX_HEAD: *mut MutexBox = core::ptr::null_mut();

fn lock_registry() {
    while REGISTRY_LOCK
        .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
        .is_err()
    {
        core::hint::spin_loop();
    }
}

fn unlock_registry() {
    REGISTRY_LOCK.store(false, Ordering::Release);
}

/// Visits every live 64-bit `Value` currently stored inside active `Mutex`es and `Channel`s
/// so `lang-rt`'s garbage collector keeps them rooted across GC cycles.
pub unsafe fn visit_sync_roots(mut visitor: impl FnMut(u64)) {
    lock_registry();
    // SAFETY: guarded by `REGISTRY_LOCK`.
    unsafe {
        let mut m = MUTEX_HEAD;
        while !m.is_null() {
            let mb = &*m;
            if mb.payload_bytes == 0 {
                visitor(mb.value);
            }
            m = mb.reg_next;
        }
    }
    unlock_registry();

    // Scan live channels via the generational slot table (`CHAN_TABLE` -> `ch.mu`).
    with_chan_table(|tbl| {
        if tbl.slots.is_null() {
            return;
        }
        // SAFETY: `tbl.slots` holds `tbl.len` initialized `ChanSlot`s under `CHAN_TABLE` lock.
        unsafe {
            for idx in 0..tbl.len {
                let slot = &*tbl.slots.add(idx);
                if slot.state != ChanSlotState::Live || slot.ptr.is_null() {
                    continue;
                }
                let ch = &*slot.ptr;
                ch.mu.lock();
                {
                    let inner = &*ch.inner.get();
                    if inner.elem_bytes == 0 && !inner.slots.is_null() && inner.cap > 0 {
                        for i in 0..inner.len {
                            let pos = (inner.head + i) % inner.cap;
                            visitor(*inner.slots.add(pos));
                        }
                    }
                }
                ch.mu.unlock();
            }
        }
    });
}

// ---------------------------------------------------------------------------
// `Sync::Mutex`
// ---------------------------------------------------------------------------

#[repr(C, align(8))]
struct MutexBox {
    mu: OsMutex,
    payload_bytes: usize,
    value: u64,
    storage: *mut u8,
    reg_prev: *mut MutexBox,
    reg_next: *mut MutexBox,
}

pub unsafe fn mutex_new(init_val: u64, payload_bytes: u64) -> u64 {
    let pbytes = payload_bytes as usize;
    let ptr = unsafe { alloc(Layout::new::<MutexBox>()) }.cast::<MutexBox>();
    if ptr.is_null() {
        return tag_small_int(0);
    }
    let storage = if pbytes > 0 {
        let Ok(lay) = Layout::from_size_align(pbytes, 8) else {
            unsafe { dealloc(ptr.cast::<u8>(), Layout::new::<MutexBox>()) };
            return tag_small_int(0);
        };
        let buf = unsafe { alloc(lay) };
        if buf.is_null() {
            unsafe { dealloc(ptr.cast::<u8>(), Layout::new::<MutexBox>()) };
            return tag_small_int(0);
        }
        buf
    } else {
        core::ptr::null_mut()
    };
    let stored = if pbytes > 0 {
        unsafe { sret_copy(storage, init_val) }
    } else {
        init_val
    };
    unsafe {
        ptr.write(MutexBox {
            mu: OsMutex::uninit(),
            payload_bytes: pbytes,
            value: stored,
            storage,
            reg_prev: core::ptr::null_mut(),
            reg_next: core::ptr::null_mut(),
        });
        (*ptr).mu.init();
    }
    lock_registry();
    unsafe {
        let old_head = MUTEX_HEAD;
        (*ptr).reg_next = old_head;
        if !old_head.is_null() {
            (*old_head).reg_prev = ptr;
        }
        MUTEX_HEAD = ptr;
    }
    unlock_registry();
    encode_handle(ptr)
}

pub unsafe fn mutex_lock(handle: u64) -> u64 {
    let ptr = decode_handle::<MutexBox>(handle);
    if ptr.is_null() {
        return TAG_UNIT;
    }
    unsafe {
        (*ptr).mu.lock();
        (*ptr).value
    }
}

pub unsafe fn mutex_try_lock(handle: u64, out_val: u64) -> u64 {
    let ptr = decode_handle::<MutexBox>(handle);
    if ptr.is_null() {
        return TAG_FALSE;
    }
    unsafe {
        if (*ptr).mu.try_lock() {
            if out_val != 0 {
                *(out_val as *mut u64) = (*ptr).value;
            }
            TAG_TRUE
        } else {
            TAG_FALSE
        }
    }
}

pub unsafe fn mutex_unlock(handle: u64) {
    let ptr = decode_handle::<MutexBox>(handle);
    if !ptr.is_null() {
        unsafe { (*ptr).mu.unlock() };
    }
}

pub unsafe fn mutex_set(handle: u64, new_val: u64) {
    let ptr = decode_handle::<MutexBox>(handle);
    if ptr.is_null() {
        return;
    }
    unsafe {
        (*ptr).mu.lock();
        if (*ptr).payload_bytes > 0 {
            (*ptr).value = sret_copy((*ptr).storage, new_val);
        } else {
            (*ptr).value = new_val;
        }
        (*ptr).mu.unlock();
    }
}

pub unsafe fn mutex_free(handle: u64) {
    let ptr = decode_handle::<MutexBox>(handle);
    if ptr.is_null() {
        return;
    }
    lock_registry();
    unsafe {
        let prev = (*ptr).reg_prev;
        let next = (*ptr).reg_next;
        if !prev.is_null() {
            (*prev).reg_next = next;
        } else if MUTEX_HEAD == ptr {
            MUTEX_HEAD = next;
        }
        if !next.is_null() {
            (*next).reg_prev = prev;
        }
    }
    unlock_registry();
    unsafe {
        (*ptr).mu.destroy();
        if (*ptr).payload_bytes > 0
            && !(*ptr).storage.is_null()
            && let Ok(lay) = Layout::from_size_align((*ptr).payload_bytes, 8)
        {
            dealloc((*ptr).storage, lay);
        }
        dealloc(ptr.cast::<u8>(), Layout::new::<MutexBox>());
    }
}

// ---------------------------------------------------------------------------
// `Sync::Channel` (bounded MPMC ring buffer with generational handle table)
// ---------------------------------------------------------------------------

const CHAN_SLOT_BITS: u32 = 20;
const CHAN_MAX_SLOTS: usize = 1usize << CHAN_SLOT_BITS;
const CHAN_SLOT_MASK: u64 = (1u64 << CHAN_SLOT_BITS) - 1;
const CHAN_GEN_BITS: u32 = 42;
const CHAN_GEN_MASK: u64 = (1u64 << CHAN_GEN_BITS) - 1;

#[inline]
fn encode_chan_handle(slot_idx: usize, generation: u64) -> u64 {
    let raw =
        ((generation & CHAN_GEN_MASK) << CHAN_SLOT_BITS) | ((slot_idx as u64) & CHAN_SLOT_MASK);
    tag_small_int(raw as i64)
}

#[inline]
fn decode_chan_handle(handle: u64) -> Option<(usize, u64)> {
    let raw_i = untag_small_int(handle)?;
    if raw_i <= 0 {
        return None;
    }
    let raw = raw_i as u64;
    let slot_idx = (raw & CHAN_SLOT_MASK) as usize;
    let generation = (raw >> CHAN_SLOT_BITS) & CHAN_GEN_MASK;
    if generation == 0 {
        return None;
    }
    Some((slot_idx, generation))
}

#[inline]
fn bump_chan_gen(generation: u64) -> u64 {
    let next = (generation + 1) & CHAN_GEN_MASK;
    if next == 0 { 1 } else { next }
}

struct ChanInner {
    slots: *mut u64,
    slot_flags: *mut u8,
    storage: *mut u8,
    cap: usize,
    elem_bytes: usize,
    head: usize,
    tail: usize,
    len: usize,
    tx_closed: bool,
    rx_closed: bool,
}

#[repr(C, align(8))]
struct ChanRing {
    mu: OsMutex,
    not_full: OsCondvar,
    not_empty: OsCondvar,
    inner: core::cell::UnsafeCell<ChanInner>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
enum ChanSlotState {
    Free = 0,
    Live = 1,
    Closing = 2,
}

struct ChanSlot {
    generation: u64,
    state: ChanSlotState,
    in_flight: usize,
    next_free: usize,
    ptr: *mut ChanRing,
}

struct ChanTable {
    slots: *mut ChanSlot,
    cap: usize,
    len: usize,
    free_head: usize,
}

// SAFETY: `ChanTable` is only accessed while holding the global `CHAN_TABLE` mutex.
unsafe impl Send for ChanTable {}

impl ChanTable {
    const fn new() -> Self {
        Self {
            slots: core::ptr::null_mut(),
            cap: 0,
            len: 0,
            free_head: usize::MAX,
        }
    }

    fn alloc_slot(&mut self, ptr: *mut ChanRing) -> Option<(usize, u64)> {
        if self.free_head != usize::MAX {
            let idx = self.free_head;
            // SAFETY: `idx < self.len <= self.cap` and `self.slots` is non-null.
            let slot = unsafe { &mut *self.slots.add(idx) };
            self.free_head = slot.next_free;
            slot.state = ChanSlotState::Live;
            slot.in_flight = 0;
            slot.next_free = usize::MAX;
            slot.ptr = ptr;
            return Some((idx, slot.generation));
        }
        if self.len >= CHAN_MAX_SLOTS {
            return None;
        }
        if self.len == self.cap {
            let new_cap = if self.cap == 0 {
                16
            } else {
                self.cap.saturating_mul(2).min(CHAN_MAX_SLOTS)
            };
            if new_cap <= self.cap {
                return None;
            }
            let new_lay = Layout::array::<ChanSlot>(new_cap).ok()?;
            // SAFETY: `new_cap >= 16`, so `new_lay.size() > 0`.
            let new_buf = unsafe { alloc(new_lay) }.cast::<ChanSlot>();
            if new_buf.is_null() {
                return None;
            }
            if !self.slots.is_null() && self.len > 0 {
                // SAFETY: `new_buf` is newly allocated for `new_cap > self.len` slots.
                unsafe {
                    core::ptr::copy_nonoverlapping(self.slots, new_buf, self.len);
                }
            }
            if !self.slots.is_null()
                && let Ok(old_lay) = Layout::array::<ChanSlot>(self.cap)
            {
                // SAFETY: `self.slots` was allocated with `old_lay`.
                unsafe { dealloc(self.slots.cast::<u8>(), old_lay) };
            }
            self.slots = new_buf;
            self.cap = new_cap;
        }
        let idx = self.len;
        self.len += 1;
        // SAFETY: `idx < self.cap` and `self.slots` is non-null.
        unsafe {
            self.slots.add(idx).write(ChanSlot {
                generation: 1,
                state: ChanSlotState::Live,
                in_flight: 0,
                next_free: usize::MAX,
                ptr,
            });
        }
        Some((idx, 1))
    }
}

#[cfg(not(all(feature = "no-std", unix)))]
static CHAN_TABLE: std::sync::Mutex<ChanTable> = std::sync::Mutex::new(ChanTable::new());

#[cfg(not(all(feature = "no-std", unix)))]
fn with_chan_table<R>(f: impl FnOnce(&mut ChanTable) -> R) -> R {
    let mut guard = CHAN_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    f(&mut guard)
}

#[cfg(all(feature = "no-std", unix))]
struct NoStdChanTableLock {
    init_state: core::sync::atomic::AtomicU8,
    mu: OsMutex,
    table: core::cell::UnsafeCell<ChanTable>,
}

#[cfg(all(feature = "no-std", unix))]
// SAFETY: access to `table` is serialized by `mu` once `init_state == 2`.
unsafe impl Sync for NoStdChanTableLock {}

#[cfg(all(feature = "no-std", unix))]
static CHAN_TABLE: NoStdChanTableLock = NoStdChanTableLock {
    init_state: core::sync::atomic::AtomicU8::new(0),
    mu: OsMutex::uninit(),
    table: core::cell::UnsafeCell::new(ChanTable::new()),
};

#[cfg(all(feature = "no-std", unix))]
fn with_chan_table<R>(f: impl FnOnce(&mut ChanTable) -> R) -> R {
    if CHAN_TABLE.init_state.load(Ordering::Acquire) != 2 {
        if CHAN_TABLE
            .init_state
            .compare_exchange(0, 1, Ordering::AcqRel, Ordering::Acquire)
            .is_ok()
        {
            // SAFETY: single initializer thread runs `pthread_mutex_init` once.
            unsafe { CHAN_TABLE.mu.init() };
            CHAN_TABLE.init_state.store(2, Ordering::Release);
        } else {
            while CHAN_TABLE.init_state.load(Ordering::Acquire) != 2 {
                core::hint::spin_loop();
            }
        }
    }
    // SAFETY: `mu` is initialized and serializes mutable access to `table`.
    unsafe {
        CHAN_TABLE.mu.lock();
        let res = f(&mut *CHAN_TABLE.table.get());
        CHAN_TABLE.mu.unlock();
        res
    }
}

unsafe fn chan_destroy(ptr: *mut ChanRing) {
    unsafe {
        (*ptr).not_full.destroy();
        (*ptr).not_empty.destroy();
        (*ptr).mu.destroy();
        let inner = &mut *(*ptr).inner.get();
        let cap = inner.cap;
        if !inner.slots.is_null()
            && let Ok(lay) = Layout::from_size_align(cap.saturating_mul(8).max(1), 8)
        {
            dealloc(inner.slots.cast::<u8>(), lay);
        }
        if !inner.slot_flags.is_null()
            && let Ok(lay) = Layout::from_size_align(cap.max(1), 1)
        {
            dealloc(inner.slot_flags, lay);
        }
        if inner.elem_bytes > 0
            && !inner.storage.is_null()
            && let Ok(lay) = Layout::from_size_align(cap.saturating_mul(inner.elem_bytes), 8)
        {
            dealloc(inner.storage, lay);
        }
        dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
    }
}

fn chan_acquire(handle: u64) -> Option<(usize, *const ChanRing)> {
    let (slot_idx, generation) = decode_chan_handle(handle)?;
    with_chan_table(|tbl| {
        if tbl.slots.is_null() || slot_idx >= tbl.len {
            return None;
        }
        // SAFETY: `slot_idx < tbl.len` under `CHAN_TABLE` lock.
        let slot = unsafe { &mut *tbl.slots.add(slot_idx) };
        if slot.state != ChanSlotState::Live || slot.generation != generation || slot.ptr.is_null()
        {
            return None;
        }
        slot.in_flight += 1;
        Some((slot_idx, slot.ptr as *const ChanRing))
    })
}

fn chan_release(slot_idx: usize) {
    let to_destroy = with_chan_table(|tbl| {
        if tbl.slots.is_null() || slot_idx >= tbl.len {
            return core::ptr::null_mut();
        }
        // SAFETY: `slot_idx < tbl.len` under `CHAN_TABLE` lock.
        let slot = unsafe { &mut *tbl.slots.add(slot_idx) };
        slot.in_flight = slot.in_flight.saturating_sub(1);
        if slot.state == ChanSlotState::Closing && slot.in_flight == 0 {
            let ptr = slot.ptr;
            slot.ptr = core::ptr::null_mut();
            slot.state = ChanSlotState::Free;
            slot.generation = bump_chan_gen(slot.generation);
            slot.next_free = tbl.free_head;
            tbl.free_head = slot_idx;
            ptr
        } else {
            core::ptr::null_mut()
        }
    });
    if !to_destroy.is_null() {
        // SAFETY: `in_flight == 0` and slot is now `Free` with bumped generation; no other thread holds `ptr`.
        unsafe { chan_destroy(to_destroy) };
    }
}

pub unsafe fn chan_new(cap_val: u64, elem_bytes: u64) -> u64 {
    let Some(cap_i64) = untag_small_int(cap_val) else {
        return tag_small_int(0);
    };
    if cap_i64 <= 0 {
        return tag_small_int(0);
    }
    let cap = cap_i64 as usize;
    let ebytes = elem_bytes as usize;
    let ptr = unsafe { alloc(Layout::new::<ChanRing>()) }.cast::<ChanRing>();
    if ptr.is_null() {
        return tag_small_int(0);
    }
    let Some(slots_bytes) = cap.checked_mul(8) else {
        unsafe { dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>()) };
        return tag_small_int(0);
    };
    let Ok(slots_lay) = Layout::from_size_align(slots_bytes, 8) else {
        unsafe { dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>()) };
        return tag_small_int(0);
    };
    let slots = unsafe { alloc(slots_lay) }.cast::<u64>();
    if slots.is_null() {
        unsafe { dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>()) };
        return tag_small_int(0);
    }
    let Ok(flags_lay) = Layout::from_size_align(cap, 1) else {
        unsafe {
            dealloc(slots.cast::<u8>(), slots_lay);
            dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
        }
        return tag_small_int(0);
    };
    let slot_flags = unsafe { alloc(flags_lay) };
    if slot_flags.is_null() {
        unsafe {
            dealloc(slots.cast::<u8>(), slots_lay);
            dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
        }
        return tag_small_int(0);
    }
    let storage = if ebytes > 0 {
        let Some(total) = cap.checked_mul(ebytes) else {
            unsafe {
                dealloc(slot_flags, flags_lay);
                dealloc(slots.cast::<u8>(), slots_lay);
                dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
            }
            return tag_small_int(0);
        };
        let Ok(st_lay) = Layout::from_size_align(total, 8) else {
            unsafe {
                dealloc(slot_flags, flags_lay);
                dealloc(slots.cast::<u8>(), slots_lay);
                dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
            }
            return tag_small_int(0);
        };
        let buf = unsafe { alloc(st_lay) };
        if buf.is_null() {
            unsafe {
                dealloc(slot_flags, flags_lay);
                dealloc(slots.cast::<u8>(), slots_lay);
                dealloc(ptr.cast::<u8>(), Layout::new::<ChanRing>());
            }
            return tag_small_int(0);
        }
        buf
    } else {
        core::ptr::null_mut()
    };
    unsafe {
        ptr.write(ChanRing {
            mu: OsMutex::uninit(),
            not_full: OsCondvar::uninit(),
            not_empty: OsCondvar::uninit(),
            inner: core::cell::UnsafeCell::new(ChanInner {
                slots,
                slot_flags,
                storage,
                cap,
                elem_bytes: ebytes,
                head: 0,
                tail: 0,
                len: 0,
                tx_closed: false,
                rx_closed: false,
            }),
        });
        (*ptr).mu.init();
        (*ptr).not_full.init();
        (*ptr).not_empty.init();
    }
    let Some((slot_idx, generation)) = with_chan_table(|tbl| tbl.alloc_slot(ptr)) else {
        unsafe { chan_destroy(ptr) };
        return tag_small_int(0);
    };
    encode_chan_handle(slot_idx, generation)
}

/// Sends `val` into channel `handle`. Returns tagged SmallInt: `0` = Ok, `1` = Full, `2` = Closed.
pub unsafe fn chan_send(handle: u64, val: u64, mode_flags: u64) -> u64 {
    let Some((slot_idx, ptr)) = chan_acquire(handle) else {
        return tag_small_int(2);
    };
    let is_try = (mode_flags & 1) != 0;
    let is_new = (mode_flags & 2) != 0;
    let status = unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        loop {
            let inner = &mut *ch.inner.get();
            if inner.rx_closed || inner.tx_closed {
                ch.mu.unlock();
                break tag_small_int(2);
            }
            if inner.len < inner.cap {
                let tail = inner.tail;
                let stored = if inner.elem_bytes > 0 {
                    sret_copy(inner.storage.add(tail * inner.elem_bytes), val)
                } else {
                    val
                };
                *inner.slots.add(tail) = stored;
                *inner.slot_flags.add(tail) = u8::from(is_new);
                inner.tail = (tail + 1) % inner.cap;
                inner.len += 1;
                ch.not_empty.signal();
                ch.mu.unlock();
                break tag_small_int(0);
            }
            if is_try {
                ch.mu.unlock();
                break tag_small_int(1);
            }
            // Drop `&mut ChanInner` before sleeping on condvar (zero aliasing UB under Miri).
            ch.not_full.wait(&ch.mu);
        }
    };
    chan_release(slot_idx);
    status
}

/// Receives from channel `handle` into `out_buf`.
/// Returns `(status_small_int, was_new_flag)`: status `0` = Ok, `1` = Empty, `2` = Closed.
pub unsafe fn chan_recv_raw(handle: u64, out_buf: u64, mode_flags: u64) -> (u64, bool) {
    let Some((slot_idx, ptr)) = chan_acquire(handle) else {
        return (tag_small_int(2), false);
    };
    let is_try = (mode_flags & 1) != 0;
    let res = unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        loop {
            let inner = &mut *ch.inner.get();
            if inner.rx_closed {
                ch.mu.unlock();
                break (tag_small_int(2), false);
            }
            if inner.len > 0 {
                let head = inner.head;
                let raw_val = *inner.slots.add(head);
                let was_new = *inner.slot_flags.add(head) != 0;
                let out_val = if inner.elem_bytes > 0 && out_buf != 0 {
                    sret_copy((out_buf as *mut u8).add(8), raw_val)
                } else {
                    raw_val
                };
                if out_buf != 0 {
                    *(out_buf as *mut u64) = out_val;
                }
                inner.head = (head + 1) % inner.cap;
                inner.len -= 1;
                ch.not_full.signal();
                ch.mu.unlock();
                break (tag_small_int(0), was_new);
            }
            if inner.tx_closed {
                ch.mu.unlock();
                break (tag_small_int(2), false);
            }
            if is_try {
                ch.mu.unlock();
                break (tag_small_int(1), false);
            }
            ch.not_empty.wait(&ch.mu);
        }
    };
    chan_release(slot_idx);
    res
}

pub unsafe fn chan_close_tx(handle: u64) {
    let Some((slot_idx, ptr)) = chan_acquire(handle) else {
        return;
    };
    unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        {
            let inner = &mut *ch.inner.get();
            inner.tx_closed = true;
        }
        ch.not_empty.broadcast();
        ch.not_full.broadcast();
        ch.mu.unlock();
    }
    chan_release(slot_idx);
}

pub unsafe fn chan_close_rx(handle: u64) {
    let Some((slot_idx, generation)) = decode_chan_handle(handle) else {
        return;
    };
    let ptr = with_chan_table(|tbl| {
        if tbl.slots.is_null() || slot_idx >= tbl.len {
            return core::ptr::null();
        }
        // SAFETY: `slot_idx < tbl.len` under `CHAN_TABLE` lock.
        let slot = unsafe { &mut *tbl.slots.add(slot_idx) };
        if slot.state != ChanSlotState::Live || slot.generation != generation || slot.ptr.is_null()
        {
            return core::ptr::null();
        }
        slot.state = ChanSlotState::Closing;
        slot.in_flight += 1;
        slot.ptr as *const ChanRing
    });
    if ptr.is_null() {
        return;
    }
    unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        {
            let inner = &mut *ch.inner.get();
            inner.rx_closed = true;
            inner.len = 0;
            inner.head = 0;
            inner.tail = 0;
        }
        ch.not_full.broadcast();
        ch.not_empty.broadcast();
        ch.mu.unlock();
    }
    chan_release(slot_idx);
}

/// Returns `true` when channel `handle` has free capacity or is closed (used by `lang-rt`
/// MPMC waiter relay on fiber cancellation).
pub unsafe fn chan_has_space_or_closed(handle: u64) -> bool {
    let Some((slot_idx, ptr)) = chan_acquire(handle) else {
        return true;
    };
    let ready = unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        let ready = {
            let inner = &*ch.inner.get();
            inner.len < inner.cap || inner.rx_closed || inner.tx_closed
        };
        ch.mu.unlock();
        ready
    };
    chan_release(slot_idx);
    ready
}

/// Returns `true` when channel `handle` has buffered items or tx-closed (used by `lang-rt`
/// MPMC waiter relay on fiber cancellation).
pub unsafe fn chan_has_item_or_closed(handle: u64) -> bool {
    let Some((slot_idx, ptr)) = chan_acquire(handle) else {
        return true;
    };
    let ready = unsafe {
        let ch = &*ptr;
        ch.mu.lock();
        let ready = {
            let inner = &*ch.inner.get();
            inner.len > 0 || inner.tx_closed || inner.rx_closed
        };
        ch.mu.unlock();
        ready
    };
    chan_release(slot_idx);
    ready
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_abi::value::SMALL_INT_MAX;

    #[test]
    fn channel_generational_handles_reclaim_on_close_rx_and_reject_stale_tx_under_miri() {
        let cap = tag_small_int(2);
        let h1 = unsafe { chan_new(cap, 0) };
        assert_ne!(h1, 0);
        let raw1 = untag_small_int(h1).expect("channel handle must be SmallInt");
        assert!(((1i64 << CHAN_SLOT_BITS)..=SMALL_INT_MAX).contains(&raw1));

        let v1 = tag_small_int(42);
        let v2 = tag_small_int(99);
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v1, 1) }),
            Some(0),
            "first try_send must succeed"
        );
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v2, 1) }),
            Some(0),
            "second try_send must succeed"
        );
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v1, 1) }),
            Some(1),
            "third try_send on full buffer must return Full (1)"
        );

        let mut seen = [0u64; 4];
        let mut seen_len = 0usize;
        unsafe {
            visit_sync_roots(|v| {
                if seen_len < seen.len() {
                    seen[seen_len] = v;
                    seen_len += 1;
                }
            });
        }
        assert!(seen[..seen_len].contains(&v1));
        assert!(seen[..seen_len].contains(&v2));

        let mut out = 0u64;
        assert_eq!(
            untag_small_int(unsafe { chan_recv_raw(h1, (&raw mut out) as u64, 1) }.0),
            Some(0)
        );
        assert_eq!(out, v1);

        // Close Rx WITHOUT calling close_tx: must reclaim ChanRing cleanly (no leak)
        // and reject stale Tx operations safely without UAF.
        unsafe { chan_close_rx(h1) };
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v2, 1) }),
            Some(2),
            "stale Tx try_send after close_rx must report Closed (2)"
        );
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v2, 0) }),
            Some(2),
            "stale Tx blocking send after close_rx must report Closed (2)"
        );

        // Allocate a fresh channel: reuses the freed slot with a bumped generation,
        // so stale handle `h1` must NOT alias `h2`.
        let h2 = unsafe { chan_new(cap, 0) };
        assert_ne!(h1, h2);
        let raw2 = untag_small_int(h2).expect("reused handle must be SmallInt");
        assert_eq!(
            (raw1 as u64) & CHAN_SLOT_MASK,
            (raw2 as u64) & CHAN_SLOT_MASK
        );
        assert_eq!(
            untag_small_int(unsafe { chan_send(h1, v1, 1) }),
            Some(2),
            "stale handle must stay rejected even after slot reuse"
        );
        assert_eq!(untag_small_int(unsafe { chan_send(h2, v2, 1) }), Some(0));
        unsafe { chan_close_tx(h2) };
        assert_eq!(
            untag_small_int(unsafe { chan_send(h2, v1, 1) }),
            Some(2),
            "try_send after close_tx must report Closed (2)"
        );
        let mut out2 = 0u64;
        assert_eq!(
            untag_small_int(unsafe { chan_recv_raw(h2, (&raw mut out2) as u64, 1) }.0),
            Some(0)
        );
        assert_eq!(out2, v2);
        assert_eq!(
            untag_small_int(unsafe { chan_recv_raw(h2, (&raw mut out2) as u64, 1) }.0),
            Some(2),
            "try_recv on drained tx-closed channel must report Closed (2)"
        );
        unsafe { chan_close_rx(h2) };
    }
}
