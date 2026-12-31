//! Zero-GC, `@no(alloc)`-compatible asynchronous I/O backend (`std/async_io`).
//!
//! Uses a fixed pre-allocated op table (256 slots, zero heap allocation). On Linux hosts
//! (outside `miri` / `no-std`), lazily initializes a real kernel `io_uring` instance
//! (`SYS_io_uring_setup` / `SYS_io_uring_enter`) submitting zero-copy `IORING_OP_READ` /
//! `IORING_OP_WRITE` SQEs directly against `SysBufHeader.ptr` and draining `IORING_OP_ASYNC_CANCEL`
//! before reclaiming/freeing buffers on cancellation. When `io_uring` is unavailable (e.g.
//! seccomp-restricted containers, macOS, Windows, or `miri`), falls back seamlessly to
//! zero-copy POSIX/OS `poll` + `read`/`write` directly on `SysBufHeader.ptr`.

use core::cell::UnsafeCell;
use core::sync::atomic::{AtomicBool, Ordering};

use crate::{SysBufHeader, sys_buf_free, tag_small_int, untag_small_int};

const MAX_AIO_OPS: usize = 256;

const OP_FREE: u8 = 0;
const OP_READ: u8 = 1;
const OP_WRITE: u8 = 2;

const STATE_PENDING: u8 = 0;
const STATE_DONE: u8 = 1;

// Unified negative `Fd::Error` wire codes decoded by `std/fd.ril::decode_error`.
const ERR_INVALID_FD: i64 = -7;
const ERR_INVALID_INPUT: i64 = -8;
#[cfg(any(miri, feature = "no-std"))]
const ERR_UNSUPPORTED: i64 = -9;
const ERR_CANCELLED: i64 = -10;
const ERR_CLOSED: i64 = -11;

#[derive(Clone, Copy)]
struct AioOpSlot {
    kind: u8,
    state: u8,
    using_uring: bool,
    fd: i32,
    buf_handle: u64,
    generation: u32,
    result: i64,
}

impl AioOpSlot {
    const fn empty() -> Self {
        Self {
            kind: OP_FREE,
            state: STATE_PENDING,
            using_uring: false,
            fd: -1,
            buf_handle: 0,
            generation: 1,
            result: 0,
        }
    }
}

struct SpinLock<T> {
    locked: AtomicBool,
    data: UnsafeCell<T>,
}

// SAFETY: `SpinLock` provides exclusive access via `AtomicBool` acquire/release spin.
#[allow(unsafe_code, reason = "SpinLock serializes access to inner T")]
unsafe impl<T: Send> Sync for SpinLock<T> {}

impl<T> SpinLock<T> {
    const fn new(val: T) -> Self {
        Self {
            locked: AtomicBool::new(false),
            data: UnsafeCell::new(val),
        }
    }

    #[allow(unsafe_code, reason = "spinlock provides exclusive mutable access")]
    fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        while self
            .locked
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        // SAFETY: lock held exclusively.
        let out = f(unsafe { &mut *self.data.get() });
        self.locked.store(false, Ordering::Release);
        out
    }
}

struct AioTable {
    slots: [AioOpSlot; MAX_AIO_OPS],
    #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
    uring: Option<linux_uring::KernelUring>,
    #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
    uring_probed: bool,
}

impl AioTable {
    const fn new() -> Self {
        Self {
            slots: [AioOpSlot::empty(); MAX_AIO_OPS],
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            uring: None,
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            uring_probed: false,
        }
    }
}

#[allow(
    unsafe_code,
    reason = "KernelUring ring pointers are protected by AIO_TABLE SpinLock"
)]
// SAFETY: raw pointers inside `KernelUring` are only accessed while `AIO_TABLE` spinlock is held.
unsafe impl Send for AioTable {}

static AIO_TABLE: SpinLock<AioTable> = SpinLock::new(AioTable::new());

fn pack_op_id(slot: usize, generation: u32) -> u64 {
    let raw = ((u64::from(generation)) << 16) | (slot as u64 + 1);
    tag_small_int(raw as i64)
}

fn unpack_op_id(op_id: u64) -> Option<(usize, u32)> {
    let raw = untag_small_int(op_id)? as u64;
    let slot_plus_1 = (raw & 0xFFFF) as usize;
    let generation = (raw >> 16) as u32;
    if slot_plus_1 == 0 || slot_plus_1 > MAX_AIO_OPS || generation == 0 {
        return None;
    }
    Some((slot_plus_1 - 1, generation))
}

#[allow(
    unsafe_code,
    reason = "reads SysBufHeader ptr and len for zero-copy I/O"
)]
unsafe fn buf_ptr_and_len(buf_handle: u64) -> Option<(*mut u8, usize)> {
    let hdr_ptr = crate::decode_handle::<SysBufHeader>(buf_handle);
    if hdr_ptr.is_null() {
        return None;
    }
    // SAFETY: `buf_handle` is a live `Sys::Buffer<U8>` (`*mut SysBufHeader`).
    let hdr = unsafe { &*hdr_ptr };
    Some((hdr.ptr, hdr.len))
}

#[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
#[allow(unsafe_code, reason = "direct Linux io_uring syscalls and mmap rings")]
mod linux_uring {
    use core::ffi::c_void;
    use core::sync::atomic::{AtomicU32, Ordering};

    const SYS_IO_URING_SETUP: i64 = 425;
    const SYS_IO_URING_ENTER: i64 = 426;

    const IORING_ENTER_GETEVENTS: u32 = 1;
    const IORING_OP_ASYNC_CANCEL: u8 = 14;
    const IORING_OP_READ: u8 = 22;
    const IORING_OP_WRITE: u8 = 23;

    const IORING_OFF_SQ_RING: i64 = 0;
    const IORING_OFF_CQ_RING: i64 = 0x0800_0000;
    const IORING_OFF_SQES: i64 = 0x1000_0000;

    const PROT_READ: i32 = 1;
    const PROT_WRITE: i32 = 2;
    const MAP_SHARED: i32 = 1;
    const MAP_POPULATE: i32 = 0x8000;

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoSqringOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        flags: u32,
        dropped: u32,
        array: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default, Clone, Copy)]
    struct IoCqringOffsets {
        head: u32,
        tail: u32,
        ring_mask: u32,
        ring_entries: u32,
        overflow: u32,
        cqes: u32,
        flags: u32,
        resv1: u32,
        user_addr: u64,
    }

    #[repr(C)]
    #[derive(Default)]
    struct IoUringParams {
        sq_entries: u32,
        cq_entries: u32,
        flags: u32,
        sq_thread_cpu: u32,
        sq_thread_idle: u32,
        features: u32,
        wq_fd: u32,
        resv: [u32; 3],
        sq_off: IoSqringOffsets,
        cq_off: IoCqringOffsets,
    }

    #[repr(C)]
    #[derive(Default)]
    struct IoUringSqe {
        opcode: u8,
        flags: u8,
        ioprio: u16,
        fd: i32,
        off: u64,
        addr: u64,
        len: u32,
        rw_flags: u32,
        user_data: u64,
        buf_index: u16,
        personality: u16,
        splice_fd_in: i32,
        pad2: [u64; 2],
    }

    #[repr(C)]
    #[derive(Clone, Copy)]
    struct IoUringCqe {
        user_data: u64,
        res: i32,
        flags: u32,
    }

    unsafe extern "C" {
        fn syscall(num: i64, ...) -> i64;
        fn mmap(
            addr: *mut c_void,
            length: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            offset: i64,
        ) -> *mut c_void;
        fn close(fd: i32) -> i32;
    }

    pub(super) struct KernelUring {
        ring_fd: i32,
        sq_head: *const AtomicU32,
        sq_tail: *const AtomicU32,
        sq_ring_mask: u32,
        sq_array: *mut u32,
        sqes: *mut IoUringSqe,
        cq_head: *const AtomicU32,
        cq_tail: *const AtomicU32,
        cq_ring_mask: u32,
        cqes: *const IoUringCqe,
    }

    impl KernelUring {
        pub(super) fn try_init() -> Option<Self> {
            let mut params = IoUringParams::default();
            // SAFETY: valid Linux `io_uring_setup(64, &params)` syscall.
            let fd = unsafe {
                syscall(
                    SYS_IO_URING_SETUP,
                    64u32 as i64,
                    (&raw mut params).cast::<c_void>(),
                )
            };
            if fd < 0 {
                return None;
            }
            let ring_fd = fd as i32;
            let sq_sz = params.sq_off.array as usize + params.sq_entries as usize * 4;
            let cq_sz = params.cq_off.cqes as usize
                + params.cq_entries as usize * core::mem::size_of::<IoUringCqe>();
            let sqes_sz = params.sq_entries as usize * core::mem::size_of::<IoUringSqe>();
            // SAFETY: `ring_fd` is a valid io_uring fd and offsets match kernel ABI.
            let sq_ptr = unsafe {
                mmap(
                    core::ptr::null_mut(),
                    sq_sz,
                    PROT_READ | PROT_WRITE,
                    MAP_SHARED | MAP_POPULATE,
                    ring_fd,
                    IORING_OFF_SQ_RING,
                )
            };
            if sq_ptr.addr() == usize::MAX {
                // SAFETY: `ring_fd` is an open fd created by `io_uring_setup` above.
                unsafe { close(ring_fd) };
                return None;
            }
            // SAFETY: `ring_fd` is a valid io_uring fd and `IORING_OFF_CQ_RING` matches kernel ABI.
            let cq_ptr = unsafe {
                mmap(
                    core::ptr::null_mut(),
                    cq_sz,
                    PROT_READ | PROT_WRITE,
                    MAP_SHARED | MAP_POPULATE,
                    ring_fd,
                    IORING_OFF_CQ_RING,
                )
            };
            if cq_ptr.addr() == usize::MAX {
                // SAFETY: `ring_fd` is an open fd created by `io_uring_setup` above.
                unsafe { close(ring_fd) };
                return None;
            }
            // SAFETY: `ring_fd` is a valid io_uring fd and `IORING_OFF_SQES` matches kernel ABI.
            let sqes_ptr = unsafe {
                mmap(
                    core::ptr::null_mut(),
                    sqes_sz,
                    PROT_READ | PROT_WRITE,
                    MAP_SHARED | MAP_POPULATE,
                    ring_fd,
                    IORING_OFF_SQES,
                )
            };
            if sqes_ptr.addr() == usize::MAX {
                // SAFETY: `ring_fd` is an open fd created by `io_uring_setup` above.
                unsafe { close(ring_fd) };
                return None;
            }
            // SAFETY: offsets returned by kernel lie within mapped ring regions.
            unsafe {
                let sq_b = sq_ptr.cast::<u8>();
                let cq_b = cq_ptr.cast::<u8>();
                let sq_ring_mask = *(sq_b.add(params.sq_off.ring_mask as usize).cast::<u32>());
                let cq_ring_mask = *(cq_b.add(params.cq_off.ring_mask as usize).cast::<u32>());
                Some(Self {
                    ring_fd,
                    sq_head: sq_b.add(params.sq_off.head as usize).cast::<AtomicU32>(),
                    sq_tail: sq_b.add(params.sq_off.tail as usize).cast::<AtomicU32>(),
                    sq_ring_mask,
                    sq_array: sq_b.add(params.sq_off.array as usize).cast::<u32>(),
                    sqes: sqes_ptr.cast::<IoUringSqe>(),
                    cq_head: cq_b.add(params.cq_off.head as usize).cast::<AtomicU32>(),
                    cq_tail: cq_b.add(params.cq_off.tail as usize).cast::<AtomicU32>(),
                    cq_ring_mask,
                    cqes: cq_b.add(params.cq_off.cqes as usize).cast::<IoUringCqe>(),
                })
            }
        }

        fn push_sqe(&self, sqe: IoUringSqe) -> bool {
            // SAFETY: ring pointers are mapped for the lifetime of `KernelUring`.
            unsafe {
                let head = (*self.sq_head).load(Ordering::Acquire);
                let tail = (*self.sq_tail).load(Ordering::Relaxed);
                if tail.wrapping_sub(head) > self.sq_ring_mask {
                    return false;
                }
                let idx = tail & self.sq_ring_mask;
                core::ptr::write(self.sqes.add(idx as usize), sqe);
                core::ptr::write(self.sq_array.add(idx as usize), idx);
                (*self.sq_tail).store(tail.wrapping_add(1), Ordering::Release);
                let rc = syscall(
                    SYS_IO_URING_ENTER,
                    i64::from(self.ring_fd),
                    1i64,
                    0i64,
                    0i64,
                    core::ptr::null::<c_void>(),
                    0i64,
                );
                rc >= 0
            }
        }

        pub(super) fn submit_rw(
            &self,
            is_write: bool,
            fd: i32,
            ptr: *mut u8,
            len: usize,
            user_data: u64,
        ) -> bool {
            let sqe = IoUringSqe {
                opcode: if is_write {
                    IORING_OP_WRITE
                } else {
                    IORING_OP_READ
                },
                fd,
                off: u64::MAX, // Use current file/pipe offset
                addr: ptr.addr() as u64,
                len: len.min(u32::MAX as usize) as u32,
                user_data,
                ..IoUringSqe::default()
            };
            self.push_sqe(sqe)
        }

        pub(super) fn submit_cancel(&self, target_user_data: u64) {
            let sqe = IoUringSqe {
                opcode: IORING_OP_ASYNC_CANCEL,
                addr: target_user_data,
                user_data: u64::MAX,
                ..IoUringSqe::default()
            };
            let _ = self.push_sqe(sqe);
        }

        pub(super) fn ring_fd(&self) -> i32 {
            self.ring_fd
        }

        pub(super) fn pop_cqe(&self) -> Option<(u64, i32)> {
            // SAFETY: CQ ring pointers are mapped and exclusively accessed under spinlock.
            unsafe {
                let head = (*self.cq_head).load(Ordering::Relaxed);
                let tail = (*self.cq_tail).load(Ordering::Acquire);
                if head == tail {
                    return None;
                }
                let cqe = *self.cqes.add((head & self.cq_ring_mask) as usize);
                (*self.cq_head).store(head.wrapping_add(1), Ordering::Release);
                Some((cqe.user_data, cqe.res))
            }
        }

        pub(super) fn wait_one_cqe_fd(ring_fd: i32) {
            // SAFETY: blocks until at least 1 CQE is available on the process-lifetime `ring_fd`.
            unsafe {
                let _ = syscall(
                    SYS_IO_URING_ENTER,
                    i64::from(ring_fd),
                    0i64,
                    1i64,
                    i64::from(IORING_ENTER_GETEVENTS),
                    core::ptr::null::<c_void>(),
                    0i64,
                );
            }
        }
    }
}

#[cfg(all(unix, not(miri), not(feature = "no-std")))]
#[allow(unsafe_code, reason = "direct POSIX read/write on SysBufHeader.ptr")]
fn fallback_rw(is_write: bool, fd: i32, ptr: *mut u8, len: usize) -> i64 {
    unsafe extern "C" {
        fn read(fd: i32, buf: *mut u8, count: usize) -> isize;
        fn write(fd: i32, buf: *const u8, count: usize) -> isize;
    }
    if len == 0 {
        return 0;
    }
    // SAFETY: `ptr` is valid for `len` bytes from `SysBufHeader`.
    let rc = unsafe {
        if is_write {
            write(fd, ptr, len)
        } else {
            read(fd, ptr, len)
        }
    };
    if rc >= 0 {
        rc as i64
    } else {
        let e = std::io::Error::last_os_error().raw_os_error().unwrap_or(1);
        crate::sys_ops::normalize_sys_io_errno(e)
    }
}

#[cfg(all(windows, not(miri), not(feature = "no-std")))]
#[allow(unsafe_code, reason = "direct CRT _read/_write on SysBufHeader.ptr")]
fn fallback_rw(is_write: bool, fd: i32, ptr: *mut u8, len: usize) -> i64 {
    unsafe extern "C" {
        fn _read(fd: i32, buf: *mut u8, count: u32) -> i32;
        fn _write(fd: i32, buf: *const u8, count: u32) -> i32;
    }
    if len == 0 {
        return 0;
    }
    let count = len.min(i32::MAX as usize) as u32;
    // SAFETY: `ptr` is valid for `count` bytes.
    let rc = unsafe {
        if is_write {
            _write(fd, ptr, count)
        } else {
            _read(fd, ptr, count)
        }
    };
    if rc >= 0 {
        i64::from(rc)
    } else {
        let e = std::io::Error::last_os_error().raw_os_error().unwrap_or(1);
        crate::sys_ops::normalize_sys_io_errno(e)
    }
}

#[cfg(any(miri, feature = "no-std"))]
fn fallback_rw(_is_write: bool, _fd: i32, _ptr: *mut u8, _len: usize) -> i64 {
    ERR_UNSUPPORTED
}

#[allow(
    unsafe_code,
    reason = "reads owned SysBufHeader pointer for zero-copy I/O"
)]
fn submit_op(is_write: bool, fd_val: u64, buf_handle: u64) -> u64 {
    let fd = untag_small_int(fd_val).unwrap_or(-1) as i32;
    AIO_TABLE.with(|table| {
        #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
        if !table.uring_probed {
            table.uring_probed = true;
            table.uring = linux_uring::KernelUring::try_init();
        }
        let Some((idx, slot)) = table
            .slots
            .iter_mut()
            .enumerate()
            .find(|(_, s)| s.kind == OP_FREE)
        else {
            // The caller retains the buffer when no slot is available.
            return tag_small_int(0);
        };
        let generation = slot.generation;
        let op_id = pack_op_id(idx, generation);
        slot.kind = if is_write { OP_WRITE } else { OP_READ };
        slot.state = STATE_PENDING;
        slot.using_uring = false;
        slot.fd = fd;
        slot.buf_handle = buf_handle;
        slot.result = 0;

        if fd < 0 {
            slot.state = STATE_DONE;
            slot.result = ERR_INVALID_FD;
            return op_id;
        }
        // SAFETY: `buf_handle` is a live owned `Sys::Buffer<U8>` moved into this op.
        let Some((ptr, len)) = (unsafe { buf_ptr_and_len(buf_handle) }) else {
            slot.state = STATE_DONE;
            slot.result = ERR_INVALID_INPUT;
            return op_id;
        };

        #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
        if let Some(ref uring) = table.uring
            && uring.submit_rw(is_write, fd, ptr, len, op_id)
        {
            slot.using_uring = true;
            return op_id;
        }
        let _ = (ptr, len);
        op_id
    })
}

/// Submits an asynchronous read from `fd_val` into `buf_handle` (taking ownership only on a nonzero ID).
pub fn aio_submit_read(fd_val: u64, buf_handle: u64) -> u64 {
    submit_op(false, fd_val, buf_handle)
}

/// Submits an asynchronous write of `buf_handle` to `fd_val` (taking ownership only on a nonzero ID).
pub fn aio_submit_write(fd_val: u64, buf_handle: u64) -> u64 {
    submit_op(true, fd_val, buf_handle)
}

/// Descriptor of how a cooperative M:N fiber scheduler should poll a pending `Aio` op.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AioPollWait {
    /// Linux `io_uring` shared ring fd (poll with `POLLIN = 1` in a loop, draining CQEs each turn).
    UringFd(i32),
    /// Portable fallback target fd with poll event mask (`POLLIN = 1` or `POLLOUT = 4`).
    TargetFd(i32, i16),
}

/// Returns a cooperative poll target if `op_id` is still pending, draining any completed
/// Linux `io_uring` CQEs first so already-completed ops return `None` immediately.
pub fn aio_op_poll_info(op_id: u64) -> Option<AioPollWait> {
    let (idx, generation) = unpack_op_id(op_id)?;
    AIO_TABLE.with(|table| {
        #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
        drain_cqes(table);
        let slot = table.slots.get(idx)?;
        if slot.kind == OP_FREE || slot.generation != generation || slot.state == STATE_DONE {
            return None;
        }
        if slot.using_uring {
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            {
                return table
                    .uring
                    .as_ref()
                    .map(|u| AioPollWait::UringFd(u.ring_fd()));
            }
            #[cfg(not(all(target_os = "linux", not(miri), not(feature = "no-std"))))]
            return None;
        }
        let ev = if slot.kind == OP_WRITE { 4i16 } else { 1i16 };
        Some(AioPollWait::TargetFd(slot.fd, ev))
    })
}

#[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
fn drain_cqes(table: &mut AioTable) {
    let Some(ref uring) = table.uring else {
        return;
    };
    while let Some((user_data, res)) = uring.pop_cqe() {
        if let Some((idx, generation)) = unpack_op_id(user_data)
            && let Some(slot) = table.slots.get_mut(idx)
            && slot.kind != OP_FREE
            && slot.generation == generation
        {
            slot.state = STATE_DONE;
            slot.result = if res >= 0 {
                i64::from(res)
            } else {
                crate::sys_ops::normalize_sys_io_errno(-res)
            };
        }
    }
}

/// Synchronously waits until `op_id` completes (reaping `io_uring` CQE or executing zero-copy rw).
#[allow(
    unsafe_code,
    reason = "reads owned SysBufHeader pointer for zero-copy fallback rw"
)]
pub fn aio_wait(op_id: u64) -> u64 {
    let Some((idx, generation)) = unpack_op_id(op_id) else {
        return 0;
    };
    loop {
        enum Action {
            Done,
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            WaitUring(i32),
            RunFallback {
                is_write: bool,
                fd: i32,
                buf_handle: u64,
            },
        }
        let act = AIO_TABLE.with(|table| {
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            drain_cqes(table);
            let Some(slot) = table.slots.get(idx) else {
                return Action::Done;
            };
            if slot.kind == OP_FREE || slot.generation != generation || slot.state == STATE_DONE {
                Action::Done
            } else if slot.using_uring {
                #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
                if let Some(ref uring) = table.uring {
                    return Action::WaitUring(uring.ring_fd());
                }
                Action::Done
            } else {
                Action::RunFallback {
                    is_write: slot.kind == OP_WRITE,
                    fd: slot.fd,
                    buf_handle: slot.buf_handle,
                }
            }
        });
        match act {
            Action::Done => return 0,
            #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
            Action::WaitUring(ring_fd) => {
                // Wait outside `AIO_TABLE` spinlock so concurrent submit/poll/cancel on other
                // threads or fibers cannot deadlock against a blocking `io_uring_enter`.
                linux_uring::KernelUring::wait_one_cqe_fd(ring_fd);
            }
            Action::RunFallback {
                is_write,
                fd,
                buf_handle,
            } => {
                // SAFETY: `buf_handle` is exclusively owned by this pending op slot.
                let rc = match unsafe { buf_ptr_and_len(buf_handle) } {
                    Some((ptr, len)) => fallback_rw(is_write, fd, ptr, len),
                    None => ERR_INVALID_INPUT,
                };
                AIO_TABLE.with(|table| {
                    if let Some(slot) = table.slots.get_mut(idx)
                        && slot.kind != OP_FREE
                        && slot.generation == generation
                    {
                        slot.state = STATE_DONE;
                        slot.result = rc;
                    }
                });
                return 0;
            }
        }
    }
}

/// Completes `op_id`, writes the reclaimed `Sys::Buffer<U8>` handle into `*out_buf`, and
/// returns tagged `SmallInt` (`>= 0` = bytes transferred, `< 0` = normalized error code).
///
/// # Safety
/// If `out_buf != 0`, it must be a valid, aligned pointer to an 8-byte writable `u64` slot.
#[allow(
    unsafe_code,
    reason = "writes reclaimed buffer handle into caller out_buf slot"
)]
pub unsafe fn aio_finish(op_id: u64, out_buf: u64) -> u64 {
    let Some((idx, generation)) = unpack_op_id(op_id) else {
        if out_buf != 0 {
            // SAFETY: caller passed valid 8-byte out slot.
            unsafe { *(out_buf as *mut u64) = 0 };
        }
        return tag_small_int(ERR_CLOSED);
    };
    // Ensure completion if caller called `finish` without prior `wait`.
    aio_wait(op_id);
    let (rc, buf_handle) = AIO_TABLE.with(|table| {
        let Some(slot) = table.slots.get_mut(idx) else {
            return (ERR_CLOSED, 0u64);
        };
        if slot.kind == OP_FREE || slot.generation != generation {
            return (ERR_CLOSED, 0u64);
        }
        let rc = slot.result;
        let buf = slot.buf_handle;
        slot.kind = OP_FREE;
        slot.buf_handle = 0;
        slot.generation = slot.generation.wrapping_add(1).max(1);
        (rc, buf)
    });
    if out_buf != 0 {
        // SAFETY: caller passed valid 8-byte out slot.
        unsafe { *(out_buf as *mut u64) = buf_handle };
    }
    tag_small_int(rc)
}

/// Cancels an in-flight operation, waits for kernel DMA completion before freeing, and
/// frees the owned `Sys::Buffer<U8>`. Safe inside `defer` (`@no(panic)`).
pub fn aio_cancel(op_id: u64) {
    let Some((idx, generation)) = unpack_op_id(op_id) else {
        return;
    };
    #[cfg(all(target_os = "linux", not(miri), not(feature = "no-std")))]
    {
        let need_uaio_cancel = AIO_TABLE.with(|table| {
            drain_cqes(table);
            let Some(slot) = table.slots.get(idx) else {
                return false;
            };
            if slot.kind != OP_FREE
                && slot.generation == generation
                && slot.state != STATE_DONE
                && slot.using_uring
            {
                if let Some(ref uring) = table.uring {
                    uring.submit_cancel(op_id);
                }
                true
            } else {
                false
            }
        });
        if need_uaio_cancel {
            // Must wait for kernel CQE so DMA no longer touches `buf_handle` before freeing.
            aio_wait(op_id);
        }
    }
    let buf_handle = AIO_TABLE.with(|table| {
        let Some(slot) = table.slots.get_mut(idx) else {
            return 0u64;
        };
        if slot.kind == OP_FREE || slot.generation != generation {
            return 0u64;
        }
        let buf = slot.buf_handle;
        slot.kind = OP_FREE;
        slot.buf_handle = 0;
        slot.result = ERR_CANCELLED;
        slot.generation = slot.generation.wrapping_add(1).max(1);
        buf
    });
    if buf_handle != 0 {
        let _ = sys_buf_free(buf_handle);
    }
}

#[cfg(all(test, not(all(feature = "no-std", unix))))]
#[test]
fn full_table_leaves_the_original_buffer_available_for_retry() {
    use crate::{sys_buf_alloc, sys_buf_get};
    let word = tag_small_int;
    // An invalid descriptor queues an immediate error without starting I/O.
    let fd = word(-1);
    let mut pending = [0; MAX_AIO_OPS];
    for slot in &mut pending {
        let buf = sys_buf_alloc(word(1), word(0), word(1), word(0));
        assert_ne!(buf, word(0));
        *slot = aio_submit_read(fd, buf);
        assert_ne!(*slot, word(0));
    }
    let retry = sys_buf_alloc(word(1), word(42), word(1), word(0));
    assert_ne!(retry, word(0));
    assert_eq!(aio_submit_write(fd, retry), word(0));
    assert_eq!(sys_buf_get(retry, word(0)), word(42));
    for op in pending {
        aio_cancel(op);
    }
    let op = aio_submit_write(fd, retry);
    assert_ne!(op, word(0));
    aio_cancel(op);
}
