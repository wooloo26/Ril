use core::alloc::Layout;

use lang_abi::{
    heap::{
        KIND_ARRAY, KIND_PACKED_ARRAY, KIND_RECORD, KIND_STATIC_BYTES, KIND_STATIC_STR, PACKED_U8,
    },
    value::{SMALL_INT_TAG, TAG_TRUE},
};

use crate::{
    ObjHeader, ObjRawVec, ObjSeqHeader, StaticBytes, SysBufHeader, decode_handle,
    os::{self, alloc, dealloc},
    tag_small_int, untag_small_int,
};

/// Normalizes a raw OS errno into Ril's portable negative `Sys::IoErr` wire code:
/// `-1` NotFound, `-2` PermissionDenied, `-3` AlreadyExists, `-4` BrokenPipe,
/// `-5` Interrupted, `-6` WouldBlock, `-7` InvalidFd, `-8` InvalidInput,
/// `-9` Unsupported, `-10` Cancelled, `-11` Closed, `-100 - errno` OsError(errno).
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
            89 => -10,     // ECANCELED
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
            125 => -10,    // ECANCELED
            other => -100 - if other > 0 { other as i64 } else { 0 },
        }
    }
}

/// Writes `bytes` to `fd`, retrying `EINTR`, returning partial bytes written on subsequent errors
/// (e.g. `EAGAIN` on non-blocking fds) or a normalized negative `Sys::IoErr` code if zero bytes were written.
pub fn sys_write_raw_slice(fd: i32, bytes: &[u8]) -> i64 {
    let mut written_total = 0usize;
    while written_total < bytes.len() {
        let Some(rem) = bytes.get(written_total..) else {
            break;
        };
        match os::write_fd(fd, rem) {
            Ok(0) => break,
            Ok(w) => written_total += w,
            Err(code) => {
                let norm = normalize_sys_io_errno(code);
                if norm == -5 {
                    continue;
                }
                if written_total > 0 {
                    return written_total as i64;
                }
                return norm;
            }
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
                os_flags |= 0x0200; // O_CREAT
            }
            if (flags & 128) != 0 {
                os_flags |= 0x0800; // O_EXCL
            }
            if (flags & 256) != 0 {
                os_flags |= 0x20000; // O_NOCTTY
            }
            if (flags & 512) != 0 {
                os_flags |= 0x0400; // O_TRUNC
            }
            if (flags & 1024) != 0 {
                os_flags |= 0x0008; // O_APPEND
            }
            if (flags & 2048) != 0 {
                os_flags |= 0x0004; // O_NONBLOCK
            }
            if (flags & 524_288) != 0 {
                os_flags |= 0x100_0000; // O_CLOEXEC
            }
        }
        #[cfg(not(target_os = "macos"))]
        {
            os_flags |= flags & (64 | 128 | 256 | 512 | 1024 | 2048 | 524_288);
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
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let kind = unsafe { (*(seq_val as *const ObjHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
            let sb = unsafe { &*(seq_val as *const StaticBytes) };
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
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>` header.
            let vec = unsafe { &*(seq_val as *const ObjRawVec<u8>) };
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
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &*(seq_val as *const ObjRawVec<u64>) };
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

/// Resolves a `Sys::Buffer<U8>` tagged handle into `(ptr + off, count)` if in bounds and 1-byte packed.
#[allow(
    unsafe_code,
    reason = "bounds-checked raw pointer slice projection for Sys::Buffer<U8>"
)]
pub fn sys_buf_u8_ptr_len(buf_val: u64, off: usize, count: usize) -> Option<(*mut u8, usize)> {
    if (buf_val & SMALL_INT_TAG) == 0 {
        return None;
    }
    let hdr_ptr = decode_handle::<SysBufHeader>(buf_val);
    if hdr_ptr.is_null() {
        return None;
    }
    // SAFETY: `hdr_ptr` is a live `SysBufHeader` allocated by `sys_buf_alloc`.
    let hdr = unsafe { &*hdr_ptr };
    if hdr.elem_size != 1 || off.checked_add(count).is_none_or(|end| end > hdr.len) {
        return None;
    }
    if count == 0 {
        return Some((core::ptr::NonNull::<u8>::dangling().as_ptr(), 0));
    }
    // SAFETY: `off + count <= hdr.len`, so `hdr.ptr.add(off)` is within the buffer allocation.
    Some((unsafe { hdr.ptr.add(off) }, count))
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
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let kind = unsafe { (*(seq_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(seq_val as *mut ObjRawVec<u8>) };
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
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(seq_val as *mut ObjRawVec<u64>) };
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
        pub(super) fn read(fd: i32, buf: *mut u8, count: usize) -> isize;
        pub(super) fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        pub(super) fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
        pub(super) fn ioctl(fd: i32, request: u64, ...) -> i32;
        pub(super) fn fsync(fd: i32) -> i32;
        #[cfg(not(target_os = "macos"))]
        pub(super) fn fdatasync(fd: i32) -> i32;
        pub(super) fn lseek(fd: i32, offset: i64, whence: i32) -> i64;
        pub(super) fn pread(fd: i32, buf: *mut u8, count: usize, offset: i64) -> isize;
        pub(super) fn pwrite(fd: i32, buf: *const u8, count: usize, offset: i64) -> isize;
        pub(super) fn ftruncate(fd: i32, length: i64) -> i32;
        pub(super) fn mmap(
            addr: *mut core::ffi::c_void,
            len: usize,
            prot: i32,
            flags: i32,
            fd: i32,
            offset: i64,
        ) -> *mut core::ffi::c_void;
        pub(super) fn munmap(addr: *mut core::ffi::c_void, len: usize) -> i32;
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
    // SAFETY: `path_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let kind = unsafe { (*(path_val as *const ObjHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
            let sb = unsafe { &*(path_val as *const StaticBytes) };
            let slice = if sb.len == 0 {
                &[]
            } else {
                // SAFETY: `sb.ptr` holds `sb.len` bytes.
                unsafe { core::slice::from_raw_parts(sb.ptr, sb.len) }
            };
            tag_small_int(sys_fd_open_raw_slice(slice, flags, mode))
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &*(path_val as *const ObjRawVec<u8>) };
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
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &*(path_val as *const ObjRawVec<u64>) };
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

#[allow(unsafe_code, reason = "POSIX fcntl O_NONBLOCK toggle for Sys::Io::Fd")]
pub fn sys_fd_set_nonblocking(fd_val: u64, enabled_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    let enabled = enabled_val == TAG_TRUE;
    #[cfg(unix)]
    {
        const F_GETFL: i32 = 3;
        const F_SETFL: i32 = 4;
        #[cfg(target_os = "macos")]
        const O_NONBLOCK_FLAG: i32 = 0x0004;
        #[cfg(not(target_os = "macos"))]
        const O_NONBLOCK_FLAG: i32 = 0x0800;

        // SAFETY: `fcntl(F_GETFL)` reads descriptor status flags for `fd`.
        let cur = unsafe { unix_fd::fcntl(fd as i32, F_GETFL) };
        if cur < 0 {
            return tag_small_int(normalize_sys_io_errno(os::last_os_error(9)));
        }
        let next = if enabled {
            cur | O_NONBLOCK_FLAG
        } else {
            cur & !O_NONBLOCK_FLAG
        };
        // SAFETY: `fcntl(F_SETFL, next)` updates descriptor status flags for `fd`.
        let rc = unsafe { unix_fd::fcntl(fd as i32, F_SETFL, next) };
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(9)))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = enabled;
        tag_small_int(-9)
    }
}

#[allow(unsafe_code, reason = "POSIX batch poll(2) over []Sys::Io::PollFd")]
pub fn sys_fd_poll_many(fds_val: u64, timeout_val: u64) -> u64 {
    let Some(timeout_ms) = untag_small_int(timeout_val) else {
        return tag_small_int(-8);
    };
    if fds_val == 0 || (fds_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `fds_val` is an 8-byte aligned non-null array pointer with `ObjHeader`.
    let hdr = unsafe { &*(fds_val as *const ObjHeader) };
    if hdr.kind != KIND_ARRAY {
        return tag_small_int(-8);
    }
    // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
    let vec = unsafe { &*(fds_val as *const ObjRawVec<u64>) };
    let n = vec.len;
    if n == 0 {
        return tag_small_int(0);
    }
    #[cfg(unix)]
    {
        // Record layout for `Sys::Io::PollFd = .{ fd, events, var revents }` in alphabetical order:
        // slot 0 = events, slot 1 = fd, slot 2 = revents.
        let mut stack_pfds = [const {
            unix_fd::PollFd {
                fd: -1,
                events: 0,
                revents: 0,
            }
        }; 64];
        let mut heap_ptr: *mut unix_fd::PollFd = core::ptr::null_mut();
        let mut heap_layout = Layout::new::<unix_fd::PollFd>();
        let pfds_ptr: *mut unix_fd::PollFd = if n <= stack_pfds.len() {
            stack_pfds.as_mut_ptr()
        } else {
            let Ok(lay) = Layout::array::<unix_fd::PollFd>(n) else {
                return tag_small_int(-112);
            };
            // SAFETY: allocates temporary pollfd array for `n > 64`.
            let raw = unsafe { alloc(lay) };
            if raw.is_null() {
                return tag_small_int(-112);
            }
            heap_ptr = raw.cast::<unix_fd::PollFd>();
            heap_layout = lay;
            heap_ptr
        };

        let mut invalid = false;
        for i in 0..n {
            // SAFETY: `i < vec.len`.
            let rec_val = unsafe { vec.ptr.add(i).read() };
            if rec_val == 0 || (rec_val & 7) != 0 {
                invalid = true;
                break;
            }
            // SAFETY: aligned non-null record pointer.
            let rec_hdr = unsafe { &*(rec_val as *const ObjSeqHeader) };
            if rec_hdr.header.kind != KIND_RECORD || rec_hdr.len < 3 {
                invalid = true;
                break;
            }
            // SAFETY: `rec_hdr.len >= 3`; fields immediately follow `ObjSeqHeader`.
            let fields = unsafe {
                (rec_val as *const u8)
                    .add(core::mem::size_of::<ObjSeqHeader>())
                    .cast::<u64>()
            };
            // SAFETY: slots 0 and 1 are initialized tagged small ints.
            let (Some(events), Some(fd)) = (
                untag_small_int(unsafe { fields.add(0).read() }),
                untag_small_int(unsafe { fields.add(1).read() }),
            ) else {
                invalid = true;
                break;
            };
            // SAFETY: `i < n`.
            unsafe {
                pfds_ptr.add(i).write(unix_fd::PollFd {
                    fd: fd as i32,
                    events: events as i16,
                    revents: 0,
                });
            }
        }
        if invalid {
            if !heap_ptr.is_null() {
                // SAFETY: `heap_ptr` was allocated with `heap_layout`.
                unsafe { dealloc(heap_ptr.cast::<u8>(), heap_layout) };
            }
            return tag_small_int(-8);
        }

        // SAFETY: `pfds_ptr` holds `n` initialized `PollFd` structs.
        let rc = unsafe { unix_fd::poll(pfds_ptr, n as u64, timeout_ms as i32) };
        let err = if rc < 0 { os::last_os_error(5) } else { 0 };
        if rc >= 0 {
            for i in 0..n {
                // SAFETY: `i < n` and validated above as `KIND_RECORD` with `len >= 3`.
                unsafe {
                    let revents = (*pfds_ptr.add(i)).revents;
                    let rec_val = vec.ptr.add(i).read();
                    let fields = (rec_val as *mut u8)
                        .add(core::mem::size_of::<ObjSeqHeader>())
                        .cast::<u64>();
                    fields.add(2).write(tag_small_int(i64::from(revents)));
                }
            }
        }
        if !heap_ptr.is_null() {
            // SAFETY: `heap_ptr` was allocated with `heap_layout`.
            unsafe { dealloc(heap_ptr.cast::<u8>(), heap_layout) };
        }
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(err))
        } else {
            tag_small_int(i64::from(rc))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (vec, timeout_ms);
        tag_small_int(-9)
    }
}

#[allow(unsafe_code, reason = "POSIX ioctl for Sys::Io::Fd device control")]
pub fn sys_fd_ioctl(fd_val: u64, req_raw: u64, arg_raw: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-22);
    };
    if fd < 0 {
        return tag_small_int(-9);
    }
    #[cfg(unix)]
    {
        // SAFETY: integer ioctl on live opened fd; `req_raw` and `arg_raw` are unboxed 64-bit values.
        let rc = unsafe { unix_fd::ioctl(fd as i32, req_raw, arg_raw as usize) };
        if rc < 0 {
            let code = os::last_os_error(22);
            tag_small_int(-i64::from(code))
        } else {
            tag_small_int(i64::from(rc))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (req_raw, arg_raw);
        tag_small_int(-38)
    }
}

#[allow(unsafe_code, reason = "POSIX fsync for Sys::Io::Fd")]
pub fn sys_fd_sync(fd_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    #[cfg(unix)]
    {
        // SAFETY: `fd` is a valid live descriptor.
        let rc = unsafe { unix_fd::fsync(fd as i32) };
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(5)))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(not(unix))]
    {
        tag_small_int(-9)
    }
}

#[allow(unsafe_code, reason = "POSIX fdatasync for Sys::Io::Fd")]
pub fn sys_fd_datasync(fd_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    #[cfg(all(unix, not(target_os = "macos")))]
    {
        // SAFETY: `fd` is a valid live descriptor.
        let rc = unsafe { unix_fd::fdatasync(fd as i32) };
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(5)))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(target_os = "macos")]
    {
        sys_fd_sync(fd_val)
    }
    #[cfg(not(unix))]
    {
        tag_small_int(-9)
    }
}

/// Performs POSIX `lseek(fd, offset, whence)` (`whence`: `0` = SET, `1` = CUR, `2` = END).
#[allow(unsafe_code, reason = "POSIX lseek for Sys::Io::Fd")]
pub fn sys_fd_seek(fd_val: u64, off_raw: u64, whence_val: u64) -> u64 {
    let (Some(fd), Some(whence)) = (untag_small_int(fd_val), untag_small_int(whence_val)) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    if !(0..=2).contains(&whence) {
        return tag_small_int(-8);
    }
    #[cfg(unix)]
    {
        let off = off_raw as i64;
        // SAFETY: `fd` is a live OS file descriptor and `whence` is 0/1/2 (POSIX SEEK_SET/CUR/END).
        let pos = unsafe { unix_fd::lseek(fd as i32, off, whence as i32) };
        if pos < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(22)))
        } else if pos > lang_abi::value::SMALL_INT_MAX {
            tag_small_int(-8)
        } else {
            tag_small_int(pos)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = off_raw;
        tag_small_int(-9)
    }
}

/// Performs POSIX `pread(fd, dst, file_offset)` without modifying `fd`'s cursor.
#[allow(unsafe_code, reason = "POSIX pread for Sys::Io::Fd")]
pub fn sys_fd_read_at_raw_slice(fd: i32, dst: &mut [u8], file_offset: i64) -> i64 {
    if file_offset < 0 {
        return -8;
    }
    if dst.is_empty() {
        return 0;
    }
    #[cfg(unix)]
    {
        // SAFETY: `dst` is valid writable memory of length `dst.len()`.
        let n = unsafe { unix_fd::pread(fd, dst.as_mut_ptr(), dst.len(), file_offset) };
        if n < 0 {
            normalize_sys_io_errno(os::last_os_error(5))
        } else {
            n as i64
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (fd, dst, file_offset);
        -9
    }
}

/// Performs POSIX `pwrite(fd, src, file_offset)` without modifying `fd`'s cursor.
#[allow(unsafe_code, reason = "POSIX pwrite for Sys::Io::Fd")]
pub fn sys_fd_write_at_raw_slice(fd: i32, src: &[u8], file_offset: i64) -> i64 {
    if file_offset < 0 {
        return -8;
    }
    if src.is_empty() {
        return 0;
    }
    #[cfg(unix)]
    {
        let mut written = 0usize;
        while written < src.len() {
            let Some(rem) = src.get(written..) else {
                break;
            };
            let Some(pos) = file_offset.checked_add(written as i64) else {
                return -8;
            };
            // SAFETY: `rem` is valid readable memory of length `rem.len()`.
            let n = unsafe { unix_fd::pwrite(fd, rem.as_ptr(), rem.len(), pos) };
            if n < 0 {
                let norm = normalize_sys_io_errno(os::last_os_error(5));
                if norm == -5 {
                    continue;
                }
                return if written > 0 { written as i64 } else { norm };
            }
            if n == 0 {
                break;
            }
            written += n as usize;
        }
        written as i64
    }
    #[cfg(not(unix))]
    {
        let _ = (fd, src, file_offset);
        -9
    }
}

/// Reads from `fd` at `file_offset` into `seq_val[off..off+count]` without changing cursor.
#[allow(
    unsafe_code,
    reason = "zero-copy pread into MutByteSeq (Buffer<U8>, []U8, [N]U8)"
)]
pub fn sys_fd_read_at(
    fd_val: u64,
    seq_val: u64,
    off_val: u64,
    count_val: u64,
    file_off_val: u64,
) -> u64 {
    let (Some(fd), Some(off), Some(count), Some(file_off)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
        untag_small_int(file_off_val),
    ) else {
        return tag_small_int(-8);
    };
    if off < 0 || count < 0 || file_off < 0 {
        return tag_small_int(-8);
    }
    if fd < 0 {
        return tag_small_int(-7);
    }
    let (off, count) = (off as usize, count as usize);
    if (seq_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(seq_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &mut *hdr_ptr };
        if off.saturating_add(count) > hdr.len {
            return tag_small_int(-8);
        }
        if count == 0 {
            return tag_small_int(0);
        }
        if hdr.elem_size == 1 {
            // SAFETY: `off + count <= hdr.len` and `elem_size == 1`.
            let dst = unsafe { core::slice::from_raw_parts_mut(hdr.ptr.add(off), count) };
            return tag_small_int(sys_fd_read_at_raw_slice(fd as i32, dst, file_off));
        }
        let mut chunk = [0u8; 4096];
        let take = count.min(chunk.len());
        let Some(sub) = chunk.get_mut(..take) else {
            return tag_small_int(0);
        };
        let n = sys_fd_read_at_raw_slice(fd as i32, sub, file_off);
        if n > 0 {
            for (i, &b) in sub.iter().take(n as usize).enumerate() {
                // SAFETY: `off + i < hdr.len`.
                unsafe {
                    hdr.ptr
                        .cast::<u64>()
                        .add(off + i)
                        .write(tag_small_int(i64::from(b)));
                }
            }
        }
        return tag_small_int(n);
    }
    if seq_val == 0 || (seq_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let kind = unsafe { (*(seq_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(seq_val as *mut ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= vec.len` and `PACKED_U8` stores contiguous `u8`s.
            let dst = unsafe { core::slice::from_raw_parts_mut(vec.ptr.add(off), count) };
            tag_small_int(sys_fd_read_at_raw_slice(fd as i32, dst, file_off))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(seq_val as *mut ObjRawVec<u64>) };
            if off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            let mut chunk = [0u8; 4096];
            let take = count.min(chunk.len());
            let Some(sub) = chunk.get_mut(..take) else {
                return tag_small_int(0);
            };
            let n = sys_fd_read_at_raw_slice(fd as i32, sub, file_off);
            if n > 0 {
                for (i, &b) in sub.iter().take(n as usize).enumerate() {
                    // SAFETY: `off + i < vec.len`.
                    unsafe {
                        vec.ptr.add(off + i).write(tag_small_int(i64::from(b)));
                    }
                }
            }
            tag_small_int(n)
        }
        _ => tag_small_int(-8),
    }
}

/// Writes `seq_val[off..off+count]` to `fd` at `file_offset` without changing cursor.
#[allow(
    unsafe_code,
    reason = "zero-copy pwrite from ByteSeq (Buffer<U8>, bytes, []U8, [N]U8)"
)]
pub fn sys_fd_write_at(
    fd_val: u64,
    seq_val: u64,
    off_val: u64,
    count_val: u64,
    file_off_val: u64,
) -> u64 {
    let (Some(fd), Some(off), Some(count), Some(file_off)) = (
        untag_small_int(fd_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
        untag_small_int(file_off_val),
    ) else {
        return tag_small_int(-8);
    };
    if off < 0 || count < 0 || file_off < 0 {
        return tag_small_int(-8);
    }
    if fd < 0 {
        return tag_small_int(-7);
    }
    let (off, count) = (off as usize, count as usize);
    if (seq_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(seq_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &*hdr_ptr };
        if off.saturating_add(count) > hdr.len {
            return tag_small_int(-8);
        }
        if count == 0 {
            return tag_small_int(0);
        }
        if hdr.elem_size == 1 {
            // SAFETY: `off + count <= hdr.len` and `elem_size == 1`.
            let src = unsafe { core::slice::from_raw_parts(hdr.ptr.add(off), count) };
            return tag_small_int(sys_fd_write_at_raw_slice(fd as i32, src, file_off));
        }
        let mut chunk = [0u8; 4096];
        let mut written_total = 0usize;
        while written_total < count {
            let n = (count - written_total).min(chunk.len());
            let Some(sub) = chunk.get_mut(..n) else {
                break;
            };
            for (i, slot) in sub.iter_mut().enumerate() {
                // SAFETY: `off + written_total + i < hdr.len`.
                let v = unsafe { hdr.ptr.cast::<u64>().add(off + written_total + i).read() };
                *slot = untag_small_int(v).unwrap_or(0) as u8;
            }
            let Some(pos) = file_off.checked_add(written_total as i64) else {
                return tag_small_int(-8);
            };
            let w = sys_fd_write_at_raw_slice(fd as i32, sub, pos);
            if w < 0 {
                return tag_small_int(if written_total > 0 {
                    written_total as i64
                } else {
                    w
                });
            }
            if w == 0 {
                break;
            }
            written_total += w as usize;
        }
        return tag_small_int(written_total as i64);
    }
    if seq_val == 0 || (seq_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `seq_val` is an 8-byte aligned non-null object pointer with `ObjHeader`.
    let kind = unsafe { (*(seq_val as *const ObjHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
            let sb = unsafe { &*(seq_val as *const StaticBytes) };
            if off.saturating_add(count) > sb.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= sb.len`.
            let src = unsafe { core::slice::from_raw_parts(sb.ptr.add(off), count) };
            tag_small_int(sys_fd_write_at_raw_slice(fd as i32, src, file_off))
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &*(seq_val as *const ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `off + count <= vec.len` and `PACKED_U8` stores contiguous `u8`s.
            let src = unsafe { core::slice::from_raw_parts(vec.ptr.add(off), count) };
            tag_small_int(sys_fd_write_at_raw_slice(fd as i32, src, file_off))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &*(seq_val as *const ObjRawVec<u64>) };
            if off.saturating_add(count) > vec.len {
                return tag_small_int(-8);
            }
            if count == 0 {
                return tag_small_int(0);
            }
            let mut chunk = [0u8; 4096];
            let mut written_total = 0usize;
            while written_total < count {
                let n = (count - written_total).min(chunk.len());
                let Some(sub) = chunk.get_mut(..n) else {
                    break;
                };
                for (i, slot) in sub.iter_mut().enumerate() {
                    // SAFETY: `off + written_total + i < vec.len`.
                    let v = unsafe { vec.ptr.add(off + written_total + i).read() };
                    *slot = untag_small_int(v).unwrap_or(0) as u8;
                }
                let Some(pos) = file_off.checked_add(written_total as i64) else {
                    return tag_small_int(-8);
                };
                let w = sys_fd_write_at_raw_slice(fd as i32, sub, pos);
                if w < 0 {
                    return tag_small_int(if written_total > 0 {
                        written_total as i64
                    } else {
                        w
                    });
                }
                if w == 0 {
                    break;
                }
                written_total += w as usize;
            }
            tag_small_int(written_total as i64)
        }
        _ => tag_small_int(-8),
    }
}

/// Performs POSIX `ftruncate(fd, size)`.
#[allow(unsafe_code, reason = "POSIX ftruncate for Sys::Io::Fd")]
pub fn sys_fd_truncate(fd_val: u64, size_val: u64) -> u64 {
    let (Some(fd), Some(size)) = (untag_small_int(fd_val), untag_small_int(size_val)) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    if size < 0 {
        return tag_small_int(-8);
    }
    #[cfg(unix)]
    {
        // SAFETY: `fd` is a valid live descriptor and `size >= 0`.
        let rc = unsafe { unix_fd::ftruncate(fd as i32, size) };
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(5)))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = size;
        tag_small_int(-9)
    }
}

/// Queries the byte size of seekable `fd` without disturbing its cursor.
#[allow(unsafe_code, reason = "POSIX lseek save/restore for Sys::Io::Fd size")]
pub fn sys_fd_size(fd_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    #[cfg(unix)]
    {
        // SAFETY: `fd` is a valid live descriptor; SEEK_CUR (1) queries the current cursor.
        let cur = unsafe { unix_fd::lseek(fd as i32, 0, 1) };
        if cur < 0 {
            return tag_small_int(normalize_sys_io_errno(os::last_os_error(22)));
        }
        // SAFETY: `fd` is a valid live descriptor; SEEK_END (2) queries the byte size.
        let end = unsafe { unix_fd::lseek(fd as i32, 0, 2) };
        let err = if end < 0 { os::last_os_error(22) } else { 0 };
        // SAFETY: `fd` is a valid live descriptor; SEEK_SET (0) restores `cur`.
        let _ = unsafe { unix_fd::lseek(fd as i32, cur, 0) };
        if end < 0 {
            tag_small_int(normalize_sys_io_errno(err))
        } else if end > lang_abi::value::SMALL_INT_MAX {
            tag_small_int(-8)
        } else {
            tag_small_int(end)
        }
    }
    #[cfg(not(unix))]
    {
        tag_small_int(-9)
    }
}

#[allow(
    unsafe_code,
    reason = "POSIX ioctl with mutable byte buffer across all MutByteSeq layouts"
)]
pub fn sys_fd_ioctl_bytes(fd_val: u64, req_raw: u64, buf_val: u64) -> u64 {
    let Some(fd) = untag_small_int(fd_val) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    #[cfg(unix)]
    {
        if (buf_val & SMALL_INT_TAG) != 0 {
            let hdr_ptr = decode_handle::<SysBufHeader>(buf_val);
            if hdr_ptr.is_null() {
                return tag_small_int(-8);
            }
            // SAFETY: `hdr_ptr` is a live `SysBufHeader` exclusively borrowed via `mut`.
            let hdr = unsafe { &mut *hdr_ptr };
            if hdr.elem_size != 1 || (hdr.len > 0 && hdr.ptr.is_null()) {
                return tag_small_int(-8);
            }
            // SAFETY: caller exclusively borrows `mut buf`; kernel reads/writes `hdr.ptr`.
            let rc = unsafe { unix_fd::ioctl(fd as i32, req_raw, hdr.ptr) };
            return if rc < 0 {
                tag_small_int(normalize_sys_io_errno(os::last_os_error(22)))
            } else {
                tag_small_int(i64::from(rc))
            };
        }
        if buf_val == 0 || (buf_val & 7) != 0 {
            return tag_small_int(-8);
        }
        // SAFETY: `buf_val` is an 8-byte aligned non-null object pointer.
        let kind = unsafe { (*(buf_val as *const ObjHeader)).kind };
        match kind {
            KIND_PACKED_ARRAY => {
                // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
                let vec = unsafe { &mut *(buf_val as *mut ObjRawVec<u8>) };
                if vec.header.aux != PACKED_U8 {
                    return tag_small_int(-8);
                }
                // SAFETY: `vec.ptr` is contiguous mutable bytes exclusively borrowed via `mut`.
                let rc = unsafe { unix_fd::ioctl(fd as i32, req_raw, vec.ptr) };
                if rc < 0 {
                    tag_small_int(normalize_sys_io_errno(os::last_os_error(22)))
                } else {
                    tag_small_int(i64::from(rc))
                }
            }
            KIND_ARRAY => {
                // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
                let vec = unsafe { &mut *(buf_val as *mut ObjRawVec<u64>) };
                let n = vec.len;
                let mut stack_buf = [0u8; 4096];
                let mut heap_ptr: *mut u8 = core::ptr::null_mut();
                let mut heap_layout = Layout::new::<u8>();
                let ptr: *mut u8 = if n <= stack_buf.len() {
                    stack_buf.as_mut_ptr()
                } else {
                    let Ok(lay) = Layout::from_size_align(n, 8) else {
                        return tag_small_int(-112);
                    };
                    // SAFETY: temporary scratch buffer for unpacked byte array ioctl.
                    let raw = unsafe { alloc(lay) };
                    if raw.is_null() {
                        return tag_small_int(-112);
                    }
                    heap_ptr = raw;
                    heap_layout = lay;
                    raw
                };
                for i in 0..n {
                    // SAFETY: `i < n == vec.len`.
                    unsafe {
                        let v = vec.ptr.add(i).read();
                        ptr.add(i).write(untag_small_int(v).unwrap_or(0) as u8);
                    }
                }
                // SAFETY: `ptr` holds `n` writable scratch bytes for `ioctl`.
                let rc = unsafe { unix_fd::ioctl(fd as i32, req_raw, ptr) };
                let err = if rc < 0 { os::last_os_error(22) } else { 0 };
                if rc >= 0 {
                    for i in 0..n {
                        // SAFETY: `i < n == vec.len`.
                        unsafe {
                            let b = ptr.add(i).read();
                            vec.ptr.add(i).write(tag_small_int(i64::from(b)));
                        }
                    }
                }
                if !heap_ptr.is_null() {
                    // SAFETY: `heap_ptr` was allocated with `heap_layout`.
                    unsafe { dealloc(heap_ptr, heap_layout) };
                }
                if rc < 0 {
                    tag_small_int(normalize_sys_io_errno(err))
                } else {
                    tag_small_int(i64::from(rc))
                }
            }
            _ => tag_small_int(-8),
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (req_raw, buf_val);
        tag_small_int(-9)
    }
}

#[derive(Clone, Copy)]
struct MmapSlot {
    in_use: bool,
    ptr: *mut u8,
    len: usize,
    writable: bool,
}

impl MmapSlot {
    const EMPTY: Self = Self {
        in_use: false,
        ptr: core::ptr::null_mut(),
        len: 0,
        writable: false,
    };
}

const MAX_MMAP_SLOTS: usize = 64;
static MMAP_LOCK: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
static mut MMAP_SLOTS: [MmapSlot; MAX_MMAP_SLOTS] = [MmapSlot::EMPTY; MAX_MMAP_SLOTS];

#[inline]
fn mmap_lock() {
    while MMAP_LOCK
        .compare_exchange_weak(
            false,
            true,
            core::sync::atomic::Ordering::Acquire,
            core::sync::atomic::Ordering::Relaxed,
        )
        .is_err()
    {
        core::hint::spin_loop();
    }
}

#[inline]
fn mmap_unlock() {
    MMAP_LOCK.store(false, core::sync::atomic::Ordering::Release);
}

#[allow(
    unsafe_code,
    reason = "zero-alloc fixed 64-slot mmap descriptor table for linear Sys::Io::Mmap"
)]
pub fn sys_mmap_fd(fd_val: u64, off_raw: u64, len_val: u64, writable_val: u64) -> u64 {
    let (Some(fd), Some(len_i)) = (untag_small_int(fd_val), untag_small_int(len_val)) else {
        return tag_small_int(-8);
    };
    if fd < 0 {
        return tag_small_int(-7);
    }
    if len_i <= 0 {
        return tag_small_int(-8);
    }
    let Ok(off_i64) = i64::try_from(off_raw) else {
        return tag_small_int(-8);
    };
    let writable = writable_val == TAG_TRUE;
    #[cfg(unix)]
    {
        const PROT_READ: i32 = 1;
        const PROT_WRITE: i32 = 2;
        const MAP_SHARED: i32 = 1;
        let prot = if writable {
            PROT_READ | PROT_WRITE
        } else {
            PROT_READ
        };
        let len = len_i as usize;
        // SAFETY: POSIX `mmap(NULL, len, prot, MAP_SHARED, fd, off)`.
        let ptr = unsafe {
            unix_fd::mmap(
                core::ptr::null_mut(),
                len,
                prot,
                MAP_SHARED,
                fd as i32,
                off_i64,
            )
            .cast::<u8>()
        };
        if ptr as usize == usize::MAX {
            return tag_small_int(normalize_sys_io_errno(os::last_os_error(22)));
        }
        mmap_lock();
        let mut chosen = 0usize;
        // SAFETY: protected by `MMAP_LOCK`.
        unsafe {
            let slots = &raw mut MMAP_SLOTS;
            for (idx, slot) in (*slots).iter_mut().enumerate() {
                if !slot.in_use {
                    *slot = MmapSlot {
                        in_use: true,
                        ptr,
                        len,
                        writable,
                    };
                    chosen = idx + 1;
                    break;
                }
            }
        }
        mmap_unlock();
        if chosen == 0 {
            // SAFETY: table full — immediately unmap to avoid leaking mapping.
            unsafe {
                let _ = unix_fd::munmap(ptr.cast::<core::ffi::c_void>(), len);
            }
            return tag_small_int(-112);
        }
        tag_small_int(chosen as i64)
    }
    #[cfg(not(unix))]
    {
        let _ = (off_i64, writable);
        tag_small_int(-9)
    }
}

#[allow(
    unsafe_code,
    reason = "unmaps and frees a linear Sys::Io::Mmap descriptor slot"
)]
pub fn sys_munmap(id_val: u64) -> u64 {
    let Some(id) = untag_small_int(id_val) else {
        return tag_small_int(-8);
    };
    if id < 1 || (id as usize) > MAX_MMAP_SLOTS {
        return tag_small_int(-8);
    }
    let idx = (id as usize) - 1;
    mmap_lock();
    // SAFETY: protected by `MMAP_LOCK`.
    let taken = unsafe {
        let slots = &raw mut MMAP_SLOTS;
        if let Some(slot) = (*slots).get_mut(idx)
            && slot.in_use
        {
            let copy = *slot;
            *slot = MmapSlot::EMPTY;
            Some(copy)
        } else {
            None
        }
    };
    mmap_unlock();
    let Some(slot) = taken else {
        return tag_small_int(-7);
    };
    #[cfg(unix)]
    {
        // SAFETY: `slot.ptr` / `slot.len` came from `mmap` and linear `Mmap` guarantees single unmap.
        let rc = unsafe { unix_fd::munmap(slot.ptr.cast::<core::ffi::c_void>(), slot.len) };
        if rc < 0 {
            tag_small_int(normalize_sys_io_errno(os::last_os_error(22)))
        } else {
            tag_small_int(0)
        }
    }
    #[cfg(not(unix))]
    {
        let _ = slot;
        tag_small_int(-9)
    }
}

#[allow(unsafe_code, reason = "queries length of active Sys::Io::Mmap slot")]
pub fn sys_mmap_len(id_val: u64) -> u64 {
    let Some(id) = untag_small_int(id_val) else {
        return tag_small_int(0);
    };
    if id < 1 || (id as usize) > MAX_MMAP_SLOTS {
        return tag_small_int(0);
    }
    let idx = (id as usize) - 1;
    mmap_lock();
    // SAFETY: protected by `MMAP_LOCK`.
    let len = unsafe {
        let slots = &raw const MMAP_SLOTS;
        (*slots)
            .get(idx)
            .copied()
            .filter(|slot| slot.in_use)
            .map_or(0, |slot| slot.len)
    };
    mmap_unlock();
    tag_small_int(len as i64)
}

#[allow(
    unsafe_code,
    reason = "volatile byte copy from Sys::Io::Mmap into any MutByteSeq"
)]
pub fn sys_mmap_read_into(id_val: u64, off_val: u64, dst_val: u64, count_val: u64) -> u64 {
    let (Some(id), Some(off_i), Some(count_i)) = (
        untag_small_int(id_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-8);
    };
    if id < 1 || (id as usize) > MAX_MMAP_SLOTS || off_i < 0 || count_i < 0 {
        return tag_small_int(-8);
    }
    let off = off_i as usize;
    let count = count_i as usize;
    let idx = (id as usize) - 1;
    mmap_lock();
    // SAFETY: protected by `MMAP_LOCK`.
    let slot = unsafe {
        let slots = &raw const MMAP_SLOTS;
        (*slots).get(idx).copied().unwrap_or(MmapSlot::EMPTY)
    };
    mmap_unlock();
    if !slot.in_use {
        return tag_small_int(-7);
    }
    let Some(end) = off.checked_add(count) else {
        return tag_small_int(-8);
    };
    if end > slot.len {
        return tag_small_int(-8);
    }
    if (dst_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(dst_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &mut *hdr_ptr };
        if hdr.elem_size != 1 || count > hdr.len {
            return tag_small_int(-8);
        }
        for i in 0..count {
            // SAFETY: `off + i < slot.len` and `i < hdr.len`.
            unsafe {
                let b = core::ptr::read_volatile(slot.ptr.add(off + i));
                hdr.ptr.add(i).write(b);
            }
        }
        return tag_small_int(count as i64);
    }
    if dst_val == 0 || (dst_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `dst_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(dst_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || count > vec.len {
                return tag_small_int(-8);
            }
            for i in 0..count {
                // SAFETY: `off + i < slot.len` and `i < vec.len`.
                unsafe {
                    let b = core::ptr::read_volatile(slot.ptr.add(off + i));
                    vec.ptr.add(i).write(b);
                }
            }
            tag_small_int(count as i64)
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u64>) };
            if count > vec.len {
                return tag_small_int(-8);
            }
            for i in 0..count {
                // SAFETY: `off + i < slot.len` and `i < vec.len`.
                unsafe {
                    let b = core::ptr::read_volatile(slot.ptr.add(off + i));
                    vec.ptr.add(i).write(tag_small_int(i64::from(b)));
                }
            }
            tag_small_int(count as i64)
        }
        _ => tag_small_int(-8),
    }
}

#[allow(
    unsafe_code,
    reason = "volatile byte copy from raw Rust byte slice into writable Sys::Io::Mmap"
)]
pub fn sys_mmap_write_raw_slice(id_val: u64, off_val: u64, src: &[u8], count_val: u64) -> u64 {
    let (Some(id), Some(off_i), Some(count_i)) = (
        untag_small_int(id_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-8);
    };
    if id < 1 || (id as usize) > MAX_MMAP_SLOTS || off_i < 0 || count_i < 0 {
        return tag_small_int(-8);
    }
    let off = off_i as usize;
    let count = count_i as usize;
    if count > src.len() {
        return tag_small_int(-8);
    }
    let idx = (id as usize) - 1;
    mmap_lock();
    // SAFETY: protected by `MMAP_LOCK`.
    let slot = unsafe {
        let slots = &raw const MMAP_SLOTS;
        (*slots).get(idx).copied().unwrap_or(MmapSlot::EMPTY)
    };
    mmap_unlock();
    if !slot.in_use {
        return tag_small_int(-7);
    }
    if !slot.writable {
        return tag_small_int(-2);
    }
    let Some(end) = off.checked_add(count) else {
        return tag_small_int(-8);
    };
    if end > slot.len {
        return tag_small_int(-8);
    }
    for (i, &b) in src.iter().take(count).enumerate() {
        // SAFETY: `off + i < slot.len`.
        unsafe {
            core::ptr::write_volatile(slot.ptr.add(off + i), b);
        }
    }
    tag_small_int(count as i64)
}

#[allow(
    unsafe_code,
    reason = "volatile byte copy from any ByteSeq into writable Sys::Io::Mmap"
)]
pub fn sys_mmap_write_from(id_val: u64, off_val: u64, src_val: u64, count_val: u64) -> u64 {
    let (Some(id), Some(off_i), Some(count_i)) = (
        untag_small_int(id_val),
        untag_small_int(off_val),
        untag_small_int(count_val),
    ) else {
        return tag_small_int(-8);
    };
    if id < 1 || (id as usize) > MAX_MMAP_SLOTS || off_i < 0 || count_i < 0 {
        return tag_small_int(-8);
    }
    let off = off_i as usize;
    let count = count_i as usize;
    let idx = (id as usize) - 1;
    mmap_lock();
    // SAFETY: protected by `MMAP_LOCK`.
    let slot = unsafe {
        let slots = &raw const MMAP_SLOTS;
        (*slots).get(idx).copied().unwrap_or(MmapSlot::EMPTY)
    };
    mmap_unlock();
    if !slot.in_use {
        return tag_small_int(-7);
    }
    if !slot.writable {
        return tag_small_int(-2);
    }
    let Some(end) = off.checked_add(count) else {
        return tag_small_int(-8);
    };
    if end > slot.len {
        return tag_small_int(-8);
    }
    if (src_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(src_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &*hdr_ptr };
        if hdr.elem_size != 1 || count > hdr.len {
            return tag_small_int(-8);
        }
        for i in 0..count {
            // SAFETY: `i < hdr.len` and `off + i < slot.len`.
            unsafe {
                let b = hdr.ptr.add(i).read();
                core::ptr::write_volatile(slot.ptr.add(off + i), b);
            }
        }
        return tag_small_int(count as i64);
    }
    if src_val == 0 || (src_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `src_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(src_val as *const ObjHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
            let sb = unsafe { &*(src_val as *const StaticBytes) };
            if count > sb.len {
                return tag_small_int(-8);
            }
            for i in 0..count {
                // SAFETY: `i < sb.len` and `off + i < slot.len`.
                unsafe {
                    let b = sb.ptr.add(i).read();
                    core::ptr::write_volatile(slot.ptr.add(off + i), b);
                }
            }
            tag_small_int(count as i64)
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &*(src_val as *const ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || count > vec.len {
                return tag_small_int(-8);
            }
            for i in 0..count {
                // SAFETY: `i < vec.len` and `off + i < slot.len`.
                unsafe {
                    let b = vec.ptr.add(i).read();
                    core::ptr::write_volatile(slot.ptr.add(off + i), b);
                }
            }
            tag_small_int(count as i64)
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &*(src_val as *const ObjRawVec<u64>) };
            if count > vec.len {
                return tag_small_int(-8);
            }
            for i in 0..count {
                // SAFETY: `i < vec.len` and `off + i < slot.len`.
                unsafe {
                    let v = vec.ptr.add(i).read();
                    core::ptr::write_volatile(
                        slot.ptr.add(off + i),
                        untag_small_int(v).unwrap_or(0) as u8,
                    );
                }
            }
            tag_small_int(count as i64)
        }
        _ => tag_small_int(-8),
    }
}

#[allow(unsafe_code, reason = "OS CSPRNG entropy fill for Sys::Random::fill")]
fn fill_os_random_slice(dst: &mut [u8]) -> i64 {
    if dst.is_empty() {
        return 0;
    }
    #[cfg(unix)]
    {
        #[cfg(target_os = "macos")]
        const O_CLOEXEC: i32 = 0x1000000;
        #[cfg(not(target_os = "macos"))]
        const O_CLOEXEC: i32 = 0x80000;
        const URANDOM_PATH: &[u8] = b"/dev/urandom\0";
        // SAFETY: NUL-terminated path to OS CSPRNG device.
        let fd = unsafe { unix_fd::open(URANDOM_PATH.as_ptr(), O_CLOEXEC) };
        if fd < 0 {
            return normalize_sys_io_errno(os::last_os_error(5));
        }
        let mut filled = 0usize;
        let mut err_out = 0i64;
        while filled < dst.len() {
            // SAFETY: `filled < dst.len()`.
            let n = unsafe { unix_fd::read(fd, dst.as_mut_ptr().add(filled), dst.len() - filled) };
            if n > 0 {
                filled += n as usize;
            } else if n == 0 {
                err_out = -8;
                break;
            } else {
                let norm = normalize_sys_io_errno(os::last_os_error(5));
                if norm == -5 {
                    continue;
                }
                err_out = norm;
                break;
            }
        }
        // SAFETY: `fd` was opened above.
        unsafe {
            let _ = unix_fd::close(fd);
        }
        err_out
    }
    #[cfg(windows)]
    {
        #[link(name = "bcrypt")]
        unsafe extern "system" {
            fn BCryptGenRandom(
                h_algorithm: *mut core::ffi::c_void,
                pb_buffer: *mut u8,
                cb_buffer: u32,
                dw_flags: u32,
            ) -> i32;
        }
        const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 0x0000_0002;
        let mut off = 0usize;
        while off < dst.len() {
            let chunk = (dst.len() - off).min(u32::MAX as usize) as u32;
            // SAFETY: `off + chunk <= dst.len()`.
            let status = unsafe {
                BCryptGenRandom(
                    core::ptr::null_mut(),
                    dst.as_mut_ptr().add(off),
                    chunk,
                    BCRYPT_USE_SYSTEM_PREFERRED_RNG,
                )
            };
            if status < 0 {
                return -105;
            }
            off += chunk as usize;
        }
        0
    }
    #[cfg(not(any(unix, windows)))]
    {
        let _ = dst;
        -9
    }
}

#[allow(
    unsafe_code,
    reason = "fills any MutByteSeq layout with OS CSPRNG bytes for Sys::Random::fill"
)]
pub fn sys_random_fill(dst_val: u64) -> u64 {
    if (dst_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(dst_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-8);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader` exclusively borrowed via `mut`.
        let hdr = unsafe { &mut *hdr_ptr };
        if hdr.elem_size != 1 {
            return tag_small_int(-8);
        }
        if hdr.len == 0 {
            return tag_small_int(0);
        }
        // SAFETY: `hdr.ptr` has `hdr.len` writable bytes.
        let slice = unsafe { core::slice::from_raw_parts_mut(hdr.ptr, hdr.len) };
        return tag_small_int(fill_os_random_slice(slice));
    }
    if dst_val == 0 || (dst_val & 7) != 0 {
        return tag_small_int(-8);
    }
    // SAFETY: `dst_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(dst_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 {
                return tag_small_int(-8);
            }
            if vec.len == 0 {
                return tag_small_int(0);
            }
            // SAFETY: `vec.ptr` has `vec.len` writable bytes.
            let slice = unsafe { core::slice::from_raw_parts_mut(vec.ptr, vec.len) };
            tag_small_int(fill_os_random_slice(slice))
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u64>) };
            let mut chunk = [0u8; 4096];
            let mut off = 0usize;
            while off < vec.len {
                let n = (vec.len - off).min(chunk.len());
                let Some(slice) = chunk.get_mut(..n) else {
                    break;
                };
                let rc = fill_os_random_slice(slice);
                if rc < 0 {
                    return tag_small_int(rc);
                }
                for (i, &b) in slice.iter().enumerate() {
                    // SAFETY: `off + i < vec.len`.
                    unsafe {
                        vec.ptr.add(off + i).write(tag_small_int(i64::from(b)));
                    }
                }
                off += n;
            }
            tag_small_int(0)
        }
        _ => tag_small_int(-8),
    }
}

/// Copies `dst.len()` bytes from any non-GC `ByteSeq` (`Sys::Buffer<U8>`, `KIND_STATIC_BYTES`,
/// packed `[n]U8`, or `[]U8`) starting at `off` into `dst`.
/// Returns `true` on success, `false` if out of bounds or unsupported layout.
#[allow(
    unsafe_code,
    reason = "reads a byte range from any ByteSeq layout for Bytes::from_slice and Builder"
)]
pub fn sys_read_byte_seq_range(src_val: u64, off: usize, dst: &mut [u8]) -> bool {
    let cnt = dst.len();
    let Some(end) = off.checked_add(cnt) else {
        return false;
    };
    if cnt == 0 {
        return true;
    }
    if (src_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(src_val);
        if hdr_ptr.is_null() {
            return false;
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &*hdr_ptr };
        if end > hdr.len {
            return false;
        }
        if hdr.elem_size == 1 {
            // SAFETY: `off + cnt <= hdr.len`.
            let src = unsafe { core::slice::from_raw_parts(hdr.ptr.add(off), cnt) };
            dst.copy_from_slice(src);
            return true;
        }
        for (i, slot) in dst.iter_mut().enumerate() {
            // SAFETY: `off + i < hdr.len`.
            let v = unsafe { hdr.ptr.cast::<u64>().add(off + i).read() };
            let Some(b) = untag_small_int(v) else {
                return false;
            };
            *slot = b as u8;
        }
        return true;
    }
    if src_val == 0 || (src_val & 7) != 0 {
        return false;
    }
    // SAFETY: `src_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(src_val as *const ObjHeader)).kind };
    match kind {
        KIND_STATIC_BYTES => {
            // SAFETY: `kind == KIND_STATIC_BYTES`.
            let sb = unsafe { &*(src_val as *const StaticBytes) };
            if end > sb.len {
                return false;
            }
            // SAFETY: `off + cnt <= sb.len`.
            let src = unsafe { core::slice::from_raw_parts(sb.ptr.add(off), cnt) };
            dst.copy_from_slice(src);
            true
        }
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY`.
            let vec = unsafe { &*(src_val as *const ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || end > vec.len {
                return false;
            }
            // SAFETY: `off + cnt <= vec.len`.
            let src = unsafe { core::slice::from_raw_parts(vec.ptr.add(off), cnt) };
            dst.copy_from_slice(src);
            true
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY`.
            let vec = unsafe { &*(src_val as *const ObjRawVec<u64>) };
            if end > vec.len {
                return false;
            }
            for (i, slot) in dst.iter_mut().enumerate() {
                // SAFETY: `off + i < vec.len`.
                let v = unsafe { vec.ptr.add(off + i).read() };
                let Some(b) = untag_small_int(v) else {
                    return false;
                };
                *slot = b as u8;
            }
            true
        }
        _ => false,
    }
}

/// Copies `src` bytes into any mutable byte sequence at `dst_off` (`Sys::Buffer<U8>`, packed `[n]U8`, or `[]U8`).
/// Overlap-safe when `src` aliases `dst` (`core::ptr::copy`).
/// Returns `true` on success, or `false` if out of bounds or unsupported layout.
#[allow(
    unsafe_code,
    reason = "copies bytes into any MutByteSeq layout at offset for Bytes::copy_slice"
)]
pub fn sys_copy_bytes_into_dst_at(dst_val: u64, dst_off: usize, src: &[u8]) -> bool {
    let n = src.len();
    let Some(end) = dst_off.checked_add(n) else {
        return false;
    };
    if (dst_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(dst_val);
        if hdr_ptr.is_null() {
            return false;
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &mut *hdr_ptr };
        if hdr.elem_size != 1 || end > hdr.len {
            return false;
        }
        if n > 0 {
            // SAFETY: `dst_off + n <= hdr.len`; `copy` handles overlapping regions safely.
            unsafe {
                core::ptr::copy(src.as_ptr(), hdr.ptr.add(dst_off), n);
            }
        }
        return true;
    }
    if dst_val == 0 || (dst_val & 7) != 0 {
        return false;
    }
    // SAFETY: `dst_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(dst_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || end > vec.len {
                return false;
            }
            if n > 0 {
                // SAFETY: `dst_off + n <= vec.len`; `copy` handles overlapping regions safely.
                unsafe {
                    core::ptr::copy(src.as_ptr(), vec.ptr.add(dst_off), n);
                }
            }
            true
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u64>) };
            if end > vec.len {
                return false;
            }
            for (i, &b) in src.iter().enumerate() {
                // SAFETY: `dst_off + i < vec.len`.
                unsafe {
                    vec.ptr.add(dst_off + i).write(tag_small_int(i64::from(b)));
                }
            }
            true
        }
        _ => false,
    }
}

/// Overlap-safe byte copy from any `ByteSeq` (`Sys::Buffer<U8>`, `KIND_STATIC_BYTES`, packed `[n]U8`,
/// or `[]U8`) into any mutable `ByteSeq` (`Sys::Buffer<U8>`, packed `[n]U8`, or `[]U8`).
/// Returns `true` on success, or `false` on bounds/type error.
#[allow(
    unsafe_code,
    reason = "overlap-safe ByteSeq-to-MutByteSeq copy for Bytes::copy_slice"
)]
pub fn sys_bytes_copy_slice(
    dst_val: u64,
    dst_off_val: u64,
    src_val: u64,
    src_off_val: u64,
    count_val: u64,
) -> bool {
    let (Some(doff_i), Some(soff_i), Some(cnt_i)) = (
        untag_small_int(dst_off_val),
        untag_small_int(src_off_val),
        untag_small_int(count_val),
    ) else {
        return false;
    };
    if doff_i < 0 || soff_i < 0 || cnt_i < 0 {
        return false;
    }
    let doff = doff_i as usize;
    let soff = soff_i as usize;
    let cnt = cnt_i as usize;
    let (Some(src_end), Some(dst_end)) = (soff.checked_add(cnt), doff.checked_add(cnt)) else {
        return false;
    };
    if cnt == 0 {
        return true;
    }

    // Fast path: raw contiguous byte source (`Sys::Buffer<U8>` elem_size==1, `KIND_STATIC_BYTES`, `KIND_PACKED_ARRAY` PACKED_U8).
    let raw_src: Option<*const u8> = if (src_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(src_val);
        if hdr_ptr.is_null() {
            return false;
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader`.
        let hdr = unsafe { &*hdr_ptr };
        if src_end > hdr.len {
            return false;
        }
        if hdr.elem_size == 1 {
            // SAFETY: `soff + cnt <= hdr.len`.
            Some(unsafe { hdr.ptr.add(soff) })
        } else {
            None
        }
    } else if src_val == 0 || (src_val & 7) != 0 {
        return false;
    } else {
        // SAFETY: `src_val` is an 8-byte aligned non-null object pointer.
        let kind = unsafe { (*(src_val as *const ObjHeader)).kind };
        match kind {
            KIND_STATIC_BYTES => {
                // SAFETY: `kind == KIND_STATIC_BYTES` guarantees `StaticBytes`.
                let sb = unsafe { &*(src_val as *const StaticBytes) };
                if src_end > sb.len {
                    return false;
                }
                // SAFETY: `soff + cnt <= sb.len`.
                Some(unsafe { sb.ptr.add(soff) })
            }
            KIND_PACKED_ARRAY => {
                // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
                let vec = unsafe { &*(src_val as *const ObjRawVec<u8>) };
                if vec.header.aux != PACKED_U8 || src_end > vec.len {
                    return false;
                }
                // SAFETY: `soff + cnt <= vec.len`.
                Some(unsafe { vec.ptr.add(soff) })
            }
            KIND_ARRAY => None,
            _ => return false,
        }
    };

    if let Some(src_ptr) = raw_src {
        // SAFETY: `src_ptr` is valid for `cnt` bytes.
        let src_slice = unsafe { core::slice::from_raw_parts(src_ptr, cnt) };
        return sys_copy_bytes_into_dst_at(dst_val, doff, src_slice);
    }

    // Fallback: boxed `KIND_ARRAY` (`u64` tagged SmallInts) or non-byte-packed `Sys::Buffer`.
    // Handle self-overlap (`dst_val == src_val && doff > soff`) by copying backwards.
    let read_src_byte = |i: usize| -> Option<u8> {
        let idx = soff + i;
        if (src_val & SMALL_INT_TAG) != 0 {
            let hdr_ptr = decode_handle::<SysBufHeader>(src_val);
            if hdr_ptr.is_null() {
                return None;
            }
            // SAFETY: `idx < hdr.len`.
            let v = unsafe { (*hdr_ptr).ptr.cast::<u64>().add(idx).read() };
            untag_small_int(v).map(|x| x as u8)
        } else {
            // SAFETY: `kind == KIND_ARRAY` verified above.
            let vec = unsafe { &*(src_val as *const ObjRawVec<u64>) };
            if idx >= vec.len {
                return None;
            }
            // SAFETY: `idx < vec.len`.
            let v = unsafe { vec.ptr.add(idx).read() };
            untag_small_int(v).map(|x| x as u8)
        }
    };

    let reverse = dst_val == src_val && doff > soff;
    let write_dst_byte = |i: usize, b: u8| -> bool {
        let idx = doff + i;
        if (dst_val & SMALL_INT_TAG) != 0 {
            let hdr_ptr = decode_handle::<SysBufHeader>(dst_val);
            if hdr_ptr.is_null() {
                return false;
            }
            // SAFETY: `hdr_ptr` is valid.
            let hdr = unsafe { &mut *hdr_ptr };
            if hdr.elem_size != 1 || dst_end > hdr.len {
                return false;
            }
            // SAFETY: `idx < hdr.len`.
            unsafe { hdr.ptr.add(idx).write(b) };
            true
        } else if dst_val == 0 || (dst_val & 7) != 0 {
            false
        } else {
            // SAFETY: `dst_val` is an 8-byte aligned non-null object pointer.
            let kind = unsafe { (*(dst_val as *const ObjHeader)).kind };
            match kind {
                KIND_PACKED_ARRAY => {
                    // SAFETY: `kind == KIND_PACKED_ARRAY`.
                    let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u8>) };
                    if vec.header.aux != PACKED_U8 || dst_end > vec.len {
                        return false;
                    }
                    // SAFETY: `idx < vec.len`.
                    unsafe { vec.ptr.add(idx).write(b) };
                    true
                }
                KIND_ARRAY => {
                    // SAFETY: `kind == KIND_ARRAY`.
                    let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u64>) };
                    if dst_end > vec.len {
                        return false;
                    }
                    // SAFETY: `idx < vec.len`.
                    unsafe { vec.ptr.add(idx).write(tag_small_int(i64::from(b))) };
                    true
                }
                _ => false,
            }
        }
    };

    if reverse {
        for i in (0..cnt).rev() {
            let Some(b) = read_src_byte(i) else {
                return false;
            };
            if !write_dst_byte(i, b) {
                return false;
            }
        }
    } else {
        for i in 0..cnt {
            let Some(b) = read_src_byte(i) else {
                return false;
            };
            if !write_dst_byte(i, b) {
                return false;
            }
        }
    }
    true
}

/// Copies `src` bytes into any mutable byte sequence (`Sys::Buffer<U8>`, packed `[n]U8`, or `[]U8`).
/// Returns tagged byte count on success, or `-1` (`BufferTooSmall`) if `src.len()` exceeds capacity.
#[allow(
    unsafe_code,
    reason = "copies bytes into any MutByteSeq layout for Sys::Format::{write_str, write_f64, write_f32}"
)]
pub fn sys_copy_slice_to_dst(dst_val: u64, src: &[u8]) -> u64 {
    let n = src.len();
    if (dst_val & SMALL_INT_TAG) != 0 {
        let hdr_ptr = decode_handle::<SysBufHeader>(dst_val);
        if hdr_ptr.is_null() {
            return tag_small_int(-1);
        }
        // SAFETY: `hdr_ptr` is a live `SysBufHeader` exclusively borrowed via `mut`.
        let hdr = unsafe { &mut *hdr_ptr };
        if hdr.elem_size != 1 || n > hdr.len {
            return tag_small_int(-1);
        }
        if n > 0 {
            // SAFETY: `hdr.ptr` has `hdr.len >= n` writable bytes.
            unsafe {
                core::ptr::copy_nonoverlapping(src.as_ptr(), hdr.ptr, n);
            }
        }
        return tag_small_int(n as i64);
    }
    if dst_val == 0 || (dst_val & 7) != 0 {
        return tag_small_int(-1);
    }
    // SAFETY: `dst_val` is an 8-byte aligned non-null object pointer.
    let kind = unsafe { (*(dst_val as *const ObjHeader)).kind };
    match kind {
        KIND_PACKED_ARRAY => {
            // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `ObjRawVec<u8>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u8>) };
            if vec.header.aux != PACKED_U8 || n > vec.len {
                return tag_small_int(-1);
            }
            if n > 0 {
                // SAFETY: `vec.ptr` has `vec.len >= n` writable bytes.
                unsafe {
                    core::ptr::copy_nonoverlapping(src.as_ptr(), vec.ptr, n);
                }
            }
            tag_small_int(n as i64)
        }
        KIND_ARRAY => {
            // SAFETY: `kind == KIND_ARRAY` guarantees `ObjRawVec<u64>`.
            let vec = unsafe { &mut *(dst_val as *mut ObjRawVec<u64>) };
            if n > vec.len {
                return tag_small_int(-1);
            }
            for (i, &b) in src.iter().enumerate() {
                // SAFETY: `i < n <= vec.len`.
                unsafe {
                    vec.ptr.add(i).write(tag_small_int(i64::from(b)));
                }
            }
            tag_small_int(n as i64)
        }
        _ => tag_small_int(-1),
    }
}

#[allow(
    unsafe_code,
    reason = "reads static UTF-8 text object in zero-GC Sys::Format::write_str"
)]
pub fn sys_str_copy_bytes(dst_val: u64, str_val: u64) -> u64 {
    if str_val == 0 || (str_val & 7) != 0 {
        return tag_small_int(-1);
    }
    // SAFETY: caller passes a valid non-GC static string/bytes object.
    unsafe {
        let hdr = &*(str_val as *const ObjHeader);
        if hdr.kind != KIND_STATIC_STR && hdr.kind != KIND_STATIC_BYTES {
            return tag_small_int(-1);
        }
        let sb = &*(str_val as *const StaticBytes);
        let bytes = if sb.len == 0 || sb.ptr.is_null() {
            &[]
        } else {
            core::slice::from_raw_parts(sb.ptr, sb.len)
        };
        sys_copy_slice_to_dst(dst_val, bytes)
    }
}

struct StackFmtBuf {
    buf: [u8; 64],
    len: usize,
}

impl core::fmt::Write for StackFmtBuf {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let bytes = s.as_bytes();
        let rem = self.buf.len().saturating_sub(self.len);
        if bytes.len() > rem {
            return Err(core::fmt::Error);
        }
        if let Some(dst) = self.buf.get_mut(self.len..self.len + bytes.len()) {
            dst.copy_from_slice(bytes);
            self.len += bytes.len();
            Ok(())
        } else {
            Err(core::fmt::Error)
        }
    }
}

pub fn sys_format_f64(dst_val: u64, x: f64) -> u64 {
    use core::fmt::Write as _;
    let mut out = StackFmtBuf {
        buf: [0u8; 64],
        len: 0,
    };
    let ok = if x.is_nan() {
        out.write_str("NaN").is_ok()
    } else if x.is_infinite() {
        out.write_str(if x.is_sign_negative() { "-inf" } else { "inf" })
            .is_ok()
    } else {
        write!(&mut out, "{x}").is_ok()
    };
    if !ok {
        return tag_small_int(-1);
    }
    sys_copy_slice_to_dst(dst_val, out.buf.get(..out.len).unwrap_or(&[]))
}

pub fn sys_format_f32(dst_val: u64, x: f32) -> u64 {
    use core::fmt::Write as _;
    let mut out = StackFmtBuf {
        buf: [0u8; 64],
        len: 0,
    };
    let ok = if x.is_nan() {
        out.write_str("NaN").is_ok()
    } else if x.is_infinite() {
        out.write_str(if x.is_sign_negative() { "-inf" } else { "inf" })
            .is_ok()
    } else {
        write!(&mut out, "{x}").is_ok()
    };
    if !ok {
        return tag_small_int(-1);
    }
    sys_copy_slice_to_dst(dst_val, out.buf.get(..out.len).unwrap_or(&[]))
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

/// Performs a volatile 8-bit MMIO read.
///
/// # Safety
/// `addr` must point to a readable 8-bit MMIO register or memory location.
#[allow(
    unsafe_code,
    reason = "volatile 8-bit MMIO register read (`Sys::Mmio::read<U8>`)"
)]
pub unsafe fn sys_mmio_read_u8(addr: u64) -> u64 {
    // SAFETY: caller supplies a valid MMIO register address.
    let v = unsafe { core::ptr::read_volatile(addr as usize as *const u8) };
    tag_small_int(i64::from(v))
}

/// Performs a volatile 8-bit MMIO write.
///
/// # Safety
/// `addr` must point to a writable 8-bit MMIO register or memory location.
#[allow(
    unsafe_code,
    reason = "volatile 8-bit MMIO register write (`Sys::Mmio::write<U8>`)"
)]
pub unsafe fn sys_mmio_write_u8(addr: u64, val: u64) {
    // SAFETY: caller supplies a valid MMIO register address.
    unsafe { core::ptr::write_volatile(addr as usize as *mut u8, val as u8) };
}

/// Performs a volatile 16-bit MMIO read.
///
/// # Safety
/// `addr` must be 2-byte aligned and point to a readable 16-bit MMIO register.
#[allow(
    unsafe_code,
    reason = "volatile 16-bit MMIO register read (`Sys::Mmio::read<U16>`)"
)]
pub unsafe fn sys_mmio_read_u16(addr: u64) -> u64 {
    // SAFETY: caller proved `Aligned2` and supplies a valid MMIO register address.
    let v = unsafe { core::ptr::read_volatile(addr as usize as *const u16) };
    tag_small_int(i64::from(v))
}

/// Performs a volatile 16-bit MMIO write.
///
/// # Safety
/// `addr` must be 2-byte aligned and point to a writable 16-bit MMIO register.
#[allow(
    unsafe_code,
    reason = "volatile 16-bit MMIO register write (`Sys::Mmio::write<U16>`)"
)]
pub unsafe fn sys_mmio_write_u16(addr: u64, val: u64) {
    // SAFETY: caller proved `Aligned2` and supplies a valid MMIO register address.
    unsafe { core::ptr::write_volatile(addr as usize as *mut u16, val as u16) };
}

/// Performs a volatile 32-bit MMIO read.
///
/// # Safety
/// `addr` must be 4-byte aligned and point to a readable 32-bit MMIO register.
#[allow(
    unsafe_code,
    reason = "volatile 32-bit MMIO register read (`Sys::Mmio::read<U32>`)"
)]
pub unsafe fn sys_mmio_read_u32(addr: u64) -> u64 {
    // SAFETY: caller proved `Aligned4` and supplies a valid MMIO register address.
    let v = unsafe { core::ptr::read_volatile(addr as usize as *const u32) };
    tag_small_int(i64::from(v))
}

/// Performs a volatile 32-bit MMIO write.
///
/// # Safety
/// `addr` must be 4-byte aligned and point to a writable 32-bit MMIO register.
#[allow(
    unsafe_code,
    reason = "volatile 32-bit MMIO register write (`Sys::Mmio::write<U32>`)"
)]
pub unsafe fn sys_mmio_write_u32(addr: u64, val: u64) {
    // SAFETY: caller proved `Aligned4` and supplies a valid MMIO register address.
    unsafe { core::ptr::write_volatile(addr as usize as *mut u32, val as u32) };
}
