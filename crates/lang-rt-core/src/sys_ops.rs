use core::alloc::Layout;

use lang_abi::{
    heap::{KIND_ARRAY, KIND_PACKED_ARRAY, KIND_RECORD, KIND_STATIC_BYTES, PACKED_U8},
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
/// `-9` Unsupported, `-100 - errno` OsError(errno).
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
                os_flags |= 0x0200;
            }
            if (flags & 512) != 0 {
                os_flags |= 0x0400;
            }
            if (flags & 2048) != 0 {
                os_flags |= 0x0004;
            }
        }
        #[cfg(not(target_os = "macos"))]
        {
            os_flags |= flags & (64 | 512 | 2048);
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
        pub(super) fn fcntl(fd: i32, cmd: i32, ...) -> i32;
        pub(super) fn poll(fds: *mut PollFd, nfds: u64, timeout: i32) -> i32;
        pub(super) fn ioctl(fd: i32, request: u64, ...) -> i32;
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
pub fn sys_fd_ioctl(fd_val: u64, req_val: u64, arg_val: u64) -> u64 {
    let (Some(fd), Some(req), Some(arg)) = (
        untag_small_int(fd_val),
        untag_small_int(req_val),
        untag_small_int(arg_val),
    ) else {
        return tag_small_int(-22);
    };
    if fd < 0 {
        return tag_small_int(-9);
    }
    #[cfg(unix)]
    {
        // SAFETY: integer ioctl on live opened fd.
        let rc = unsafe { unix_fd::ioctl(fd as i32, req as u64, arg as usize) };
        if rc < 0 {
            let code = os::last_os_error(22);
            tag_small_int(-i64::from(code))
        } else {
            tag_small_int(i64::from(rc))
        }
    }
    #[cfg(not(unix))]
    {
        let _ = (req, arg);
        tag_small_int(-38)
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
    os::os_exit(code);
}
