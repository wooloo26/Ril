//! Thin OS/libc abstraction layer so `lang-rt-core` compiles as `#![no_std]` for standalone
//! `liblrt_core.a` archives (avoiding linking Rust `std`, shrinking binaries from ~2.9 MB to ~25 KB)
//! while continuing to work seamlessly inside `std` host builds (JIT & Windows).

#[cfg(unix)]
#[allow(
    unsafe_code,
    reason = "shared POSIX byte I/O declarations for hosted and no-std builds"
)]
unsafe extern "C" {
    pub(crate) fn read(fd: i32, buf: *mut core::ffi::c_void, count: usize) -> isize;
    pub(crate) fn write(fd: i32, buf: *const core::ffi::c_void, count: usize) -> isize;
}

#[cfg(all(feature = "no-std", unix))]
#[allow(unsafe_code, reason = "direct libc bindings for zero-std nogc runtime")]
mod imp {
    use core::alloc::Layout;
    use core::ffi::c_void;

    #[repr(C)]
    struct Timespec {
        tv_sec: i64,
        tv_nsec: i64,
    }

    const CLOCK_REALTIME: i32 = 0;
    #[cfg(target_os = "macos")]
    const CLOCK_MONOTONIC: i32 = 6;
    #[cfg(not(target_os = "macos"))]
    const CLOCK_MONOTONIC: i32 = 1;

    #[repr(C)]
    struct Tm {
        tm_sec: i32,
        tm_min: i32,
        tm_hour: i32,
        tm_mday: i32,
        tm_mon: i32,
        tm_year: i32,
        tm_wday: i32,
        tm_yday: i32,
        tm_isdst: i32,
        _pad: [u64; 4],
    }

    unsafe extern "C" {
        fn malloc(size: usize) -> *mut c_void;
        fn realloc(ptr: *mut c_void, size: usize) -> *mut c_void;
        fn free(ptr: *mut c_void);
        fn getenv(name: *const u8) -> *const u8;
        fn exit(code: i32) -> !;
        fn abort() -> !;
        fn clock_gettime(clk_id: i32, tp: *mut Timespec) -> i32;
        fn nanosleep(req: *const Timespec, rem: *mut Timespec) -> i32;
        fn localtime_r(timep: *const i64, result: *mut Tm) -> *mut Tm;
        fn gmtime_r(timep: *const i64, result: *mut Tm) -> *mut Tm;
        #[cfg(target_os = "macos")]
        fn __error() -> *mut i32;
        #[cfg(not(target_os = "macos"))]
        fn __errno_location() -> *mut i32;
        fn round(x: f64) -> f64;
        fn pow(x: f64, y: f64) -> f64;
        fn exp(x: f64) -> f64;
        fn log(x: f64) -> f64;
        fn sin(x: f64) -> f64;
        fn cos(x: f64) -> f64;
        fn tan(x: f64) -> f64;
        fn atan2(y: f64, x: f64) -> f64;
        fn asin(x: f64) -> f64;
        fn acos(x: f64) -> f64;
        fn atan(x: f64) -> f64;
        fn log2(x: f64) -> f64;
        fn log10(x: f64) -> f64;
        fn hypot(x: f64, y: f64) -> f64;
        fn sinh(x: f64) -> f64;
        fn cosh(x: f64) -> f64;
        fn tanh(x: f64) -> f64;
        fn fma(a: f64, b: f64, c: f64) -> f64;
        fn fmaf(a: f32, b: f32, c: f32) -> f32;
        fn sysconf(name: i32) -> isize;
        fn pthread_mutex_init(mutex: *mut c_void, attr: *const c_void) -> i32;
        fn pthread_mutex_destroy(mutex: *mut c_void) -> i32;
        fn pthread_mutex_lock(mutex: *mut c_void) -> i32;
        fn pthread_mutex_trylock(mutex: *mut c_void) -> i32;
        fn pthread_mutex_unlock(mutex: *mut c_void) -> i32;
        fn pthread_cond_init(cond: *mut c_void, attr: *const c_void) -> i32;
        fn pthread_cond_destroy(cond: *mut c_void) -> i32;
        fn pthread_cond_wait(cond: *mut c_void, mutex: *mut c_void) -> i32;
        fn pthread_cond_signal(cond: *mut c_void) -> i32;
        fn pthread_cond_broadcast(cond: *mut c_void) -> i32;
        fn pthread_create(
            thread: *mut usize,
            attr: *const c_void,
            start_routine: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
            arg: *mut c_void,
        ) -> i32;
        fn pthread_detach(thread: usize) -> i32;
        fn pthread_self() -> usize;
    }

    #[cfg(target_os = "macos")]
    const SC_NPROCESSORS_ONLN: i32 = 58;
    #[cfg(not(target_os = "macos"))]
    const SC_NPROCESSORS_ONLN: i32 = 84;

    #[repr(C, align(8))]
    pub(crate) struct OsMutex {
        raw: core::cell::UnsafeCell<[u64; 8]>,
    }

    // SAFETY: POSIX `pthread_mutex_t` is thread-safe for concurrent lock/unlock across threads.
    unsafe impl Sync for OsMutex {}

    impl OsMutex {
        pub(crate) const fn uninit() -> Self {
            Self {
                raw: core::cell::UnsafeCell::new([0; 8]),
            }
        }
        pub(crate) unsafe fn init(&self) {
            // SAFETY: 64-byte 8-byte-aligned buffer covers Linux/macOS `pthread_mutex_t`.
            unsafe {
                let _ = pthread_mutex_init(self.raw.get().cast::<c_void>(), core::ptr::null());
            }
        }
        pub(crate) unsafe fn destroy(&mut self) {
            // SAFETY: initialized mutex with exclusive access.
            unsafe {
                let _ = pthread_mutex_destroy(self.raw.get().cast::<c_void>());
            }
        }
        pub(crate) unsafe fn lock(&self) {
            // SAFETY: initialized mutex.
            unsafe {
                let _ = pthread_mutex_lock(self.raw.get().cast::<c_void>());
            }
        }
        pub(crate) unsafe fn try_lock(&self) -> bool {
            // SAFETY: initialized mutex.
            unsafe { pthread_mutex_trylock(self.raw.get().cast::<c_void>()) == 0 }
        }
        pub(crate) unsafe fn unlock(&self) {
            // SAFETY: caller holds this mutex.
            unsafe {
                let _ = pthread_mutex_unlock(self.raw.get().cast::<c_void>());
            }
        }
    }

    #[repr(C, align(8))]
    pub(crate) struct OsCondvar {
        raw: core::cell::UnsafeCell<[u64; 8]>,
    }

    // SAFETY: POSIX `pthread_cond_t` is thread-safe for concurrent wait/signal/broadcast.
    unsafe impl Sync for OsCondvar {}

    impl OsCondvar {
        pub(crate) const fn uninit() -> Self {
            Self {
                raw: core::cell::UnsafeCell::new([0; 8]),
            }
        }
        pub(crate) unsafe fn init(&self) {
            // SAFETY: 64-byte 8-byte-aligned buffer covers Linux/macOS `pthread_cond_t`.
            unsafe {
                let _ = pthread_cond_init(self.raw.get().cast::<c_void>(), core::ptr::null());
            }
        }
        pub(crate) unsafe fn destroy(&mut self) {
            // SAFETY: initialized condvar with exclusive access.
            unsafe {
                let _ = pthread_cond_destroy(self.raw.get().cast::<c_void>());
            }
        }
        pub(crate) unsafe fn wait(&self, mutex: &OsMutex) {
            // SAFETY: initialized condvar and locked mutex.
            unsafe {
                let _ = pthread_cond_wait(
                    self.raw.get().cast::<c_void>(),
                    mutex.raw.get().cast::<c_void>(),
                );
            }
        }
        pub(crate) unsafe fn signal(&self) {
            // SAFETY: initialized condvar.
            unsafe {
                let _ = pthread_cond_signal(self.raw.get().cast::<c_void>());
            }
        }
        pub(crate) unsafe fn broadcast(&self) {
            // SAFETY: initialized condvar.
            unsafe {
                let _ = pthread_cond_broadcast(self.raw.get().cast::<c_void>());
            }
        }
    }

    pub(crate) fn available_parallelism() -> usize {
        // SAFETY: POSIX sysconf query.
        let n = unsafe { sysconf(SC_NPROCESSORS_ONLN) };
        if n > 0 { n as usize } else { 1 }
    }

    pub(crate) unsafe fn spawn_detached(
        entry: unsafe extern "C" fn(*mut c_void) -> *mut c_void,
        arg: *mut c_void,
    ) -> bool {
        let mut tid: usize = 0;
        // SAFETY: creates detached POSIX worker thread.
        let rc = unsafe { pthread_create(&raw mut tid, core::ptr::null(), entry, arg) };
        if rc == 0 {
            // SAFETY: detaches newly created thread.
            unsafe {
                let _ = pthread_detach(tid);
            }
            true
        } else {
            false
        }
    }

    pub(crate) unsafe fn alloc(layout: Layout) -> *mut u8 {
        // SAFETY: 64-bit Unix `malloc` returns >= 8-byte aligned storage.
        unsafe { malloc(layout.size().max(1)).cast::<u8>() }
    }

    pub(crate) unsafe fn dealloc(ptr: *mut u8, _layout: Layout) {
        // SAFETY: `ptr` was allocated by `alloc`/`realloc`.
        unsafe { free(ptr.cast::<c_void>()) }
    }

    pub(crate) unsafe fn realloc_mem(ptr: *mut u8, _old: Layout, new_size: usize) -> *mut u8 {
        // SAFETY: `ptr` is null or allocated by `alloc`/`realloc`.
        unsafe { realloc(ptr.cast::<c_void>(), new_size.max(1)).cast::<u8>() }
    }

    pub(crate) fn os_exit(code: i32) -> ! {
        // SAFETY: process termination syscall.
        unsafe { exit(code) }
    }

    pub fn os_abort() -> ! {
        // SAFETY: process abort syscall.
        unsafe { abort() }
    }

    pub(crate) fn last_os_error(fallback: i32) -> i32 {
        #[cfg(target_os = "macos")]
        // SAFETY: thread-local errno pointer from libc.
        let ptr = unsafe { __error() };
        #[cfg(not(target_os = "macos"))]
        // SAFETY: thread-local errno pointer from libc.
        let ptr = unsafe { __errno_location() };
        if ptr.is_null() {
            fallback
        } else {
            // SAFETY: non-null errno pointer.
            unsafe { *ptr }
        }
    }

    pub(crate) fn current_thread_id() -> usize {
        // SAFETY: `pthread_self` has no preconditions and returns a non-zero thread identifier.
        let id = unsafe { pthread_self() };
        if id == 0 { 1 } else { id }
    }

    pub(crate) fn write_fd(fd: i32, data: &[u8]) -> Result<usize, i32> {
        // SAFETY: `data` is readable for `data.len()` bytes.
        let n = unsafe { super::write(fd, data.as_ptr().cast(), data.len()) };
        if n < 0 {
            Err(last_os_error(5))
        } else {
            Ok(n as usize)
        }
    }

    pub(crate) fn read_fd(fd: i32, data: &mut [u8]) -> Result<usize, i32> {
        // SAFETY: `data` is writable for `data.len()` bytes.
        let n = unsafe { super::read(fd, data.as_mut_ptr().cast(), data.len()) };
        if n < 0 {
            Err(last_os_error(5))
        } else {
            Ok(n as usize)
        }
    }

    pub(crate) fn write_stdout_all(mut data: &[u8]) {
        while !data.is_empty() {
            match write_fd(1, data) {
                Ok(0) | Err(_) => break,
                Ok(n) => data = &data[n..],
            }
        }
    }

    pub(crate) fn write_stderr_all(mut data: &[u8]) {
        while !data.is_empty() {
            match write_fd(2, data) {
                Ok(0) | Err(_) => break,
                Ok(n) => data = &data[n..],
            }
        }
    }

    pub(crate) fn monotonic_now_ns() -> u128 {
        let mut ts = Timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `ts` is a valid stack `timespec`.
        let rc = unsafe { clock_gettime(CLOCK_MONOTONIC, &raw mut ts) };
        if rc != 0 || ts.tv_sec < 0 {
            return 0;
        }
        (ts.tv_sec as u128) * 1_000_000_000u128 + (ts.tv_nsec.max(0) as u128)
    }

    pub(crate) fn unix_now_ns() -> i128 {
        let mut ts = Timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: `ts` is a valid stack `timespec`.
        let rc = unsafe { clock_gettime(CLOCK_REALTIME, &raw mut ts) };
        if rc != 0 {
            return 0;
        }
        i128::from(ts.tv_sec) * 1_000_000_000i128 + i128::from(ts.tv_nsec.clamp(0, 999_999_999))
    }

    pub fn local_offset_seconds(unix_seconds: i64) -> Option<i32> {
        let t = unix_seconds;
        let mut loc = Tm {
            tm_sec: 0,
            tm_min: 0,
            tm_hour: 0,
            tm_mday: 0,
            tm_mon: 0,
            tm_year: 0,
            tm_wday: 0,
            tm_yday: 0,
            tm_isdst: 0,
            _pad: [0; 4],
        };
        let mut gmt = Tm {
            tm_sec: 0,
            tm_min: 0,
            tm_hour: 0,
            tm_mday: 0,
            tm_mon: 0,
            tm_year: 0,
            tm_wday: 0,
            tm_yday: 0,
            tm_isdst: 0,
            _pad: [0; 4],
        };
        // SAFETY: `t`, `loc`, and `gmt` are valid stack objects for POSIX `localtime_r`/`gmtime_r`.
        let ok = unsafe {
            !localtime_r(&raw const t, &raw mut loc).is_null()
                && !gmtime_r(&raw const t, &raw mut gmt).is_null()
        };
        if !ok {
            return None;
        }
        let loc_sec = super::tm_to_utc_seconds(
            i64::from(loc.tm_year) + 1900,
            i64::from(loc.tm_mon) + 1,
            i64::from(loc.tm_mday),
            i64::from(loc.tm_hour),
            i64::from(loc.tm_min),
            i64::from(loc.tm_sec),
        );
        let gmt_sec = super::tm_to_utc_seconds(
            i64::from(gmt.tm_year) + 1900,
            i64::from(gmt.tm_mon) + 1,
            i64::from(gmt.tm_mday),
            i64::from(gmt.tm_hour),
            i64::from(gmt.tm_min),
            i64::from(gmt.tm_sec),
        );
        let diff = loc_sec.checked_sub(gmt_sec)?;
        if (-86_400..=86_400).contains(&diff) {
            i32::try_from(diff).ok()
        } else {
            None
        }
    }

    pub(crate) fn sleep_ms(ms: u64) {
        let req = Timespec {
            tv_sec: (ms / 1000) as i64,
            tv_nsec: ((ms % 1000) * 1_000_000) as i64,
        };
        // SAFETY: `req` is a valid `timespec`.
        unsafe {
            let _ = nanosleep(&raw const req, core::ptr::null_mut());
        }
    }

    pub(crate) fn math_round(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { round(x) }
    }
    pub(crate) fn math_pow(x: f64, y: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { pow(x, y) }
    }
    pub(crate) fn math_exp(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { exp(x) }
    }
    pub(crate) fn math_ln(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { log(x) }
    }
    pub(crate) fn math_sin(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { sin(x) }
    }
    pub(crate) fn math_cos(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { cos(x) }
    }
    pub(crate) fn math_tan(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { tan(x) }
    }
    pub(crate) fn math_atan2(y: f64, x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { atan2(y, x) }
    }
    pub(crate) fn math_asin(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { asin(x) }
    }
    pub(crate) fn math_acos(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { acos(x) }
    }
    pub(crate) fn math_atan(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { atan(x) }
    }
    pub(crate) fn math_log2(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { log2(x) }
    }
    pub(crate) fn math_log10(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { log10(x) }
    }
    pub(crate) fn math_hypot(x: f64, y: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { hypot(x, y) }
    }
    pub(crate) fn math_sinh(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { sinh(x) }
    }
    pub(crate) fn math_cosh(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { cosh(x) }
    }
    pub(crate) fn math_tanh(x: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { tanh(x) }
    }
    pub(crate) fn math_fma(a: f64, b: f64, c: f64) -> f64 {
        // SAFETY: pure libm call.
        unsafe { fma(a, b, c) }
    }
    pub(crate) fn math_fma_f32(a: f32, b: f32, c: f32) -> f32 {
        // SAFETY: pure libm call.
        unsafe { fmaf(a, b, c) }
    }
    pub(crate) fn env_test_index() -> i64 {
        // SAFETY: NUL-terminated static env key.
        let ptr = unsafe { getenv(b"__TEST_INDEX\0".as_ptr()) };
        if ptr.is_null() {
            return 0;
        }
        let mut acc: i64 = 0;
        let mut i = 0usize;
        // SAFETY: `getenv` returns a NUL-terminated C string.
        unsafe {
            loop {
                let b = *ptr.add(i);
                if b == 0 {
                    break;
                }
                if !b.is_ascii_digit() {
                    return 0;
                }
                acc = acc.saturating_mul(10).saturating_add(i64::from(b - b'0'));
                i += 1;
            }
        }
        acc
    }
}

#[cfg(not(all(feature = "no-std", unix)))]
#[cfg_attr(not(feature = "c-abi"), allow(dead_code))]
#[allow(
    unsafe_code,
    reason = "std-backed OS bindings for host JIT and Windows"
)]
mod imp {
    use core::alloc::Layout;
    use std::io::{Read as _, Write as _};

    pub(crate) unsafe fn alloc(layout: Layout) -> *mut u8 {
        // SAFETY: delegated to global allocator.
        unsafe { std::alloc::alloc(layout) }
    }

    pub(crate) unsafe fn dealloc(ptr: *mut u8, layout: Layout) {
        // SAFETY: delegated to global allocator.
        unsafe { std::alloc::dealloc(ptr, layout) }
    }

    pub(crate) unsafe fn realloc_mem(ptr: *mut u8, old: Layout, new_size: usize) -> *mut u8 {
        if ptr.is_null() {
            let Ok(new_layout) = Layout::from_size_align(new_size.max(1), old.align()) else {
                return core::ptr::null_mut();
            };
            // SAFETY: delegated to global allocator.
            return unsafe { std::alloc::alloc(new_layout) };
        }
        // SAFETY: delegated to global allocator.
        unsafe { std::alloc::realloc(ptr, old, new_size.max(1)) }
    }

    pub(crate) fn os_exit(code: i32) -> ! {
        std::process::exit(code)
    }

    pub fn os_abort() -> ! {
        std::process::abort()
    }

    pub(crate) fn last_os_error(fallback: i32) -> i32 {
        std::io::Error::last_os_error()
            .raw_os_error()
            .unwrap_or(fallback)
    }

    pub(crate) fn write_fd(fd: i32, data: &[u8]) -> Result<usize, i32> {
        let res = match fd {
            1 => {
                let r = std::io::stdout().write(data);
                let _ = std::io::stdout().flush();
                r
            }
            2 => {
                let r = std::io::stderr().write(data);
                let _ = std::io::stderr().flush();
                r
            }
            #[cfg(unix)]
            n if n >= 3 => {
                // SAFETY: `data` is valid for `data.len()` bytes.
                let w = unsafe { super::write(n, data.as_ptr().cast(), data.len()) };
                if w < 0 {
                    return Err(last_os_error(5));
                }
                return Ok(w as usize);
            }
            _ => return Err(9),
        };
        res.map_err(|e| e.raw_os_error().unwrap_or(5))
    }

    pub(crate) fn read_fd(fd: i32, data: &mut [u8]) -> Result<usize, i32> {
        let res = match fd {
            0 => std::io::stdin().read(data),
            #[cfg(unix)]
            n if n >= 3 => {
                // SAFETY: `data` is writable for `data.len()` bytes.
                let r = unsafe { super::read(n, data.as_mut_ptr().cast(), data.len()) };
                if r < 0 {
                    return Err(last_os_error(5));
                }
                return Ok(r as usize);
            }
            _ => return Err(9),
        };
        res.map_err(|e| e.raw_os_error().unwrap_or(5))
    }

    pub(crate) fn write_stdout_all(data: &[u8]) {
        let mut out = std::io::stdout();
        let _ = out.write_all(data);
        let _ = out.flush();
    }

    pub(crate) fn write_stderr_all(data: &[u8]) {
        let mut err = std::io::stderr();
        let _ = err.write_all(data);
        let _ = err.flush();
    }

    pub(crate) fn monotonic_now_ns() -> u128 {
        static ORIGIN: std::sync::OnceLock<std::time::Instant> = std::sync::OnceLock::new();
        ORIGIN
            .get_or_init(std::time::Instant::now)
            .elapsed()
            .as_nanos()
    }

    pub(crate) fn unix_now_ns() -> i128 {
        match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
            Ok(d) => i128::try_from(d.as_nanos()).unwrap_or(i128::MAX),
            Err(e) => -i128::try_from(e.duration().as_nanos()).unwrap_or(i128::MAX),
        }
    }

    pub fn local_offset_seconds(unix_seconds: i64) -> Option<i32> {
        #[cfg(all(unix, not(miri)))]
        {
            #[repr(C)]
            struct Tm {
                tm_sec: i32,
                tm_min: i32,
                tm_hour: i32,
                tm_mday: i32,
                tm_mon: i32,
                tm_year: i32,
                tm_wday: i32,
                tm_yday: i32,
                tm_isdst: i32,
                _pad: [u64; 4],
            }
            unsafe extern "C" {
                fn localtime_r(timep: *const i64, result: *mut Tm) -> *mut Tm;
                fn gmtime_r(timep: *const i64, result: *mut Tm) -> *mut Tm;
            }
            let t = unix_seconds;
            let mut loc = Tm {
                tm_sec: 0,
                tm_min: 0,
                tm_hour: 0,
                tm_mday: 0,
                tm_mon: 0,
                tm_year: 0,
                tm_wday: 0,
                tm_yday: 0,
                tm_isdst: 0,
                _pad: [0; 4],
            };
            let mut gmt = Tm {
                tm_sec: 0,
                tm_min: 0,
                tm_hour: 0,
                tm_mday: 0,
                tm_mon: 0,
                tm_year: 0,
                tm_wday: 0,
                tm_yday: 0,
                tm_isdst: 0,
                _pad: [0; 4],
            };
            // SAFETY: `t`, `loc`, and `gmt` are valid stack objects for POSIX `localtime_r`/`gmtime_r`.
            let ok = unsafe {
                !localtime_r(&raw const t, &raw mut loc).is_null()
                    && !gmtime_r(&raw const t, &raw mut gmt).is_null()
            };
            if !ok {
                return None;
            }
            let loc_sec = super::tm_to_utc_seconds(
                i64::from(loc.tm_year) + 1900,
                i64::from(loc.tm_mon) + 1,
                i64::from(loc.tm_mday),
                i64::from(loc.tm_hour),
                i64::from(loc.tm_min),
                i64::from(loc.tm_sec),
            );
            let gmt_sec = super::tm_to_utc_seconds(
                i64::from(gmt.tm_year) + 1900,
                i64::from(gmt.tm_mon) + 1,
                i64::from(gmt.tm_mday),
                i64::from(gmt.tm_hour),
                i64::from(gmt.tm_min),
                i64::from(gmt.tm_sec),
            );
            let diff = loc_sec.checked_sub(gmt_sec)?;
            if (-86_400..=86_400).contains(&diff) {
                i32::try_from(diff).ok()
            } else {
                None
            }
        }
        #[cfg(all(windows, not(miri)))]
        {
            #[repr(C)]
            struct Tm {
                tm_sec: i32,
                tm_min: i32,
                tm_hour: i32,
                tm_mday: i32,
                tm_mon: i32,
                tm_year: i32,
                tm_wday: i32,
                tm_yday: i32,
                tm_isdst: i32,
            }
            unsafe extern "C" {
                fn _localtime64_s(tm: *mut Tm, time: *const i64) -> i32;
                fn _gmtime64_s(tm: *mut Tm, time: *const i64) -> i32;
            }
            let t = unix_seconds;
            let mut loc = Tm {
                tm_sec: 0,
                tm_min: 0,
                tm_hour: 0,
                tm_mday: 0,
                tm_mon: 0,
                tm_year: 0,
                tm_wday: 0,
                tm_yday: 0,
                tm_isdst: 0,
            };
            let mut gmt = Tm {
                tm_sec: 0,
                tm_min: 0,
                tm_hour: 0,
                tm_mday: 0,
                tm_mon: 0,
                tm_year: 0,
                tm_wday: 0,
                tm_yday: 0,
                tm_isdst: 0,
            };
            // SAFETY: valid stack `Tm` structs for CRT `_localtime64_s`/`_gmtime64_s`.
            let ok = unsafe {
                _localtime64_s(&raw mut loc, &raw const t) == 0
                    && _gmtime64_s(&raw mut gmt, &raw const t) == 0
            };
            if !ok {
                return None;
            }
            let loc_sec = super::tm_to_utc_seconds(
                i64::from(loc.tm_year) + 1900,
                i64::from(loc.tm_mon) + 1,
                i64::from(loc.tm_mday),
                i64::from(loc.tm_hour),
                i64::from(loc.tm_min),
                i64::from(loc.tm_sec),
            );
            let gmt_sec = super::tm_to_utc_seconds(
                i64::from(gmt.tm_year) + 1900,
                i64::from(gmt.tm_mon) + 1,
                i64::from(gmt.tm_mday),
                i64::from(gmt.tm_hour),
                i64::from(gmt.tm_min),
                i64::from(gmt.tm_sec),
            );
            let diff = loc_sec.checked_sub(gmt_sec)?;
            if (-86_400..=86_400).contains(&diff) {
                i32::try_from(diff).ok()
            } else {
                None
            }
        }
        #[cfg(any(miri, not(any(unix, windows))))]
        {
            let _ = unix_seconds;
            None
        }
    }

    pub(crate) fn sleep_ms(ms: u64) {
        std::thread::sleep(std::time::Duration::from_millis(ms));
    }

    pub(crate) fn math_round(x: f64) -> f64 {
        x.round()
    }
    pub(crate) fn math_pow(x: f64, y: f64) -> f64 {
        x.powf(y)
    }
    pub(crate) fn math_exp(x: f64) -> f64 {
        x.exp()
    }
    pub(crate) fn math_ln(x: f64) -> f64 {
        x.ln()
    }
    pub(crate) fn math_sin(x: f64) -> f64 {
        x.sin()
    }
    pub(crate) fn math_cos(x: f64) -> f64 {
        x.cos()
    }
    pub(crate) fn math_tan(x: f64) -> f64 {
        x.tan()
    }
    pub(crate) fn math_atan2(y: f64, x: f64) -> f64 {
        y.atan2(x)
    }
    pub(crate) fn math_asin(x: f64) -> f64 {
        x.asin()
    }
    pub(crate) fn math_acos(x: f64) -> f64 {
        x.acos()
    }
    pub(crate) fn math_atan(x: f64) -> f64 {
        x.atan()
    }
    pub(crate) fn math_log2(x: f64) -> f64 {
        x.log2()
    }
    pub(crate) fn math_log10(x: f64) -> f64 {
        x.log10()
    }
    pub(crate) fn math_hypot(x: f64, y: f64) -> f64 {
        x.hypot(y)
    }
    pub(crate) fn math_sinh(x: f64) -> f64 {
        x.sinh()
    }
    pub(crate) fn math_cosh(x: f64) -> f64 {
        x.cosh()
    }
    pub(crate) fn math_tanh(x: f64) -> f64 {
        x.tanh()
    }
    pub(crate) fn math_fma(a: f64, b: f64, c: f64) -> f64 {
        a.mul_add(b, c)
    }
    pub(crate) fn math_fma_f32(a: f32, b: f32, c: f32) -> f32 {
        a.mul_add(b, c)
    }

    pub(crate) struct OsMutex {
        inner: *mut std::sync::Mutex<bool>,
        cv: *mut std::sync::Condvar,
    }

    impl OsMutex {
        pub(crate) const fn uninit() -> Self {
            Self {
                inner: core::ptr::null_mut(),
                cv: core::ptr::null_mut(),
            }
        }
        pub(crate) unsafe fn init(&mut self) {
            self.inner = Box::into_raw(Box::new(std::sync::Mutex::new(false)));
            self.cv = Box::into_raw(Box::new(std::sync::Condvar::new()));
        }
        pub(crate) unsafe fn destroy(&mut self) {
            if !self.inner.is_null() {
                // SAFETY: allocated by `init`.
                unsafe {
                    drop(Box::from_raw(self.inner));
                }
                self.inner = core::ptr::null_mut();
            }
            if !self.cv.is_null() {
                // SAFETY: allocated by `init`.
                unsafe {
                    drop(Box::from_raw(self.cv));
                }
                self.cv = core::ptr::null_mut();
            }
        }
        pub(crate) unsafe fn lock(&self) {
            // SAFETY: initialized by `init`.
            let (inner, cv) = unsafe { (&*self.inner, &*self.cv) };
            let mut guard = inner.lock().unwrap_or_else(|e| e.into_inner());
            while *guard {
                guard = cv.wait(guard).unwrap_or_else(|e| e.into_inner());
            }
            *guard = true;
        }
        pub(crate) unsafe fn try_lock(&self) -> bool {
            // SAFETY: initialized by `init`.
            let inner = unsafe { &*self.inner };
            let mut guard = inner.lock().unwrap_or_else(|e| e.into_inner());
            if *guard {
                false
            } else {
                *guard = true;
                true
            }
        }
        pub(crate) unsafe fn unlock(&self) {
            // SAFETY: initialized by `init`.
            let (inner, cv) = unsafe { (&*self.inner, &*self.cv) };
            let mut guard = inner.lock().unwrap_or_else(|e| e.into_inner());
            *guard = false;
            drop(guard);
            cv.notify_one();
        }
    }

    pub(crate) struct OsCondvar {
        cv: *mut std::sync::Condvar,
    }

    impl OsCondvar {
        pub(crate) const fn uninit() -> Self {
            Self {
                cv: core::ptr::null_mut(),
            }
        }
        pub(crate) unsafe fn init(&mut self) {
            self.cv = Box::into_raw(Box::new(std::sync::Condvar::new()));
        }
        pub(crate) unsafe fn destroy(&mut self) {
            if !self.cv.is_null() {
                // SAFETY: allocated by `init`.
                unsafe {
                    drop(Box::from_raw(self.cv));
                }
                self.cv = core::ptr::null_mut();
            }
        }
        pub(crate) unsafe fn wait(&self, mutex: &OsMutex) {
            // SAFETY: initialized by `init` and caller holds `mutex`.
            let (inner, m_cv, self_cv) = unsafe { (&*mutex.inner, &*mutex.cv, &*self.cv) };
            let mut guard = inner.lock().unwrap_or_else(|e| e.into_inner());
            *guard = false;
            m_cv.notify_one();
            guard = self_cv.wait(guard).unwrap_or_else(|e| e.into_inner());
            while *guard {
                guard = m_cv.wait(guard).unwrap_or_else(|e| e.into_inner());
            }
            *guard = true;
        }
        pub(crate) unsafe fn signal(&self) {
            // SAFETY: initialized by `init`.
            unsafe {
                (&*self.cv).notify_one();
            }
        }
        pub(crate) unsafe fn broadcast(&self) {
            // SAFETY: initialized by `init`.
            unsafe {
                (&*self.cv).notify_all();
            }
        }
    }

    pub(crate) fn current_thread_id() -> usize {
        std::thread_local! {
            static THREAD_MARKER: u8 = const { 0 };
        }
        THREAD_MARKER.with(|m| (core::ptr::from_ref(m) as usize).max(1))
    }

    pub(crate) fn available_parallelism() -> usize {
        std::thread::available_parallelism()
            .map(core::num::NonZeroUsize::get)
            .unwrap_or(1)
    }

    pub(crate) fn env_test_index() -> i64 {
        std::env::var("__TEST_INDEX")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .filter(|&n| n >= 0)
            .unwrap_or(0)
    }

    pub(crate) unsafe fn spawn_detached(
        entry: unsafe extern "C" fn(*mut core::ffi::c_void) -> *mut core::ffi::c_void,
        arg: *mut core::ffi::c_void,
    ) -> bool {
        let addr = arg as usize;
        std::thread::Builder::new()
            .name("ril-par-worker".into())
            .spawn(move || {
                // SAFETY: caller guarantees `entry` and `arg` are valid for the worker lifetime.
                unsafe {
                    let _ = entry(addr as *mut core::ffi::c_void);
                }
            })
            .is_ok()
    }
}

#[allow(dead_code)]
fn tm_to_utc_seconds(year: i64, month: i64, day: i64, hour: i64, min: i64, sec: i64) -> i64 {
    let y = year - i64::from(month <= 2);
    let era = y.div_euclid(400);
    let yoe = y - era * 400;
    let m = if month > 2 { month - 3 } else { month + 9 };
    let doy = (153 * m + 2) / 5 + day - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    let days = era * 146_097 + doe - 719_468;
    days * 86_400 + hour * 3600 + min * 60 + sec
}

#[cfg_attr(not(feature = "c-abi"), allow(dead_code, unused_imports))]
pub(crate) use imp::{
    OsCondvar, OsMutex, alloc, available_parallelism, current_thread_id, dealloc, env_test_index,
    last_os_error, math_acos, math_asin, math_atan, math_atan2, math_cos, math_cosh, math_exp,
    math_fma, math_fma_f32, math_hypot, math_ln, math_log2, math_log10, math_pow, math_round,
    math_sin, math_sinh, math_tan, math_tanh, monotonic_now_ns, os_exit, read_fd, realloc_mem,
    sleep_ms, spawn_detached, unix_now_ns, write_fd, write_stderr_all, write_stdout_all,
};
pub use imp::{local_offset_seconds, os_abort};

/// Zero-allocation in-place O(n log n) heapsort for `#![no_std]` array sorting.
#[cfg_attr(not(feature = "c-abi"), allow(dead_code))]
pub(crate) fn heapsort_by<T, F>(slice: &mut [T], mut cmp: F)
where
    F: FnMut(&T, &T) -> core::cmp::Ordering,
{
    let n = slice.len();
    if n < 2 {
        return;
    }
    let mut start = n / 2;
    while start > 0 {
        start -= 1;
        sift_down(slice, start, n, &mut cmp);
    }
    let mut end = n;
    while end > 1 {
        end -= 1;
        slice.swap(0, end);
        sift_down(slice, 0, end, &mut cmp);
    }
}

#[cfg_attr(not(feature = "c-abi"), allow(dead_code))]
fn sift_down<T, F>(slice: &mut [T], mut root: usize, end: usize, cmp: &mut F)
where
    F: FnMut(&T, &T) -> core::cmp::Ordering,
{
    loop {
        let left = root * 2 + 1;
        if left >= end {
            break;
        }
        let right = left + 1;
        let mut swap = root;
        if let (Some(a), Some(b)) = (slice.get(swap), slice.get(left))
            && cmp(a, b) == core::cmp::Ordering::Less
        {
            swap = left;
        }
        if right < end
            && let (Some(a), Some(b)) = (slice.get(swap), slice.get(right))
            && cmp(a, b) == core::cmp::Ordering::Less
        {
            swap = right;
        }
        if swap == root {
            break;
        }
        slice.swap(root, swap);
        root = swap;
    }
}

/// Formats `u64` as lowercase hexadecimal into a fixed 16-byte stack buffer (zero `core::fmt` pull-in).
#[cfg_attr(not(feature = "c-abi"), allow(dead_code))]
pub(crate) fn fmt_hex_u64(mut val: u64, out: &mut [u8; 16]) -> &[u8] {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut i = 16usize;
    loop {
        i -= 1;
        if let (Some(slot), Some(&ch)) = (out.get_mut(i), HEX.get((val & 0xF) as usize)) {
            *slot = ch;
        }
        val >>= 4;
        if val == 0 {
            break;
        }
    }
    out.get(i..).unwrap_or(&[])
}
