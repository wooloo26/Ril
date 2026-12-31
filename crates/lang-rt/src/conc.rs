//! Three-pool M:N concurrency runtime (`std/conc`):
//! - Pool 1: Cooperative M:N `corosensei` fiber scheduler with deterministic seeded simulation
//!   (`Task::simulate`), real OS timers (`Task::host`), and non-blocking `poll` fd reactor.
//! - Pool 2: Multi-core per-core TLAB Immix fork-join (`Parallel::join` in `ffi/sys.rs`).
//! - Pool 3: Dedicated OS blocking thread pool (`Task::blocking`) so blocking FFI / I/O
//!   never starves Pool 1 cooperative fibers.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
#[cfg(not(miri))]
use std::sync::{
    Arc, Condvar, Mutex, OnceLock,
    atomic::{AtomicBool, Ordering},
};
use std::time::{Duration, Instant};

#[cfg(not(miri))]
use std::cell::Cell;

#[cfg(not(miri))]
use corosensei::{Coroutine, CoroutineResult, Yielder, stack::DefaultStack};

use crate::{ObjRef, Runtime, Value, ctl::HandlerFrame};

#[derive(Clone, Debug, Default)]
enum SchedulerMode {
    #[default]
    Idle,
    Sim {
        rng: u64,
        now_ms: u64,
    },
    Host {
        origin: Instant,
    },
}

#[derive(Clone, Debug)]
struct SavedMode {
    mode: SchedulerMode,
}

#[cfg(not(miri))]
#[derive(Clone, Copy, Debug)]
enum FiberResume {
    Start,
    Continue,
    Cancel,
    FdReady(i16),
}

#[cfg(not(miri))]
#[derive(Clone, Debug)]
enum FiberYield {
    Yield,
    SleepUntilMs(u64),
    WaitFd { fd: i32, events: i16 },
    Join(u64),
    JoinAny(Vec<u64>),
    WaitBlocking(u64),
    WaitChanSend(u64),
    WaitChanRecv(u64),
    WaitConcNotify(u64),
}

#[cfg(not(miri))]
enum FiberDone {
    Completed(Value),
    Panicked(String),
    Cancelled,
}

#[cfg(not(miri))]
enum FiberStatus {
    Ready,
    Sleeping,
    WaitingFd,
    WaitingJoin,
    WaitingRace,
    WaitingBlocking,
    WaitingChanSend(u64),
    WaitingChanRecv(u64),
    WaitingConcNotify(u64),
    Completed(Value),
    Panicked(String),
    Cancelled,
}

#[cfg(not(miri))]
struct FiberEntry {
    coro_id: u64,
    active_coro_id: u64,
    ctl_yielder: *const (),
    fiber_yielder: *const Yielder<FiberResume, FiberYield>,
    task_clo: Value,
    pinned_inherited: Vec<Value>,
    handler_stack: Vec<HandlerFrame>,
    coro: Option<Coroutine<FiberResume, FiberYield, FiberDone>>,
    started: bool,
    status: FiberStatus,
    waiters: Vec<u64>,
    pending_resume: Option<FiberResume>,
    woken_chan: Option<(u64, bool)>,
}

#[cfg(not(miri))]
struct BlockingDone {
    worker_rt: Runtime,
    result: Value,
    panic: Option<String>,
}

#[cfg(not(miri))]
struct BlockingJob {
    worker_rt: Runtime,
    closure: Value,
    done: Arc<(Mutex<Option<BlockingDone>>, Condvar)>,
    ready: Arc<AtomicBool>,
}

#[cfg(not(miri))]
enum PoolTask {
    Ril(Box<BlockingJob>),
    Rust(Box<dyn FnOnce() + Send>),
}

#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "worker_rt is an isolated forked Runtime moved to a blocking thread"
)]
// SAFETY: `worker_rt` is an isolated per-core forked `Runtime` and `closure` is a pinned
// GC closure verified `Portable` by `lang-access`.
unsafe impl Send for BlockingJob {}
#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "worker_rt is returned exclusively to the parent thread for merge"
)]
// SAFETY: `worker_rt` is returned exclusively to the parent thread for merge.
unsafe impl Send for BlockingDone {}

#[cfg(not(miri))]
struct BlockingPool {
    queue: Arc<(Mutex<VecDeque<PoolTask>>, Condvar)>,
}

#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "blocking worker thread invokes lowered 0-arity Ril closure on its own forked Runtime"
)]
impl BlockingPool {
    fn global() -> &'static Self {
        static POOL: OnceLock<BlockingPool> = OnceLock::new();
        POOL.get_or_init(|| {
            let queue: Arc<(Mutex<VecDeque<PoolTask>>, Condvar)> =
                Arc::new((Mutex::new(VecDeque::new()), Condvar::new()));
            let num_threads =
                std::thread::available_parallelism().map_or(2, |n| n.get().clamp(2, 4));
            for _ in 0..num_threads {
                let q = Arc::clone(&queue);
                let _ = std::thread::Builder::new()
                    .name("ril-blocking".to_owned())
                    .spawn(move || {
                        loop {
                            let task = {
                                let (lock, cv) = &*q;
                                let mut guard = lock
                                    .lock()
                                    .unwrap_or_else(std::sync::PoisonError::into_inner);
                                while guard.is_empty() {
                                    guard = cv
                                        .wait(guard)
                                        .unwrap_or_else(std::sync::PoisonError::into_inner);
                                }
                                guard.pop_front()
                            };
                            match task {
                                Some(PoolTask::Ril(mut job)) => {
                                    let raw_rt: *mut Runtime = &raw mut job.worker_rt;
                                    // SAFETY: `raw_rt` is exclusively owned by this blocking thread.
                                    let val = unsafe { invoke_closure0(raw_rt, job.closure) };
                                    let panic = job.worker_rt.take_panic();
                                    let (done_lock, done_cv) = &*job.done;
                                    if let Ok(mut slot) = done_lock.lock() {
                                        *slot = Some(BlockingDone {
                                            worker_rt: job.worker_rt,
                                            result: val,
                                            panic,
                                        });
                                        job.ready.store(true, Ordering::Release);
                                        done_cv.notify_all();
                                    }
                                }
                                Some(PoolTask::Rust(work)) => work(),
                                None => continue,
                            }
                        }
                    });
            }
            BlockingPool { queue }
        })
    }

    fn submit(&self, task: PoolTask) {
        let (lock, cv) = &*self.queue;
        if let Ok(mut guard) = lock.lock() {
            guard.push_back(task);
            cv.notify_one();
        }
    }
}

/// Runs a pure Rust blocking operation (e.g. OS DNS resolution) on `BlockingPool` when inside
/// `Task::host`, returning `None` immediately if the active fiber is cancelled before completion.
pub(crate) fn run_blocking_rust<T: Send + 'static>(
    rt: &mut Runtime,
    work: impl FnOnce() -> T + Send + 'static,
) -> Option<T> {
    #[cfg(not(miri))]
    {
        if !rt.conc.is_host() {
            return Some(work());
        }
        let result_slot: Arc<(Mutex<Option<T>>, Condvar)> =
            Arc::new((Mutex::new(None), Condvar::new()));
        let ready = Arc::new(AtomicBool::new(false));
        let slot_bg = Arc::clone(&result_slot);
        let ready_bg = Arc::clone(&ready);
        BlockingPool::global().submit(PoolTask::Rust(Box::new(move || {
            let value = work();
            let (lock, cv) = &*slot_bg;
            if let Ok(mut guard) = lock.lock() {
                *guard = Some(value);
                ready_bg.store(true, Ordering::Release);
                cv.notify_all();
            }
        })));

        if in_fiber()
            && let Some(cur_tid) = rt.conc.current_fiber
        {
            let job_id = rt.conc.fresh_id();
            rt.conc
                .blocking_waiters
                .insert(job_id, (cur_tid, Arc::clone(&ready)));
            let cancelled = suspend_current(rt, FiberYield::WaitBlocking(job_id));
            rt.conc.blocking_waiters.remove(&job_id);
            if cancelled {
                return None;
            }
        } else {
            while !ready.load(Ordering::Acquire) {
                if rt.unwinding != 0 {
                    return None;
                }
                if !drive_scheduler_step(rt, Some(rt.conc.now_ms().saturating_add(5))) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            }
        }
        let (lock, cv) = &*result_slot;
        let mut guard = lock
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        while guard.is_none() {
            guard = cv
                .wait(guard)
                .unwrap_or_else(std::sync::PoisonError::into_inner);
        }
        guard.take()
    }
    #[cfg(miri)]
    {
        let _ = rt;
        Some(work())
    }
}

#[derive(Default)]
pub(crate) struct ConcState {
    mode: SchedulerMode,
    saved_modes: Vec<SavedMode>,
    next_id: u64,
    next_seq: u64,
    scopes: BTreeMap<u64, Vec<u64>>,
    #[cfg(not(miri))]
    fibers: BTreeMap<u64, FiberEntry>,
    #[cfg(not(miri))]
    ready: VecDeque<u64>,
    #[cfg(not(miri))]
    timers: BinaryHeap<Reverse<(u64, u64, u64)>>,
    #[cfg(not(miri))]
    fd_waiters: Vec<(u64, i32, i16)>,
    #[cfg(not(miri))]
    blocking_waiters: BTreeMap<u64, (u64, Arc<AtomicBool>)>,
    #[cfg(not(miri))]
    current_fiber: Option<u64>,
    #[cfg(not(miri))]
    stack_pool: Vec<DefaultStack>,
}

impl ConcState {
    fn fresh_id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    fn fresh_seq(&mut self) -> u64 {
        self.next_seq += 1;
        self.next_seq
    }

    fn next_rand(&mut self) -> u64 {
        if let SchedulerMode::Sim { rng, .. } = &mut self.mode {
            let mut x = if *rng == 0 {
                0x9E37_79B9_7F4A_7C15
            } else {
                *rng
            };
            x ^= x >> 12;
            x ^= x << 25;
            x ^= x >> 27;
            *rng = x;
            x.wrapping_mul(0x2545_F491_4F6C_DD1D)
        } else {
            0
        }
    }

    fn now_ms(&self) -> u64 {
        match &self.mode {
            SchedulerMode::Sim { now_ms, .. } => *now_ms,
            SchedulerMode::Host { origin } => {
                u64::try_from(origin.elapsed().as_millis()).unwrap_or(u64::MAX)
            }
            SchedulerMode::Idle => 0,
        }
    }

    fn now_ns(&self) -> u64 {
        match &self.mode {
            SchedulerMode::Sim { now_ms, .. } => now_ms.saturating_mul(1_000_000),
            SchedulerMode::Host { origin } => {
                u64::try_from(origin.elapsed().as_nanos()).unwrap_or(u64::MAX)
            }
            SchedulerMode::Idle => 0,
        }
    }

    pub(crate) fn is_host(&self) -> bool {
        matches!(self.mode, SchedulerMode::Host { .. })
    }
}

#[cfg(not(miri))]
const MAX_CONC_STACKS: usize = 256;

#[cfg(not(miri))]
const CONC_CORO_ID_PREFIX: u64 = 1u64 << 62;

#[cfg(not(miri))]
thread_local! {
    static FIBER_YIELDER: Cell<*const Yielder<FiberResume, FiberYield>> = const { Cell::new(std::ptr::null()) };
}

#[allow(unsafe_code, reason = "invokes lowered 0-arity Ril closure via C ABI")]
unsafe fn invoke_closure0(raw_rt: *mut Runtime, closure: Value) -> Value {
    // SAFETY: `raw_rt` is exclusively owned by the calling thread.
    let rt = unsafe { &mut *raw_rt };
    let Some(ObjRef::Closure {
        function,
        arity,
        environment,
    }) = rt.gc.object(closure)
    else {
        rt.raise("expected 0-arg task closure in Conc");
        return Value::UNIT;
    };
    if arity != 0 || function.is_null() {
        rt.raise("invalid 0-arg task closure in Conc");
        return Value::UNIT;
    }
    // SAFETY: lowered 0-arity Ril closures have ABI `(rt, env) -> Value`.
    let f = unsafe {
        std::mem::transmute::<*const u8, extern "C" fn(*mut Runtime, Value) -> Value>(function)
    };
    f(raw_rt, environment)
}

#[cfg(not(miri))]
#[inline]
pub(crate) fn in_fiber() -> bool {
    !FIBER_YIELDER.with(Cell::get).is_null()
}

#[cfg(miri)]
#[inline]
pub(crate) fn in_fiber() -> bool {
    false
}

pub(crate) fn is_in_host_fiber(rt: &Runtime) -> bool {
    rt.conc.is_host()
}

#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "suspends active corosensei fiber via thread-local Yielder"
)]
fn suspend_current_ex(rt: &mut Runtime, msg: FiberYield) -> FiberResume {
    let yielder_ptr = FIBER_YIELDER.with(Cell::get);
    if yielder_ptr.is_null() {
        return FiberResume::Continue;
    }
    // SAFETY: `yielder_ptr` points to the live `Yielder` on the current coroutine's entry frame.
    let resume = unsafe { (*yielder_ptr).suspend(msg) };
    if matches!(resume, FiberResume::Cancel) {
        rt.begin_abort();
    }
    resume
}

#[cfg(not(miri))]
fn suspend_current(rt: &mut Runtime, msg: FiberYield) -> bool {
    matches!(suspend_current_ex(rt, msg), FiberResume::Cancel)
}

#[cfg(all(unix, not(miri)))]
const POSIX_POLLNVAL: i16 = 0x0020;

#[cfg(all(unix, not(miri)))]
#[repr(C)]
struct PosixPollFd {
    fd: i32,
    events: i16,
    revents: i16,
}

#[cfg(all(unix, not(miri)))]
#[allow(unsafe_code, reason = "POSIX poll for cooperative non-blocking I/O")]
unsafe extern "C" {
    fn poll(fds: *mut PosixPollFd, nfds: usize, timeout: i32) -> i32;
}

/// Immediately moves any fibers parked on `target_fd` back to the ready queue.
/// Used by `Process::Signal` after draining newly arrived signal bytes from the shared self-pipe.
#[cfg(not(miri))]
pub(crate) fn wake_fd_waiters_for(rt: &mut Runtime, target_fd: i32) {
    let mut remaining = Vec::with_capacity(rt.conc.fd_waiters.len());
    for item in rt.conc.fd_waiters.drain(..) {
        if item.1 == target_fd {
            let tid = item.0;
            if let Some(f) = rt.conc.fibers.get_mut(&tid)
                && matches!(f.status, FiberStatus::WaitingFd)
            {
                f.pending_resume = Some(FiberResume::FdReady(1));
                f.status = FiberStatus::Ready;
                rt.conc.ready.push_back(tid);
            }
        } else {
            remaining.push(item);
        }
    }
    rt.conc.fd_waiters = remaining;
}

#[cfg(miri)]
pub(crate) fn wake_fd_waiters_for(_rt: &mut Runtime, _target_fd: i32) {}

/// Cooperatively yields the current host fiber (or drives the M:N scheduler when called from
/// the root task inside `Task::host`) until OS `fd` is ready for `events`
/// (`POLLIN = 1`, `POLLOUT = 4`), or returns `true` if cancelled/unwinding.
#[cfg(not(miri))]
pub(crate) fn yield_wait_fd(rt: &mut Runtime, fd: i32, events: i16) -> bool {
    if !rt.conc.is_host() {
        return false;
    }
    if in_fiber() {
        return suspend_current(rt, FiberYield::WaitFd { fd, events });
    }
    // Root task inside `Task::host`: poll `fd` together with all sibling fiber fds in one
    // syscall while pumping ready fibers and timers.
    #[cfg(unix)]
    {
        let (_, rev) = poll_fd_waiters(rt, 0, Some((fd, events)));
        if rev.is_some() {
            return rt.unwinding != 0;
        }
        let _ = drive_scheduler_step_inner(
            rt,
            Some(rt.conc.now_ms().saturating_add(10)),
            Some((fd, events)),
        );
        rt.unwinding != 0
    }
    #[cfg(not(unix))]
    {
        let _ = (fd, events);
        if !drive_scheduler_step(rt, Some(rt.conc.now_ms().saturating_add(5))) {
            std::thread::sleep(Duration::from_millis(1));
        }
        rt.unwinding != 0
    }
}

/// Cooperatively waits for `fd` to become ready for `events`, returning `revents >= 0` or a
/// normalized negative `Fd::Error` wire code (`-7` InvalidFd on `POLLNVAL`, `-9` Unsupported).
pub(crate) fn conc_wait_fd(rt: &mut Runtime, fd_val: Value, events_val: Value) -> Value {
    let Some(fd_i) = fd_val.small_int() else {
        return rt.gc.int_i64(-8);
    };
    if fd_i < 0 {
        return rt.gc.int_i64(-7);
    }
    let events = events_val.small_int().unwrap_or(0) as i16;
    if !rt.conc.is_host() {
        return rt.gc.int_i64(-9);
    }
    #[cfg(all(unix, not(miri)))]
    {
        let fd = fd_i as i32;
        if in_fiber() {
            return match suspend_current_ex(rt, FiberYield::WaitFd { fd, events }) {
                FiberResume::Cancel => rt.gc.int_i64(0),
                FiberResume::FdReady(rev) => {
                    if (rev & POSIX_POLLNVAL) != 0 {
                        rt.gc.int_i64(-7)
                    } else {
                        rt.gc.int_i64(i64::from(rev as u16))
                    }
                }
                _ => rt.gc.int_i64(0),
            };
        }
        loop {
            if rt.unwinding != 0 {
                return rt.gc.int_i64(0);
            }
            let (_, immediate_rev) = poll_fd_waiters(rt, 0, Some((fd, events)));
            if let Some(rev) = immediate_rev {
                return if (rev & POSIX_POLLNVAL) != 0 {
                    rt.gc.int_i64(-7)
                } else {
                    rt.gc.int_i64(i64::from(rev as u16))
                };
            }
            let (progressed, rev_opt) = drive_scheduler_step_inner(rt, None, Some((fd, events)));
            if let Some(rev) = rev_opt {
                return if (rev & POSIX_POLLNVAL) != 0 {
                    rt.gc.int_i64(-7)
                } else {
                    rt.gc.int_i64(i64::from(rev as u16))
                };
            }
            if !progressed {
                let (_, waited_rev) = poll_fd_waiters(rt, 10, Some((fd, events)));
                if let Some(rev) = waited_rev {
                    return if (rev & POSIX_POLLNVAL) != 0 {
                        rt.gc.int_i64(-7)
                    } else {
                        rt.gc.int_i64(i64::from(rev as u16))
                    };
                }
            }
        }
    }
    #[cfg(any(not(unix), miri))]
    {
        let _ = (fd_i, events);
        rt.gc.int_i64(-9)
    }
}

#[cfg(miri)]
pub(crate) fn yield_wait_fd(_rt: &mut Runtime, _fd: i32, _events: i16) -> bool {
    false
}

pub(crate) fn sim_enter(rt: &mut Runtime, seed: Value, start_ms: Value) -> Value {
    let seed_u = seed.small_int().unwrap_or(1).max(0) as u64;
    let start_u = start_ms.small_int().unwrap_or(0).max(0) as u64;
    let prev = std::mem::replace(
        &mut rt.conc.mode,
        SchedulerMode::Sim {
            rng: if seed_u == 0 { 1 } else { seed_u },
            now_ms: start_u,
        },
    );
    let idx = rt.conc.saved_modes.len();
    rt.conc.saved_modes.push(SavedMode { mode: prev });
    rt.gc.int_i64(idx as i64)
}

pub(crate) fn sim_exit(rt: &mut Runtime, _token: Value) {
    if let Some(saved) = rt.conc.saved_modes.pop() {
        rt.conc.mode = saved.mode;
    }
}

pub(crate) fn host_enter(rt: &mut Runtime) -> Value {
    let prev = std::mem::replace(
        &mut rt.conc.mode,
        SchedulerMode::Host {
            origin: Instant::now(),
        },
    );
    let idx = rt.conc.saved_modes.len();
    rt.conc.saved_modes.push(SavedMode { mode: prev });
    rt.gc.int_i64(idx as i64)
}

pub(crate) fn host_exit(rt: &mut Runtime, _token: Value) {
    if let Some(saved) = rt.conc.saved_modes.pop() {
        rt.conc.mode = saved.mode;
    }
}

pub(crate) fn clock_ms(rt: &mut Runtime) -> Value {
    let ms = rt.conc.now_ms().min(lang_abi::value::SMALL_INT_MAX as u64) as i64;
    rt.gc.int_i64(ms)
}

pub(crate) fn clock_ns(rt: &mut Runtime) -> Value {
    let ns = rt.conc.now_ns().min(lang_abi::value::SMALL_INT_MAX as u64) as i64;
    rt.gc.int_i64(ns)
}

pub(crate) fn scope_enter(rt: &mut Runtime) -> Value {
    let sid = rt.conc.fresh_id();
    rt.conc.scopes.insert(sid, Vec::new());
    rt.gc.int_i64(sid as i64)
}

pub(crate) fn scope_exit(rt: &mut Runtime, scope_id: Value) {
    let Some(sid) = scope_id.small_int().map(|v| v as u64) else {
        return;
    };
    let Some(tasks) = rt.conc.scopes.remove(&sid) else {
        return;
    };
    #[cfg(not(miri))]
    {
        // Cancel any unfinished child fibers in reverse spawn order (LIFO).
        for tid in tasks.into_iter().rev() {
            cancel_fiber(rt, tid);
            cleanup_fiber_slot(rt, tid);
        }
    }
    #[cfg(miri)]
    {
        let _ = tasks;
    }
}

#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "drives corosensei fiber stacks and POSIX poll reactor"
)]
fn spawn_fiber_in_scope(rt: &mut Runtime, sid: Option<u64>, task_clo: Value, enqueue: bool) -> u64 {
    let tid = rt.conc.fresh_id();
    let coro_id = CONC_CORO_ID_PREFIX | tid;
    rt.gc.pin(task_clo);
    let inherited_handlers = rt.ctl.clone_handler_stack();
    let mut pinned_inherited = Vec::new();
    for frame in &inherited_handlers {
        for arm in &frame.arms {
            rt.gc.pin(arm.handler);
            pinned_inherited.push(arm.handler);
        }
    }
    let stack =
        rt.conc.stack_pool.pop().unwrap_or_else(|| {
            DefaultStack::new(256 * 1024).unwrap_or_else(|_| std::process::abort())
        });
    let raw_rt_addr = std::ptr::from_mut(rt).addr();
    let coro = Coroutine::with_stack(stack, move |yielder, initial: FiberResume| {
        if matches!(initial, FiberResume::Cancel) {
            return FiberDone::Cancelled;
        }
        let prev_yielder = FIBER_YIELDER.with(|c| c.replace(std::ptr::from_ref(yielder)));
        let raw_rt = std::ptr::with_exposed_provenance_mut::<Runtime>(raw_rt_addr);
        // SAFETY: one thread drives all Pool 1 fibers; `raw_rt` is exclusively active here.
        let val = unsafe {
            crate::ctl::run_with_inherited_handlers(raw_rt, inherited_handlers, task_clo)
        };
        FIBER_YIELDER.with(|c| c.set(prev_yielder));
        // SAFETY: `raw_rt` is live.
        let rt_ref = unsafe { &mut *raw_rt };
        if let Some(msg) = rt_ref.take_panic() {
            FiberDone::Panicked(msg)
        } else if rt_ref.unwinding != 0 {
            let _ = rt_ref.take_unwind();
            FiberDone::Cancelled
        } else {
            FiberDone::Completed(val)
        }
    });
    rt.conc.fibers.insert(
        tid,
        FiberEntry {
            coro_id,
            active_coro_id: coro_id,
            ctl_yielder: std::ptr::null(),
            fiber_yielder: std::ptr::null(),
            task_clo,
            pinned_inherited,
            handler_stack: Vec::new(),
            coro: Some(coro),
            started: false,
            status: FiberStatus::Ready,
            waiters: Vec::new(),
            pending_resume: None,
            woken_chan: None,
        },
    );
    if let Some(scope_id) = sid
        && let Some(list) = rt.conc.scopes.get_mut(&scope_id)
    {
        list.push(tid);
    }
    if enqueue {
        rt.conc.ready.push_back(tid);
    }
    tid
}

#[cfg(not(miri))]
fn pick_next_ready(rt: &mut Runtime) -> Option<u64> {
    let len = rt.conc.ready.len();
    if len == 0 {
        return None;
    }
    if len > 1 && matches!(rt.conc.mode, SchedulerMode::Sim { .. }) {
        let idx = (rt.conc.next_rand() as usize) % len;
        rt.conc.ready.remove(idx)
    } else {
        rt.conc.ready.pop_front()
    }
}

#[cfg(not(miri))]
fn wake_waiters(rt: &mut Runtime, waiters: Vec<u64>) {
    for wid in waiters {
        if let Some(wf) = rt.conc.fibers.get_mut(&wid)
            && matches!(
                wf.status,
                FiberStatus::WaitingJoin | FiberStatus::WaitingRace
            )
        {
            wf.status = FiberStatus::Ready;
            rt.conc.ready.push_back(wid);
        }
    }
}

#[cfg(not(miri))]
fn wake_conc_fiber(rt: &mut Runtime, wid: u64, woken_chan_hint: Option<(u64, bool)>) {
    if let Some(wf) = rt.conc.fibers.get_mut(&wid) {
        if matches!(
            wf.status,
            FiberStatus::WaitingChanSend(_)
                | FiberStatus::WaitingChanRecv(_)
                | FiberStatus::WaitingConcNotify(_)
        ) {
            wf.status = FiberStatus::Ready;
            wf.woken_chan = woken_chan_hint;
            rt.conc.ready.push_back(wid);
        }
        return;
    }
    // Called from a forked worker thread (`Parallel::join` / `Task::blocking`): post wakeup for Pool 1.
    if let Ok(mut queue) = rt.gc.shared.external_wakes.lock() {
        queue.push((wid, woken_chan_hint));
        rt.gc
            .shared
            .external_wakes_pending
            .store(true, Ordering::Release);
    }
}

#[cfg(not(miri))]
fn drain_external_wakes(rt: &mut Runtime) -> bool {
    if !rt.gc.shared.external_wakes_pending.load(Ordering::Acquire) {
        return false;
    }
    let items = {
        let Ok(mut queue) = rt.gc.shared.external_wakes.lock() else {
            return false;
        };
        rt.gc
            .shared
            .external_wakes_pending
            .store(false, Ordering::Release);
        std::mem::take(&mut *queue)
    };
    let mut woke = false;
    for (wid, hint) in items {
        if let Some(wf) = rt.conc.fibers.get_mut(&wid)
            && matches!(
                wf.status,
                FiberStatus::WaitingChanSend(_)
                    | FiberStatus::WaitingChanRecv(_)
                    | FiberStatus::WaitingConcNotify(_)
            )
        {
            wf.status = FiberStatus::Ready;
            wf.woken_chan = hint;
            rt.conc.ready.push_back(wid);
            woke = true;
        }
    }
    woke
}

#[cfg(not(miri))]
fn unpin_handler_frames(rt: &mut Runtime, frames: &[HandlerFrame]) {
    for frame in frames {
        for arm in &frame.arms {
            rt.gc.unpin(arm.handler);
        }
    }
}

#[cfg(not(miri))]
fn step_fiber(rt: &mut Runtime, tid: u64, resume_msg: FiberResume) {
    let Some(mut entry) = rt.conc.fibers.remove(&tid) else {
        return;
    };
    let Some(mut coro) = entry.coro.take() else {
        rt.conc.fibers.insert(tid, entry);
        return;
    };
    let input = if matches!(resume_msg, FiberResume::Cancel) {
        entry.pending_resume = None;
        entry.woken_chan = None;
        FiberResume::Cancel
    } else if !entry.started {
        entry.started = true;
        entry.pending_resume = None;
        entry.woken_chan = None;
        FiberResume::Start
    } else {
        entry.woken_chan = None;
        entry.pending_resume.take().unwrap_or(resume_msg)
    };

    // Expose `rt` provenance for the coroutine entry closure before switching stacks.
    let _ = std::ptr::from_mut(rt).expose_provenance();
    let saved_handlers = rt
        .ctl
        .swap_handler_stack(std::mem::take(&mut entry.handler_stack));
    let saved_ctl_yielder = crate::ctl::swap_ctl_yielder(entry.ctl_yielder);
    let saved_fiber_yielder = FIBER_YIELDER.with(|c| c.replace(entry.fiber_yielder));
    let saved_coro = rt.gc.switch_coro(entry.active_coro_id);
    let saved_fiber = rt.conc.current_fiber.replace(tid);
    let saved_arena = std::mem::replace(&mut rt.gc.active_arena, std::ptr::null_mut());
    let saved_unwind = rt.take_unwind_raw();

    let res = coro.resume(input);

    rt.restore_unwind_raw(saved_unwind);
    rt.gc.active_arena = saved_arena;
    rt.conc.current_fiber = saved_fiber;
    entry.active_coro_id = rt.gc.switch_coro(saved_coro);
    entry.fiber_yielder = FIBER_YIELDER.with(|c| c.replace(saved_fiber_yielder));
    entry.ctl_yielder = crate::ctl::swap_ctl_yielder(saved_ctl_yielder);
    entry.handler_stack = rt.ctl.swap_handler_stack(saved_handlers);

    match res {
        CoroutineResult::Yield(y) => {
            entry.coro = Some(coro);
            match y {
                FiberYield::Yield => {
                    entry.status = FiberStatus::Ready;
                    rt.conc.fibers.insert(tid, entry);
                    rt.conc.ready.push_back(tid);
                }
                FiberYield::SleepUntilMs(wake_ms) => {
                    entry.status = FiberStatus::Sleeping;
                    rt.conc.fibers.insert(tid, entry);
                    let seq = rt.conc.fresh_seq();
                    rt.conc.timers.push(Reverse((wake_ms, seq, tid)));
                }
                FiberYield::WaitFd { fd, events } => {
                    entry.status = FiberStatus::WaitingFd;
                    rt.conc.fibers.insert(tid, entry);
                    rt.conc.fd_waiters.push((tid, fd, events));
                }
                FiberYield::Join(target) => {
                    let already_done = rt.conc.fibers.get(&target).is_none_or(|t| {
                        matches!(
                            t.status,
                            FiberStatus::Completed(_)
                                | FiberStatus::Panicked(_)
                                | FiberStatus::Cancelled
                        )
                    });
                    if already_done {
                        entry.status = FiberStatus::Ready;
                        rt.conc.fibers.insert(tid, entry);
                        rt.conc.ready.push_back(tid);
                    } else {
                        entry.status = FiberStatus::WaitingJoin;
                        rt.conc.fibers.insert(tid, entry);
                        if let Some(t) = rt.conc.fibers.get_mut(&target) {
                            t.waiters.push(tid);
                        }
                    }
                }
                FiberYield::JoinAny(targets) => {
                    let any_done = targets.iter().any(|target| {
                        rt.conc.fibers.get(target).is_none_or(|t| {
                            matches!(
                                t.status,
                                FiberStatus::Completed(_)
                                    | FiberStatus::Panicked(_)
                                    | FiberStatus::Cancelled
                            )
                        })
                    });
                    if any_done {
                        entry.status = FiberStatus::Ready;
                        rt.conc.fibers.insert(tid, entry);
                        rt.conc.ready.push_back(tid);
                    } else {
                        entry.status = FiberStatus::WaitingRace;
                        rt.conc.fibers.insert(tid, entry);
                        for target in targets {
                            if let Some(t) = rt.conc.fibers.get_mut(&target) {
                                t.waiters.push(tid);
                            }
                        }
                    }
                }
                FiberYield::WaitBlocking(_job_id) => {
                    entry.status = FiberStatus::WaitingBlocking;
                    rt.conc.fibers.insert(tid, entry);
                }
                FiberYield::WaitChanSend(cid) => {
                    entry.status = FiberStatus::WaitingChanSend(cid);
                    rt.conc.fibers.insert(tid, entry);
                }
                FiberYield::WaitChanRecv(cid) => {
                    entry.status = FiberStatus::WaitingChanRecv(cid);
                    rt.conc.fibers.insert(tid, entry);
                }
                FiberYield::WaitConcNotify(nid) => {
                    entry.status = FiberStatus::WaitingConcNotify(nid);
                    rt.conc.fibers.insert(tid, entry);
                }
            }
        }
        CoroutineResult::Return(done) => {
            rt.gc.clear_coro_frames(entry.coro_id);
            rt.gc.unpin(entry.task_clo);
            for v in entry.pinned_inherited.drain(..) {
                rt.gc.unpin(v);
            }
            unpin_handler_frames(rt, &entry.handler_stack);
            entry.handler_stack.clear();
            let stack = coro.into_stack();
            if rt.conc.stack_pool.len() < MAX_CONC_STACKS {
                rt.conc.stack_pool.push(stack);
            }
            let waiters = std::mem::take(&mut entry.waiters);
            match done {
                FiberDone::Completed(val) => {
                    rt.gc.pin(val);
                    entry.status = FiberStatus::Completed(val);
                }
                FiberDone::Panicked(msg) => {
                    entry.status = FiberStatus::Panicked(msg);
                }
                FiberDone::Cancelled => {
                    entry.status = FiberStatus::Cancelled;
                }
            }
            rt.conc.fibers.insert(tid, entry);
            wake_waiters(rt, waiters);
        }
    }
}

#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "queries live ChanRing readiness under chan_waiters lock for MPMC waiter relay"
)]
fn cancel_fiber(rt: &mut Runtime, tid: u64) {
    // Scrub from ready queue and fd waiters first.
    rt.conc.ready.retain(|&id| id != tid);
    rt.conc.fd_waiters.retain(|&(id, _, _)| id != tid);

    // Scrub from Sync::Channel / Task::Notify waiter lists and relay any pending woken_chan token
    // so cancelling a woken waiter never drops a wakeup for remaining MPMC waiters.
    let (chan_scrub, notify_scrub, relay_token) = match rt.conc.fibers.get_mut(&tid) {
        Some(e) => {
            let cs = match e.status {
                FiberStatus::WaitingChanSend(cid) => Some((cid, true)),
                FiberStatus::WaitingChanRecv(cid) => Some((cid, false)),
                _ => None,
            };
            let ns = match e.status {
                FiberStatus::WaitingConcNotify(nid) => Some(nid),
                _ => None,
            };
            let rt_tok = e.woken_chan.take();
            (cs, ns, rt_tok)
        }
        None => (None, None, None),
    };
    if let Some((cid, is_send)) = chan_scrub
        && let Ok(mut chans) = rt.gc.shared.chan_waiters.lock()
        && let Some(ch) = chans.get_mut(&cid)
    {
        if is_send {
            ch.send_waiters.retain(|&id| id != tid);
        } else {
            ch.recv_waiters.retain(|&id| id != tid);
        }
    }
    if let Some(nid) = notify_scrub
        && let Ok(mut notifies) = rt.gc.shared.conc_notifies.lock()
        && let Some(n) = notifies.get_mut(&nid)
    {
        n.waiters.retain(|&id| id != tid);
    }
    if let Some((cid, is_send)) = relay_token {
        let next_wid = if let Ok(mut chans) = rt.gc.shared.chan_waiters.lock()
            && let Some(ch) = chans.get_mut(&cid)
        {
            if is_send {
                // SAFETY: `cid` is still present in `chan_waiters`, so `ChanRing` is live.
                if unsafe { lang_rt_core::sync::chan_has_space_or_closed(cid) } {
                    ch.send_waiters.pop_front()
                } else {
                    None
                }
            } else {
                // SAFETY: `cid` is still present in `chan_waiters`, so `ChanRing` is live.
                if unsafe { lang_rt_core::sync::chan_has_item_or_closed(cid) } {
                    ch.recv_waiters.pop_front()
                } else {
                    None
                }
            }
        } else {
            None
        };
        if let Some(next_id) = next_wid {
            wake_conc_fiber(rt, next_id, Some((cid, is_send)));
        }
    }
    let needs_cancel = rt.conc.fibers.get(&tid).is_some_and(|e| {
        !matches!(
            e.status,
            FiberStatus::Completed(_) | FiberStatus::Panicked(_) | FiberStatus::Cancelled
        )
    });
    if !needs_cancel {
        return;
    }
    let started = rt.conc.fibers.get(&tid).is_some_and(|e| e.started);
    if !started {
        if let Some(mut entry) = rt.conc.fibers.remove(&tid) {
            rt.gc.clear_coro_frames(entry.coro_id);
            rt.gc.unpin(entry.task_clo);
            for v in entry.pinned_inherited.drain(..) {
                rt.gc.unpin(v);
            }
            unpin_handler_frames(rt, &entry.handler_stack);
            entry.handler_stack.clear();
            if let Some(coro) = entry.coro.take()
                && coro.done()
            {
                let stack = coro.into_stack();
                if rt.conc.stack_pool.len() < MAX_CONC_STACKS {
                    rt.conc.stack_pool.push(stack);
                }
            }
            let waiters = std::mem::take(&mut entry.waiters);
            entry.status = FiberStatus::Cancelled;
            rt.conc.fibers.insert(tid, entry);
            wake_waiters(rt, waiters);
        }
        return;
    }
    // Resume suspended fiber with `Cancel` so its armed `defer` cleanup runs LIFO.
    for _ in 0..64 {
        let done = rt.conc.fibers.get(&tid).is_none_or(|e| {
            matches!(
                e.status,
                FiberStatus::Completed(_) | FiberStatus::Panicked(_) | FiberStatus::Cancelled
            )
        });
        if done {
            break;
        }
        step_fiber(rt, tid, FiberResume::Cancel);
    }
}

#[cfg(not(miri))]
fn cleanup_fiber_slot(rt: &mut Runtime, tid: u64) {
    if let Some(entry) = rt.conc.fibers.remove(&tid)
        && let FiberStatus::Completed(val) = entry.status
    {
        rt.gc.unpin(val);
    }
}

#[cfg(all(unix, not(miri)))]
#[allow(
    unsafe_code,
    reason = "POSIX poll for non-blocking M:N fiber I/O reactor"
)]
fn poll_fd_waiters(
    rt: &mut Runtime,
    timeout_ms: i32,
    extra_fd: Option<(i32, i16)>,
) -> (bool, Option<i16>) {
    let fiber_count = rt.conc.fd_waiters.len();
    if fiber_count == 0 && extra_fd.is_none() {
        return (false, None);
    }
    let mut pfds: Vec<PosixPollFd> =
        Vec::with_capacity(fiber_count + usize::from(extra_fd.is_some()));
    for &(_, fd, events) in &rt.conc.fd_waiters {
        pfds.push(PosixPollFd {
            fd,
            events,
            revents: 0,
        });
    }
    if let Some((efd, eev)) = extra_fd {
        pfds.push(PosixPollFd {
            fd: efd,
            events: eev,
            revents: 0,
        });
    }
    // SAFETY: `pfds` is a valid contiguous buffer of `PosixPollFd` structs.
    let rc = unsafe { poll(pfds.as_mut_ptr(), pfds.len(), timeout_ms) };
    if rc <= 0 {
        return (false, None);
    }
    let mut woke = false;
    let mut remaining = Vec::with_capacity(fiber_count);
    for (idx, item) in rt.conc.fd_waiters.drain(..).enumerate() {
        if let Some(p) = pfds.get(idx)
            && p.revents != 0
        {
            let tid = item.0;
            if let Some(f) = rt.conc.fibers.get_mut(&tid)
                && matches!(f.status, FiberStatus::WaitingFd)
            {
                f.pending_resume = Some(FiberResume::FdReady(p.revents));
                f.status = FiberStatus::Ready;
                rt.conc.ready.push_back(tid);
                woke = true;
            }
        } else {
            remaining.push(item);
        }
    }
    rt.conc.fd_waiters = remaining;
    let extra_rev = extra_fd.and_then(|_| {
        pfds.get(fiber_count)
            .filter(|p| p.revents != 0)
            .map(|p| p.revents)
    });
    (woke, extra_rev)
}

#[cfg(all(not(unix), not(miri)))]
fn poll_fd_waiters(
    rt: &mut Runtime,
    timeout_ms: i32,
    _extra_fd: Option<(i32, i16)>,
) -> (bool, Option<i16>) {
    if rt.conc.fd_waiters.is_empty() {
        return (false, None);
    }
    if timeout_ms > 0 {
        std::thread::sleep(Duration::from_millis(timeout_ms.min(5) as u64));
    }
    let drained: Vec<_> = rt.conc.fd_waiters.drain(..).collect();
    let mut woke = false;
    for (tid, _, _) in drained {
        if let Some(f) = rt.conc.fibers.get_mut(&tid)
            && matches!(f.status, FiberStatus::WaitingFd)
        {
            f.pending_resume = Some(FiberResume::FdReady(0));
            f.status = FiberStatus::Ready;
            rt.conc.ready.push_back(tid);
            woke = true;
        }
    }
    (woke, None)
}

#[cfg(not(miri))]
fn poll_blocking_waiters(rt: &mut Runtime) -> bool {
    let mut ready_jobs = Vec::new();
    for (&job_id, (tid, ready)) in &rt.conc.blocking_waiters {
        if ready.load(Ordering::Acquire) {
            ready_jobs.push((job_id, *tid));
        }
    }
    let woke = !ready_jobs.is_empty();
    for (_job_id, tid) in ready_jobs {
        if let Some(f) = rt.conc.fibers.get_mut(&tid)
            && matches!(f.status, FiberStatus::WaitingBlocking)
        {
            f.status = FiberStatus::Ready;
            rt.conc.ready.push_back(tid);
        }
    }
    woke
}

#[cfg(not(miri))]
fn wake_due_timers(rt: &mut Runtime, now_ms: u64) -> bool {
    let mut woke = false;
    while let Some(&Reverse((wake_ms, _, _))) = rt.conc.timers.peek() {
        if wake_ms > now_ms {
            break;
        }
        let Some(Reverse((_, _, tid))) = rt.conc.timers.pop() else {
            break;
        };
        if let Some(f) = rt.conc.fibers.get_mut(&tid)
            && matches!(f.status, FiberStatus::Sleeping)
        {
            f.status = FiberStatus::Ready;
            rt.conc.ready.push_back(tid);
            woke = true;
        }
    }
    woke
}

/// Drives one scheduler tick: runs one ready fiber, or wakes ready blocking/fd/timer waiters,
/// or advances virtual/real time to the next event. Returns `(progressed, extra_fd_revents)`.
#[cfg(not(miri))]
fn drive_scheduler_step_inner(
    rt: &mut Runtime,
    outer_deadline_ms: Option<u64>,
    extra_fd: Option<(i32, i16)>,
) -> (bool, Option<i16>) {
    let _ = drain_external_wakes(rt);
    let _ = poll_blocking_waiters(rt);
    let now = rt.conc.now_ms();
    let _ = wake_due_timers(rt, now);

    if let Some(tid) = pick_next_ready(rt) {
        step_fiber(rt, tid, FiberResume::Continue);
        return (true, None);
    }

    // Discard stale timers belonging to completed/cancelled fibers.
    while let Some(&Reverse((_, _, tid))) = rt.conc.timers.peek() {
        let alive = rt
            .conc
            .fibers
            .get(&tid)
            .is_some_and(|f| matches!(f.status, FiberStatus::Sleeping));
        if alive {
            break;
        }
        rt.conc.timers.pop();
    }

    let next_timer_ms = rt.conc.timers.peek().map(|&Reverse((w, _, _))| w);
    let target_ms = match (next_timer_ms, outer_deadline_ms) {
        (Some(a), Some(b)) => Some(a.min(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };

    if matches!(rt.conc.mode, SchedulerMode::Sim { .. }) {
        if let Some(next_ms) = target_ms {
            if let SchedulerMode::Sim { now_ms, .. } = &mut rt.conc.mode
                && next_ms > *now_ms
            {
                *now_ms = next_ms;
            }
            let cur = rt.conc.now_ms();
            let _ = wake_due_timers(rt, cur);
            return (true, None);
        }
        return (false, None);
    }

    // Host mode: poll fds / blocking pool / sleep until earliest timer.
    let wait_ms = target_ms.map_or(10i32, |t| {
        let rem = t.saturating_sub(rt.conc.now_ms());
        rem.min(10) as i32
    });
    if !rt.conc.fd_waiters.is_empty() || extra_fd.is_some() {
        let (woke, rev) = poll_fd_waiters(rt, wait_ms, extra_fd);
        let _ = wake_due_timers(rt, rt.conc.now_ms());
        return (
            woke || rev.is_some() || !rt.conc.ready.is_empty() || !rt.conc.fd_waiters.is_empty(),
            rev,
        );
    }
    if !rt.conc.blocking_waiters.is_empty()
        || rt.gc.shared.active_workers.load(Ordering::Acquire) > 0
    {
        std::thread::sleep(Duration::from_millis(wait_ms.clamp(1, 5) as u64));
        let _ = drain_external_wakes(rt);
        let _ = poll_blocking_waiters(rt);
        return (true, None);
    }
    if let Some(t) = target_ms {
        let rem = t.saturating_sub(rt.conc.now_ms());
        if rem > 0 {
            std::thread::sleep(Duration::from_millis(rem.min(10)));
        }
        let cur = rt.conc.now_ms();
        let _ = wake_due_timers(rt, cur);
        return (true, None);
    }
    (false, None)
}

#[cfg(not(miri))]
fn drive_scheduler_step(rt: &mut Runtime, outer_deadline_ms: Option<u64>) -> bool {
    drive_scheduler_step_inner(rt, outer_deadline_ms, None).0
}

pub(crate) fn conc_yield(rt: &mut Runtime) -> Value {
    #[cfg(not(miri))]
    {
        if in_fiber() {
            let _ = suspend_current(rt, FiberYield::Yield);
            return Value::UNIT;
        }
        let _ = drive_scheduler_step(rt, None);
    }
    #[cfg(miri)]
    {
        let _ = rt;
    }
    Value::UNIT
}

pub(crate) fn conc_sleep_ms(rt: &mut Runtime, ms_val: Value) -> Value {
    let ms = ms_val.small_int().unwrap_or(0).max(0) as u64;
    #[cfg(not(miri))]
    {
        let wake_ms = rt.conc.now_ms().saturating_add(ms);
        if in_fiber() {
            let _ = suspend_current(rt, FiberYield::SleepUntilMs(wake_ms));
            return Value::UNIT;
        }
        while rt.conc.now_ms() < wake_ms {
            if !drive_scheduler_step(rt, Some(wake_ms)) {
                if let SchedulerMode::Sim { now_ms, .. } = &mut rt.conc.mode {
                    *now_ms = wake_ms;
                } else {
                    let rem = wake_ms.saturating_sub(rt.conc.now_ms());
                    if rem > 0 {
                        std::thread::sleep(Duration::from_millis(rem));
                    }
                }
                break;
            }
        }
        Value::UNIT
    }
    #[cfg(miri)]
    {
        if let SchedulerMode::Sim { now_ms, .. } = &mut rt.conc.mode {
            *now_ms = now_ms.saturating_add(ms);
        }
        Value::UNIT
    }
}

pub(crate) fn conc_spawn(rt: &mut Runtime, scope_id: Value, task_clo: Value) -> Value {
    let sid = scope_id.small_int().map(|v| v as u64);
    #[cfg(not(miri))]
    {
        // Eager-poll synchronously up to the child fiber's first suspension point (or completion)
        // so moved `linear` handles always arm their `defer` cleanups before `Task::spawn` returns.
        let tid = spawn_fiber_in_scope(rt, sid, task_clo, false);
        step_fiber(rt, tid, FiberResume::Start);
        rt.gc.int_i64(tid as i64)
    }
    #[cfg(miri)]
    {
        let _ = (sid, task_clo);
        let tid = rt.conc.fresh_id();
        rt.gc.int_i64(tid as i64)
    }
}

pub(crate) fn conc_join(rt: &mut Runtime, task_id: Value) -> Value {
    let Some(tid) = task_id.small_int().map(|v| v as u64) else {
        rt.raise("invalid Task::Task handle");
        return Value::UNIT;
    };
    #[cfg(not(miri))]
    {
        loop {
            let state_kind = rt.conc.fibers.get(&tid).map(|e| match &e.status {
                FiberStatus::Completed(v) => (1u8, *v, String::new()),
                FiberStatus::Panicked(msg) => (2u8, Value::UNIT, msg.clone()),
                FiberStatus::Cancelled => (3u8, Value::UNIT, String::new()),
                _ => (0u8, Value::UNIT, String::new()),
            });
            match state_kind {
                Some((1, val, _)) => return val,
                Some((2, _, msg)) => {
                    rt.raise(msg);
                    return Value::UNIT;
                }
                Some((3, _, _)) => {
                    rt.raise("joined a cancelled task");
                    return Value::UNIT;
                }
                None => {
                    rt.raise("Task::Task handle no longer exists");
                    return Value::UNIT;
                }
                Some((0, _, _)) => {
                    if in_fiber() {
                        if suspend_current(rt, FiberYield::Join(tid)) {
                            return Value::UNIT;
                        }
                    } else if !drive_scheduler_step(rt, None) {
                        rt.raise("deadlock: Task::await has no runnable fibers");
                        return Value::UNIT;
                    }
                }
                _ => return Value::UNIT,
            }
        }
    }
    #[cfg(miri)]
    {
        let _ = tid;
        Value::UNIT
    }
}

#[allow(
    unsafe_code,
    reason = "writes winning branch result into caller out_slot"
)]
unsafe fn race_closures(rt: &mut Runtime, closures: &[Value], out_slot: u64) -> Value {
    if closures.is_empty() {
        rt.raise("Task::race_any requires a non-empty task array");
        return rt.gc.int_i64(0);
    }
    #[cfg(not(miri))]
    {
        for &clo in closures {
            rt.gc.pin(clo);
        }
        let mut tids = Vec::with_capacity(closures.len());
        for &clo in closures {
            tids.push(spawn_fiber_in_scope(rt, None, clo, true));
        }
        for &clo in closures {
            rt.gc.unpin(clo);
        }

        let is_done = |r: &Runtime, id: u64| {
            r.conc.fibers.get(&id).is_some_and(|e| {
                matches!(
                    e.status,
                    FiberStatus::Completed(_) | FiberStatus::Panicked(_) | FiberStatus::Cancelled
                )
            })
        };

        let mut cancelled_self = false;
        let mut deadlocked = false;
        while !tids.iter().any(|&id| is_done(rt, id)) {
            if in_fiber() {
                if suspend_current(rt, FiberYield::JoinAny(tids.clone())) {
                    cancelled_self = true;
                    break;
                }
            } else if !drive_scheduler_step(rt, None) {
                deadlocked = true;
                break;
            }
        }

        if cancelled_self || deadlocked {
            for &id in tids.iter().rev() {
                cancel_fiber(rt, id);
                cleanup_fiber_slot(rt, id);
            }
            if deadlocked {
                rt.raise("deadlock in Task::race");
            }
            return rt.gc.int_i64(0);
        }

        let winner_pos = tids.iter().position(|&id| is_done(rt, id)).unwrap_or(0);
        let winner_id = tids.get(winner_pos).copied().unwrap_or(0);

        // Immediately cancel and unwind all losing sibling fibers in LIFO order before returning.
        for (idx, &id) in tids.iter().enumerate().rev() {
            if idx != winner_pos {
                cancel_fiber(rt, id);
                cleanup_fiber_slot(rt, id);
            }
        }

        let outcome = rt.conc.fibers.remove(&winner_id);
        match outcome.map(|e| e.status) {
            Some(FiberStatus::Completed(val)) => {
                rt.gc.unpin(val);
                if out_slot != 0 {
                    // SAFETY: `out_slot` is a valid 8-byte stack slot.
                    unsafe { *(out_slot as *mut u64) = val.0 };
                }
                rt.gc.int_i64(winner_pos as i64)
            }
            Some(FiberStatus::Panicked(msg)) => {
                rt.raise(msg);
                rt.gc.int_i64(winner_pos as i64)
            }
            _ => {
                rt.raise("Task::race winner was cancelled");
                rt.gc.int_i64(winner_pos as i64)
            }
        }
    }
    #[cfg(miri)]
    {
        let first_clo = closures[0];
        let val = unsafe { invoke_closure0(std::ptr::from_mut(rt), first_clo) };
        if out_slot != 0 {
            unsafe { *(out_slot as *mut u64) = val.0 };
        }
        rt.gc.int_i64(0)
    }
}

#[allow(
    unsafe_code,
    reason = "writes winning branch result into caller out_slot"
)]
pub(crate) unsafe fn conc_race(
    rt: &mut Runtime,
    first_clo: Value,
    second_clo: Value,
    out_slot: u64,
) -> Value {
    // SAFETY: forwards caller `out_slot` to `race_closures`.
    unsafe { race_closures(rt, &[first_clo, second_clo], out_slot) }
}

#[allow(
    unsafe_code,
    reason = "writes winning branch result into caller out_slot"
)]
pub(crate) unsafe fn conc_race_any(rt: &mut Runtime, tasks_arr: Value, out_slot: u64) -> Value {
    let closures = match rt.gc.object(tasks_arr) {
        Some(ObjRef::Array(items)) => items.to_vec(),
        _ => {
            rt.raise("Task::race_any expects an array of task closures");
            return rt.gc.int_i64(0);
        }
    };
    // SAFETY: forwards caller `out_slot` to `race_closures`.
    unsafe { race_closures(rt, &closures, out_slot) }
}

// ---------------------------------------------------------------------------
// Adaptive Unified `Sync::Channel` & Epoch-Based `Task::Notify`
// ---------------------------------------------------------------------------

#[allow(
    unsafe_code,
    reason = "delegates channel allocation to lang-rt-core ChanRing and registers fiber waiter queues"
)]
pub(crate) fn adaptive_chan_new(rt: &mut Runtime, cap: Value, elem_bytes: u64) -> Value {
    // SAFETY: allocates bounded channel ring buffer.
    let h = unsafe { lang_rt_core::sync::chan_new(cap.0, elem_bytes) };
    let zero_tag = rt.gc.int_i64(0).0;
    if h != zero_tag
        && let Ok(mut chans) = rt.gc.shared.chan_waiters.lock()
    {
        chans.insert(h, crate::gc::ChanWaiters::default());
    }
    Value(h)
}

#[allow(
    unsafe_code,
    reason = "adapts Sync::Channel::send between cooperative Pool 1 fibers and OS threads"
)]
pub(crate) fn adaptive_chan_send(
    rt: &mut Runtime,
    handle: Value,
    val: Value,
    mode_flags: u64,
) -> Value {
    let ok_tag = rt.gc.int_i64(0).0;
    let closed_tag = rt.gc.int_i64(2).0;
    let is_try = (mode_flags & 1) != 0;
    let in_conc = !matches!(rt.conc.mode, SchedulerMode::Idle);

    if is_try {
        let (st, wake_tid) = {
            let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
                return Value(closed_tag);
            };
            let Some(entry) = chans.get_mut(&handle.0) else {
                return Value(closed_tag);
            };
            // SAFETY: `handle` is live in `chan_waiters` and `is_try` never blocks.
            let st = unsafe { lang_rt_core::sync::chan_send(handle.0, val.0, mode_flags) };
            let w = if st == ok_tag {
                entry.recv_waiters.pop_front()
            } else {
                None
            };
            (st, w)
        };
        #[cfg(not(miri))]
        if let Some(wid) = wake_tid {
            wake_conc_fiber(rt, wid, Some((handle.0, false)));
        }
        #[cfg(miri)]
        let _ = wake_tid;
        return Value(st);
    }

    if !in_conc {
        // OS-thread path (`Sync::host`, `Task::blocking`, or `@no(gc)`): block on `OsCondvar`,
        // then wake any waiting Pool 1 fiber upon success. `CHAN_TABLE` validates the generational
        // handle atomically and pins `ChanRing` via `in_flight` across the blocking call.
        // SAFETY: `chan_send` validates the generational handle and never dereferences freed memory.
        let st = unsafe { lang_rt_core::sync::chan_send(handle.0, val.0, mode_flags) };
        if st == ok_tag {
            let wake_tid = rt
                .gc
                .shared
                .chan_waiters
                .lock()
                .ok()
                .and_then(|mut chans| chans.get_mut(&handle.0)?.recv_waiters.pop_front());
            #[cfg(not(miri))]
            if let Some(wid) = wake_tid {
                wake_conc_fiber(rt, wid, Some((handle.0, false)));
            }
            #[cfg(miri)]
            let _ = wake_tid;
        }
        return Value(st);
    }

    // Cooperative `@Task` path (`Task::host` or `Task::simulate`): non-blocking probe under
    // `chan_waiters`, cooperatively suspending the fiber on backpressure.
    loop {
        let (st, wake_tid) = {
            let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
                return Value(closed_tag);
            };
            let Some(entry) = chans.get_mut(&handle.0) else {
                return Value(closed_tag);
            };
            // SAFETY: `handle` is live in `chan_waiters` and `mode_flags | 1` never blocks.
            let st = unsafe { lang_rt_core::sync::chan_send(handle.0, val.0, mode_flags | 1) };
            if st == ok_tag {
                (st, entry.recv_waiters.pop_front())
            } else if st == closed_tag {
                (st, None)
            } else {
                #[cfg(not(miri))]
                if let Some(cur_tid) = rt.conc.current_fiber {
                    entry.send_waiters.push_back(cur_tid);
                }
                (st, None)
            }
        };
        if st == ok_tag {
            #[cfg(not(miri))]
            if let Some(wid) = wake_tid {
                wake_conc_fiber(rt, wid, Some((handle.0, false)));
            }
            #[cfg(miri)]
            let _ = wake_tid;
            return Value(st);
        }
        if st == closed_tag {
            return Value(st);
        }
        #[cfg(not(miri))]
        {
            if in_fiber() {
                if suspend_current(rt, FiberYield::WaitChanSend(handle.0)) {
                    return Value(closed_tag);
                }
            } else if !drive_scheduler_step(rt, None) {
                rt.raise("deadlock in Sync::Channel::send");
                return Value(closed_tag);
            }
        }
        #[cfg(miri)]
        {
            rt.raise("deadlock in Sync::Channel::send");
            return Value(closed_tag);
        }
    }
}

#[allow(
    unsafe_code,
    reason = "adapts Sync::Channel::recv between cooperative Pool 1 fibers and OS threads"
)]
pub(crate) unsafe fn adaptive_chan_recv(
    rt: &mut Runtime,
    handle: Value,
    out_buf: u64,
    mode_flags: u64,
) -> Value {
    let ok_tag = rt.gc.int_i64(0).0;
    let closed_tag = rt.gc.int_i64(2).0;
    let is_try = (mode_flags & 1) != 0;
    let is_recv_new = (mode_flags & 2) != 0;
    let in_conc = !matches!(rt.conc.mode, SchedulerMode::Idle);

    let finish_recv = |rt: &mut Runtime, was_new: bool| {
        if is_recv_new && !was_new && out_buf != 0 {
            // Mix of `Channel::send(shared_gc_obj)` + `Channel::recv_new()`: deep-clone GC
            // payload to uphold `new T` isolation while keeping the source pinned across GC.
            // SAFETY: `out_buf` holds the received value word.
            let raw = unsafe { *(out_buf as *const u64) };
            let val = Value(raw);
            if !val.is_immediate() && !rt.gc.is_non_gc(val) {
                rt.gc.pin(val);
                if let Ok(cloned) = rt.gc.clone_graph(val) {
                    // SAFETY: overwrite `out_buf` with isolated GC clone.
                    unsafe { *(out_buf as *mut u64) = cloned.0 };
                }
                rt.gc.unpin(val);
            }
        }
    };

    if is_try {
        let (st, was_new, wake_tid) = {
            let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
                return Value(closed_tag);
            };
            let Some(entry) = chans.get_mut(&handle.0) else {
                return Value(closed_tag);
            };
            // SAFETY: `handle` is live in `chan_waiters` and `is_try` never blocks.
            let (st, was_new) =
                unsafe { lang_rt_core::sync::chan_recv_raw(handle.0, out_buf, mode_flags) };
            let w = if st == ok_tag {
                entry.send_waiters.pop_front()
            } else {
                None
            };
            (st, was_new, w)
        };
        if st == ok_tag {
            #[cfg(not(miri))]
            if let Some(wid) = wake_tid {
                wake_conc_fiber(rt, wid, Some((handle.0, true)));
            }
            #[cfg(miri)]
            let _ = wake_tid;
            finish_recv(rt, was_new);
        }
        return Value(st);
    }

    if !in_conc {
        // OS-thread path: block on `OsCondvar`, then wake any waiting Pool 1 fiber upon success.
        // SAFETY: `chan_recv_raw` validates the generational handle and pins `ChanRing` via `in_flight`.
        let (st, was_new) =
            unsafe { lang_rt_core::sync::chan_recv_raw(handle.0, out_buf, mode_flags) };
        if st == ok_tag {
            let wake_tid = rt
                .gc
                .shared
                .chan_waiters
                .lock()
                .ok()
                .and_then(|mut chans| chans.get_mut(&handle.0)?.send_waiters.pop_front());
            #[cfg(not(miri))]
            if let Some(wid) = wake_tid {
                wake_conc_fiber(rt, wid, Some((handle.0, true)));
            }
            #[cfg(miri)]
            let _ = wake_tid;
            finish_recv(rt, was_new);
        }
        return Value(st);
    }

    // Cooperative `@Conc` path: non-blocking probe under `chan_waiters`, cooperatively
    // suspending the fiber when empty.
    loop {
        let (st, was_new, wake_tid) = {
            let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
                return Value(closed_tag);
            };
            let Some(entry) = chans.get_mut(&handle.0) else {
                return Value(closed_tag);
            };
            // SAFETY: `handle` is live in `chan_waiters` and `mode_flags | 1` never blocks.
            let (st, was_new) =
                unsafe { lang_rt_core::sync::chan_recv_raw(handle.0, out_buf, mode_flags | 1) };
            if st == ok_tag {
                (st, was_new, entry.send_waiters.pop_front())
            } else if st == closed_tag {
                (st, false, None)
            } else {
                #[cfg(not(miri))]
                if let Some(cur_tid) = rt.conc.current_fiber {
                    entry.recv_waiters.push_back(cur_tid);
                }
                (st, false, None)
            }
        };
        if st == ok_tag {
            #[cfg(not(miri))]
            if let Some(wid) = wake_tid {
                wake_conc_fiber(rt, wid, Some((handle.0, true)));
            }
            #[cfg(miri)]
            let _ = wake_tid;
            finish_recv(rt, was_new);
            return Value(st);
        }
        if st == closed_tag {
            return Value(st);
        }
        #[cfg(not(miri))]
        {
            if in_fiber() {
                if suspend_current(rt, FiberYield::WaitChanRecv(handle.0)) {
                    return Value(closed_tag);
                }
            } else if !drive_scheduler_step(rt, None) {
                rt.raise("deadlock in Sync::Channel::recv");
                return Value(closed_tag);
            }
        }
        #[cfg(miri)]
        {
            rt.raise("deadlock in Sync::Channel::recv");
            return Value(closed_tag);
        }
    }
}

#[allow(
    unsafe_code,
    reason = "synchronizes ChanRing tx close with cooperative fiber waiter cleanup"
)]
pub(crate) fn adaptive_chan_close_tx(rt: &mut Runtime, handle: Value) {
    let waiters: Vec<u64> = {
        let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
            return;
        };
        let Some(entry) = chans.get_mut(&handle.0) else {
            return;
        };
        let mut drained: Vec<u64> = entry.recv_waiters.drain(..).collect();
        drained.extend(entry.send_waiters.drain(..));
        // SAFETY: `chan_close_tx` validates the generational handle and broadcasts both condvars.
        unsafe { lang_rt_core::sync::chan_close_tx(handle.0) };
        drained
    };
    #[cfg(not(miri))]
    for wid in waiters {
        wake_conc_fiber(rt, wid, None);
    }
    #[cfg(miri)]
    let _ = waiters;
}

#[allow(
    unsafe_code,
    reason = "synchronizes ChanRing rx close with cooperative fiber waiter cleanup"
)]
pub(crate) fn adaptive_chan_close_rx(rt: &mut Runtime, handle: Value) {
    let waiters: Vec<u64> = {
        let Ok(mut chans) = rt.gc.shared.chan_waiters.lock() else {
            return;
        };
        let mut drained: Vec<u64> = if let Some(mut entry) = chans.remove(&handle.0) {
            let mut w: Vec<u64> = entry.send_waiters.drain(..).collect();
            w.extend(entry.recv_waiters.drain(..));
            w
        } else {
            Vec::new()
        };
        // SAFETY: `chan_close_rx` transitions slot `Live -> Closing`, wakes OS waiters, and frees once `in_flight == 0`.
        unsafe { lang_rt_core::sync::chan_close_rx(handle.0) };
        drained.shrink_to_fit();
        drained
    };
    #[cfg(not(miri))]
    for wid in waiters {
        wake_conc_fiber(rt, wid, None);
    }
    #[cfg(miri)]
    let _ = waiters;
}

pub(crate) fn conc_notify_new(rt: &mut Runtime) -> Value {
    let nid = rt.gc.shared.fresh_conc_obj_id();
    if let Ok(mut notifies) = rt.gc.shared.conc_notifies.lock() {
        notifies.insert(
            nid,
            crate::gc::ConcNotifyData {
                epoch: 0,
                waiters: Vec::new(),
            },
        );
    }
    rt.gc.int_i64(nid as i64)
}

pub(crate) fn conc_notify_epoch(rt: &mut Runtime, handle: Value) -> Value {
    let Some(nid) = handle.small_int().map(|v| v as u64) else {
        return rt.gc.int_i64(-1);
    };
    let val = {
        let Ok(notifies) = rt.gc.shared.conc_notifies.lock() else {
            return rt.gc.int_i64(-1);
        };
        match notifies.get(&nid) {
            Some(n) => n.epoch.min(lang_abi::value::SMALL_INT_MAX as u64) as i64,
            None => -1,
        }
    };
    rt.gc.int_i64(val)
}

pub(crate) fn conc_notify_notify_all(rt: &mut Runtime, handle: Value) {
    let Some(nid) = handle.small_int().map(|v| v as u64) else {
        return;
    };
    let waiters: Vec<u64> = {
        let Ok(mut notifies) = rt.gc.shared.conc_notifies.lock() else {
            return;
        };
        let Some(n) = notifies.get_mut(&nid) else {
            return;
        };
        n.epoch = n.epoch.saturating_add(1);
        std::mem::take(&mut n.waiters)
    };
    #[cfg(not(miri))]
    for tid in waiters {
        wake_conc_fiber(rt, tid, None);
    }
    #[cfg(miri)]
    let _ = waiters;
}

pub(crate) fn conc_notify_wait_since(rt: &mut Runtime, handle: Value, since_val: Value) -> Value {
    let Some(nid) = handle.small_int().map(|v| v as u64) else {
        return rt.gc.int_i64(-1);
    };
    let since = since_val.small_int().unwrap_or(0).max(0) as u64;
    loop {
        let step = {
            let Ok(mut notifies) = rt.gc.shared.conc_notifies.lock() else {
                return rt.gc.int_i64(-1);
            };
            if let Some(n) = notifies.get_mut(&nid) {
                if n.epoch > since {
                    (0u8, n.epoch)
                } else {
                    #[cfg(not(miri))]
                    if let Some(cur_tid) = rt.conc.current_fiber
                        && !n.waiters.contains(&cur_tid)
                    {
                        n.waiters.push(cur_tid);
                    }
                    (1u8, 0)
                }
            } else {
                (2u8, 0)
            }
        };
        match step {
            (0, ep) => {
                let clamped = ep.min(lang_abi::value::SMALL_INT_MAX as u64) as i64;
                return rt.gc.int_i64(clamped);
            }
            (2, _) => return rt.gc.int_i64(-1),
            _ => {
                #[cfg(not(miri))]
                {
                    if in_fiber() {
                        if suspend_current(rt, FiberYield::WaitConcNotify(nid)) {
                            return rt.gc.int_i64(-1);
                        }
                    } else if !drive_scheduler_step(rt, None) {
                        rt.raise("deadlock in Task::Notify::wait_since");
                        return rt.gc.int_i64(-1);
                    }
                }
                #[cfg(miri)]
                {
                    rt.raise("deadlock in Task::Notify::wait_since");
                    return rt.gc.int_i64(-1);
                }
            }
        }
    }
}

pub(crate) fn conc_notify_close(rt: &mut Runtime, handle: Value) {
    let Some(nid) = handle.small_int().map(|v| v as u64) else {
        return;
    };
    let waiters: Vec<u64> = {
        let Ok(mut notifies) = rt.gc.shared.conc_notifies.lock() else {
            return;
        };
        let Some(n) = notifies.remove(&nid) else {
            return;
        };
        n.waiters
    };
    #[cfg(not(miri))]
    for tid in waiters {
        wake_conc_fiber(rt, tid, None);
    }
    #[cfg(miri)]
    let _ = waiters;
}

#[allow(
    unsafe_code,
    reason = "offloads non-ctl blocking closure to Pool 3 OS blocking pool"
)]
pub(crate) fn conc_blocking(rt: &mut Runtime, work_clo: Value) -> Value {
    #[cfg(not(miri))]
    {
        // Under deterministic simulation (`Task::simulate`), yield once and execute deterministically.
        if !rt.conc.is_host() {
            let _ = conc_yield(rt);
            if rt.unwinding != 0 {
                return Value::UNIT;
            }
            // SAFETY: `rt` is live and `work_clo` is a validated 0-arity Ril closure.
            return unsafe { invoke_closure0(std::ptr::from_mut(rt), work_clo) };
        }
        rt.gc.pin(work_clo);
        rt.gc.shared.active_workers.fetch_add(1, Ordering::AcqRel);
        let worker_rt = rt.fork_worker();
        let done_pair: Arc<(Mutex<Option<BlockingDone>>, Condvar)> =
            Arc::new((Mutex::new(None), Condvar::new()));
        let ready = Arc::new(AtomicBool::new(false));
        BlockingPool::global().submit(PoolTask::Ril(Box::new(BlockingJob {
            worker_rt,
            closure: work_clo,
            done: Arc::clone(&done_pair),
            ready: Arc::clone(&ready),
        })));

        let mut cancelled = false;
        if in_fiber()
            && let Some(cur_tid) = rt.conc.current_fiber
        {
            let job_id = rt.conc.fresh_id();
            rt.conc
                .blocking_waiters
                .insert(job_id, (cur_tid, Arc::clone(&ready)));
            cancelled = suspend_current(rt, FiberYield::WaitBlocking(job_id));
            rt.conc.blocking_waiters.remove(&job_id);
        }

        // Wait for blocking OS worker to finish before merging its TLAB blocks back!
        let finished = {
            let (lock, cv) = &*done_pair;
            let mut guard = lock
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            while guard.is_none() {
                guard = cv
                    .wait(guard)
                    .unwrap_or_else(std::sync::PoisonError::into_inner);
            }
            guard.take()
        };
        if let Some(done) = finished {
            rt.merge_worker(done.worker_rt);
            rt.gc.shared.active_workers.fetch_sub(1, Ordering::AcqRel);
            rt.gc.unpin(work_clo);
            if cancelled {
                return Value::UNIT;
            }
            if let Some(msg) = done.panic {
                rt.raise(msg);
                return Value::UNIT;
            }
            done.result
        } else {
            rt.gc.shared.active_workers.fetch_sub(1, Ordering::AcqRel);
            rt.gc.unpin(work_clo);
            Value::UNIT
        }
    }
    #[cfg(miri)]
    {
        unsafe { invoke_closure0(std::ptr::from_mut(rt), work_clo) }
    }
}
