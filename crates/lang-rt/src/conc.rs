//! Three-pool M:N concurrency runtime (`std/conc`):
//! - Pool 1: Cooperative M:N `corosensei` fiber scheduler with deterministic seeded simulation
//!   (`Conc::sim`), real OS timers (`Conc::with_host`), and non-blocking `poll` fd reactor.
//! - Pool 2: Multi-core per-core TLAB Immix fork-join (`Par::join` in `ffi/sys.rs`).
//! - Pool 3: Dedicated OS blocking thread pool (`Conc::blocking`) so blocking FFI / I/O
//!   never starves Pool 1 cooperative fibers.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
#[cfg(not(miri))]
use std::sync::{Arc, Condvar, Mutex, OnceLock, atomic::Ordering};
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
}

#[cfg(not(miri))]
#[derive(Clone, Copy, Debug)]
enum FiberYield {
    Yield,
    SleepUntilMs(u64),
    WaitFd { fd: i32, events: i16 },
    Join(u64),
    WaitBlocking(u64),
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
    WaitingBlocking,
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
}

#[cfg(not(miri))]
type BlockingDonePair = Arc<(Mutex<Option<BlockingDone>>, Condvar)>;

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
    queue: Arc<(Mutex<VecDeque<BlockingJob>>, Condvar)>,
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
            let queue: Arc<(Mutex<VecDeque<BlockingJob>>, Condvar)> =
                Arc::new((Mutex::new(VecDeque::new()), Condvar::new()));
            let num_threads =
                std::thread::available_parallelism().map_or(2, |n| n.get().clamp(2, 4));
            for _ in 0..num_threads {
                let q = Arc::clone(&queue);
                let _ = std::thread::Builder::new()
                    .name("ril-blocking".to_owned())
                    .spawn(move || {
                        loop {
                            let job = {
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
                            let Some(mut job) = job else { continue };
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
                                done_cv.notify_all();
                            }
                        }
                    });
            }
            BlockingPool { queue }
        })
    }

    fn submit(&self, job: BlockingJob) {
        let (lock, cv) = &*self.queue;
        if let Ok(mut guard) = lock.lock() {
            guard.push_back(job);
            cv.notify_one();
        }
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
    blocking_waiters: BTreeMap<u64, (u64, BlockingDonePair)>,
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
fn suspend_current(rt: &mut Runtime, msg: FiberYield) -> bool {
    let yielder_ptr = FIBER_YIELDER.with(Cell::get);
    if yielder_ptr.is_null() {
        return false;
    }
    // SAFETY: `yielder_ptr` points to the live `Yielder` on the current coroutine's entry frame.
    let resume = unsafe { (*yielder_ptr).suspend(msg) };
    if matches!(resume, FiberResume::Cancel) {
        rt.begin_abort();
        true
    } else {
        false
    }
}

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

/// Cooperatively yields the current host fiber (or drives the M:N scheduler when called from
/// the root task inside `Conc::with_host`) until OS `fd` is ready for `events`
/// (`POLLIN = 1`, `POLLOUT = 4`), or returns `true` if cancelled/unwinding.
#[cfg(not(miri))]
#[allow(
    unsafe_code,
    reason = "POSIX poll on root host task while driving cooperative fibers"
)]
pub(crate) fn yield_wait_fd(rt: &mut Runtime, fd: i32, events: i16) -> bool {
    if !rt.conc.is_host() {
        return false;
    }
    if in_fiber() {
        return suspend_current(rt, FiberYield::WaitFd { fd, events });
    }
    // Root task inside `Conc::with_host`: pump ready fibers / timers / fd waiters so sibling
    // tasks (e.g. a spawned client connecting to our listening socket) make progress without
    // deadlocking the scheduler thread.
    #[cfg(unix)]
    {
        let mut pfd = PosixPollFd {
            fd,
            events,
            revents: 0,
        };
        // First do a non-blocking poll check.
        // SAFETY: `pfd` is a valid stack PosixPollFd of length 1.
        if unsafe { poll(&raw mut pfd, 1, 0) } > 0 {
            return rt.unwinding != 0;
        }
        if !drive_scheduler_step(rt, Some(rt.conc.now_ms().saturating_add(5))) {
            // SAFETY: no other fibers runnable; wait briefly on `fd`.
            let _ = unsafe { poll(&raw mut pfd, 1, 10) };
        }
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
fn spawn_fiber_in_scope(rt: &mut Runtime, sid: Option<u64>, task_clo: Value) -> u64 {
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
        },
    );
    if let Some(scope_id) = sid
        && let Some(list) = rt.conc.scopes.get_mut(&scope_id)
    {
        list.push(tid);
    }
    rt.conc.ready.push_back(tid);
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
            && matches!(wf.status, FiberStatus::WaitingJoin)
        {
            wf.status = FiberStatus::Ready;
            rt.conc.ready.push_back(wid);
        }
    }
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
    let input = if !entry.started && !matches!(resume_msg, FiberResume::Cancel) {
        entry.started = true;
        FiberResume::Start
    } else {
        resume_msg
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
                FiberYield::WaitBlocking(_job_id) => {
                    entry.status = FiberStatus::WaitingBlocking;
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
fn cancel_fiber(rt: &mut Runtime, tid: u64) {
    // Scrub from ready queue and fd waiters first.
    rt.conc.ready.retain(|&id| id != tid);
    rt.conc.fd_waiters.retain(|&(id, _, _)| id != tid);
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
            if let Some(coro) = entry.coro.take() {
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
fn poll_fd_waiters(rt: &mut Runtime, timeout_ms: i32) -> bool {
    if rt.conc.fd_waiters.is_empty() {
        return false;
    }
    let mut pfds: Vec<PosixPollFd> = rt
        .conc
        .fd_waiters
        .iter()
        .map(|&(_, fd, events)| PosixPollFd {
            fd,
            events,
            revents: 0,
        })
        .collect();
    // SAFETY: `pfds` is a valid contiguous buffer of `PosixPollFd` structs.
    let rc = unsafe { poll(pfds.as_mut_ptr(), pfds.len(), timeout_ms) };
    if rc <= 0 {
        return false;
    }
    let mut woke = false;
    let mut remaining = Vec::with_capacity(rt.conc.fd_waiters.len());
    for (idx, item) in rt.conc.fd_waiters.drain(..).enumerate() {
        if pfds.get(idx).is_some_and(|p| p.revents != 0) {
            let tid = item.0;
            if let Some(f) = rt.conc.fibers.get_mut(&tid)
                && matches!(f.status, FiberStatus::WaitingFd)
            {
                f.status = FiberStatus::Ready;
                rt.conc.ready.push_back(tid);
                woke = true;
            }
        } else {
            remaining.push(item);
        }
    }
    rt.conc.fd_waiters = remaining;
    woke
}

#[cfg(all(not(unix), not(miri)))]
fn poll_fd_waiters(rt: &mut Runtime, timeout_ms: i32) -> bool {
    if rt.conc.fd_waiters.is_empty() {
        return false;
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
            f.status = FiberStatus::Ready;
            rt.conc.ready.push_back(tid);
            woke = true;
        }
    }
    woke
}

#[cfg(not(miri))]
fn poll_blocking_waiters(rt: &mut Runtime) -> bool {
    let mut ready_jobs = Vec::new();
    for (&job_id, (tid, pair)) in &rt.conc.blocking_waiters {
        if let Ok(guard) = pair.0.lock()
            && guard.is_some()
        {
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
/// or advances virtual/real time to the next event. Returns `false` if completely idle.
#[cfg(not(miri))]
fn drive_scheduler_step(rt: &mut Runtime, outer_deadline_ms: Option<u64>) -> bool {
    let _ = poll_blocking_waiters(rt);
    let now = rt.conc.now_ms();
    let _ = wake_due_timers(rt, now);

    if let Some(tid) = pick_next_ready(rt) {
        step_fiber(rt, tid, FiberResume::Continue);
        return true;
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
            return true;
        }
        return false;
    }

    // Host mode: poll fds / blocking pool / sleep until earliest timer.
    let wait_ms = target_ms.map_or(10i32, |t| {
        let rem = t.saturating_sub(rt.conc.now_ms());
        rem.min(10) as i32
    });
    if !rt.conc.fd_waiters.is_empty() {
        let _ = poll_fd_waiters(rt, wait_ms);
        return true;
    }
    if !rt.conc.blocking_waiters.is_empty() {
        std::thread::sleep(Duration::from_millis(wait_ms.clamp(1, 5) as u64));
        let _ = poll_blocking_waiters(rt);
        return true;
    }
    if let Some(t) = target_ms {
        let rem = t.saturating_sub(rt.conc.now_ms());
        if rem > 0 {
            std::thread::sleep(Duration::from_millis(rem.min(10)));
        }
        let cur = rt.conc.now_ms();
        let _ = wake_due_timers(rt, cur);
        return true;
    }
    false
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
        let tid = spawn_fiber_in_scope(rt, sid, task_clo);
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
        rt.raise("invalid Conc::Task handle");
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
                    rt.raise("Conc::Task handle no longer exists");
                    return Value::UNIT;
                }
                Some((0, _, _)) => {
                    if in_fiber() {
                        if suspend_current(rt, FiberYield::Join(tid)) {
                            return Value::UNIT;
                        }
                    } else if !drive_scheduler_step(rt, None) {
                        rt.raise("deadlock: Conc::join has no runnable fibers");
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
pub(crate) unsafe fn conc_race(
    rt: &mut Runtime,
    first_clo: Value,
    second_clo: Value,
    out_slot: u64,
) -> Value {
    #[cfg(not(miri))]
    {
        let t1 = spawn_fiber_in_scope(rt, None, first_clo);
        let t2 = spawn_fiber_in_scope(rt, None, second_clo);

        let is_done = |r: &Runtime, id: u64| {
            r.conc.fibers.get(&id).is_some_and(|e| {
                matches!(
                    e.status,
                    FiberStatus::Completed(_) | FiberStatus::Panicked(_) | FiberStatus::Cancelled
                )
            })
        };

        // Drive until either `t1` or `t2` finishes.
        let mut cancelled_self = false;
        while !is_done(rt, t1) && !is_done(rt, t2) {
            if in_fiber() {
                // Inside a parent fiber: yield cooperatively so outer scheduler / timers advance,
                // while also stepping our two race children in lockstep.
                let _ = drive_scheduler_step(rt, None);
                if is_done(rt, t1) || is_done(rt, t2) {
                    break;
                }
                if suspend_current(rt, FiberYield::Yield) {
                    cancelled_self = true;
                    break;
                }
            } else if !drive_scheduler_step(rt, None) {
                break;
            }
        }

        if cancelled_self {
            cancel_fiber(rt, t2);
            cancel_fiber(rt, t1);
            cleanup_fiber_slot(rt, t2);
            cleanup_fiber_slot(rt, t1);
            return rt.gc.int_i64(0);
        }

        let (winner_idx, winner_id, loser_id) = if is_done(rt, t1) {
            (0i64, t1, t2)
        } else {
            (1i64, t2, t1)
        };

        // Immediately cancel and unwind the losing fiber LIFO before returning!
        cancel_fiber(rt, loser_id);
        cleanup_fiber_slot(rt, loser_id);

        let outcome = rt.conc.fibers.remove(&winner_id);
        match outcome.map(|e| e.status) {
            Some(FiberStatus::Completed(val)) => {
                rt.gc.unpin(val);
                if out_slot != 0 {
                    // SAFETY: `out_slot` is a valid 8-byte stack slot.
                    unsafe { *(out_slot as *mut u64) = val.0 };
                }
                rt.gc.int_i64(winner_idx)
            }
            Some(FiberStatus::Panicked(msg)) => {
                rt.raise(msg);
                rt.gc.int_i64(winner_idx)
            }
            _ => {
                rt.raise("Conc::race winner was cancelled");
                rt.gc.int_i64(winner_idx)
            }
        }
    }
    #[cfg(miri)]
    {
        let _ = second_clo;
        let val = unsafe { invoke_closure0(rt as *mut Runtime, first_clo) };
        if out_slot != 0 {
            unsafe { *(out_slot as *mut u64) = val.0 };
        }
        rt.gc.int_i64(0)
    }
}

#[allow(
    unsafe_code,
    reason = "offloads non-ctl blocking closure to Pool 3 OS blocking pool"
)]
pub(crate) fn conc_blocking(rt: &mut Runtime, work_clo: Value) -> Value {
    #[cfg(not(miri))]
    {
        // Under deterministic simulation (`Conc::sim`), yield once and execute deterministically.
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
        BlockingPool::global().submit(BlockingJob {
            worker_rt,
            closure: work_clo,
            done: Arc::clone(&done_pair),
        });

        let mut cancelled = false;
        if in_fiber()
            && let Some(cur_tid) = rt.conc.current_fiber
        {
            let job_id = rt.conc.fresh_id();
            rt.conc
                .blocking_waiters
                .insert(job_id, (cur_tid, Arc::clone(&done_pair)));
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
        unsafe { invoke_closure0(rt as *mut Runtime, work_clo) }
    }
}
