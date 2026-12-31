"""Structured fiber concurrency, deterministic simulation scheduler, async channels, and OS signals."""

from __future__ import annotations

import asyncio
import inspect as _py_inspect
import signal as _signal
from collections.abc import Callable
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .host_time import _op_time_now_ns, _op_time_sleep_ms
from .values import (
    _UNIT,
    _UNWIND_ABORT,
    _UNWIND_PANIC,
    RilAbortError,
    _clone,
    _RilArr,
    _unwrap_draft,
)
from .vm import (
    _FiberState,
    _Frame,
    _host_loop_op,
    _register_ops,
    _register_rt_init,
    _resume_async_from_step,
    _run_async,
    _run_sync,
    _running_loop,
    _step_trampoline,
    _unwind_fiber_frames,
)

if TYPE_CHECKING:
    from .vm import _RilRuntime


class _SimContext:
    __slots__ = (
        "active_runnable",
        "now_ms",
        "pump_scheduled",
        "rng",
        "seq",
        "timers",
        "waiters",
        "yields",
    )

    def __init__(self, seed: int, start_ms: int) -> None:
        s = int(seed) & 0xFFFFFFFFFFFFFFFF
        self.rng = s if s != 0 else 1
        self.now_ms = max(0, int(start_ms))
        self.active_runnable = 0
        self.timers: list[tuple[int, int, _FiberState, asyncio.Future[Any]]] = []
        self.yields: list[tuple[_FiberState, asyncio.Future[Any]]] = []
        self.waiters: dict[_FiberState, asyncio.Future[Any]] = {}
        self.pump_scheduled = False
        self.seq = 0

    def next_rand(self) -> int:
        x = self.rng
        if x == 0:
            x = 0x9E3779B97F4A7C15
        x ^= (x >> 12) & 0xFFFFFFFFFFFFFFFF
        x ^= (x << 25) & 0xFFFFFFFFFFFFFFFF
        x ^= (x >> 27) & 0xFFFFFFFFFFFFFFFF
        self.rng = x & 0xFFFFFFFFFFFFFFFF
        return (x * 0x2545F4914F6CDD1D) & 0xFFFFFFFFFFFFFFFF


@dataclass(slots=True)
class _ConcState:
    mode: dict[str, Any] = field(default_factory=lambda: {"kind": "idle", "sim": None})
    saved_modes: list[dict[str, Any]] = field(default_factory=list)
    scopes: dict[int, list[int]] = field(default_factory=dict)
    tasks: dict[int, dict[str, Any]] = field(default_factory=dict)
    notifies: dict[int, dict[str, Any]] = field(default_factory=dict)
    next_id: int = 1
    sig_refcount: int = 0
    sig_next_token: int = 1
    sig_pending: list[int] = field(default_factory=lambda: [0, 0, 0, 0, 0])
    sig_waiters: list[list[asyncio.Future[Any]]] = field(
        default_factory=lambda: [[], [], [], [], []]
    )
    sig_installed: list[int] = field(default_factory=list)


def _conc_state(rt: _RilRuntime) -> _ConcState:
    st = rt._ext.get("conc")
    if not isinstance(st, _ConcState):
        st = _ConcState()
        rt._ext["conc"] = st
    return st


class _ConcHooksImpl:
    def mark_runnable(self, fiber: _FiberState) -> None:
        ctx = fiber.sim_ctx
        _sim_mark_runnable(fiber, ctx if isinstance(ctx, _SimContext) else None)

    def mark_parked_or_done(self, fiber: _FiberState, loop: Any) -> None:
        _sim_mark_parked_or_done(fiber, loop)

    def wake_one_chan_waiter(self, waiters: list[Any]) -> None:
        _conc_wake_one_waiter(waiters)

    def wake_all_chan_waiters(self, waiters: list[Any]) -> None:
        _conc_wake_all_waiters(waiters)

    def wait_chan_send(self, rt: _RilRuntime, ch: dict[str, Any], val: Any, is_new: bool) -> Any:
        return _conc_wait_chan_send(rt, ch, val, is_new)

    def wait_chan_recv(
        self, rt: _RilRuntime, ch: dict[str, Any], out_buf: list[Any], is_recv_new: bool
    ) -> Any:
        return _conc_wait_chan_recv(rt, ch, out_buf, is_recv_new)


_CONC_HOOKS_INSTANCE = _ConcHooksImpl()


def _conc_init(rt: _RilRuntime) -> None:
    rt._conc_hooks = _CONC_HOOKS_INSTANCE


_register_rt_init(_conc_init)


def _sim_mark_runnable(fiber: _FiberState, ctx: _SimContext | None) -> None:
    if ctx is None:
        return
    if fiber.sim_ctx is not ctx:
        if fiber.sim_ctx is not None and fiber.sim_runnable:
            fiber.sim_runnable = False
            fiber.sim_ctx.active_runnable = max(0, fiber.sim_ctx.active_runnable - 1)
        fiber.sim_ctx = ctx
    if not fiber.sim_runnable:
        fiber.sim_runnable = True
        ctx.active_runnable += 1


def _sim_mark_parked_or_done(fiber: _FiberState, loop: Any) -> None:
    ctx = fiber.sim_ctx
    if ctx is None:
        return
    if fiber.sim_runnable:
        fiber.sim_runnable = False
        ctx.active_runnable = max(0, ctx.active_runnable - 1)
    if ctx.active_runnable == 0 and loop is not None:
        _conc_schedule_sim_pump(ctx, loop)


def _conc_schedule_sim_pump(ctx: _SimContext, loop: Any) -> None:
    if ctx.pump_scheduled:
        return
    ctx.pump_scheduled = True

    def _pump() -> None:
        ctx.pump_scheduled = False
        if ctx.active_runnable > 0:
            return
        ctx.yields = [(f, fut) for f, fut in ctx.yields if not fut.done()]
        if ctx.yields:
            idx = ctx.next_rand() % len(ctx.yields) if len(ctx.yields) > 1 else 0
            y_fiber, picked = ctx.yields.pop(idx)
            if not picked.done():
                _sim_mark_runnable(y_fiber, ctx)
                picked.set_result(None)
            return
        ctx.timers = [t for t in ctx.timers if not t[3].done()]
        if ctx.timers:
            best_idx = 0
            for i in range(1, len(ctx.timers)):
                if (ctx.timers[i][0], ctx.timers[i][1]) < (
                    ctx.timers[best_idx][0],
                    ctx.timers[best_idx][1],
                ):
                    best_idx = i
            wake_ms, _, t_fiber, fut = ctx.timers.pop(best_idx)
            if wake_ms > ctx.now_ms:
                ctx.now_ms = wake_ms
            if not fut.done():
                _sim_mark_runnable(t_fiber, ctx)
                fut.set_result(None)
            return
        if ctx.waiters:
            err = RilAbortError(
                "[RT_PANIC] Task::simulate deadlock: all fibers parked with no runnable tasks or pending timers"
            )
            pending = list(ctx.waiters.items())
            ctx.waiters.clear()
            for w_fiber, w_fut in pending:
                _sim_mark_runnable(w_fiber, ctx)
                if not w_fut.done():
                    w_fut.set_exception(err)

    loop.call_soon(_pump)


def _op_conc_sim_enter(rt: _RilRuntime, seed: int, start_ms: int) -> int:
    idx = len(_conc_state(rt).saved_modes)
    _conc_state(rt).saved_modes.append(_conc_state(rt).mode)
    sim_ctx = _SimContext(seed, start_ms)
    _conc_state(rt).mode = {"kind": "sim", "sim": sim_ctx}
    _sim_mark_runnable(rt.fiber, sim_ctx)
    return idx


def _op_conc_sim_exit(rt: _RilRuntime, prev: int) -> Any:
    exiting = _conc_state(rt).mode.get("sim")
    if _conc_state(rt).saved_modes:
        _conc_state(rt).mode = _conc_state(rt).saved_modes.pop()
    outer_sim = _conc_state(rt).mode.get("sim")
    if exiting is not None and rt.fiber.sim_ctx is exiting:
        _sim_mark_parked_or_done(rt.fiber, _running_loop())
        rt.fiber.sim_ctx = outer_sim
        if outer_sim is not None:
            _sim_mark_runnable(rt.fiber, outer_sim)
    return _UNIT


def _op_conc_host_enter(rt: _RilRuntime) -> int:
    idx = len(_conc_state(rt).saved_modes)
    _conc_state(rt).saved_modes.append(_conc_state(rt).mode)
    _conc_state(rt).mode = {"kind": "host", "sim": None}
    return idx


def _op_conc_host_exit(rt: _RilRuntime, prev: int) -> Any:
    if _conc_state(rt).saved_modes:
        _conc_state(rt).mode = _conc_state(rt).saved_modes.pop()
    return _UNIT


def _op_conc_clock_ms(rt: _RilRuntime) -> int:
    sim_ctx = _conc_state(rt).mode.get("sim")
    if sim_ctx is not None:
        return int(sim_ctx.now_ms)
    return (_op_time_now_ns(rt)) // 1_000_000


def _op_conc_clock_ns(rt: _RilRuntime) -> int:
    sim_ctx = _conc_state(rt).mode.get("sim")
    if sim_ctx is not None:
        return int(sim_ctx.now_ms) * 1_000_000
    return _op_time_now_ns(rt)


def _op_conc_sleep_ms(rt: _RilRuntime, ms: int) -> Any:
    dur = max(0, int(ms))
    loop = _running_loop()
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    if sim_ctx is not None:
        if loop is None:
            sim_ctx.now_ms += dur
            return _UNIT
        fiber = rt.fiber
        wake_ms = sim_ctx.now_ms + dur
        sim_ctx.seq += 1
        fut: asyncio.Future[Any] = loop.create_future()
        sim_ctx.timers.append((wake_ms, sim_ctx.seq, fiber, fut))

        async def _wait_sim() -> Any:
            await fut
            return _UNIT

        return _wait_sim()
    return _op_time_sleep_ms(rt, dur)


def _op_conc_yield(rt: _RilRuntime) -> Any:
    loop = _running_loop()
    if loop is None:
        return _UNIT
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    if sim_ctx is not None:
        fiber = rt.fiber
        fut: asyncio.Future[Any] = loop.create_future()
        sim_ctx.yields.append((fiber, fut))

        async def _wait_yield() -> Any:
            await fut
            return _UNIT

        return _wait_yield()

    async def _host_yield() -> Any:
        await asyncio.sleep(0)
        return _UNIT

    return _host_yield()


def _op_conc_scope_enter(rt: _RilRuntime) -> int:
    sid = _conc_state(rt).next_id
    _conc_state(rt).next_id += 1
    _conc_state(rt).scopes[sid] = []
    return sid


def _op_conc_scope_exit(rt: _RilRuntime, scope_id: int) -> Any:
    tids = _conc_state(rt).scopes.pop(int(scope_id), [])
    parent_fiber = rt.fiber
    sim_ctx = parent_fiber.sim_ctx
    pending: list[tuple[asyncio.Task[Any] | None, dict[str, Any]]] = []
    for tid in reversed(tids):
        info = _conc_state(rt).tasks.pop(tid, None)
        if info is not None:
            t = info["task"]
            cf: _FiberState | None = info.get("fiber")
            if t is not None and t.done() and not t.cancelled():
                # An earlier await may already have selected a sibling's
                # panic. Observe completed tasks without replacing it.
                t.exception()
            if t is not None and not t.done():
                if not info.get("started_async", True) and info.get("frames"):
                    t.cancel()
                    aw = info.get("awaitable")
                    if aw is not None and hasattr(aw, "close"):
                        try:
                            aw.close()
                        except Exception:
                            pass
                    pending.append((None, info))
                else:
                    if cf is not None and sim_ctx is not None:
                        _sim_mark_runnable(cf, sim_ctx)
                    t.cancel()
                    pending.append((t, info))
    if not pending or _running_loop() is None:
        return _UNIT

    async def _drain() -> Any:
        for t, info in pending:
            if t is None:
                cf = info.get("fiber")
                frames = info.get("frames")
                if cf is not None and frames:
                    await _unwind_fiber_frames(rt, cf, frames, bool(info.get("cleanup", False)))
                    if sim_ctx is not None:
                        _sim_mark_parked_or_done(cf, _running_loop())
            else:
                try:
                    await t
                except BaseException:
                    pass
        if sim_ctx is not None:
            _sim_mark_runnable(parent_fiber, sim_ctx)
        return _UNIT

    return _drain()


def _op_conc_spawn(rt: _RilRuntime, scope_id: int, task_clo: Any) -> int:
    clo = _unwrap_draft(task_clo)
    tid = _conc_state(rt).next_id
    _conc_state(rt).next_id += 1
    inherited = list(rt.fiber.handler_stack)
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    loop = _running_loop()
    if loop is not None:
        child_fiber = _FiberState()
        child_fiber.handler_stack.extend(inherited)
        if sim_ctx is not None:
            _sim_mark_runnable(child_fiber, sim_ctx)
        frames = [_Frame(clo.fn(rt, clo.env))]
        prev = rt.set_fiber(child_fiber)
        try:
            done, payload = _step_trampoline(rt, frames, None, True)
        finally:
            rt.set_fiber(prev)
        if done:
            if sim_ctx is not None:
                _sim_mark_parked_or_done(child_fiber, loop)
            panic_msg = (
                (child_fiber.panic_msg or "panic")
                if child_fiber.unwind_state == _UNWIND_PANIC
                else None
            )
            _conc_state(rt).tasks[tid] = {
                "task": None,
                "fiber": child_fiber,
                "waiters": [],
                "sync_val": payload,
                "sync_panic": panic_msg,
                "sync_done": True,
                "started_async": True,
            }
        else:
            awaitable, cleanup = payload
            if sim_ctx is not None:
                _sim_mark_parked_or_done(child_fiber, loop)
            waiters: list[tuple[_FiberState, asyncio.Future[Any]]] = []

            def _on_settled() -> None:
                for w_fiber, w_fut in waiters:
                    if sim_ctx is not None:
                        sim_ctx.waiters.pop(w_fiber, None)
                        _sim_mark_runnable(w_fiber, sim_ctx)
                    if not w_fut.done():
                        w_fut.set_result(None)
                waiters.clear()

            info: dict[str, Any] = {
                "task": None,
                "fiber": child_fiber,
                "frames": frames,
                "awaitable": awaitable,
                "cleanup": cleanup,
                "started_async": False,
                "waiters": waiters,
                "sync_val": _UNIT,
                "sync_panic": None,
                "sync_done": False,
            }
            task = loop.create_task(
                _resume_async_from_step(
                    rt,
                    child_fiber,
                    frames,
                    awaitable,
                    cleanup,
                    info,
                    on_settled=_on_settled,
                )
            )
            info["task"] = task
            _conc_state(rt).tasks[tid] = info
    else:
        val = _run_sync(rt, clo.fn, clo.env, [])
        _conc_state(rt).tasks[tid] = {
            "task": None,
            "fiber": None,
            "waiters": [],
            "sync_val": val,
            "sync_panic": None,
            "sync_done": True,
            "started_async": True,
        }
    sc = _conc_state(rt).scopes.get(int(scope_id))
    if sc is not None:
        sc.append(tid)
    return tid


def _op_conc_join(rt: _RilRuntime, task_id: int) -> Any:
    info = _conc_state(rt).tasks.get(int(task_id))
    if info is None:
        rt.raise_panic("Task::Task handle no longer exists")
        return _UNIT
    if info["sync_done"]:
        if info.get("sync_panic") is not None:
            rt.raise_panic(str(info["sync_panic"]))
            return _UNIT
        return info["sync_val"]
    task = info["task"]
    parent_fiber = rt.fiber
    sim_ctx = parent_fiber.sim_ctx
    loop = _running_loop()
    if task.done():
        try:
            return task.result()
        except RilAbortError as exc:
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return _UNIT

    wait_fut: asyncio.Future[Any] | None = None
    if sim_ctx is not None and loop is not None:
        wait_fut = loop.create_future()
        info["waiters"].append((parent_fiber, wait_fut))
        sim_ctx.waiters[parent_fiber] = wait_fut

    async def _await_task() -> Any:
        try:
            if wait_fut is not None:
                await wait_fut
            return await task
        except RilAbortError as exc:
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return _UNIT
        finally:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)

    return _await_task()


def _op_conc_race(rt: _RilRuntime, first_clo: Any, second_clo: Any, out_slot: list[Any]) -> Any:
    c1 = _unwrap_draft(first_clo)
    c2 = _unwrap_draft(second_clo)
    parent_fiber = rt.fiber
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    inherited = list(parent_fiber.handler_stack)
    loop = _running_loop()
    if loop is None:
        out_slot[0] = _run_sync(rt, c1.fn, c1.env, [])
        return 0

    f1 = _FiberState()
    f1.handler_stack.extend(inherited)
    f2 = _FiberState()
    f2.handler_stack.extend(inherited)
    if sim_ctx is not None:
        _sim_mark_runnable(f1, sim_ctx)
        _sim_mark_runnable(f2, sim_ctx)
    race_fut: asyncio.Future[Any] = loop.create_future()
    if sim_ctx is not None:
        sim_ctx.waiters[parent_fiber] = race_fut
    winner_ref: list[int | None] = [None]

    async def _do_race() -> Any:
        t1: asyncio.Task[Any] | None = None
        t2: asyncio.Task[Any] | None = None

        def _on_done(idx: int) -> None:
            if winner_ref[0] is not None:
                return
            winner_ref[0] = idx
            other_t = t2 if idx == 0 else t1
            other_f = f2 if idx == 0 else f1
            if other_t is not None and not other_t.done():
                if sim_ctx is not None:
                    _sim_mark_runnable(other_f, sim_ctx)
                other_t.cancel()
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
                _sim_mark_runnable(parent_fiber, sim_ctx)
            if not race_fut.done():
                race_fut.set_result(idx)

        t1 = loop.create_task(
            _run_async(
                rt,
                c1.fn,
                c1.env,
                [],
                False,
                None,
                fiber=f1,
                on_settled=lambda: _on_done(0),
            )
        )
        t2 = loop.create_task(
            _run_async(
                rt,
                c2.fn,
                c2.env,
                [],
                False,
                None,
                fiber=f2,
                on_settled=lambda: _on_done(1),
            )
        )
        try:
            win_idx = await race_fut
        except asyncio.CancelledError:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
            for t, cf in ((t2, f2), (t1, f1)):
                if not t.done():
                    if sim_ctx is not None:
                        _sim_mark_runnable(cf, sim_ctx)
                    t.cancel()
            for t in (t2, t1):
                try:
                    await t
                except BaseException:
                    pass
            raise
        except RilAbortError as exc:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return 0
        winner = t1 if win_idx == 0 else t2
        loser = t2 if win_idx == 0 else t1
        if not loser.done():
            loser_f = f2 if win_idx == 0 else f1
            if sim_ctx is not None:
                _sim_mark_runnable(loser_f, sim_ctx)
            loser.cancel()
        try:
            await loser
        except BaseException:
            pass
        if sim_ctx is not None:
            _sim_mark_runnable(parent_fiber, sim_ctx)
        try:
            out_slot[0] = winner.result()
        except RilAbortError as exc:
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return win_idx
        return win_idx

    return _do_race()


def _op_conc_race_any(rt: _RilRuntime, tasks_arr: Any, out_slot: list[Any]) -> Any:
    arr = _unwrap_draft(tasks_arr)
    if not isinstance(arr, _RilArr) or not arr.items:
        rt.raise_panic("Task::race_any requires a non-empty task array")
        return 0
    closures = [_unwrap_draft(c) for c in arr.items]
    parent_fiber = rt.fiber
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    inherited = list(parent_fiber.handler_stack)
    loop = _running_loop()
    if loop is None:
        out_slot[0] = _run_sync(rt, closures[0].fn, closures[0].env, [])
        return 0

    fibers: list[_FiberState] = []
    for _ in closures:
        f = _FiberState()
        f.handler_stack.extend(inherited)
        if sim_ctx is not None:
            _sim_mark_runnable(f, sim_ctx)
        fibers.append(f)
    race_fut: asyncio.Future[Any] = loop.create_future()
    if sim_ctx is not None:
        sim_ctx.waiters[parent_fiber] = race_fut
    winner_ref: list[int | None] = [None]

    async def _do_race_any() -> Any:
        tasks: list[asyncio.Task[Any]] = []

        def _on_done(idx: int) -> None:
            if winner_ref[0] is not None:
                return
            winner_ref[0] = idx
            for j in range(len(tasks) - 1, -1, -1):
                if j != idx and not tasks[j].done():
                    if sim_ctx is not None:
                        _sim_mark_runnable(fibers[j], sim_ctx)
                    tasks[j].cancel()
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
                _sim_mark_runnable(parent_fiber, sim_ctx)
            if not race_fut.done():
                race_fut.set_result(idx)

        for i, (clo, f) in enumerate(zip(closures, fibers, strict=False)):
            t = loop.create_task(
                _run_async(
                    rt,
                    clo.fn,
                    clo.env,
                    [],
                    False,
                    None,
                    fiber=f,
                    on_settled=(lambda idx=i: _on_done(idx)),
                )
            )
            tasks.append(t)
        try:
            win_idx = await race_fut
        except asyncio.CancelledError:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
            for j in range(len(tasks) - 1, -1, -1):
                if not tasks[j].done():
                    if sim_ctx is not None:
                        _sim_mark_runnable(fibers[j], sim_ctx)
                    tasks[j].cancel()
            for j in range(len(tasks) - 1, -1, -1):
                try:
                    await tasks[j]
                except BaseException:
                    pass
            raise
        except RilAbortError as exc:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(parent_fiber, None)
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return 0
        for j in range(len(tasks) - 1, -1, -1):
            if j != win_idx:
                if not tasks[j].done():
                    if sim_ctx is not None:
                        _sim_mark_runnable(fibers[j], sim_ctx)
                    tasks[j].cancel()
                try:
                    await tasks[j]
                except BaseException:
                    pass
        if sim_ctx is not None:
            _sim_mark_runnable(parent_fiber, sim_ctx)
        try:
            out_slot[0] = tasks[win_idx].result()
        except RilAbortError as exc:
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return win_idx
        return win_idx

    return _do_race_any()


def _conc_wake_one_waiter(waiters: list[tuple[_FiberState, asyncio.Future[Any]]]) -> None:
    while waiters:
        w_fiber, w_fut = waiters.pop(0)
        if w_fut.done():
            continue
        sctx = w_fiber.sim_ctx
        if sctx is not None:
            sctx.waiters.pop(w_fiber, None)
            _sim_mark_runnable(w_fiber, sctx)
        w_fut.set_result(None)
        return


def _conc_wake_all_waiters(waiters: list[tuple[_FiberState, asyncio.Future[Any]]]) -> None:
    pending = list(waiters)
    waiters.clear()
    for w_fiber, w_fut in pending:
        if w_fut.done():
            continue
        sctx = w_fiber.sim_ctx
        if sctx is not None:
            sctx.waiters.pop(w_fiber, None)
            _sim_mark_runnable(w_fiber, sctx)
        w_fut.set_result(None)


def _conc_wait_chan_send(rt: _RilRuntime, ch: dict[str, Any], val: Any, is_new: bool) -> Any:
    loop = _running_loop()
    if loop is None:
        rt.raise_panic("Channel::send blocked on full channel in single-threaded Python runtime")
        return 2
    fiber = rt.fiber
    sim_ctx = fiber.sim_ctx
    first_fut: asyncio.Future[Any] = loop.create_future()
    ch["send_waiters"].append((fiber, first_fut))
    if sim_ctx is not None:
        sim_ctx.waiters[fiber] = first_fut

    async def _wait_send() -> int:
        cur_fut: asyncio.Future[Any] | None = first_fut
        try:
            while True:
                if cur_fut is not None:
                    await cur_fut
                    cur_fut = None
                if ch["rx_closed"] or ch["tx_closed"]:
                    return 2
                if len(ch["buf"]) < ch["cap"]:
                    ch["buf"].append((val, is_new))
                    _conc_wake_one_waiter(ch["recv_waiters"])
                    return 0
                cur_fut = loop.create_future()
                ch["send_waiters"].append((fiber, cur_fut))
                if sim_ctx is not None:
                    sim_ctx.waiters[fiber] = cur_fut
                _sim_mark_parked_or_done(fiber, loop)
        except asyncio.CancelledError:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            if cur_fut is not None:
                ch["send_waiters"] = [w for w in ch["send_waiters"] if w[1] is not cur_fut]
            if len(ch["buf"]) < ch["cap"] or ch["rx_closed"] or ch["tx_closed"]:
                _conc_wake_one_waiter(ch["send_waiters"])
            raise
        except RilAbortError as exc:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, fiber)
            return 2

    return _wait_send()


def _conc_wait_chan_recv(
    rt: _RilRuntime, ch: dict[str, Any], out_buf: list[Any], is_recv_new: bool
) -> Any:
    loop = _running_loop()
    if loop is None:
        rt.raise_panic("Channel::recv blocked on empty channel in single-threaded Python runtime")
        return 2
    fiber = rt.fiber
    sim_ctx = fiber.sim_ctx
    first_fut: asyncio.Future[Any] = loop.create_future()
    ch["recv_waiters"].append((fiber, first_fut))
    if sim_ctx is not None:
        sim_ctx.waiters[fiber] = first_fut

    async def _wait_recv() -> int:
        cur_fut: asyncio.Future[Any] | None = first_fut
        try:
            while True:
                if cur_fut is not None:
                    await cur_fut
                    cur_fut = None
                if ch["buf"]:
                    val, was_new = ch["buf"].pop(0)
                    out_buf[0] = _clone(rt, val) if (is_recv_new and not was_new) else val
                    _conc_wake_one_waiter(ch["send_waiters"])
                    return 0
                if ch["tx_closed"]:
                    return 2
                cur_fut = loop.create_future()
                ch["recv_waiters"].append((fiber, cur_fut))
                if sim_ctx is not None:
                    sim_ctx.waiters[fiber] = cur_fut
                _sim_mark_parked_or_done(fiber, loop)
        except asyncio.CancelledError:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            if cur_fut is not None:
                ch["recv_waiters"] = [w for w in ch["recv_waiters"] if w[1] is not cur_fut]
            if ch["buf"] or ch["tx_closed"]:
                _conc_wake_one_waiter(ch["recv_waiters"])
            raise
        except RilAbortError as exc:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, fiber)
            return 2

    return _wait_recv()


@_host_loop_op
def _op_conc_notify_new(rt: _RilRuntime) -> int:
    nid = _conc_state(rt).next_id
    _conc_state(rt).next_id += 1
    _conc_state(rt).notifies[nid] = {"epoch": 0, "closed": False, "waiters": []}
    return nid


@_host_loop_op
def _op_conc_notify_epoch(rt: _RilRuntime, handle: int) -> int:
    n = _conc_state(rt).notifies.get(int(handle))
    if n is None or n["closed"]:
        return -1
    return int(n["epoch"])


@_host_loop_op
def _op_conc_notify_notify_all(rt: _RilRuntime, handle: int) -> Any:
    n = _conc_state(rt).notifies.get(int(handle))
    if n is not None and not n["closed"]:
        n["epoch"] += 1
        _conc_wake_all_waiters(n["waiters"])
    return _UNIT


@_host_loop_op
def _op_conc_notify_wait_since(rt: _RilRuntime, handle: int, since: int) -> Any:
    n = _conc_state(rt).notifies.get(int(handle))
    if n is None or n["closed"]:
        return -1
    since_ep = int(since)
    if n["epoch"] > since_ep:
        return int(n["epoch"])
    loop = _running_loop()
    if loop is None:
        rt.raise_panic("deadlock in Task::Notify::wait_since")
        return -1
    fiber = rt.fiber
    sim_ctx = fiber.sim_ctx
    first_fut: asyncio.Future[Any] = loop.create_future()
    n["waiters"].append((fiber, first_fut))
    if sim_ctx is not None:
        sim_ctx.waiters[fiber] = first_fut

    async def _wait_notify() -> int:
        cur_fut: asyncio.Future[Any] | None = first_fut
        try:
            while True:
                if cur_fut is not None:
                    await cur_fut
                    cur_fut = None
                if n["closed"]:
                    return -1
                if n["epoch"] > since_ep:
                    return int(n["epoch"])
                cur_fut = loop.create_future()
                n["waiters"].append((fiber, cur_fut))
                if sim_ctx is not None:
                    sim_ctx.waiters[fiber] = cur_fut
                _sim_mark_parked_or_done(fiber, loop)
        except asyncio.CancelledError:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            if cur_fut is not None:
                n["waiters"] = [x for x in n["waiters"] if x[1] is not cur_fut]
            raise
        except RilAbortError as exc:
            if sim_ctx is not None:
                sim_ctx.waiters.pop(fiber, None)
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, fiber)
            return -1

    return _wait_notify()


@_host_loop_op
def _op_conc_notify_close(rt: _RilRuntime, handle: int) -> Any:
    n = _conc_state(rt).notifies.pop(int(handle), None)
    if n is not None:
        n["closed"] = True
        _conc_wake_all_waiters(n["waiters"])
    return _UNIT


def _op_proc_signal_enter(rt: _RilRuntime) -> int:
    if _conc_state(rt).sig_refcount == 0:
        _conc_state(rt).sig_pending = [0, 0, 0, 0, 0]
        _conc_state(rt).sig_installed = []
        loop = _running_loop()
        sig_names = ("SIGINT", "SIGTERM", "SIGHUP", "SIGUSR1", "SIGUSR2")
        if loop is not None:
            for idx, name in enumerate(sig_names):
                sig_num = getattr(_signal, name, None)
                if sig_num is None:
                    continue

                def _on_sig(code: int = idx) -> None:
                    waiters = _conc_state(rt).sig_waiters[code]
                    while waiters:
                        fut = waiters.pop(0)
                        if not fut.done():
                            fut.set_result(None)
                            return
                    _conc_state(rt).sig_pending[code] += 1

                try:
                    loop.add_signal_handler(sig_num, _on_sig)
                    _conc_state(rt).sig_installed.append(sig_num)
                except (NotImplementedError, RuntimeError, ValueError, OSError):
                    pass
    _conc_state(rt).sig_refcount += 1
    tok = _conc_state(rt).sig_next_token
    _conc_state(rt).sig_next_token += 1
    return tok


def _op_proc_signal_wait(rt: _RilRuntime, code: int) -> Any:
    idx = int(code)
    if idx < 0 or idx >= 5:
        return _UNIT
    if _conc_state(rt).sig_pending[idx] > 0:
        _conc_state(rt).sig_pending[idx] -= 1
        return _UNIT
    loop = _running_loop()
    if loop is None:
        rt.raise_panic("Process::signal_host requires async event loop")
        return _UNIT
    fut: asyncio.Future[Any] = loop.create_future()
    _conc_state(rt).sig_waiters[idx].append(fut)

    async def _wait_sig() -> Any:
        try:
            await fut
            return _UNIT
        except asyncio.CancelledError:
            _conc_state(rt).sig_waiters[idx] = [
                f for f in _conc_state(rt).sig_waiters[idx] if f is not fut
            ]
            raise

    return _wait_sig()


def _op_proc_signal_exit(rt: _RilRuntime, _token: int) -> Any:
    if _conc_state(rt).sig_refcount <= 0:
        return _UNIT
    _conc_state(rt).sig_refcount -= 1
    if _conc_state(rt).sig_refcount == 0:
        loop = _running_loop()
        if loop is not None:
            for sig_num in _conc_state(rt).sig_installed:
                try:
                    loop.remove_signal_handler(sig_num)
                except (NotImplementedError, RuntimeError, ValueError, OSError):
                    pass
        _conc_state(rt).sig_installed = []
        _conc_state(rt).sig_pending = [0, 0, 0, 0, 0]
    return _UNIT


def _op_conc_blocking(rt: _RilRuntime, work_clo: Any) -> Any:
    clo = _unwrap_draft(work_clo)
    parent_fiber = rt.fiber
    inherited = list(parent_fiber.handler_stack)
    loop = _running_loop()
    if loop is None:
        return _run_sync(rt, clo.fn, clo.env, [])
    sim_ctx: _SimContext | None = _conc_state(rt).mode.get("sim")
    if sim_ctx is not None:

        async def _sim_block() -> Any:
            fut: asyncio.Future[Any] = loop.create_future()
            sim_ctx.yields.append((parent_fiber, fut))
            await fut
            child_fiber = _FiberState()
            child_fiber.handler_stack.extend(inherited)
            _sim_mark_runnable(child_fiber, sim_ctx)
            _sim_mark_parked_or_done(parent_fiber, loop)
            return await _run_async(
                rt,
                clo.fn,
                clo.env,
                [],
                False,
                None,
                fiber=child_fiber,
                on_settled=lambda: _sim_mark_runnable(parent_fiber, sim_ctx),
            )

        return _sim_block()

    async def _host_block() -> Any:
        f = _FiberState()
        f.handler_stack.extend(inherited)
        pending: asyncio.Task[Any] | None = None
        cancelled = False

        async def _invoke(op: Callable[[], Any]) -> Any:
            # Run both the readiness check and waiter registration on the loop.
            # Only the worker may synchronously wait for the resulting future.
            nonlocal pending
            prev = rt.set_fiber(f)
            try:
                result = op()
            finally:
                rt.set_fiber(prev)
            if not _py_inspect.isawaitable(result):
                return result
            pending = asyncio.current_task()
            if cancelled and pending is not None:
                pending.cancel()
            try:
                return await result
            except asyncio.CancelledError:
                # Return an unwind signal through the synchronous trampoline so
                # deferred resource cleanup can still run on the worker.
                f.unwind_state = _UNWIND_ABORT
                return _UNIT
            finally:
                pending = None

        def _dispatch(op: Callable[[], Any]) -> Any:
            return asyncio.run_coroutine_threadsafe(_invoke(op), loop).result()

        def _worker() -> Any:
            prev = rt.set_fiber(f)
            rt._tls.host_dispatch = _dispatch
            try:
                frames = [_Frame(clo.fn(rt, clo.env))]
                _, val = _step_trampoline(rt, frames, None, False)
                if f.unwind_state == _UNWIND_PANIC:
                    raise RilAbortError(f"[RT_PANIC] {f.panic_msg or 'panic'}")
                return val
            finally:
                del rt._tls.host_dispatch
                rt.set_fiber(prev)

        worker = asyncio.create_task(asyncio.to_thread(_worker))
        try:
            return await asyncio.shield(worker)
        except asyncio.CancelledError:
            cancelled = True
            if pending is not None:
                pending.cancel()
                await worker
            else:
                worker.cancel()
            raise
        except RilAbortError as exc:
            msg = str(exc)
            if msg.startswith("[RT_PANIC] "):
                msg = msg[len("[RT_PANIC] ") :]
            rt.raise_panic(msg, parent_fiber)
            return _UNIT

    return _host_block()


_register_ops(
    conc_sim_enter=_op_conc_sim_enter,
    conc_sim_exit=_op_conc_sim_exit,
    conc_host_enter=_op_conc_host_enter,
    conc_host_exit=_op_conc_host_exit,
    conc_clock_ms=_op_conc_clock_ms,
    conc_clock_ns=_op_conc_clock_ns,
    conc_sleep_ms=_op_conc_sleep_ms,
    conc_yield=_op_conc_yield,
    conc_scope_enter=_op_conc_scope_enter,
    conc_scope_exit=_op_conc_scope_exit,
    conc_spawn=_op_conc_spawn,
    conc_join=_op_conc_join,
    conc_race=_op_conc_race,
    conc_race_any=_op_conc_race_any,
    conc_notify_new=_op_conc_notify_new,
    conc_notify_epoch=_op_conc_notify_epoch,
    conc_notify_notify_all=_op_conc_notify_notify_all,
    conc_notify_wait_since=_op_conc_notify_wait_since,
    conc_notify_close=_op_conc_notify_close,
    proc_signal_enter=_op_proc_signal_enter,
    proc_signal_wait=_op_proc_signal_wait,
    proc_signal_exit=_op_proc_signal_exit,
    conc_blocking=_op_conc_blocking,
)
