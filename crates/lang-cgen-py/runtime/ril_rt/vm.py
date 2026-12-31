"""Core Ril Python 3.12+ VM: fiber state, runtime registry, op dispatch, and trampoline."""

from __future__ import annotations

# @ril-section: ASYNC
import asyncio
import inspect as _py_inspect

# @ril-end-section
import os
import sys

# @ril-section: PAR_SYNC | CONC
import threading

# @ril-end-section
from collections.abc import Callable
from typing import Any, Concatenate, Protocol

from .values import (
    _OP_ABORT_CTL,
    _OP_CALL,
    _OP_CALL_FN_HANDLER,
    _OP_FOREIGN,
    _OP_PERFORM_CTL,
    _OP_RESUME_CTL,
    _OP_WITH_CTL,
    _UNIT,
    _UNWIND_ABORT,
    _UNWIND_NONE,
    _UNWIND_PANIC,
    RilAbortError,
    _RilArr,
    _RilClo,
    _RilCont,
    _RilSliceView,
    _RilStr,
    _RilSum,
    _RilTup,
    _RilUnitTag,
    _text,
    _unwrap_draft,
)


class _ConcHooks(Protocol):
    def mark_runnable(self, fiber: _FiberState) -> None: ...
    def mark_parked_or_done(self, fiber: _FiberState, loop: Any) -> None: ...
    def wake_one_chan_waiter(self, waiters: list[Any]) -> None: ...
    def wake_all_chan_waiters(self, waiters: list[Any]) -> None: ...
    def wait_chan_send(
        self, rt: _RilRuntime, ch: dict[str, Any], val: Any, is_new: bool
    ) -> Any: ...
    def wait_chan_recv(
        self, rt: _RilRuntime, ch: dict[str, Any], out_buf: list[Any], is_recv_new: bool
    ) -> Any: ...


class _SysBufHooks(Protocol):
    def get_backing(self, rt: _RilRuntime, handle: int) -> Any: ...
    def wrap_inbound(
        self, rt: _RilRuntime, raw: Any, scalar: str, writable: bool
    ) -> tuple[int, memoryview]: ...
    def release_inbound(self, rt: _RilRuntime, handle: int, mv: memoryview) -> None: ...


class _LocalFiber:
    __slots__ = ("fiber",)

    def __init__(self) -> None:
        self.fiber: _FiberState | None = None


class _FiberState:
    __slots__ = (
        "active_fn_handlers",
        "cleanup_depth",
        "handler_stack",
        "panic_msg",
        "saved_unwind",
        "sim_ctx",
        "sim_runnable",
        "unwind_state",
    )

    def __init__(self) -> None:
        self.unwind_state: int = _UNWIND_NONE
        self.panic_msg: str | None = None
        self.handler_stack: list[Any] = []
        self.active_fn_handlers: list[list[Any]] = []
        self.cleanup_depth: int = 0
        self.saved_unwind: list[tuple[int, str | None]] = []
        self.sim_ctx: Any = None
        self.sim_runnable: bool = False


_RT_INIT_HOOKS: list[Callable[[_RilRuntime], None]] = []


def _register_rt_init(fn: Callable[[_RilRuntime], None]) -> None:
    _RT_INIT_HOOKS.append(fn)


class _RilRuntime:
    def __init__(self, tag_names: list[str], record_shapes: list[list[list[Any]]]) -> None:
        self.tag_names: list[str] = tag_names
        self.record_shapes: list[list[list[Any]]] = record_shapes
        self.record_indices: dict[int, dict[str, int]] = {}
        self._tls: Any = _LocalFiber()
        # @ril-section: PAR_SYNC | CONC
        self._tls = threading.local()
        # @ril-end-section
        self._tag_id_by_name: dict[str, int] = {name: idx for idx, name in enumerate(tag_names)}
        self._ext: dict[str, Any] = {}
        self._charge_arena: Callable[[Any, int], bool] | None = None
        self._conc_hooks: _ConcHooks | None = None
        self._sys_buf_hooks: _SysBufHooks | None = None
        for init in _RT_INIT_HOOKS:
            init(self)

    @property
    def fiber(self) -> _FiberState:
        st = getattr(self._tls, "fiber", None)
        if not isinstance(st, _FiberState):
            st = _FiberState()
            self._tls.fiber = st
        return st

    def set_fiber(self, fiber: _FiberState | None) -> _FiberState | None:
        prev = getattr(self._tls, "fiber", None)
        self._tls.fiber = fiber
        return prev if isinstance(prev, _FiberState) else None

    def raise_panic(self, msg: str, fiber: _FiberState | None = None) -> Any:
        # After an await the trampoline has restored the thread-local fiber.
        # Deliver a suspended operation's failure to the fiber that awaited it.
        f = self.fiber if fiber is None else fiber
        if f.cleanup_depth > 0:
            raise RilAbortError(f"[RT_ABORT] panic inside defer cleanup: {msg}")
        f.unwind_state = _UNWIND_PANIC
        f.panic_msg = msg
        return _UNIT

    def enter_cleanup(self) -> None:
        f = self.fiber
        f.cleanup_depth += 1
        f.saved_unwind.append((f.unwind_state, f.panic_msg))
        f.unwind_state = _UNWIND_NONE
        f.panic_msg = None

    def leave_cleanup(self) -> None:
        f = self.fiber
        f.cleanup_depth = max(0, f.cleanup_depth - 1)
        if f.saved_unwind:
            st, msg = f.saved_unwind.pop()
            if f.unwind_state == _UNWIND_NONE:
                f.unwind_state = st
                f.panic_msg = msg

    def save_unwind(self) -> tuple[int, str | None]:
        f = self.fiber
        saved = (f.unwind_state, f.panic_msg)
        f.unwind_state = _UNWIND_NONE
        f.panic_msg = None
        return saved

    def restore_unwind(self, saved: tuple[int, str | None]) -> None:
        f = self.fiber
        f.unwind_state, f.panic_msg = saved

    def tag_id(self, name: str) -> int:
        return self._tag_id_by_name.get(name, 0)


class _Ops:
    """Dynamic op dispatch namespace populated by enabled runtime modules."""


def _register_ops(**fns: Callable[..., Any]) -> None:
    for name, fn in fns.items():
        setattr(_Ops, name, staticmethod(fn))


# @ril-section: PAR_SYNC | CONC
def _host_loop_op[**P, T](
    op: Callable[Concatenate[_RilRuntime, P], T],
) -> Callable[Concatenate[_RilRuntime, P], T]:
    """Keep a channel or notification operation and its waiter queue on the host loop."""

    def invoke(rt: _RilRuntime, /, *args: P.args, **kwargs: P.kwargs) -> T:
        dispatch: Callable[[Callable[[], T]], T] | None = getattr(rt._tls, "host_dispatch", None)
        if dispatch is None:
            return op(rt, *args, **kwargs)
        return dispatch(lambda: op(rt, *args, **kwargs))

    return invoke


# @ril-end-section
def _running_loop() -> Any:
    # @ril-section: ASYNC
    try:
        return asyncio.get_running_loop()
    except RuntimeError:
        pass
    # @ril-end-section
    return None


def _op_finish(rt: _RilRuntime, val: Any) -> int:
    f = rt.fiber
    if f.unwind_state == _UNWIND_PANIC:
        sys.stderr.write(f"[RT_PANIC] {f.panic_msg or 'panic'}\n")
        return 1
    val = _unwrap_draft(val)
    if isinstance(val, _RilSum) and val.tag_id == 3 and val.payloads:
        msg = _text(rt, val.payloads[0]).v
        sys.stderr.write(msg + "\n")
        return 1
    return 0


def _op_test_index(rt: _RilRuntime) -> int:
    raw = os.environ.get("__TEST_INDEX")
    if raw is None:
        return 0
    try:
        v = int(raw, 10)
    except ValueError:
        return 0
    return v if v >= 0 else 0


def _op_panic(rt: _RilRuntime, msg: Any) -> Any:
    s = _text(rt, msg).v
    return rt.raise_panic(s)


def _op_panic_take(rt: _RilRuntime) -> Any:
    f = rt.fiber
    if f.unwind_state != _UNWIND_PANIC:
        return _UNIT
    msg = f.panic_msg or "panic"
    f.unwind_state = _UNWIND_NONE
    f.panic_msg = None
    return _RilStr(msg)


def _op_is_tag_id(rt: _RilRuntime, val: Any, tag_id: int) -> bool:
    v = _unwrap_draft(val)
    if isinstance(v, (_RilUnitTag, _RilSum)):
        return v.tag_id == tag_id
    return False


def _op_closure(rt: _RilRuntime, fn: Any, arity: int, env: Any) -> _RilClo:
    return _RilClo(fn, int(arity), env)


def _op_closure_address(rt: _RilRuntime, clo: Any, arity: int) -> Any:
    return _unwrap_draft(clo).fn


def _op_closure_environment(rt: _RilRuntime, clo: Any) -> Any:
    return _unwrap_draft(clo).env


def _op_handler_push_fn(rt: _RilRuntime, op_id: int, clo: Any) -> Any:
    rt.fiber.handler_stack.append(("fn", int(op_id), clo))
    return _UNIT


def _op_handler_push_fn_frame(rt: _RilRuntime, entries: Any) -> Any:
    # entries is a flat RilArr [op_id_0, kind_0, clo_0, ...] (stride 3)
    raw = _unwrap_draft(entries).items
    arms = []
    for i in range(0, len(raw) - 2, 3):
        kind_raw = raw[i + 1]
        arm_kind = (1 if kind_raw else 0) if type(kind_raw) is bool else int(kind_raw)
        arms.append((int(raw[i]), arm_kind, raw[i + 2]))
    rt.fiber.handler_stack.append(("fn_frame", arms))
    return _UNIT


def _op_handler_pop(rt: _RilRuntime) -> Any:
    if rt.fiber.handler_stack:
        rt.fiber.handler_stack.pop()
    return _UNIT


def _op_handler_enter_fn(rt: _RilRuntime, op_id: int) -> Any:
    stack = rt.fiber.handler_stack
    for idx in range(len(stack) - 1, -1, -1):
        entry = stack[idx]
        if entry[0] == "fn" and entry[1] == op_id:
            detached = stack[idx:]
            del stack[idx:]
            rt.fiber.active_fn_handlers.append(detached)
            return entry[2]
        if entry[0] == "fn_frame":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind == 0:
                    detached = stack[idx:]
                    del stack[idx:]
                    rt.fiber.active_fn_handlers.append(detached)
                    return clo
    rt.raise_panic(f"unhandled effect op {op_id}")
    return _UNIT


def _op_handler_leave_fn(rt: _RilRuntime) -> Any:
    if rt.fiber.active_fn_handlers:
        rt.fiber.handler_stack.extend(rt.fiber.active_fn_handlers.pop())
    return _UNIT


_register_ops(
    finish=_op_finish,
    test_index=_op_test_index,
    panic=_op_panic,
    panic_take=_op_panic_take,
    is_tag_id=_op_is_tag_id,
    closure=_op_closure,
    closure_address=_op_closure_address,
    closure_environment=_op_closure_environment,
    handler_push_fn=_op_handler_push_fn,
    handler_push_fn_frame=_op_handler_push_fn_frame,
    handler_pop=_op_handler_pop,
    handler_enter_fn=_op_handler_enter_fn,
    handler_leave_fn=_op_handler_leave_fn,
)


def _find_fn_handler(fiber: _FiberState, op_id: int) -> Any:
    for idx in range(len(fiber.handler_stack) - 1, -1, -1):
        entry = fiber.handler_stack[idx]
        if entry[0] == "fn" and entry[1] == op_id:
            return (idx, entry[2])
        if entry[0] == "fn_frame":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind == 0:
                    return (idx, clo)
        if entry[0] == "ctl":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind == 0:
                    return (idx, clo)
    return None


# @ril-section: CTL
def _find_ctl_handler(fiber: _FiberState, op_id: int) -> Any:
    for idx in range(len(fiber.handler_stack) - 1, -1, -1):
        entry = fiber.handler_stack[idx]
        if entry[0] == "ctl":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind != 0:
                    return (idx, arm_kind, clo, entry[2])
        if entry[0] == "fn_frame":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind != 0:
                    return (idx, arm_kind, clo, -1)
    return None


# @ril-end-section


class _Frame:
    __slots__ = ("cleanup", "ctl_marker", "gen", "saved_handlers")

    def __init__(
        self, gen: Any, cleanup: bool = False, saved_handlers: Any = None, ctl_marker: int = -1
    ) -> None:
        self.gen = gen
        self.cleanup = cleanup
        self.saved_handlers = saved_handlers
        self.ctl_marker = ctl_marker


# @ril-section: CTL
def _install_capture(
    fiber: _FiberState, frames: list[_Frame], handlers: list[Any], frame_base: int
) -> None:
    """Rebase both stacks while keeping nested prompts at their own depths."""
    if frames and handlers and handlers[0][0] == "ctl":
        frame_delta = frame_base - handlers[0][2]
        handler_delta = len(fiber.handler_stack) - frames[0].ctl_marker

        def rebase(entries: list[Any]) -> None:
            for idx, entry in enumerate(entries):
                if entry[0] == "ctl":
                    entries[idx] = ("ctl", entry[1], entry[2] + frame_delta)

        rebase(handlers)
        for frame in frames:
            if frame.ctl_marker >= 0:
                frame.ctl_marker += handler_delta
            if frame.saved_handlers is not None:
                rebase(frame.saved_handlers)
    fiber.handler_stack.extend(handlers)


def _unwind_capture(rt: _RilRuntime, frames: list[_Frame], handlers: list[Any]) -> None:
    """Run deferred calls in their original handler scopes before returning to the arm."""
    fiber = rt.fiber
    outer = fiber.handler_stack
    saved = rt.save_unwind()
    fiber.handler_stack = outer.copy()
    try:
        _install_capture(fiber, frames, handlers, 0)
        fiber.unwind_state = _UNWIND_ABORT
        _step_trampoline(rt, frames, (True, _UNIT), False)
    finally:
        fiber.handler_stack = outer
        rt.restore_unwind(saved)


# @ril-end-section
def _step_trampoline(
    rt: _RilRuntime, frames: list[_Frame], pending_send: Any, allow_async: bool
) -> tuple[bool, Any]:
    fiber = rt.fiber
    send_val = pending_send
    while frames:
        top = frames[-1]
        try:
            cmd = top.gen.send(send_val)
        except StopIteration as stop:
            val = stop.value
            frames.pop()
            if top.saved_handlers is not None:
                fiber.handler_stack.extend(top.saved_handlers)
            if top.ctl_marker >= 0 and len(fiber.handler_stack) > top.ctl_marker:
                del fiber.handler_stack[top.ctl_marker :]
            u = fiber.unwind_state != _UNWIND_NONE
            if top.cleanup:
                rt.leave_cleanup()
            if not frames:
                return (True, val)
            send_val = (u, val)
            continue

        op = cmd[0]
        if op == _OP_CALL:
            _, fn, env, args, cleanup = cmd
            if cleanup:
                rt.enter_cleanup()
            gen = fn(rt, env, *args)
            frames.append(_Frame(gen, cleanup=cleanup))
            send_val = None
        elif op == _OP_CALL_FN_HANDLER:
            _, op_id, args, cleanup = cmd
            found = _find_fn_handler(fiber, int(op_id))
            if found is None:
                rt.raise_panic(f"unhandled effect op {op_id}")
                send_val = (True, _UNIT)
                continue
            h_idx, clo = found
            saved = fiber.handler_stack[h_idx:]
            del fiber.handler_stack[h_idx:]
            if cleanup:
                rt.enter_cleanup()
            gen = clo.fn(rt, clo.env, *args)
            frames.append(_Frame(gen, cleanup=cleanup, saved_handlers=saved))
            send_val = None
        # @ril-section: CTL
        elif op == _OP_WITH_CTL:
            _, entries_val, body_clo, cleanup = cmd
            raw = _unwrap_draft(entries_val).items
            arms = []
            for i in range(0, len(raw) - 2, 3):
                kind_raw = raw[i + 1]
                arm_kind = (1 if kind_raw else 0) if type(kind_raw) is bool else int(kind_raw)
                arms.append((int(raw[i]), arm_kind, raw[i + 2]))
            if cleanup:
                rt.enter_cleanup()
            marker = len(fiber.handler_stack)
            base_frame_idx = len(frames)
            fiber.handler_stack.append(("ctl", arms, base_frame_idx))
            gen = body_clo.fn(rt, body_clo.env)
            frames.append(_Frame(gen, cleanup=cleanup, ctl_marker=marker))
            send_val = None
        elif op == _OP_PERFORM_CTL:
            _, op_id, args, packed, cleanup = cmd
            found = _find_ctl_handler(fiber, int(op_id))
            if found is None:
                rt.raise_panic(f"unhandled ctl op {op_id}")
                send_val = (True, _UNIT)
                continue
            h_idx, arm_kind, h_clo, base_frame_idx = found
            packed_args = args[0] if packed else (_UNIT if not args else _RilTup(list(args)))
            if arm_kind in (2, 4, 5, 6):
                saved = fiber.handler_stack[h_idx:]
                del fiber.handler_stack[h_idx:]
                if arm_kind == 4:
                    gen = h_clo.fn(rt, h_clo.env, _UNIT)
                elif arm_kind == 5:
                    gen = h_clo.fn(rt, h_clo.env, args[0], _UNIT)
                elif arm_kind == 6:
                    gen = h_clo.fn(rt, h_clo.env, args[0], args[1], _UNIT)
                else:
                    gen = h_clo.fn(rt, h_clo.env, packed_args, _UNIT)
                frames.append(_Frame(gen, cleanup=cleanup, saved_handlers=saved))
                send_val = None
            else:
                captured_frames = frames[base_frame_idx:]
                del frames[base_frame_idx:]
                captured_handlers = fiber.handler_stack[h_idx:]
                del fiber.handler_stack[h_idx:]
                if arm_kind == 3:
                    _unwind_capture(rt, captured_frames, captured_handlers)
                    gen = h_clo.fn(rt, h_clo.env, packed_args, _UNIT)
                    frames.append(_Frame(gen, cleanup=cleanup))
                else:
                    k = _RilCont(captured_frames, captured_handlers)
                    gen = h_clo.fn(rt, h_clo.env, packed_args, k)
                    frames.append(_Frame(gen, cleanup=cleanup))
                send_val = None
        elif op == _OP_RESUME_CTL:
            _, k, val, cleanup = cmd
            if not isinstance(k, _RilCont) or k.used:
                rt.raise_panic("continuation already consumed")
                send_val = (True, _UNIT)
                continue
            k.used = True
            _install_capture(fiber, k.frames, k.handlers, len(frames))
            frames.extend(k.frames)
            send_val = (False, val)
        elif op == _OP_ABORT_CTL:
            _, k, cleanup = cmd
            if not isinstance(k, _RilCont) or k.used:
                rt.raise_panic("continuation already consumed")
                send_val = (True, _UNIT)
                continue
            k.used = True
            _unwind_capture(rt, k.frames, k.handlers)
            send_val = (False, _UNIT)
        # @ril-end-section
        elif op == _OP_FOREIGN:
            _, invoke_fn, args, cleanup = cmd
            if cleanup:
                rt.enter_cleanup()
            res = invoke_fn(rt, *args)
            # @ril-section: ASYNC
            if _py_inspect.isawaitable(res):
                if not allow_async:
                    if cleanup:
                        rt.leave_cleanup()
                    raise RilAbortError("cannot await async FFI call from synchronous context")
                return (False, (res, cleanup))
            # @ril-end-section
            u = fiber.unwind_state != _UNWIND_NONE
            if cleanup:
                rt.leave_cleanup()
            send_val = (u, res)
        else:
            raise RilAbortError(f"unknown trampoline op {op}")
    return (True, _UNIT)


def _run_sync(
    rt: _RilRuntime,
    fn: Any,
    env: Any,
    args: list[Any],
    finish_entry: bool = False,
) -> Any:
    fiber = _FiberState()
    prev = rt.set_fiber(fiber)
    try:
        frames = [_Frame(fn(rt, env, *args))]
        done, val = _step_trampoline(rt, frames, None, False)
        if not done:
            raise RilAbortError("unexpected async suspension in sync runner")
        if finish_entry:
            return _op_finish(rt, val)
        if fiber.unwind_state == _UNWIND_PANIC:
            raise RilAbortError(f"[RT_PANIC] {fiber.panic_msg or 'panic'}")
        return val
    finally:
        rt.set_fiber(prev)


# @ril-section: ASYNC
async def _unwind_fiber_frames(
    rt: _RilRuntime, fiber: _FiberState, frames: list[_Frame], cleanup: bool
) -> None:
    if rt._conc_hooks is not None:
        rt._conc_hooks.mark_runnable(fiber)
    unwind_frames = list(frames)
    prev = rt.set_fiber(fiber)
    try:
        if cleanup:
            rt.leave_cleanup()
        fiber.unwind_state = _UNWIND_ABORT
        fiber.panic_msg = None
    finally:
        rt.set_fiber(prev)
    u_send: Any = (True, _UNIT)
    while unwind_frames:
        prev = rt.set_fiber(fiber)
        try:
            u_done, u_payload = _step_trampoline(rt, unwind_frames, u_send, True)
        finally:
            rt.set_fiber(prev)
        if u_done:
            break
        u_await, u_clean = u_payload
        try:
            u_val = await u_await
        except BaseException:
            u_val = _UNIT
        prev = rt.set_fiber(fiber)
        try:
            u_u = fiber.unwind_state != _UNWIND_NONE
            if u_clean:
                rt.leave_cleanup()
            u_send = (u_u, u_val)
        finally:
            rt.set_fiber(prev)


async def _resume_async_from_step(
    rt: _RilRuntime,
    fiber: _FiberState,
    frames: list[_Frame],
    awaitable: Any,
    cleanup: bool,
    task_info: dict[str, Any],
    on_settled: Any = None,
) -> Any:
    loop = _running_loop()
    task_info["started_async"] = True
    try:
        first_await: Any = awaitable
        first_cleanup = cleanup
        pending_send: Any = None
        while True:
            if first_await is not None:
                cur_await = first_await
                cur_cleanup = first_cleanup
                first_await = None
            else:
                prev = rt.set_fiber(fiber)
                try:
                    done, payload = _step_trampoline(rt, frames, pending_send, True)
                    if done:
                        if fiber.unwind_state == _UNWIND_PANIC:
                            raise RilAbortError(f"[RT_PANIC] {fiber.panic_msg or 'panic'}")
                        return payload
                finally:
                    rt.set_fiber(prev)
                cur_await, cur_cleanup = payload
                if rt._conc_hooks is not None:
                    rt._conc_hooks.mark_parked_or_done(fiber, loop)
            try:
                val = await cur_await
            except asyncio.CancelledError:
                await _unwind_fiber_frames(rt, fiber, frames, cur_cleanup)
                raise
            if rt._conc_hooks is not None:
                rt._conc_hooks.mark_runnable(fiber)
            prev = rt.set_fiber(fiber)
            try:
                u = fiber.unwind_state != _UNWIND_NONE
                if cur_cleanup:
                    rt.leave_cleanup()
                pending_send = (u, val)
            finally:
                rt.set_fiber(prev)
    finally:
        if on_settled is not None:
            on_settled()
        if rt._conc_hooks is not None:
            rt._conc_hooks.mark_parked_or_done(fiber, loop)


async def _run_async(
    rt: _RilRuntime,
    fn: Any,
    env: Any,
    args: list[Any],
    finish_entry: bool = False,
    initial_handlers: list[Any] | None = None,
    fiber: _FiberState | None = None,
    on_settled: Any = None,
) -> Any:
    if fiber is None:
        fiber = _FiberState()
        if initial_handlers:
            fiber.handler_stack.extend(initial_handlers)
    frames = [_Frame(fn(rt, env, *args))]
    pending_send: Any = None
    loop = _running_loop()
    try:
        while True:
            prev = rt.set_fiber(fiber)
            try:
                done, payload = _step_trampoline(rt, frames, pending_send, True)
                if done:
                    if finish_entry:
                        return _op_finish(rt, payload)
                    if fiber.unwind_state == _UNWIND_PANIC:
                        raise RilAbortError(f"[RT_PANIC] {fiber.panic_msg or 'panic'}")
                    return payload
            finally:
                rt.set_fiber(prev)
            awaitable, cleanup = payload
            if rt._conc_hooks is not None:
                rt._conc_hooks.mark_parked_or_done(fiber, loop)
            try:
                val = await awaitable
            except asyncio.CancelledError:
                await _unwind_fiber_frames(rt, fiber, frames, cleanup)
                raise
            if rt._conc_hooks is not None:
                rt._conc_hooks.mark_runnable(fiber)
            prev = rt.set_fiber(fiber)
            try:
                u = fiber.unwind_state != _UNWIND_NONE
                if cleanup:
                    rt.leave_cleanup()
                pending_send = (u, val)
            finally:
                rt.set_fiber(prev)
    finally:
        if on_settled is not None:
            on_settled()
        if rt._conc_hooks is not None:
            rt._conc_hooks.mark_parked_or_done(fiber, loop)


# @ril-end-section


def _copy_bytes_to_sys_dst(rt: _RilRuntime, dst: Any, raw: bytes) -> int:
    n = len(raw)
    if type(dst) is int and rt._sys_buf_hooks is not None:
        backing = rt._sys_buf_hooks.get_backing(rt, dst)
        if not isinstance(backing, bytearray) or n > len(backing):
            return -1
        backing[:n] = raw
        return n
    target = _unwrap_draft(dst)
    if isinstance(target, _RilSliceView):
        if n > target.length:
            return -1
        if target.kind == "sysbuf" and rt._sys_buf_hooks is not None:
            backing = rt._sys_buf_hooks.get_backing(rt, int(target.target))
            if not isinstance(backing, bytearray):
                return -1
            backing[target.off : target.off + n] = raw
            return n
        for idx, b in enumerate(raw):
            target.set_elem(target.off + idx, b)
        return n
    if isinstance(target, _RilArr):
        if n > len(target.items):
            return -1
        for idx, b in enumerate(raw):
            target.items[idx] = b
        return n
    return -1
