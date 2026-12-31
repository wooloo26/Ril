from __future__ import annotations

import asyncio
from collections.abc import Generator
from typing import Any

import pytest

from ril_rt import RilAbortError, _RilRuntime, _run_async, _run_sync
from ril_rt.values import (
    _OP_ABORT_CTL,
    _OP_CALL_FN_HANDLER,
    _OP_FOREIGN,
    _OP_PERFORM_CTL,
    _OP_RESUME_CTL,
    _OP_WITH_CTL,
    _UNIT,
    _UNWIND_NONE,
    _mk_arr,
    _mk_clo,
    _mk_str,
)
from ril_rt.vm import _op_handler_pop, _op_handler_push_fn, _op_panic, _op_panic_take


def test_fn_effect_handler_and_panic_recover() -> None:
    rt = _RilRuntime([], [])
    seen: list[int] = []

    def handler_fn(_rt: _RilRuntime, _env: Any, x: int) -> Generator[Any, Any, Any]:
        yield from ()
        seen.append(x)
        return x * 10

    def main_fn(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        _op_handler_push_fn(r, 7, _mk_clo(handler_fn, 1, _UNIT))
        res = yield (_OP_CALL_FN_HANDLER, 7, [4], False)
        _op_handler_pop(r)
        return res[1]

    assert _run_sync(rt, main_fn, _UNIT, []) == 40
    assert seen == [4]

    _op_panic(rt, _mk_str("recoverable"))
    taken = _op_panic_take(rt)
    assert taken.v == "recoverable"
    assert rt.fiber.unwind_state == _UNWIND_NONE


def test_one_shot_ctl_resume_and_unwind() -> None:
    rt = _RilRuntime([], [])
    events: list[str] = []

    def ctl_handler(_rt: _RilRuntime, _env: Any, v: int, k: Any) -> Generator[Any, Any, Any]:
        events.append(f"handle:{v}")
        if v == 1:
            res = yield (_OP_RESUME_CTL, k, v * 100, False)
            return res[1]
        _ = yield (_OP_ABORT_CTL, k, False)
        return 777

    def body_fn(_rt: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        a = yield (_OP_PERFORM_CTL, 42, [1], True, False)
        b = yield (_OP_PERFORM_CTL, 42, [2], True, False)
        if b[0]:
            events.append("defer_cleanup")
            return _UNIT
        return a[1] + b[1]

    def root_fn(_rt: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        res = yield (
            _OP_WITH_CTL,
            _mk_arr([42, 1, _mk_clo(ctl_handler, 2, _UNIT)]),
            _mk_clo(body_fn, 0, _UNIT),
            False,
        )
        return res[1]

    out = _run_sync(rt, root_fn, _UNIT, [])
    assert out == 777
    assert events == ["handle:1", "handle:2", "defer_cleanup"]


def test_async_fiber_isolation() -> None:
    rt = _RilRuntime([], [])

    async def run() -> None:
        fut_a: asyncio.Future[int] = asyncio.get_running_loop().create_future()
        fut_b: asyncio.Future[int] = asyncio.get_running_loop().create_future()

        def await_fut(_rt: _RilRuntime, fut: asyncio.Future[int]) -> Any:
            async def _wait() -> int:
                return await fut

            return _wait()

        def fib_a(_rt: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
            res = yield (_OP_FOREIGN, await_fut, [fut_a], False)
            return int(res[1]) + 10

        def fib_b(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
            res = yield (_OP_FOREIGN, await_fut, [fut_b], False)
            if res[1] == 0:
                r.raise_panic("fib_b_boom")
                return _UNIT
            return int(res[1])

        task_a = asyncio.create_task(_run_async(rt, fib_a, _UNIT, []))
        task_b = asyncio.create_task(_run_async(rt, fib_b, _UNIT, []))
        await asyncio.sleep(0)

        # Sync execution interleaved while async fibers are suspended
        def sync_fn(_rt: _RilRuntime, _env: Any, x: int) -> Generator[Any, Any, Any]:
            yield from ()
            return x * 3

        assert _run_sync(rt, sync_fn, _UNIT, [7]) == 21

        # Panic in fib_b does not corrupt fib_a
        fut_b.set_result(0)
        with pytest.raises(RilAbortError, match="fib_b_boom"):
            await task_b

        fut_a.set_result(5)
        assert await task_a == 15

    asyncio.run(run())


@pytest.mark.parametrize("arm_kind", [1, 3])
def test_ctl_unwind_installs_captured_handlers_only_for_cleanup(arm_kind: int) -> None:
    rt = _RilRuntime([], [])
    seen: list[str] = []

    def record(_r: _RilRuntime, name: str) -> Generator[Any, Any, Any]:
        yield from ()
        seen.append(name)
        return _UNIT

    def abort(_r: _RilRuntime, _env: Any, _arg: Any, k: Any) -> Generator[Any, Any, Any]:
        if arm_kind == 1:
            yield (_OP_ABORT_CTL, k, False)
        yield (_OP_CALL_FN_HANDLER, 7, [], False)
        return 88

    def body(_r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        unwinding, _ = yield (_OP_PERFORM_CTL, 42, [], False, False)
        assert unwinding
        yield (_OP_CALL_FN_HANDLER, 7, [], True)
        return _UNIT

    def main(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        _op_handler_push_fn(r, 7, _mk_clo(record, 0, "outer"))
        result = yield (
            _OP_WITH_CTL,
            _mk_arr([42, arm_kind, _mk_clo(abort, 2, _UNIT), 7, 0, _mk_clo(record, 0, "inner")]),
            _mk_clo(body, 0, _UNIT),
            False,
        )
        _op_handler_pop(r)
        assert not r.fiber.handler_stack
        return result[1]

    assert _run_sync(rt, main, _UNIT, []) == 88
    assert seen == ["inner", "outer"]


def test_nested_prompt_keeps_its_frame_and_handler_depth_after_resume() -> None:
    rt = _RilRuntime([], [])
    events: list[str] = []

    def record(_r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        yield from ()
        events.append("arm")
        return _UNIT

    def resume(r: _RilRuntime, _env: Any, _arg: Any, k: Any) -> Generator[Any, Any, Any]:
        _op_handler_push_fn(r, 7, _mk_clo(record, 0, _UNIT))
        result = yield (_OP_RESUME_CTL, k, 41, False)
        yield (_OP_CALL_FN_HANDLER, 7, [], False)
        _op_handler_pop(r)
        return result[1]

    def stop(_r: _RilRuntime, _env: Any, arg: Any, k: Any) -> Generator[Any, Any, Any]:
        yield (_OP_ABORT_CTL, k, False)
        return arg + 1

    def inner(_r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        _, value = yield (_OP_PERFORM_CTL, 1, [], False, False)
        unwinding, _ = yield (_OP_PERFORM_CTL, 2, [value], True, False)
        assert unwinding
        events.append("inner")
        return _UNIT

    def outer(_r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        unwinding, result = yield (
            _OP_WITH_CTL,
            _mk_arr([2, 1, _mk_clo(stop, 2, _UNIT)]),
            _mk_clo(inner, 0, _UNIT),
            False,
        )
        assert not unwinding
        events.append("outer")
        return result

    def main(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
        _, result = yield (
            _OP_WITH_CTL,
            _mk_arr([1, 1, _mk_clo(resume, 2, _UNIT)]),
            _mk_clo(outer, 0, _UNIT),
            False,
        )
        assert not r.fiber.handler_stack
        return result

    assert _run_sync(rt, main, _UNIT, []) == 42
    assert events == ["inner", "outer", "arm"]
