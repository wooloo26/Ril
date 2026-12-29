"""Host wall/monotonic clock and sleep operations."""

from __future__ import annotations

# @ril-section: ASYNC
import asyncio

# @ril-end-section
import time
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import _UNIT
from .vm import _register_ops, _register_rt_init, _running_loop

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _TimeState:
    t0_ns: int = field(default_factory=time.monotonic_ns)


def _time_state(rt: _RilRuntime) -> _TimeState:
    st = rt._ext.get("time")
    if not isinstance(st, _TimeState):
        st = _TimeState()
        rt._ext["time"] = st
    return st


def _time_init(rt: _RilRuntime) -> None:
    _time_state(rt)


_register_rt_init(_time_init)


_U62_MAX = 4611686018427387903


def _op_time_now_ms(rt: _RilRuntime) -> int:
    return (time.monotonic_ns() - _time_state(rt).t0_ns) // 1_000_000


def _op_time_now_ns(rt: _RilRuntime) -> int:
    return time.monotonic_ns() - _time_state(rt).t0_ns


def _op_time_unix_ms(rt: _RilRuntime) -> int:
    return min(max(0, time.time_ns() // 1_000_000), _U62_MAX)


def _op_time_unix_ns(rt: _RilRuntime) -> int:
    return min(max(0, time.time_ns()), _U62_MAX)


def _op_time_sleep_ms(rt: _RilRuntime, ms: int) -> Any:
    if ms <= 0:
        return _UNIT
    # @ril-section: ASYNC
    if _running_loop() is not None:

        async def _sleep_coro() -> Any:
            await asyncio.sleep(ms / 1000.0)
            return _UNIT

        return _sleep_coro()
    # @ril-end-section
    time.sleep(ms / 1000.0)
    return _UNIT


_register_ops(
    time_now_ms=_op_time_now_ms,
    time_now_ns=_op_time_now_ns,
    time_unix_ms=_op_time_unix_ms,
    time_unix_ns=_op_time_unix_ns,
    time_sleep_ms=_op_time_sleep_ms,
)
