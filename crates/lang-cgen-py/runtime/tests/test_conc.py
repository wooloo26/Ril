from __future__ import annotations

import asyncio
from collections.abc import Generator
from typing import Any

from ril_rt import _RilRuntime, _run_async
from ril_rt.conc import (
    _op_conc_blocking,
    _op_conc_clock_ms,
    _op_conc_join,
    _op_conc_notify_close,
    _op_conc_notify_epoch,
    _op_conc_notify_new,
    _op_conc_notify_notify_all,
    _op_conc_notify_wait_since,
    _op_conc_race,
    _op_conc_scope_enter,
    _op_conc_scope_exit,
    _op_conc_sim_enter,
    _op_conc_sim_exit,
    _op_conc_sleep_ms,
    _op_conc_spawn,
)
from ril_rt.par_sync import (
    _op_chan_close_rx,
    _op_chan_close_tx,
    _op_chan_new,
    _op_chan_recv,
    _op_chan_send,
)
from ril_rt.values import _OP_FOREIGN, _UNIT, _mk_clo


def test_conc_sim_scope_race_chan_watch_and_blocking() -> None:
    rt = _RilRuntime([], [])

    async def run() -> None:
        # 1. Deterministic simulation clock + structured scope spawn/join + race
        def sim_main(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
            prev = _op_conc_sim_enter(r, 42, 1000)
            sid = _op_conc_scope_enter(r)

            def slow_task(_rt: _RilRuntime, _e: Any) -> Generator[Any, Any, Any]:
                _ = yield (_OP_FOREIGN, _op_conc_sleep_ms, [50], False)
                return _op_conc_clock_ms(_rt)

            def fast_task(_rt: _RilRuntime, _e: Any) -> Generator[Any, Any, Any]:
                _ = yield (_OP_FOREIGN, _op_conc_sleep_ms, [10], False)
                return 77

            tid = _op_conc_spawn(r, sid, _mk_clo(slow_task, 0, _UNIT))
            t_res = yield (_OP_FOREIGN, _op_conc_join, [tid], False)
            assert t_res[1] == 1050

            slot: list[Any] = [None]
            winner = yield (
                _OP_FOREIGN,
                _op_conc_race,
                [_mk_clo(slow_task, 0, _UNIT), _mk_clo(fast_task, 0, _UNIT), slot],
                False,
            )
            assert winner[1] == 1
            assert slot[0] == 77

            _ = yield (_OP_FOREIGN, _op_conc_scope_exit, [sid], False)
            _op_conc_sim_exit(r, prev)
            return _op_conc_clock_ms(r) >= 0

        assert await _run_async(rt, sim_main, _UNIT, []) is True

        # 2. Adaptive unified Sync::Channel + Task::Notify + conc_blocking
        def async_main(r: _RilRuntime, _env: Any) -> Generator[Any, Any, Any]:
            ch = _op_chan_new(r, 1, 0)
            sid = _op_conc_scope_enter(r)

            def producer(_rt: _RilRuntime, _e: Any) -> Generator[Any, Any, Any]:
                s1 = yield (_OP_FOREIGN, _op_chan_send, [ch, 11, 0], False)
                s2 = yield (_OP_FOREIGN, _op_chan_send, [ch, 22, 0], False)
                _op_chan_close_tx(_rt, ch)
                return (s1[1], s2[1])

            tid = _op_conc_spawn(r, sid, _mk_clo(producer, 0, _UNIT))
            out_buf: list[Any] = [None]
            r1 = yield (_OP_FOREIGN, _op_chan_recv, [ch, out_buf, 0], False)
            v1 = out_buf[0]
            r2 = yield (_OP_FOREIGN, _op_chan_recv, [ch, out_buf, 0], False)
            v2 = out_buf[0]
            _ = yield (_OP_FOREIGN, _op_conc_join, [tid], False)
            _op_chan_close_rx(r, ch)
            assert (r1[1], v1, r2[1], v2) == (0, 11, 0, 22)

            # Epoch-based Task::Notify
            n = _op_conc_notify_new(r)
            assert _op_conc_notify_epoch(r, n) == 0
            _op_conc_notify_notify_all(r, n)
            _op_conc_notify_notify_all(r, n)
            ep1 = yield (_OP_FOREIGN, _op_conc_notify_wait_since, [n, 0], False)
            assert ep1[1] == 2
            _op_conc_notify_close(r, n)
            assert _op_conc_notify_epoch(r, n) == -1

            # Blocking offload
            def cpu_work(_rt: _RilRuntime, _e: Any) -> Generator[Any, Any, Any]:
                yield from ()
                return 6 * 7

            blk = yield (_OP_FOREIGN, _op_conc_blocking, [_mk_clo(cpu_work, 0, _UNIT)], False)
            _ = yield (_OP_FOREIGN, _op_conc_scope_exit, [sid], False)
            return blk[1]

        assert await _run_async(rt, async_main, _UNIT, []) == 42

    asyncio.run(run())
