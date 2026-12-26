from __future__ import annotations

import threading
from typing import Any

from ril_rt import _RilRuntime
from ril_rt.atomics import (
    _op_atomic_alloc,
    _op_atomic_cas,
    _op_atomic_fetch_add,
    _op_atomic_fetch_sub,
    _op_atomic_free,
    _op_atomic_load,
    _op_atomic_store,
    _op_atomic_swap,
)
from ril_rt.par_sync import (
    _op_chan_close_rx,
    _op_chan_close_tx,
    _op_chan_new,
    _op_chan_recv,
    _op_chan_send,
    _op_mutex_free,
    _op_mutex_lock,
    _op_mutex_new,
    _op_mutex_set,
    _op_mutex_try_lock,
    _op_mutex_unlock,
    _op_shared_cell_cas,
    _op_shared_cell_load,
    _op_shared_cell_new,
    _op_shared_cell_store,
)
from ril_rt.values import _mk_arr


def test_width_specialized_atomics() -> None:
    rt = _RilRuntime([], [])

    h8 = _op_atomic_alloc(rt, 250, 8)
    assert _op_atomic_fetch_add(rt, h8, 10, 4, 8) == 250
    assert _op_atomic_load(rt, h8, 4, 8) == 4  # 8-bit wrap
    prev = [0]
    assert _op_atomic_cas(rt, h8, 4, 99, 0x0404, prev, 8)
    assert prev[0] == 4
    assert not _op_atomic_cas(rt, h8, 4, 1, 0x0404, prev, 8)
    assert prev[0] == 99
    _op_atomic_free(rt, h8)

    h32 = _op_atomic_alloc(rt, 100, 32)
    assert _op_atomic_swap(rt, h32, 300, 4, 32) == 100
    assert _op_atomic_fetch_sub(rt, h32, 50, 4, 32) == 300
    assert _op_atomic_load(rt, h32, 4, 32) == 250
    _op_atomic_store(rt, h32, 0x1_0000_0005, 4, 32)
    assert _op_atomic_load(rt, h32, 4, 32) == 5
    _op_atomic_free(rt, h32)


def test_mutex_channel_and_shared_cell() -> None:
    rt = _RilRuntime([], [])

    mu = _op_mutex_new(rt, 10, 0)
    assert _op_mutex_lock(rt, mu) == 10
    _op_mutex_unlock(rt, mu)
    _op_mutex_set(rt, mu, 42)
    out = [0]
    assert _op_mutex_try_lock(rt, mu, out)
    assert out[0] == 42
    _op_mutex_unlock(rt, mu)
    _op_mutex_free(rt, mu)

    ch = _op_chan_new(rt, 2, 0)
    assert _op_chan_send(rt, ch, _mk_arr([1, 2]), 1) == 0
    assert _op_chan_send(rt, ch, 99, 1) == 0
    assert _op_chan_send(rt, ch, 100, 1) == 1  # full (try_send)

    received: list[int] = []

    def consumer() -> None:
        buf: list[Any] = [None]
        assert _op_chan_recv(rt, ch, buf, 0) == 0
        arr = buf[0]
        assert arr is not None
        received.append(len(arr.items))
        assert _op_chan_recv(rt, ch, buf, 0) == 0
        received.append(int(buf[0]))

    t = threading.Thread(target=consumer)
    t.start()
    t.join(timeout=5.0)
    assert received == [2, 99]

    _op_chan_close_tx(rt, ch)
    _op_chan_close_rx(rt, ch)

    cell = _op_shared_cell_new(rt, 1)
    assert _op_shared_cell_load(rt, cell) == 1
    _op_shared_cell_store(rt, cell, 2)
    assert _op_shared_cell_cas(rt, cell, 2, 3)
    assert not _op_shared_cell_cas(rt, cell, 2, 4)
    assert _op_shared_cell_load(rt, cell) == 3
