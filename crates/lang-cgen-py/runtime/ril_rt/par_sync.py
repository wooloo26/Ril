"""Blocking Mutex, bounded Channel, and SharedCell synchronization primitives."""

from __future__ import annotations

import threading
from _thread import LockType
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import _UNIT, _clone
from .vm import _host_loop_op, _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _ParSyncState:
    mutexes: dict[int, list[Any]] = field(default_factory=dict)
    channels: dict[int, dict[str, Any]] = field(default_factory=dict)
    shared_cells: dict[int, Any] = field(default_factory=dict)
    shared_cell_lock: LockType = field(default_factory=threading.Lock)
    next_id: int = 1


def _par_sync_state(rt: _RilRuntime) -> _ParSyncState:
    st = rt._ext.get("par_sync")
    if not isinstance(st, _ParSyncState):
        st = _ParSyncState()
        rt._ext["par_sync"] = st
    return st


def _op_mutex_new(rt: _RilRuntime, init_val: Any, _payload_bytes: int) -> int:
    hid = _par_sync_state(rt).next_id
    _par_sync_state(rt).next_id += 1
    _par_sync_state(rt).mutexes[hid] = [init_val, False]
    return hid


def _op_mutex_lock(rt: _RilRuntime, handle: int) -> Any:
    entry = _par_sync_state(rt).mutexes.get(int(handle))
    if entry is None:
        return _UNIT
    if entry[1]:
        return rt.raise_panic("re-entrant Mutex::lock deadlock")
    entry[1] = True
    return entry[0]


def _op_mutex_try_lock(rt: _RilRuntime, handle: int, out_val: list[Any]) -> bool:
    entry = _par_sync_state(rt).mutexes.get(int(handle))
    if entry is None or entry[1]:
        return False
    entry[1] = True
    out_val[0] = entry[0]
    return True


def _op_mutex_unlock(rt: _RilRuntime, handle: int) -> Any:
    entry = _par_sync_state(rt).mutexes.get(int(handle))
    if entry is not None:
        entry[1] = False
    return _UNIT


def _op_mutex_set(rt: _RilRuntime, handle: int, val: Any) -> Any:
    entry = _par_sync_state(rt).mutexes.get(int(handle))
    if entry is None:
        return _UNIT
    if entry[1]:
        return rt.raise_panic("re-entrant Mutex::set deadlock")
    entry[0] = val
    return _UNIT


def _op_mutex_free(rt: _RilRuntime, handle: int) -> Any:
    _par_sync_state(rt).mutexes.pop(int(handle), None)
    return _UNIT


@_host_loop_op
def _op_chan_new(rt: _RilRuntime, cap: int, _elem_bytes: int) -> int:
    c = int(cap)
    if c <= 0:
        return 0
    hid = _par_sync_state(rt).next_id
    _par_sync_state(rt).next_id += 1
    _par_sync_state(rt).channels[hid] = {
        "cap": c,
        "buf": [],
        "tx_closed": False,
        "rx_closed": False,
        "send_waiters": [],
        "recv_waiters": [],
    }
    return hid


@_host_loop_op
def _op_chan_send(rt: _RilRuntime, handle: int, val: Any, mode_flags: int) -> Any:
    ch = _par_sync_state(rt).channels.get(int(handle))
    if ch is None or ch["rx_closed"] or ch["tx_closed"]:
        return 2
    is_try = (int(mode_flags) & 1) != 0
    is_new = (int(mode_flags) & 2) != 0
    hooks = rt._conc_hooks
    if len(ch["buf"]) < ch["cap"]:
        ch["buf"].append((val, is_new))
        if hooks is not None:
            hooks.wake_one_chan_waiter(ch["recv_waiters"])
        return 0
    if is_try:
        return 1
    if hooks is not None:
        return hooks.wait_chan_send(rt, ch, val, is_new)
    rt.raise_panic("Channel::send blocked on full channel in single-threaded Python runtime")
    return 2


@_host_loop_op
def _op_chan_recv(rt: _RilRuntime, handle: int, out_buf: list[Any], mode_flags: int) -> Any:
    ch = _par_sync_state(rt).channels.get(int(handle))
    if ch is None:
        return 2
    is_try = (int(mode_flags) & 1) != 0
    is_recv_new = (int(mode_flags) & 2) != 0
    hooks = rt._conc_hooks
    if ch["buf"]:
        val, was_new = ch["buf"].pop(0)
        if is_recv_new and not was_new:
            val = _clone(rt, val)
        out_buf[0] = val
        if hooks is not None:
            hooks.wake_one_chan_waiter(ch["send_waiters"])
        return 0
    if ch["tx_closed"]:
        return 2
    if is_try:
        return 1
    if hooks is not None:
        return hooks.wait_chan_recv(rt, ch, out_buf, is_recv_new)
    rt.raise_panic("Channel::recv blocked on empty channel in single-threaded Python runtime")
    return 2


@_host_loop_op
def _op_chan_close_tx(rt: _RilRuntime, handle: int) -> Any:
    cid = int(handle)
    ch = _par_sync_state(rt).channels.get(cid)
    if ch is not None:
        ch["tx_closed"] = True
        hooks = rt._conc_hooks
        if hooks is not None:
            hooks.wake_all_chan_waiters(ch["recv_waiters"])
            hooks.wake_all_chan_waiters(ch["send_waiters"])
        if ch["rx_closed"] and not ch["buf"]:
            _par_sync_state(rt).channels.pop(cid, None)
    return _UNIT


@_host_loop_op
def _op_chan_close_rx(rt: _RilRuntime, handle: int) -> Any:
    cid = int(handle)
    ch = _par_sync_state(rt).channels.pop(cid, None)
    if ch is not None:
        ch["rx_closed"] = True
        ch["buf"].clear()
        hooks = rt._conc_hooks
        if hooks is not None:
            hooks.wake_all_chan_waiters(ch["send_waiters"])
            hooks.wake_all_chan_waiters(ch["recv_waiters"])
    return _UNIT


def _op_shared_cell_new(rt: _RilRuntime, init_val: Any) -> int:
    with _par_sync_state(rt).shared_cell_lock:
        cid = _par_sync_state(rt).next_id
        _par_sync_state(rt).next_id += 1
        _par_sync_state(rt).shared_cells[cid] = init_val
        return cid


def _op_shared_cell_load(rt: _RilRuntime, handle: int) -> Any:
    with _par_sync_state(rt).shared_cell_lock:
        return _par_sync_state(rt).shared_cells.get(int(handle), _UNIT)


def _op_shared_cell_store(rt: _RilRuntime, handle: int, val: Any) -> Any:
    with _par_sync_state(rt).shared_cell_lock:
        _par_sync_state(rt).shared_cells[int(handle)] = val
    return _UNIT


def _op_shared_cell_cas(rt: _RilRuntime, handle: int, expected: Any, next_val: Any) -> bool:
    with _par_sync_state(rt).shared_cell_lock:
        cid = int(handle)
        cur = _par_sync_state(rt).shared_cells.get(cid)
        if cur is expected or cur == expected:
            _par_sync_state(rt).shared_cells[cid] = next_val
            return True
        return False


_register_ops(
    mutex_new=_op_mutex_new,
    mutex_lock=_op_mutex_lock,
    mutex_try_lock=_op_mutex_try_lock,
    mutex_unlock=_op_mutex_unlock,
    mutex_set=_op_mutex_set,
    mutex_free=_op_mutex_free,
    chan_new=_op_chan_new,
    chan_send=_op_chan_send,
    chan_recv=_op_chan_recv,
    chan_close_tx=_op_chan_close_tx,
    chan_close_rx=_op_chan_close_rx,
    shared_cell_new=_op_shared_cell_new,
    shared_cell_load=_op_shared_cell_load,
    shared_cell_store=_op_shared_cell_store,
    shared_cell_cas=_op_shared_cell_cas,
)
