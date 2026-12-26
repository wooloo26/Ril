"""Width-specialized 8/32/64-bit atomic integer slots."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import _UNIT
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _AtomicsState:
    slots: dict[int, int] = field(default_factory=dict)
    next_id: int = 1


def _atomics_state(rt: _RilRuntime) -> _AtomicsState:
    st = rt._ext.get("atomics")
    if not isinstance(st, _AtomicsState):
        st = _AtomicsState()
        rt._ext["atomics"] = st
    return st


def _op_atomic_init_stack(rt: _RilRuntime, slot: Any, raw_init: int, bits: int = 64) -> int:
    hid = _atomics_state(rt).next_id
    _atomics_state(rt).next_id += 1
    _atomics_state(rt).slots[hid] = int(raw_init) & ((1 << bits) - 1)
    return hid


def _op_atomic_alloc(rt: _RilRuntime, raw_init: int, bits: int = 64) -> int:
    hid = _atomics_state(rt).next_id
    _atomics_state(rt).next_id += 1
    _atomics_state(rt).slots[hid] = int(raw_init) & ((1 << bits) - 1)
    return hid


def _op_atomic_free(rt: _RilRuntime, handle: int) -> Any:
    _atomics_state(rt).slots.pop(int(handle), None)
    return _UNIT


def _op_atomic_load(rt: _RilRuntime, handle: int, _ord: int, bits: int = 64) -> int:
    return _atomics_state(rt).slots.get(int(handle), 0) & ((1 << bits) - 1)


def _op_atomic_store(rt: _RilRuntime, handle: int, val: int, _ord: int, bits: int = 64) -> Any:
    _atomics_state(rt).slots[int(handle)] = int(val) & ((1 << bits) - 1)
    return _UNIT


def _op_atomic_swap(rt: _RilRuntime, handle: int, val: int, _ord: int, bits: int = 64) -> int:
    mask = (1 << bits) - 1
    h = int(handle)
    prev = _atomics_state(rt).slots.get(h, 0) & mask
    _atomics_state(rt).slots[h] = int(val) & mask
    return prev


def _op_atomic_fetch_add(
    rt: _RilRuntime, handle: int, delta: int, _ord: int, bits: int = 64
) -> int:
    mask = (1 << bits) - 1
    h = int(handle)
    prev = _atomics_state(rt).slots.get(h, 0) & mask
    _atomics_state(rt).slots[h] = (prev + int(delta)) & mask
    return prev


def _op_atomic_fetch_sub(
    rt: _RilRuntime, handle: int, delta: int, _ord: int, bits: int = 64
) -> int:
    mask = (1 << bits) - 1
    h = int(handle)
    prev = _atomics_state(rt).slots.get(h, 0) & mask
    _atomics_state(rt).slots[h] = (prev - int(delta)) & mask
    return prev


def _op_atomic_cas(
    rt: _RilRuntime,
    handle: int,
    expected: int,
    desired: int,
    _ord: int,
    out_prev: list[Any],
    bits: int = 64,
) -> bool:
    mask = (1 << bits) - 1
    h = int(handle)
    cur = _atomics_state(rt).slots.get(h, 0) & mask
    out_prev[0] = cur
    if cur == (int(expected) & mask):
        _atomics_state(rt).slots[h] = int(desired) & mask
        return True
    return False


_register_ops(
    atomic_init_stack=_op_atomic_init_stack,
    atomic_alloc=_op_atomic_alloc,
    atomic_free=_op_atomic_free,
    atomic_load=_op_atomic_load,
    atomic_store=_op_atomic_store,
    atomic_swap=_op_atomic_swap,
    atomic_fetch_add=_op_atomic_fetch_add,
    atomic_fetch_sub=_op_atomic_fetch_sub,
    atomic_cas=_op_atomic_cas,
)
