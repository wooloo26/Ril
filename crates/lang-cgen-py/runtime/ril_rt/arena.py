"""Lexical chunked and fixed bump arena tracking."""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import (
    _UNIT,
    _UNWIND_NONE,
    _UNWIND_OOM,
    _mk_arr,
    _RilArr,
    _RilRec,
    _RilSliceView,
    _RilSum,
    _RilTup,
    _unwrap_draft,
)
from .vm import _register_ops, _register_rt_init

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _ArenaState:
    arenas: dict[int, _PyArena] = field(default_factory=dict)
    frames: dict[int, tuple[_PyArena | None, _PyArena, int, bool]] = field(default_factory=dict)
    next_id: int = 1
    active: _PyArena | None = None


def _arena_state(rt: _RilRuntime) -> _ArenaState:
    st = rt._ext.get("arena")
    if not isinstance(st, _ArenaState):
        st = _ArenaState()
        rt._ext["arena"] = st
    return st


def _arena_init(rt: _RilRuntime) -> None:
    def _charge(owner: Any, nbytes: int) -> bool:
        return _charge_arena(rt, owner if isinstance(owner, _PyArena) else None, nbytes)

    rt._charge_arena = _charge


_register_rt_init(_arena_init)


class _PyArena:
    __slots__ = ("cap", "fixed", "id", "used")

    def __init__(self, aid: int, cap: int, fixed: bool) -> None:
        self.id = aid
        self.cap = cap
        self.used = 0
        self.fixed = fixed


def _packed_elem_size(kind: int) -> int:
    if kind in (3, 4):
        return 1
    if kind in (5, 6):
        return 2
    if kind in (7, 8, 9):
        return 4
    return 8


def _charge_arena(rt: _RilRuntime, arena: _PyArena | None, nbytes: int) -> bool:
    if arena is None:
        return True
    aligned = (nbytes + 7) & ~7
    nxt = arena.used + aligned
    if arena.fixed and nxt > arena.cap:
        rt.fiber.unwind_state = _UNWIND_OOM
        return False
    arena.used = nxt
    if not arena.fixed and arena.used > arena.cap:
        arena.cap = max(arena.cap * 2, arena.used)
    return True


def _op_sys_arena_new(rt: _RilRuntime, cap: int) -> int:
    n = int(cap)
    if n <= 0:
        return 0
    aid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    _arena_state(rt).arenas[aid] = _PyArena(aid, max(64, n), False)
    return aid


def _op_sys_arena_used(rt: _RilRuntime, handle: int) -> int:
    a = _arena_state(rt).arenas.get(int(handle))
    return a.used if a is not None else 0


def _op_sys_arena_cap(rt: _RilRuntime, handle: int) -> int:
    a = _arena_state(rt).arenas.get(int(handle))
    return a.cap if a is not None else 0


def _op_sys_arena_free(rt: _RilRuntime, handle: int) -> Any:
    _arena_state(rt).arenas.pop(int(handle), None)
    return _UNIT


def _op_arena_scope_enter(rt: _RilRuntime, handle: int) -> int:
    arena = _arena_state(rt).arenas.get(int(handle))
    if arena is None:
        rt.fiber.unwind_state = _UNWIND_OOM
        return 0
    fid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    _arena_state(rt).frames[fid] = (_arena_state(rt).active, arena, arena.used, False)
    _arena_state(rt).active = arena
    return fid


def _op_arena_fixed_enter(rt: _RilRuntime, backing: Any) -> int:
    b = _unwrap_draft(backing)
    if isinstance(b, _RilArr):
        cap = len(b.items)
    elif isinstance(b, _RilSliceView):
        cap = b.length
    else:
        cap = 0
    aid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    arena = _PyArena(aid, cap, True)
    _arena_state(rt).arenas[aid] = arena
    fid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    _arena_state(rt).frames[fid] = (_arena_state(rt).active, arena, 0, True)
    _arena_state(rt).active = arena
    return fid


def _op_arena_scoped_enter(rt: _RilRuntime, cap: int) -> int:
    n = int(cap)
    if n <= 0:
        rt.fiber.unwind_state = _UNWIND_OOM
        return 0
    aid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    arena = _PyArena(aid, max(64, n), False)
    _arena_state(rt).arenas[aid] = arena
    fid = _arena_state(rt).next_id
    _arena_state(rt).next_id += 1
    _arena_state(rt).frames[fid] = (_arena_state(rt).active, arena, 0, True)
    _arena_state(rt).active = arena
    return fid


def _op_arena_scope_abort(rt: _RilRuntime, token: int) -> Any:
    frame = _arena_state(rt).frames.pop(int(token), None)
    if frame is not None:
        prev, arena, saved_used, free_on_abort = frame
        _arena_state(rt).active = prev
        arena.used = saved_used
        if free_on_abort:
            _arena_state(rt).arenas.pop(arena.id, None)
    return _UNIT


def _op_arena_scope_exit(rt: _RilRuntime, token: int, ret_val: Any) -> Any:
    _op_arena_scope_abort(rt, token)
    return ret_val


def _op_arena_current(rt: _RilRuntime) -> int:
    active = _arena_state(rt).active
    return active.id if active is not None else 0


def _op_arena_in_region_enter(rt: _RilRuntime, token: int) -> int:
    st = _arena_state(rt)
    prev = st.active.id if st.active is not None else 0
    tid = int(token)
    st.active = None if tid == 0 else st.arenas.get(tid)
    return prev


def _op_arena_in_region_exit(rt: _RilRuntime, saved_prev: int) -> Any:
    pid = int(saved_prev)
    _arena_state(rt).active = None if pid == 0 else _arena_state(rt).arenas.get(pid)
    return _UNIT


def _op_arena_take_oom(rt: _RilRuntime) -> bool:
    if rt.fiber.unwind_state == _UNWIND_OOM:
        rt.fiber.unwind_state = _UNWIND_NONE
        return True
    return False


def _op_arena_array_new(rt: _RilRuntime, cap: int, elem_size: int) -> Any:
    n = max(0, int(cap))
    if not _charge_arena(rt, _arena_state(rt).active, 40 + n * elem_size):
        return _UNIT
    arr = _mk_arr([])
    if _arena_state(rt).active is not None:
        arr._arena_owner = (_arena_state(rt).active, elem_size)
    return arr


def _op_arena_raw_array_new(rt: _RilRuntime, elem_kind: int, cap: int) -> Any:
    return _op_arena_array_new(rt, cap, _packed_elem_size(int(elem_kind)))


def _op_arena_record_new(rt: _RilRuntime, shape_id: int, length: int) -> Any:
    n = max(0, int(length))
    if not _charge_arena(rt, _arena_state(rt).active, 24 + n * 8):
        return _UNIT
    return _RilRec(int(shape_id), [_UNIT] * n)


def _op_arena_tuple_new(rt: _RilRuntime, length: int) -> Any:
    n = max(0, int(length))
    if not _charge_arena(rt, _arena_state(rt).active, 24 + n * 8):
        return _UNIT
    return _RilTup([_UNIT] * n)


def _op_arena_tag_new(rt: _RilRuntime, tag_id: int, length: int) -> Any:
    n = max(0, int(length))
    if n > 0 and not _charge_arena(rt, _arena_state(rt).active, 24 + n * 8):
        return _UNIT
    return _RilSum(int(tag_id), [_UNIT] * n)


_register_ops(
    sys_arena_new=_op_sys_arena_new,
    sys_arena_used=_op_sys_arena_used,
    sys_arena_cap=_op_sys_arena_cap,
    sys_arena_free=_op_sys_arena_free,
    arena_scope_enter=_op_arena_scope_enter,
    arena_fixed_enter=_op_arena_fixed_enter,
    arena_scoped_enter=_op_arena_scoped_enter,
    arena_scope_abort=_op_arena_scope_abort,
    arena_scope_exit=_op_arena_scope_exit,
    arena_current=_op_arena_current,
    arena_in_region_enter=_op_arena_in_region_enter,
    arena_in_region_exit=_op_arena_in_region_exit,
    arena_take_oom=_op_arena_take_oom,
    arena_array_new=_op_arena_array_new,
    arena_raw_array_new=_op_arena_raw_array_new,
    arena_record_new=_op_arena_record_new,
    arena_tuple_new=_op_arena_tuple_new,
    arena_tag_new=_op_arena_tag_new,
)
