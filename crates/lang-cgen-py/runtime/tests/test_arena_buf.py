from __future__ import annotations

from ril_rt import _RilRuntime
from ril_rt.arena import (
    _op_arena_array_new,
    _op_arena_current,
    _op_arena_fixed_enter,
    _op_arena_in_region_enter,
    _op_arena_in_region_exit,
    _op_arena_record_new,
    _op_arena_scope_abort,
    _op_arena_scope_enter,
    _op_arena_scope_exit,
    _op_arena_scoped_enter,
    _op_arena_take_oom,
    _op_sys_arena_free,
    _op_sys_arena_new,
    _op_sys_arena_used,
)
from ril_rt.collections import _op_array_push
from ril_rt.sys_buf import (
    _op_sys_buf_alloc,
    _op_sys_buf_alloc_f64,
    _op_sys_buf_copy_from,
    _op_sys_buf_copy_within,
    _op_sys_buf_equal,
    _op_sys_buf_free,
    _op_sys_buf_get,
    _op_sys_buf_get_f64,
    _op_sys_buf_get_word,
    _op_sys_buf_len,
    _op_sys_buf_resize,
    _op_sys_buf_set,
    _op_sys_buf_set_f64,
    _op_sys_buf_set_word,
)
from ril_rt.values import _UNWIND_OOM, _mk_arr, _mk_rec


def test_arena_fixed_oom_and_in_region_owner_charging() -> None:
    rt = _RilRuntime([], [])

    # Fixed arena OOM when exceeding byte budget
    backing = _mk_arr([0] * 64)
    ftok = _op_arena_fixed_enter(rt, backing)
    _op_arena_record_new(rt, 0, 2)
    assert rt.fiber.unwind_state == 0
    _op_arena_record_new(rt, 0, 20)
    assert rt.fiber.unwind_state == _UNWIND_OOM
    assert _op_arena_take_oom(rt)
    _op_arena_scope_abort(rt, ftok)

    # Scoped arena + in_region: pushing to an outer-owned array charges the outer arena owner
    outer = _op_sys_arena_new(rt, 256)
    t_outer = _op_arena_scope_enter(rt, outer)
    outer_tok = _op_arena_current(rt)
    outer_arr = _op_arena_array_new(rt, 0, 8)
    used_before = _op_sys_arena_used(rt, outer)

    t_inner = _op_arena_scoped_enter(rt, 256)
    saved = _op_arena_in_region_enter(rt, 0)  # switch active arena to GC (None)
    _op_array_push(rt, outer_arr, 123)
    assert _op_sys_arena_used(rt, outer) == used_before + 8
    _op_arena_in_region_exit(rt, saved)

    assert _op_arena_scope_exit(rt, t_inner, outer_tok) == outer_tok
    _op_arena_scope_abort(rt, t_outer)
    _op_sys_arena_free(rt, outer)


def test_sys_buf_scalar_f64_and_record_ops() -> None:
    rt = _RilRuntime([], [])

    b1 = _op_sys_buf_alloc(rt, 4, 7, 1, 0)
    b2 = _op_sys_buf_alloc(rt, 4, 7, 1, 0)
    assert _op_sys_buf_len(rt, b1) == 4
    assert _op_sys_buf_equal(rt, b1, b2)

    _op_sys_buf_set(rt, b1, 1, 42)
    assert _op_sys_buf_get(rt, b1, 1) == 42
    assert not _op_sys_buf_equal(rt, b1, b2)

    _op_sys_buf_copy_from(rt, b2, 0, b1, 0, 4)
    assert _op_sys_buf_equal(rt, b1, b2)
    _op_sys_buf_copy_within(rt, b1, 1, 2, 2)
    assert _op_sys_buf_get(rt, b1, 2) == 42

    assert _op_sys_buf_resize(rt, b1, 6, 99)
    assert _op_sys_buf_len(rt, b1) == 6
    assert _op_sys_buf_get(rt, b1, 5) == 99
    _op_sys_buf_free(rt, b1)
    _op_sys_buf_free(rt, b2)

    # f64 buffer
    fb = _op_sys_buf_alloc_f64(rt, 2, 1.5)
    _op_sys_buf_set_f64(rt, fb, 1, -2.5)
    assert _op_sys_buf_get_f64(rt, fb, 0) == 1.5
    assert _op_sys_buf_get_f64(rt, fb, 1) == -2.5
    _op_sys_buf_free(rt, fb)

    # Flat record buffer
    rb = _op_sys_buf_alloc(rt, 2, _mk_rec(0, [10, 20]), 16, 3)
    assert _op_sys_buf_get_word(rt, rb, 1, 0) == 10
    _op_sys_buf_set_word(rt, rb, 0, 1, 77)
    assert _op_sys_buf_get_word(rt, rb, 0, 1) == 77
    _op_sys_buf_free(rt, rb)
