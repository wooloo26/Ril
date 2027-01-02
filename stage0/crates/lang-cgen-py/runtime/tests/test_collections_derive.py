from __future__ import annotations

import math

from ril_rt import _RilRuntime
from ril_rt.collections import (
    _op_array_pop,
    _op_array_push,
    _op_array_reverse,
    _op_array_sort,
    _op_array_split_commit,
    _op_array_split_view,
    _op_array_swap,
    _op_len,
    _op_load,
    _op_map_contains,
    _op_map_entries,
    _op_map_keys,
    _op_map_pop_entry,
    _op_map_remove,
    _op_map_replace,
    _op_record_get,
    _op_record_set,
    _op_safe_load,
    _op_slice,
    _op_store,
)
from ril_rt.derive import _draft_abort, _draft_begin, _draft_commit, _draft_read
from ril_rt.values import _NONE, _mk_arr, _mk_map, _mk_rec, _mk_str, _mk_tup


def test_array_map_record_and_slice_ops() -> None:
    rt = _RilRuntime([], [[["x", False], ["y", False]]])
    arr = _mk_arr([3, 1, 2])
    _op_array_push(rt, arr, 4)
    assert _op_len(rt, arr) == 4
    assert _op_array_pop(rt, arr).payloads[0] == 4
    _op_array_swap(rt, arr, 0, 2)
    assert arr.items == [2, 1, 3]
    _op_array_reverse(rt, arr)
    assert arr.items == [3, 1, 2]

    floats = _mk_arr([2.0, float("nan"), -1.0])
    _op_array_sort(rt, floats)
    assert floats.items[0] == -1.0
    assert floats.items[1] == 2.0
    assert math.isnan(floats.items[2])

    sub = _op_slice(rt, _mk_arr([10, 20, 30, 40]), 1, 3, False, False)
    assert sub.items == [20, 30]
    inc = _op_slice(rt, _mk_arr([10, 20, 30, 40]), 1, 2, True, False)
    assert inc.items == [20, 30]

    # Split view + commit
    base = _mk_arr([1, 2, 3, 4])
    view = _op_array_split_view(rt, base, 1, 2)
    view.items[0] = 99
    _op_array_split_commit(rt, base, view, 1)
    assert base.items == [1, 99, 3, 4]

    # Map structural key operations
    m = _mk_map([])
    k1 = _mk_tup([1, 2])
    assert _op_map_replace(rt, m, k1, _mk_str("v1")) is _NONE
    assert _op_map_contains(rt, m, _mk_tup([1, 2]))
    assert _op_load(rt, m, _mk_tup([1, 2])).v == "v1"
    assert _op_safe_load(rt, m, _mk_tup([9, 9])) is _NONE
    assert _op_map_replace(rt, m, _mk_tup([1, 2]), _mk_str("v2")).payloads[0].v == "v1"
    assert len(_op_map_keys(rt, m).items) == 1
    assert len(_op_map_entries(rt, m).items) == 1
    assert _op_map_remove(rt, m, _mk_tup([1, 2])).payloads[0].v == "v2"
    assert _op_map_pop_entry(rt, m) is _NONE


def test_derive_cow_draft_isolation_and_abort() -> None:
    rt = _RilRuntime([], [[["x", False]], [["a", False], ["b", False]]])
    leaf = _mk_rec(0, [10])
    root = _mk_rec(1, [leaf, leaf])

    draft = _draft_begin(rt, root)
    a_child = _op_record_get(rt, draft, 0)
    _op_record_set(rt, a_child, 0, 99)
    committed = _draft_commit(rt, draft)

    assert leaf.fields[0] == 10
    assert root.fields[0].fields[0] == 10
    assert committed.fields[0].fields[0] == 99
    assert committed.fields[1].fields[0] == 99  # cyclic/shared leaf cloned as one identity node

    arr = _mk_arr([1, 2])
    d2 = _draft_begin(rt, arr)
    _op_store(rt, d2, 0, 88)
    assert _draft_read(rt, d2).items == [88, 2]
    _draft_abort(rt, d2)
    assert arr.items == [1, 2]


def test_mapped_record_keys_use_the_current_shape() -> None:
    rt = _RilRuntime([], [[["a", 0], ["z", 0]], [["z", 0]]])
    pair = _mk_rec(0, [12, 21])
    single = _mk_rec(1, [33])
    key = _mk_str("z")
    assert _op_load(rt, pair, key) == 21
    assert _op_load(rt, single, key) == 33
    _op_store(rt, pair, key, 42)
    assert _op_load(rt, pair, 1) == 42
    assert _op_load(rt, pair, _mk_str("a")) == 12
