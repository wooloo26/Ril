"""Array, record, tuple, map, sum, indexing, slicing, and sorting operations."""

from __future__ import annotations

import math
from typing import TYPE_CHECKING, Any

from .values import (
    _NONE,
    _UNIT,
    _cmp,
    _eq,
    _RilArr,
    _RilBytes,
    _RilMap,
    _RilRec,
    _RilSliceView,
    _RilStr,
    _RilSum,
    _RilTup,
    _some,
    _unwrap_draft,
)
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _op_len(rt: _RilRuntime, v: Any) -> int:
    v = _unwrap_draft(v)
    tv = type(v)
    if tv is _RilStr:
        return len(v.v)
    if tv is _RilBytes:
        return len(v.v)
    if tv is _RilArr or tv is _RilTup:
        return len(v.items)
    if tv is _RilSliceView:
        return int(v.length)
    if tv is _RilMap:
        return len(v.entries)
    if tv is _RilRec:
        return len(v.fields)
    rt.raise_panic("len on unsupported value")
    return 0


def _op_array_get(rt: _RilRuntime, arr: Any, idx: int) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        if 0 <= idx < a.length:
            return a.get_elem(a.off + idx)
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if 0 <= idx < len(a.items):
        return a.items[idx]
    rt.raise_panic("array index out of bounds")
    return _UNIT


def _op_array_set(rt: _RilRuntime, arr: Any, idx: int, val: Any) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        if 0 <= idx < a.length:
            a.set_elem(a.off + idx, val)
            return _UNIT
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if 0 <= idx < len(a.items):
        a.items[idx] = val
        return _UNIT
    rt.raise_panic("array index out of bounds")
    return _UNIT


def _op_array_push(rt: _RilRuntime, arr: Any, val: Any) -> Any:
    a = _unwrap_draft(arr)
    if a._arena_owner is not None and rt._charge_arena is not None:
        owner, es = a._arena_owner
        if not rt._charge_arena(owner, es):
            return _UNIT
    a.items.append(val)
    return _UNIT


def _op_array_pop(rt: _RilRuntime, arr: Any) -> Any:
    items = _unwrap_draft(arr).items
    return _some(items.pop()) if items else _NONE


def _op_array_truncate(rt: _RilRuntime, arr: Any, new_len: int) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        rt.raise_panic("cannot resize a fixed split slice view")
        return _UNIT
    limit = int(new_len)
    if limit >= 0 and limit < len(a.items):
        del a.items[limit:]
    return _UNIT


def _op_array_swap(rt: _RilRuntime, arr: Any, i: int, j: int) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        if 0 <= i < a.length and 0 <= j < a.length:
            tmp = a.get_elem(a.off + i)
            a.set_elem(a.off + i, a.get_elem(a.off + j))
            a.set_elem(a.off + j, tmp)
            return _UNIT
        rt.raise_panic("array swap index out of bounds")
        return _UNIT
    items = a.items
    if 0 <= i < len(items) and 0 <= j < len(items):
        items[i], items[j] = items[j], items[i]
        return _UNIT
    rt.raise_panic("array swap index out of bounds")
    return _UNIT


def _op_array_reverse(rt: _RilRuntime, arr: Any) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        lo = 0
        hi = a.length - 1
        while lo < hi:
            tmp = a.get_elem(a.off + lo)
            a.set_elem(a.off + lo, a.get_elem(a.off + hi))
            a.set_elem(a.off + hi, tmp)
            lo += 1
            hi -= 1
        return _UNIT
    a.items.reverse()
    return _UNIT


def _op_array_sort(rt: _RilRuntime, arr: Any) -> Any:
    from functools import cmp_to_key

    def _sort_cmp(x: Any, y: Any) -> int:
        ux = _unwrap_draft(x)
        uy = _unwrap_draft(y)
        if type(ux) is float and type(uy) is float:
            nx = math.isnan(ux)
            ny = math.isnan(uy)
            if nx or ny:
                return 0 if (nx and ny) else (1 if nx else -1)
        res = _cmp(rt, ux, uy)
        return 0 if isinstance(res, float) else res

    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        if a.length <= 1:
            return _UNIT
        tmp = [a.get_elem(a.off + idx) for idx in range(a.length)]
        tmp.sort(key=cmp_to_key(_sort_cmp))
        for idx, val in enumerate(tmp):
            a.set_elem(a.off + idx, val)
        return _UNIT
    a.items.sort(key=cmp_to_key(_sort_cmp))
    return _UNIT


def _op_record_new(rt: _RilRuntime, shape_id: int, length: int) -> _RilRec:
    return _RilRec(int(shape_id), [_UNIT] * int(length))


def _op_tuple_new(rt: _RilRuntime, length: int) -> _RilTup:
    return _RilTup([_UNIT] * int(length))


def _op_tag_n_new(rt: _RilRuntime, tag_id: int, length: int) -> _RilSum:
    return _RilSum(int(tag_id), [_UNIT] * int(length))


def _op_record_get(rt: _RilRuntime, rec: Any, idx: int) -> Any:
    r = _unwrap_draft(rec)
    if isinstance(r, _RilRec):
        return r.fields[idx]
    if isinstance(r, _RilTup):
        return r.items[idx]
    if isinstance(r, _RilSum):
        return r.payloads[idx]
    rt.raise_panic("record_get on non-record")
    return _UNIT


def _op_record_set(rt: _RilRuntime, rec: Any, idx: int, val: Any) -> Any:
    r = _unwrap_draft(rec)
    if isinstance(r, _RilRec):
        r.fields[idx] = val
        return _UNIT
    if isinstance(r, _RilTup):
        r.items[idx] = val
        return _UNIT
    if isinstance(r, _RilSum):
        r.payloads[idx] = val
        return _UNIT
    rt.raise_panic("record_set on non-record")
    return _UNIT


def _op_map_replace(rt: _RilRuntime, m: Any, k: Any, v: Any) -> Any:
    mp = _unwrap_draft(m)
    for pair in mp.entries:
        if _eq(rt, pair[0], k):
            old = pair[1]
            pair[1] = v
            return _some(old)
    mp.entries.append([k, v])
    return _NONE


def _op_map_remove(rt: _RilRuntime, m: Any, k: Any) -> Any:
    mp = _unwrap_draft(m)
    for idx, pair in enumerate(mp.entries):
        if _eq(rt, pair[0], k):
            mp.entries.pop(idx)
            return _some(pair[1])
    return _NONE


def _op_map_pop_entry(rt: _RilRuntime, m: Any) -> Any:
    mp = _unwrap_draft(m)
    if not mp.entries:
        return _NONE
    pair = mp.entries.pop()
    return _some(_RilTup([pair[0], pair[1]]))


def _op_map_contains(rt: _RilRuntime, m: Any, k: Any) -> bool:
    mp = _unwrap_draft(m)
    return any(_eq(rt, pair[0], k) for pair in mp.entries)


def _op_map_keys(rt: _RilRuntime, m: Any) -> _RilArr:
    return _RilArr([pair[0] for pair in _unwrap_draft(m).entries])


def _op_map_entries(rt: _RilRuntime, m: Any) -> _RilArr:
    return _RilArr([_RilTup([pair[0], pair[1]]) for pair in _unwrap_draft(m).entries])


def _record_index(rt: _RilRuntime, record: _RilRec, key: Any) -> int | None:
    if type(key) is int:
        return key if 0 <= key < len(record.fields) else None
    shape = record.shape_id
    if type(key) is _RilStr and 0 <= shape < len(rt.record_shapes):
        indices = rt.record_indices.get(shape)
        if indices is None:
            indices = {field[0]: i for i, field in enumerate(rt.record_shapes[shape])}
            rt.record_indices[shape] = indices
        return indices.get(key.v)
    return None


def _op_load(rt: _RilRuntime, target: Any, key: Any) -> Any:
    t = _unwrap_draft(target)
    tt = type(t)
    if tt is _RilArr:
        if type(key) is int and 0 <= key < len(t.items):
            return t.items[key]
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if tt is _RilSliceView:
        if type(key) is int and 0 <= key < t.length:
            return t.get_elem(t.off + key)
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if tt is _RilTup:
        return t.items[key]
    if tt is _RilRec:
        index = _record_index(rt, t, key)
        if index is None:
            return rt.raise_panic("unknown record field")
        return t.fields[index]
    if tt is _RilSum:
        return t.payloads[key]
    if tt is _RilBytes:
        if type(key) is int and 0 <= key < len(t.v):
            return t.v[key]
        rt.raise_panic("bytes index out of bounds")
        return 0
    if tt is _RilStr:
        if type(key) is int and 0 <= key < len(t.v):
            return _RilStr(t.v[key])
        rt.raise_panic("string index out of bounds")
        return _RilStr("")
    if tt is _RilMap:
        for k, v in t.entries:
            if _eq(rt, k, key):
                return v
        rt.raise_panic("missing map key")
        return _UNIT
    rt.raise_panic(f"load on unsupported target {type(t).__name__} key={type(key).__name__}")
    return _UNIT


def _op_safe_load(rt: _RilRuntime, target: Any, key: Any) -> Any:
    t = _unwrap_draft(target)
    tt = type(t)
    if tt is _RilArr:
        return _some(t.items[key]) if (type(key) is int and 0 <= key < len(t.items)) else _NONE
    if tt is _RilSliceView:
        return (
            _some(t.get_elem(t.off + key)) if (type(key) is int and 0 <= key < t.length) else _NONE
        )
    if tt is _RilBytes:
        return _some(t.v[key]) if (type(key) is int and 0 <= key < len(t.v)) else _NONE
    if tt is _RilStr:
        return _some(_RilStr(t.v[key])) if (type(key) is int and 0 <= key < len(t.v)) else _NONE
    if tt is _RilMap:
        for k, v in t.entries:
            if _eq(rt, k, key):
                return _some(v)
        return _NONE
    return _NONE


def _op_store(rt: _RilRuntime, target: Any, key: Any, val: Any) -> Any:
    t = _unwrap_draft(target)
    tt = type(t)
    if tt is _RilArr:
        if type(key) is int and 0 <= key < len(t.items):
            t.items[key] = val
            return _UNIT
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if tt is _RilSliceView:
        if type(key) is int and 0 <= key < t.length:
            t.set_elem(t.off + key, val)
            return _UNIT
        rt.raise_panic("array index out of bounds")
        return _UNIT
    if tt is _RilRec:
        index = _record_index(rt, t, key)
        if index is None:
            return rt.raise_panic("unknown record field")
        t.fields[index] = val
        return _UNIT
    if tt is _RilTup:
        t.items[key] = val
        return _UNIT
    if tt is _RilSum:
        t.payloads[key] = val
        return _UNIT
    if tt is _RilMap:
        for pair in t.entries:
            if _eq(rt, pair[0], key):
                pair[1] = val
                return _UNIT
        t.entries.append([key, val])
        return _UNIT
    rt.raise_panic("store on unsupported target")
    return _UNIT


def _op_iter_at(rt: _RilRuntime, target: Any, pos: int) -> Any:
    t = _unwrap_draft(target)
    tt = type(t)
    if tt is _RilArr:
        return t.items[pos]
    if tt is _RilSliceView:
        return t.get_elem(t.off + pos)
    if tt is _RilBytes:
        return t.v[pos]
    if tt is _RilStr:
        return _RilStr(t.v[pos])
    if tt is _RilMap:
        pair = t.entries[pos]
        return _RilTup([pair[0], pair[1]])
    rt.raise_panic("iter_at on unsupported collection")
    return _UNIT


def _op_map_key_at(rt: _RilRuntime, target: Any, pos: int) -> Any:
    return _unwrap_draft(target).entries[pos][0]


def _op_slice(rt: _RilRuntime, target: Any, lo: Any, hi: Any, inclusive: bool, safe: bool) -> Any:
    t = _unwrap_draft(target)
    tt = type(t)
    if tt is _RilArr:
        n = len(t.items)
    elif tt is _RilSliceView:
        n = t.length
    else:
        n = len(t.v)
    s = 0 if lo is _UNIT else int(lo)
    if hi is _UNIT:
        end = n
    else:
        end = int(hi) + 1 if inclusive else int(hi)
    if s < 0 or end < s or end > n:
        if safe:
            return _NONE
        rt.raise_panic("slice out of bounds")
        return _UNIT
    if tt is _RilArr:
        res: Any = _RilArr(list(t.items[s:end]))
    elif tt is _RilSliceView:
        res = _RilArr([t.get_elem(t.off + i) for i in range(s, end)])
    elif tt is _RilBytes:
        res = _RilBytes(t.v[s:end])
    else:
        res = _RilStr(t.v[s:end])
    return _some(res) if safe else res


def _op_safe_member(rt: _RilRuntime, target: Any, key: Any) -> Any:
    return _op_safe_load(rt, target, key)


def _op_array_split_view(rt: _RilRuntime, arr: Any, offset: int, length: int) -> Any:
    a = _unwrap_draft(arr)
    o = max(0, int(offset))
    seg_len = max(0, int(length))
    if type(a) is _RilSliceView:
        clamped_off = min(o, a.length)
        clamped_len = min(seg_len, a.length - clamped_off)
        return _RilSliceView(
            a.kind,
            a.target,
            a.off + clamped_off,
            clamped_len,
            a.get_elem,
            a.set_elem,
        )
    view = _RilArr(list(a.items[o : o + seg_len]))
    return view


def _op_array_split_commit(rt: _RilRuntime, arr: Any, view: Any, offset: int) -> Any:
    a = _unwrap_draft(arr)
    if type(a) is _RilSliceView:
        return _UNIT
    v = _unwrap_draft(view)
    o = max(0, int(offset))
    a.items[o : o + len(v.items)] = v.items
    return _UNIT


def _op_slice_view_from_bytes(rt: _RilRuntime, bytes_val: Any) -> Any:
    b = _unwrap_draft(bytes_val)
    if type(b) is not _RilBytes:
        return bytes_val
    raw = b.v

    def _get(idx: int) -> int:
        return raw[idx]

    def _set(idx: int, val: Any) -> None:
        pass

    return _RilSliceView("bytes", b, 0, len(raw), _get, _set)


_register_ops(
    len=_op_len,
    array_get=_op_array_get,
    array_set=_op_array_set,
    array_push=_op_array_push,
    array_pop=_op_array_pop,
    array_truncate=_op_array_truncate,
    array_swap=_op_array_swap,
    array_reverse=_op_array_reverse,
    array_sort=_op_array_sort,
    record_new=_op_record_new,
    tuple_new=_op_tuple_new,
    tag_n_new=_op_tag_n_new,
    record_get=_op_record_get,
    record_set=_op_record_set,
    map_replace=_op_map_replace,
    map_remove=_op_map_remove,
    map_pop_entry=_op_map_pop_entry,
    map_contains=_op_map_contains,
    map_keys=_op_map_keys,
    map_entries=_op_map_entries,
    load=_op_load,
    safe_load=_op_safe_load,
    store=_op_store,
    iter_at=_op_iter_at,
    map_key_at=_op_map_key_at,
    slice=_op_slice,
    safe_member=_op_safe_member,
    array_split_view=_op_array_split_view,
    array_split_commit=_op_array_split_commit,
    slice_view_from_bytes=_op_slice_view_from_bytes,
)
