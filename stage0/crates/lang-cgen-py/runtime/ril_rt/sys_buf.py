"""Manual zero-GC Sys::Buffer storage and memoryview FFI hooks."""

from __future__ import annotations

import array as _array
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import _UNIT, RilBoundaryError, _eq, _RilSliceView, _unwrap_draft
from .vm import _register_ops, _register_rt_init

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _find_array_code(candidates: str, itemsize: int) -> str:
    for tc in candidates:
        if _array.array(tc).itemsize == itemsize:
            return tc
    raise RuntimeError(f"no Python array typecode with itemsize={itemsize}")


_SYS_BUF_TC_I8 = _find_array_code("b", 1)
_SYS_BUF_TC_U16 = _find_array_code("H", 2)
_SYS_BUF_TC_I16 = _find_array_code("h", 2)
_SYS_BUF_TC_U32 = _find_array_code("IL", 4)
_SYS_BUF_TC_I32 = _find_array_code("il", 4)
_SYS_BUF_TC_U64 = _find_array_code("QL", 8)
_SYS_BUF_TC_I64 = _find_array_code("ql", 8)


class _RilSysBuf:
    __slots__ = (
        "backing",
        "elem_kind",
        "elem_size",
        "external",
        "length",
        "record_words",
        "values",
    )

    def __init__(
        self,
        elem_size: int,
        elem_kind: int,
        length: int,
        backing: Any,
        values: list[Any] | None,
        record_words: int,
        external: bool = False,
    ) -> None:
        self.elem_size = elem_size
        self.elem_kind = elem_kind
        self.length = length
        self.backing = backing
        self.values = values
        self.record_words = record_words
        self.external = external


def _sys_buf_coerce(elem_size: int, elem_kind: int, val: Any) -> Any:
    if elem_kind == 6 or elem_kind == 2:
        return float(val)
    iv = int(val)
    if elem_size == 1:
        u = iv & 0xFF
        return (u - 0x100) if (elem_kind == 1 and u >= 0x80) else u
    if elem_size == 2:
        u = iv & 0xFFFF
        return (u - 0x10000) if (elem_kind == 1 and u >= 0x8000) else u
    if elem_size == 4:
        u = iv & 0xFFFFFFFF
        return (u - 0x100000000) if (elem_kind == 1 and u >= 0x80000000) else u
    u = iv & 0xFFFFFFFFFFFFFFFF
    return (u - 0x10000000000000000) if (elem_kind == 5 and u >= 0x8000000000000000) else u


def _make_sys_buf_backing(elem_size: int, elem_kind: int, length: int, init: Any) -> Any:
    if elem_kind == 0 and elem_size == 1:
        b = int(init) & 0xFF
        return bytearray([b]) * length if length > 0 else bytearray()
    tc: str | None = None
    if elem_kind == 1 and elem_size == 1:
        tc = _SYS_BUF_TC_I8
    elif elem_kind == 0 and elem_size == 2:
        tc = _SYS_BUF_TC_U16
    elif elem_kind == 1 and elem_size == 2:
        tc = _SYS_BUF_TC_I16
    elif elem_kind == 0 and elem_size == 4:
        tc = _SYS_BUF_TC_U32
    elif elem_kind == 1 and elem_size == 4:
        tc = _SYS_BUF_TC_I32
    elif elem_kind == 6 and elem_size == 4:
        tc = "f"
    elif elem_kind == 2 and elem_size == 8:
        tc = "d"
    elif elem_kind == 4 and elem_size == 8:
        tc = _SYS_BUF_TC_U64
    elif elem_kind == 5 and elem_size == 8:
        tc = _SYS_BUF_TC_I64
    if tc is None:
        return None
    if length == 0:
        return _array.array(tc)
    coerced = _sys_buf_coerce(elem_size, elem_kind, init)
    return _array.array(tc, [coerced]) * length


_SYS_BUF_SCALAR_META: dict[str, tuple[int, int, str]] = {
    "u8": (1, 0, "B"),
    "i8": (1, 1, "b"),
    "u16": (2, 0, _SYS_BUF_TC_U16),
    "i16": (2, 1, _SYS_BUF_TC_I16),
    "u32": (4, 0, _SYS_BUF_TC_U32),
    "i32": (4, 1, _SYS_BUF_TC_I32),
    "u64": (8, 4, _SYS_BUF_TC_U64),
    "i64": (8, 5, _SYS_BUF_TC_I64),
    "f32": (4, 6, "f"),
    "f64": (8, 2, "d"),
}


def _sys_buf_mv_matches(mv: memoryview, scalar: str) -> bool:
    meta = _SYS_BUF_SCALAR_META.get(scalar)
    if meta is None or not mv.c_contiguous or mv.ndim != 1:
        return False
    es, ek, _ = meta
    if mv.itemsize != es:
        return False
    fmt = mv.format.lstrip("@=<>!")
    if scalar == "u8":
        return fmt in ("B", "c")
    if scalar == "i8":
        return fmt == "b"
    if scalar == "f32":
        return fmt == "f"
    if scalar == "f64":
        return fmt == "d"
    if ek in (0, 4):
        return fmt in ("B", "H", "I", "L", "Q")
    return fmt in ("b", "h", "i", "l", "q")


@dataclass(slots=True)
class _SysBufState:
    bufs: dict[int, _RilSysBuf] = field(default_factory=dict)
    next_id: int = 1


def _sys_buf_state(rt: _RilRuntime) -> _SysBufState:
    st = rt._ext.get("sys_buf")
    if not isinstance(st, _SysBufState):
        st = _SysBufState()
        rt._ext["sys_buf"] = st
    return st


class _SysBufHooksImpl:
    def get_backing(self, rt: _RilRuntime, handle: int) -> Any:
        entry = _sys_buf_state(rt).bufs.get(handle)
        return entry.backing if entry is not None else None

    def wrap_inbound(
        self, rt: _RilRuntime, raw: Any, scalar: str, writable: bool
    ) -> tuple[int, memoryview]:
        meta = _SYS_BUF_SCALAR_META.get(scalar)
        if meta is None:
            raise RilBoundaryError(f"unsupported buffer element kind {scalar!r}")
        try:
            mv = memoryview(raw)
        except TypeError as exc:
            raise RilBoundaryError(
                f"expected buffer-protocol object (memoryview), got {type(raw).__name__}"
            ) from exc
        if not _sys_buf_mv_matches(mv, scalar):
            fmt = mv.format
            itemsize = mv.itemsize
            mv.release()
            raise RilBoundaryError(
                f"memoryview format/itemsize ({fmt!r}, {itemsize}) does not match Sys::Buffer<{scalar}>"
            )
        if writable and mv.readonly:
            mv.release()
            raise RilBoundaryError("mut Sys::Buffer requires a writable memoryview")
        es, ek, _ = meta
        st = _sys_buf_state(rt)
        hid = st.next_id
        st.next_id += 1
        st.bufs[hid] = _RilSysBuf(es, ek, len(mv), mv, None, 0)
        return hid, mv

    def release_inbound(self, rt: _RilRuntime, handle: int, mv: memoryview) -> None:
        _sys_buf_state(rt).bufs.pop(handle, None)
        try:
            mv.release()
        except Exception:
            pass


_SYS_BUF_HOOKS_INSTANCE = _SysBufHooksImpl()


def _sys_buf_init(rt: _RilRuntime) -> None:
    rt._sys_buf_hooks = _SYS_BUF_HOOKS_INSTANCE


_register_rt_init(_sys_buf_init)


def _op_sys_buf_alloc(
    rt: _RilRuntime, count: int, init: Any, elem_size: int, elem_kind: int
) -> int:
    n = int(count)
    es = int(elem_size)
    ek = int(elem_kind)
    if n < 0 or es <= 0 or ek < 0 or ek > 6:
        return 0
    backing = _make_sys_buf_backing(es, ek, n, init)
    if backing is not None:
        entry = _RilSysBuf(es, ek, n, backing, None, 0)
    elif ek == 3:
        rw = es // 8
        if rw <= 0:
            return 0
        rec = _unwrap_draft(init)
        vals = [rec.fields[w] for _ in range(n) for w in range(rw)]
        entry = _RilSysBuf(es, ek, n, None, vals, rw)
    else:
        entry = _RilSysBuf(es, ek, n, None, [init] * n, 0)
    hid = _sys_buf_state(rt).next_id
    _sys_buf_state(rt).next_id += 1
    _sys_buf_state(rt).bufs[hid] = entry
    return hid


def _op_sys_buf_alloc_f64(rt: _RilRuntime, count: int, init: float) -> int:
    return _op_sys_buf_alloc(rt, count, float(init), 8, 2)


def _op_sys_buf_free(rt: _RilRuntime, handle: int) -> Any:
    st = _sys_buf_state(rt)
    hid = int(handle)
    e = st.bufs.get(hid)
    if e is not None and not e.external:
        st.bufs.pop(hid, None)
    return _UNIT


def _op_sys_buf_len(rt: _RilRuntime, handle: int) -> int:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    return e.length if e is not None else 0


def _op_sys_buf_get(rt: _RilRuntime, handle: int, idx: int) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    if e is None or i < 0 or i >= e.length:
        return _UNIT
    if e.backing is not None:
        v = e.backing[i]
        return float(v) if e.elem_kind in (2, 6) else int(v)
    assert e.values is not None
    return e.values[i]


def _op_sys_buf_set(rt: _RilRuntime, handle: int, idx: int, val: Any) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    if e is None or i < 0 or i >= e.length:
        return _UNIT
    if e.backing is not None:
        e.backing[i] = _sys_buf_coerce(e.elem_size, e.elem_kind, val)
    elif e.elem_kind == 3 and e.values is not None:
        rec = _unwrap_draft(val)
        base = i * e.record_words
        for w in range(e.record_words):
            e.values[base + w] = rec.fields[w]
    elif e.values is not None:
        e.values[i] = val
    return _UNIT


def _op_sys_buf_get_f64(rt: _RilRuntime, handle: int, idx: int) -> float:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    if e is None or i < 0 or i >= e.length or e.backing is None:
        return 0.0
    return float(e.backing[i])


def _op_sys_buf_set_f64(rt: _RilRuntime, handle: int, idx: int, val: float) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    if e is not None and 0 <= i < e.length and e.backing is not None:
        e.backing[i] = float(val)
    return _UNIT


def _op_sys_buf_get_word(rt: _RilRuntime, handle: int, idx: int, word_idx: int) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    w = int(word_idx)
    if e is None or e.values is None or i < 0 or i >= e.length or w < 0 or w >= e.record_words:
        return _UNIT
    return e.values[i * e.record_words + w]


def _op_sys_buf_get_word_f64(rt: _RilRuntime, handle: int, idx: int, word_idx: int) -> float:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    w = int(word_idx)
    if e is None or e.values is None or i < 0 or i >= e.length or w < 0 or w >= e.record_words:
        return 0.0
    return float(e.values[i * e.record_words + w])


def _op_sys_buf_set_word(rt: _RilRuntime, handle: int, idx: int, word_idx: int, val: Any) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    i = int(idx)
    w = int(word_idx)
    if e is not None and e.values is not None and 0 <= i < e.length and 0 <= w < e.record_words:
        e.values[i * e.record_words + w] = val
    return _UNIT


def _op_sys_buf_fill(rt: _RilRuntime, handle: int, val: Any) -> Any:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    if e is None or e.length == 0:
        return _UNIT
    if e.backing is not None:
        c = _sys_buf_coerce(e.elem_size, e.elem_kind, val)
        if isinstance(e.backing, bytearray):
            e.backing[:] = bytes([c]) * e.length
        elif isinstance(e.backing, memoryview):
            for i in range(e.length):
                e.backing[i] = c
        else:
            e.backing[:] = _array.array(e.backing.typecode, [c]) * e.length
    elif e.elem_kind == 3 and e.values is not None:
        rec = _unwrap_draft(val)
        rw = e.record_words
        for i in range(e.length):
            base = i * rw
            for w in range(rw):
                e.values[base + w] = rec.fields[w]
    elif e.values is not None:
        for i in range(e.length):
            e.values[i] = val
    return _UNIT


def _op_sys_buf_fill_f64(rt: _RilRuntime, handle: int, val: float) -> Any:
    return _op_sys_buf_fill(rt, handle, float(val))


def _op_sys_buf_copy_from(
    rt: _RilRuntime,
    dst_h: int,
    dst_off: int,
    src_h: int,
    src_off: int,
    count: int,
) -> bool:
    dst = _sys_buf_state(rt).bufs.get(int(dst_h))
    src = _sys_buf_state(rt).bufs.get(int(src_h))
    d = int(dst_off)
    s = int(src_off)
    n = int(count)
    if (
        dst is None
        or src is None
        or dst.elem_size != src.elem_size
        or dst.elem_kind != src.elem_kind
        or d < 0
        or s < 0
        or n < 0
        or d + n > dst.length
        or s + n > src.length
    ):
        return False
    if n == 0:
        return True
    if dst.backing is not None and src.backing is not None:
        if isinstance(dst.backing, memoryview) or isinstance(src.backing, memoryview):
            tmp = [src.backing[s + i] for i in range(n)]
            for i in range(n):
                dst.backing[d + i] = tmp[i]
        else:
            dst.backing[d : d + n] = src.backing[s : s + n]
        return True
    if dst.values is not None and src.values is not None:
        stride = dst.record_words if dst.record_words > 0 else 1
        dst.values[d * stride : (d + n) * stride] = src.values[s * stride : (s + n) * stride]
        return True
    return False


def _op_sys_buf_copy_within(
    rt: _RilRuntime, handle: int, src_off: int, dst_off: int, count: int
) -> bool:
    return _op_sys_buf_copy_from(rt, handle, dst_off, handle, src_off, count)


def _op_sys_buf_equal(rt: _RilRuntime, a_h: int, b_h: int) -> bool:
    a = _sys_buf_state(rt).bufs.get(int(a_h))
    b = _sys_buf_state(rt).bufs.get(int(b_h))
    if (
        a is None
        or b is None
        or a.length != b.length
        or a.elem_size != b.elem_size
        or a.elem_kind != b.elem_kind
    ):
        return False
    if a.backing is not None and b.backing is not None:
        if a.elem_kind in (2, 6):
            return all(a.backing[i] == b.backing[i] for i in range(a.length))
        return list(a.backing) == list(b.backing)
    if a.values is not None and b.values is not None:
        return all(_eq(rt, av, bv) for av, bv in zip(a.values, b.values, strict=False))
    return False


def _op_sys_buf_resize(rt: _RilRuntime, handle: int, new_len_v: int, fill: Any) -> bool:
    e = _sys_buf_state(rt).bufs.get(int(handle))
    new_len = int(new_len_v)
    if e is None or e.external or new_len < 0:
        return False
    if new_len == e.length:
        return True
    if e.backing is not None:
        if isinstance(e.backing, memoryview):
            return False
        if new_len < e.length:
            del e.backing[new_len:]
        else:
            extra = new_len - e.length
            c = _sys_buf_coerce(e.elem_size, e.elem_kind, fill)
            if isinstance(e.backing, bytearray):
                e.backing.extend(bytes([c]) * extra)
            else:
                e.backing.extend(_array.array(e.backing.typecode, [c]) * extra)
        e.length = new_len
        return True
    if e.values is not None:
        if e.elem_kind == 3:
            rw = e.record_words
            if new_len < e.length:
                del e.values[new_len * rw :]
            else:
                rec = _unwrap_draft(fill)
                for _ in range(new_len - e.length):
                    e.values.extend(rec.fields[:rw])
        else:
            if new_len < e.length:
                del e.values[new_len:]
            else:
                e.values.extend([fill] * (new_len - e.length))
        e.length = new_len
        return True
    return False


def _op_sys_buf_resize_f64(rt: _RilRuntime, handle: int, new_len_v: int, fill: float) -> bool:
    return _op_sys_buf_resize(rt, handle, new_len_v, float(fill))


def _op_sys_buf_split_view(rt: _RilRuntime, handle: int, offset: int, length: int) -> int:
    st = _sys_buf_state(rt)
    src = st.bufs.get(int(handle))
    if src is None:
        return 0
    o = min(src.length, max(0, int(offset)))
    seg_len = min(src.length - o, max(0, int(length)))
    if src.backing is not None:
        mv = memoryview(src.backing)[o : o + seg_len]
        entry = _RilSysBuf(src.elem_size, src.elem_kind, seg_len, mv, None, 0, external=True)
    elif src.values is not None:
        stride = src.record_words if src.record_words > 0 else 1
        vals = src.values[o * stride : (o + seg_len) * stride]
        entry = _RilSysBuf(
            src.elem_size, src.elem_kind, seg_len, None, vals, src.record_words, external=True
        )
    else:
        return 0
    hid = st.next_id
    st.next_id += 1
    st.bufs[hid] = entry
    return hid


def _op_sys_buf_split_commit(rt: _RilRuntime, parent_h: int, view_h: int, offset: int) -> Any:
    st = _sys_buf_state(rt)
    v = st.bufs.pop(int(view_h), None)
    if v is None:
        return _UNIT
    if isinstance(v.backing, memoryview):
        v.backing.release()
    elif v.values is not None:
        p = st.bufs.get(int(parent_h))
        if p is not None and p.values is not None:
            o = max(0, int(offset))
            stride = p.record_words if p.record_words > 0 else 1
            base = o * stride
            limit = min(len(v.values), max(0, len(p.values) - base))
            p.values[base : base + limit] = v.values[:limit]
    return _UNIT


def _op_slice_view_from_sys_buf(rt: _RilRuntime, handle: int) -> Any:
    hid = int(handle)
    e = _sys_buf_state(rt).bufs.get(hid)
    length = e.length if e is not None else 0

    def _get(idx: int) -> Any:
        return _op_sys_buf_get(rt, hid, idx)

    def _set(idx: int, val: Any) -> None:
        _op_sys_buf_set(rt, hid, idx, val)

    return _RilSliceView("sysbuf", hid, 0, length, _get, _set)


_register_ops(
    sys_buf_alloc=_op_sys_buf_alloc,
    sys_buf_alloc_f64=_op_sys_buf_alloc_f64,
    sys_buf_free=_op_sys_buf_free,
    sys_buf_len=_op_sys_buf_len,
    sys_buf_get=_op_sys_buf_get,
    sys_buf_set=_op_sys_buf_set,
    sys_buf_get_f64=_op_sys_buf_get_f64,
    sys_buf_set_f64=_op_sys_buf_set_f64,
    sys_buf_get_word=_op_sys_buf_get_word,
    sys_buf_get_word_f64=_op_sys_buf_get_word_f64,
    sys_buf_set_word=_op_sys_buf_set_word,
    sys_buf_fill=_op_sys_buf_fill,
    sys_buf_fill_f64=_op_sys_buf_fill_f64,
    sys_buf_copy_from=_op_sys_buf_copy_from,
    sys_buf_copy_within=_op_sys_buf_copy_within,
    sys_buf_equal=_op_sys_buf_equal,
    sys_buf_resize=_op_sys_buf_resize,
    sys_buf_resize_f64=_op_sys_buf_resize_f64,
    sys_buf_split_view=_op_sys_buf_split_view,
    sys_buf_split_commit=_op_sys_buf_split_commit,
    slice_view_from_sys_buf=_op_slice_view_from_sys_buf,
)
