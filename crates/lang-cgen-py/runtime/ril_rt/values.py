"""Core Ril Python 3.12+ value representations, equality, cloning, and formatting."""

from __future__ import annotations

import math
from typing import Any, Final, Protocol

type RilValue = Any


class _RuntimeLike(Protocol):
    tag_names: list[str]
    record_shapes: list[list[list[Any]]]

    def raise_panic(self, msg: str) -> Any: ...


_UNIT: Final[object] = object()
_UNWIND_NONE: Final[int] = 0
_UNWIND_PANIC: Final[int] = 1
_UNWIND_ABORT: Final[int] = 2
_UNWIND_OOM: Final[int] = 5

_OP_CALL: Final[int] = 1
_OP_CALL_FN_HANDLER: Final[int] = 2
_OP_WITH_CTL: Final[int] = 3
_OP_PERFORM_CTL: Final[int] = 4
_OP_RESUME_CTL: Final[int] = 5
_OP_ABORT_CTL: Final[int] = 6
_OP_FOREIGN: Final[int] = 7


class RilAbortError(RuntimeError):
    pass


class RilBoundaryError(TypeError):
    pass


class _RilStr:
    __slots__ = ("v",)

    def __init__(self, v: str) -> None:
        self.v = v


class _RilBytes:
    __slots__ = ("v",)

    def __init__(self, v: bytes) -> None:
        self.v = v


class _RilArr:
    __slots__ = ("_arena_owner", "items")

    def __init__(self, items: list[Any]) -> None:
        self.items = items
        self._arena_owner: tuple[Any, int] | None = None


class _RilSliceView:
    __slots__ = ("get_elem", "kind", "length", "off", "set_elem", "target")

    def __init__(
        self,
        kind: str,
        target: Any,
        off: int,
        length: int,
        get_elem: Any,
        set_elem: Any,
    ) -> None:
        self.kind = kind
        self.target = target
        self.off = off
        self.length = length
        self.get_elem = get_elem
        self.set_elem = set_elem


class _RilTup:
    __slots__ = ("items",)

    def __init__(self, items: list[Any]) -> None:
        self.items = items


class _RilRec:
    __slots__ = ("fields", "shape_id")

    def __init__(self, shape_id: int, fields: list[Any]) -> None:
        self.shape_id = shape_id
        self.fields = fields


class _RilMap:
    __slots__ = ("entries",)

    def __init__(self, entries: list[list[Any]]) -> None:
        self.entries = entries


class _RilUnitTag:
    __slots__ = ("tag_id",)

    def __init__(self, tag_id: int) -> None:
        self.tag_id = tag_id


class _RilSum:
    __slots__ = ("payloads", "tag_id")

    def __init__(self, tag_id: int, payloads: list[Any]) -> None:
        self.tag_id = tag_id
        self.payloads = payloads


class _RilClo:
    __slots__ = ("arity", "env", "fn")

    def __init__(self, fn: Any, arity: int, env: Any) -> None:
        self.fn = fn
        self.arity = arity
        self.env = env


class _RilDraft:
    __slots__ = ("active", "copy", "origin")

    def __init__(self, origin: Any, copy: Any) -> None:
        self.origin = origin
        self.copy = copy
        self.active = True


class _RilCont:
    __slots__ = ("frames", "handlers", "used")

    def __init__(self, frames: list[Any], handlers: list[Any]) -> None:
        self.frames = frames
        self.handlers = handlers
        self.used = False


_UNIT_TAG_CACHE: dict[int, _RilUnitTag] = {}


def _unit_tag(tag_id: int) -> _RilUnitTag:
    t = _UNIT_TAG_CACHE.get(tag_id)
    if t is None:
        t = _RilUnitTag(tag_id)
        _UNIT_TAG_CACHE[tag_id] = t
    return t


_NONE = _unit_tag(0)


def _some(val: Any) -> _RilSum:
    return _RilSum(1, [val])


def _ok(val: Any) -> _RilSum:
    return _RilSum(2, [val])


def _err(val: Any) -> _RilSum:
    return _RilSum(3, [val])


def _mk_str(s: str) -> _RilStr:
    return _RilStr(s)


def _mk_bytes(b: bytes) -> _RilBytes:
    return _RilBytes(b)


def _mk_arr(items: list[Any]) -> _RilArr:
    return _RilArr(items)


def _mk_tup(items: list[Any]) -> _RilTup:
    return _RilTup(items)


def _mk_rec(shape_id: int, fields: list[Any]) -> _RilRec:
    return _RilRec(shape_id, fields)


def _mk_map(entries: list[list[Any]]) -> _RilMap:
    return _RilMap(entries)


def _mk_sum(tag_id: int, payloads: list[Any]) -> _RilSum:
    return _RilSum(tag_id, payloads)


def _mk_clo(fn: Any, arity: int, env: Any) -> _RilClo:
    return _RilClo(fn, arity, env)


def _unwrap_draft(v: Any) -> Any:
    while isinstance(v, _RilDraft):
        v = v.copy
    return v


def _validate_str_utf8(s: str) -> bool:
    try:
        s.encode("utf-8")
        return True
    except UnicodeEncodeError:
        return False


def _int_div(rt: _RuntimeLike, a: int, b: int) -> int:
    if b == 0:
        rt.raise_panic("division by zero")
        return 0
    q = abs(a) // abs(b)
    if (a < 0) ^ (b < 0):
        q = -q
    return q


def _int_rem(rt: _RuntimeLike, a: int, b: int) -> int:
    if b == 0:
        rt.raise_panic("remainder by zero")
        return 0
    q = abs(a) // abs(b)
    if (a < 0) ^ (b < 0):
        q = -q
    return a - q * b


def _int_shl(rt: _RuntimeLike, a: int, b: int) -> int:
    if b < 0:
        rt.raise_panic("negative shift amount")
        return 0
    return a << b


def _int_shr(rt: _RuntimeLike, a: int, b: int) -> int:
    if b < 0:
        rt.raise_panic("negative shift amount")
        return 0
    return a >> b


def _f64_eq(a: float, b: float) -> bool:
    if math.isnan(a) or math.isnan(b):
        return False
    return a == b


def _eq(rt: _RuntimeLike, a: Any, b: Any) -> bool:
    stack: list[tuple[Any, Any]] = [(a, b)]
    seen: set[tuple[int, int]] = set()
    while stack:
        x, y = stack.pop()
        x = _unwrap_draft(x)
        y = _unwrap_draft(y)
        tx = type(x)
        ty = type(y)
        if tx is float or ty is float:
            if tx is not float or ty is not float:
                return False
            if math.isnan(x) or math.isnan(y) or x != y:
                return False
            continue
        if x is y:
            continue
        if (tx is _RilArr or tx is _RilSliceView) and (ty is _RilArr or ty is _RilSliceView):
            pair = (id(x), id(y))
            if pair in seen:
                continue
            seen.add(pair)
            lx = len(x.items) if tx is _RilArr else x.length
            ly = len(y.items) if ty is _RilArr else y.length
            if lx != ly:
                return False
            for idx in range(lx):
                vx = x.items[idx] if tx is _RilArr else x.get_elem(x.off + idx)
                vy = y.items[idx] if ty is _RilArr else y.get_elem(y.off + idx)
                stack.append((vx, vy))
            continue
        if tx is not ty:
            return False
        if tx is int or tx is bool:
            if x != y:
                return False
            continue
        if tx is _RilStr or tx is _RilBytes:
            if x.v != y.v:
                return False
            continue
        if tx is _RilUnitTag:
            if x.tag_id != y.tag_id:
                return False
            continue
        pair = (id(x), id(y))
        if pair in seen:
            continue
        seen.add(pair)
        if tx is _RilArr or tx is _RilTup:
            if len(x.items) != len(y.items):
                return False
            for xi, yi in zip(x.items, y.items, strict=False):
                stack.append((xi, yi))
        elif tx is _RilRec:
            if x.shape_id != y.shape_id or len(x.fields) != len(y.fields):
                return False
            for xi, yi in zip(x.fields, y.fields, strict=False):
                stack.append((xi, yi))
        elif tx is _RilSum:
            if x.tag_id != y.tag_id or len(x.payloads) != len(y.payloads):
                return False
            for xi, yi in zip(x.payloads, y.payloads, strict=False):
                stack.append((xi, yi))
        elif tx is _RilMap:
            if len(x.entries) != len(y.entries):
                return False
            for k, v in x.entries:
                found = False
                for yk, yv in y.entries:
                    if _eq(rt, k, yk):
                        stack.append((v, yv))
                        found = True
                        break
                if not found:
                    return False
        else:
            return False
    return True


def _cmp(rt: _RuntimeLike, a: Any, b: Any) -> int | float:
    a = _unwrap_draft(a)
    b = _unwrap_draft(b)
    ta = type(a)
    tb = type(b)
    if ta is int and tb is int:
        return -1 if a < b else (1 if a > b else 0)
    if ta is float and tb is float:
        if math.isnan(a) or math.isnan(b):
            return float("nan")
        return -1 if a < b else (1 if a > b else 0)
    if ta is _RilStr and tb is _RilStr:
        return -1 if a.v < b.v else (1 if a.v > b.v else 0)
    if ta is _RilBytes and tb is _RilBytes:
        return -1 if a.v < b.v else (1 if a.v > b.v else 0)
    if ta is bool and tb is bool:
        return int(a) - int(b)
    rt.raise_panic("incomparable values")
    return 0


def _clone(rt: _RuntimeLike, root: Any) -> Any:
    memo: dict[int, Any] = {}
    work: list[tuple[Any, Any]] = []

    def _alloc_shallow(v: Any) -> Any:
        v = _unwrap_draft(v)
        tv = type(v)
        if tv in (int, float, bool, _RilStr, _RilBytes, _RilUnitTag) or v is _UNIT:
            return v
        vid = id(v)
        if vid in memo:
            return memo[vid]
        c: Any
        if tv is _RilArr:
            c = _RilArr([None] * len(v.items))
            memo[vid] = c
            work.append((v, c))
            return c
        if tv is _RilSliceView:
            c = _RilArr([None] * v.length)
            memo[vid] = c
            work.append((v, c))
            return c
        if tv is _RilTup:
            c = _RilTup([None] * len(v.items))
            memo[vid] = c
            work.append((v, c))
            return c
        if tv is _RilRec:
            c = _RilRec(v.shape_id, [None] * len(v.fields))
            memo[vid] = c
            work.append((v, c))
            return c
        if tv is _RilSum:
            c = _RilSum(v.tag_id, [None] * len(v.payloads))
            memo[vid] = c
            work.append((v, c))
            return c
        if tv is _RilMap:
            c = _RilMap([])
            memo[vid] = c
            work.append((v, c))
            return c
        return v

    res = _alloc_shallow(root)
    while work:
        src, dst = work.pop()
        ts = type(src)
        if ts is _RilArr or ts is _RilTup:
            dst.items = [_alloc_shallow(el) for el in src.items]
        elif ts is _RilSliceView:
            dst.items = [_alloc_shallow(src.get_elem(src.off + i)) for i in range(src.length)]
        elif ts is _RilRec:
            dst.fields = [_alloc_shallow(el) for el in src.fields]
        elif ts is _RilSum:
            dst.payloads = [_alloc_shallow(el) for el in src.payloads]
        elif ts is _RilMap:
            dst.entries = [[_alloc_shallow(k), _alloc_shallow(v)] for k, v in src.entries]
    return res


def _format_f64(v: float) -> str:
    if math.isnan(v):
        return "NaN"
    if math.isinf(v):
        return "inf" if v > 0 else "-inf"
    if v == 0.0:
        return "-0.0" if math.copysign(1.0, v) < 0 else "0.0"
    s = repr(v)
    if "." not in s and "e" not in s and "E" not in s:
        s += ".0"
    return s


_LITERAL_ESCAPES = {
    ord("\\"): "\\\\",
    ord('"'): '\\"',
    10: "\\n",
    13: "\\r",
    9: "\\t",
    0: "\\0",
}
_STR_ESCAPES = {
    **{c: f"\\u{{{c:x}}}" for c in (*range(32), *range(127, 160))},
    **_LITERAL_ESCAPES,
    ord("{"): "{{",
    ord("}"): "}}",
}


def _inspect_str(rt: _RuntimeLike, root: Any) -> str:
    # Iterative formatting using explicit frame stack
    visited: set[int] = set()

    def _fmt(v: Any, depth: int) -> str:
        v = _unwrap_draft(v)
        if v is _UNIT:
            return "()"
        tv = type(v)
        if tv is bool:
            return "true" if v else "false"
        if tv is int:
            return str(v)
        if tv is float:
            return _format_f64(v)
        if tv is _RilStr:
            return f'"{v.v.translate(_STR_ESCAPES)}"'
        if tv is _RilBytes:
            body = "".join(
                _LITERAL_ESCAPES.get(b, chr(b) if 32 <= b <= 126 else f"\\x{b:02x}") for b in v.v
            )
            return 'bytes"' + body + '"'
        if tv is _RilUnitTag:
            return (
                rt.tag_names[v.tag_id] if 0 <= v.tag_id < len(rt.tag_names) else f"Tag#{v.tag_id}"
            )
        if depth > 64 or id(v) in visited:
            return "<cycle>"
        visited.add(id(v))
        try:
            if tv is _RilArr:
                return "[" + ", ".join(_fmt(x, depth + 1) for x in v.items) + "]"
            if tv is _RilSliceView:
                return (
                    "["
                    + ", ".join(_fmt(v.get_elem(v.off + i), depth + 1) for i in range(v.length))
                    + "]"
                )
            if tv is _RilTup:
                inner = ", ".join(_fmt(x, depth + 1) for x in v.items)
                if len(v.items) == 1:
                    inner += ","
                return f"({inner})"
            if tv is _RilRec:
                shape = (
                    rt.record_shapes[v.shape_id] if 0 <= v.shape_id < len(rt.record_shapes) else []
                )
                parts = []
                for idx, fv in enumerate(v.fields):
                    fname = shape[idx][0] if idx < len(shape) else f"_{idx}"
                    parts.append(f"{fname}: {_fmt(fv, depth + 1)}")
                return ".{ " + ", ".join(parts) + " }"
            if tv is _RilSum:
                tname = (
                    rt.tag_names[v.tag_id]
                    if 0 <= v.tag_id < len(rt.tag_names)
                    else f"Tag#{v.tag_id}"
                )
                return f"{tname}(" + ", ".join(_fmt(p, depth + 1) for p in v.payloads) + ")"
            if tv is _RilMap:
                if not v.entries:
                    return "[:]"
                return (
                    "["
                    + ", ".join(
                        f"{_fmt(k, depth + 1)}: {_fmt(val, depth + 1)}" for k, val in v.entries
                    )
                    + "]"
                )
            return str(v)
        finally:
            visited.discard(id(v))

    return _fmt(root, 0)


def _text(rt: _RuntimeLike, v: Any) -> _RilStr:
    v = _unwrap_draft(v)
    if type(v) is _RilStr:
        return v
    if v is _UNIT:
        return _RilStr("()")
    if type(v) is bool:
        return _RilStr("true" if v else "false")
    if type(v) is int:
        return _RilStr(str(v))
    if type(v) is float:
        return _RilStr(_format_f64(v))
    return _RilStr(_inspect_str(rt, v))
