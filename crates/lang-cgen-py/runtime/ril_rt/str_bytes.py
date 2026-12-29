"""UTF-8 string and bytes runtime operations."""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

from .values import (
    _NONE,
    _RilArr,
    _RilBytes,
    _RilSliceView,
    _RilStr,
    _some,
    _text,
    _unwrap_draft,
)
from .vm import _copy_bytes_to_sys_dst, _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _encode_utf8(s: Any) -> _RilBytes:
    raw = _unwrap_draft(s)
    return _RilBytes(raw.v.encode("utf-8"))


def _decode_utf8(b: Any) -> Any:
    raw = _unwrap_draft(b)
    try:
        return _some(_RilStr(raw.v.decode("utf-8")))
    except UnicodeDecodeError:
        return _NONE


def _op_concat(rt: _RilRuntime, a: Any, b: Any) -> _RilStr:
    return _RilStr(_text(rt, a).v + _text(rt, b).v)


def _op_concat_many(rt: _RilRuntime, arr: Any) -> _RilStr:
    a = _unwrap_draft(arr)
    return _RilStr("".join(_text(rt, x).v for x in a.items))


def _op_str_starts_with(rt: _RilRuntime, s: Any, p: Any) -> bool:
    return bool(_unwrap_draft(s).v.startswith(_unwrap_draft(p).v))


def _op_str_ends_with(rt: _RilRuntime, s: Any, p: Any) -> bool:
    return bool(_unwrap_draft(s).v.endswith(_unwrap_draft(p).v))


def _op_str_contains(rt: _RilRuntime, s: Any, p: Any) -> bool:
    return _unwrap_draft(p).v in _unwrap_draft(s).v


def _op_str_index_of(rt: _RilRuntime, s: Any, p: Any) -> Any:
    idx = _unwrap_draft(s).v.find(_unwrap_draft(p).v)
    return _some(idx) if idx >= 0 else _NONE


def _op_str_last_index_of(rt: _RilRuntime, s: Any, p: Any) -> Any:
    idx = _unwrap_draft(s).v.rfind(_unwrap_draft(p).v)
    return _some(idx) if idx >= 0 else _NONE


def _op_str_trim(rt: _RilRuntime, s: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(s).v.strip())


def _op_str_trim_start(rt: _RilRuntime, s: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(s).v.lstrip())


def _op_str_trim_end(rt: _RilRuntime, s: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(s).v.rstrip())


def _op_str_split(rt: _RilRuntime, s: Any, sep: Any) -> _RilArr:
    sv = _unwrap_draft(s).v
    pv = _unwrap_draft(sep).v
    if pv == "":
        return _RilArr([_RilStr(ch) for ch in sv])
    return _RilArr([_RilStr(part) for part in sv.split(pv)])


def _op_str_replace(rt: _RilRuntime, s: Any, old: Any, new: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(s).v.replace(_unwrap_draft(old).v, _unwrap_draft(new).v))


def _op_str_join(rt: _RilRuntime, arr: Any, sep: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(sep).v.join(_text(rt, x).v for x in _unwrap_draft(arr).items))


def _op_str_repeat(rt: _RilRuntime, s: Any, n: int) -> _RilStr:
    return _RilStr(_unwrap_draft(s).v * max(0, n))


def _op_str_to_ascii_lower(rt: _RilRuntime, s: Any) -> _RilStr:
    sv = _unwrap_draft(s).v
    return _RilStr("".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in sv))


def _op_str_to_ascii_upper(rt: _RilRuntime, s: Any) -> _RilStr:
    sv = _unwrap_draft(s).v
    return _RilStr("".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in sv))


def _op_str_scalars(rt: _RilRuntime, s: Any) -> _RilArr:
    return _RilArr([ord(c) for c in _unwrap_draft(s).v])


def _op_str_from_scalars(rt: _RilRuntime, arr: Any) -> Any:
    chars = []
    for cp in _unwrap_draft(arr).items:
        if type(cp) is not int or cp < 0 or cp > 0x10FFFF or (0xD800 <= cp <= 0xDFFF):
            return _NONE
        chars.append(chr(cp))
    return _some(_RilStr("".join(chars)))


def _op_str_at(rt: _RilRuntime, s: Any, idx: int) -> int:
    sv = _unwrap_draft(s).v
    if 0 <= idx < len(sv):
        return ord(sv[idx])
    rt.raise_panic("string index out of bounds")
    return 0


def _extract_bytes(arr: Any) -> bytes | None:
    raw = _unwrap_draft(arr)
    if type(raw) is _RilSliceView:
        if raw.kind == "bytes":
            return bytes(raw.target.v[raw.off : raw.off + raw.length])
        out = bytearray()
        for i in range(raw.length):
            b = raw.get_elem(raw.off + i)
            if type(b) is not int or b < 0 or b > 255:
                return None
            out.append(b)
        return bytes(out)
    out = bytearray()
    for b in raw.items:
        if type(b) is not int or b < 0 or b > 255:
            return None
        out.append(b)
    return bytes(out)


def _op_bytes_from_array(rt: _RilRuntime, arr: Any) -> Any:
    raw = _extract_bytes(arr)
    if raw is None:
        return _NONE
    return _some(_RilBytes(raw))


def _op_bytes_from_u8(rt: _RilRuntime, arr: Any) -> _RilBytes:
    raw = _extract_bytes(arr)
    if raw is None:
        rt.raise_panic("Bytes::from_u8 requires U8 values")
        return _RilBytes(b"")
    return _RilBytes(raw)


def _op_bytes_concat_all(rt: _RilRuntime, arr: Any) -> _RilBytes:
    return _RilBytes(b"".join(_unwrap_draft(x).v for x in _unwrap_draft(arr).items))


def _op_bytes_slice_utf8(rt: _RilRuntime, data: Any, lo: int, hi: int) -> Any:
    dv = _unwrap_draft(data).v
    if lo < 0 or hi < lo or hi > len(dv):
        return _RilStr("")
    try:
        return _RilStr(dv[lo:hi].decode("utf-8"))
    except UnicodeDecodeError:
        return _RilStr("")


def _op_bytes_to_hex(rt: _RilRuntime, data: Any) -> _RilStr:
    return _RilStr(_unwrap_draft(data).v.hex())


def _op_bytes_from_hex(rt: _RilRuntime, s: Any) -> Any:
    try:
        return _some(_RilBytes(bytes.fromhex(_unwrap_draft(s).v)))
    except ValueError:
        return _NONE


def _op_sys_str_copy_bytes(rt: _RilRuntime, dst: Any, text: Any) -> int:
    raw = _unwrap_draft(text)
    if type(raw) is not _RilStr:
        return -1
    return _copy_bytes_to_sys_dst(rt, dst, raw.v.encode("utf-8"))


_register_ops(
    concat=_op_concat,
    concat_many=_op_concat_many,
    str_starts_with=_op_str_starts_with,
    str_ends_with=_op_str_ends_with,
    str_contains=_op_str_contains,
    str_index_of=_op_str_index_of,
    str_last_index_of=_op_str_last_index_of,
    str_trim=_op_str_trim,
    str_trim_start=_op_str_trim_start,
    str_trim_end=_op_str_trim_end,
    str_split=_op_str_split,
    str_replace=_op_str_replace,
    str_join=_op_str_join,
    str_repeat=_op_str_repeat,
    str_to_ascii_lower=_op_str_to_ascii_lower,
    str_to_ascii_upper=_op_str_to_ascii_upper,
    str_scalars=_op_str_scalars,
    str_from_scalars=_op_str_from_scalars,
    str_at=_op_str_at,
    bytes_from_array=_op_bytes_from_array,
    bytes_from_u8=_op_bytes_from_u8,
    bytes_concat_all=_op_bytes_concat_all,
    bytes_slice_utf8=_op_bytes_slice_utf8,
    bytes_to_hex=_op_bytes_to_hex,
    bytes_from_hex=_op_bytes_from_hex,
    sys_str_copy_bytes=_op_sys_str_copy_bytes,
)
