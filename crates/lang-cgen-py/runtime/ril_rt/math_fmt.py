"""Float math, IEEE-754 bitcasts, and numeric parsing/formatting."""

from __future__ import annotations

import math
import struct
from typing import TYPE_CHECKING, Any

from .values import _NONE, _RilStr, _some, _unwrap_draft
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _math_round(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    # Ril Math::round uses round-half-away-from-zero (matching Rust f64::round)
    if x >= 0.0:
        return math.floor(x + 0.5)
    return math.ceil(x - 0.5)


def _f64_rem(a: float, b: float) -> float:
    if math.isnan(a) or math.isnan(b) or math.isinf(a) or b == 0.0:
        return float("nan")
    return math.fmod(a, b)


def _f64_sqrt(x: float) -> float:
    if math.isnan(x) or x < 0.0:
        return float("nan")
    return math.sqrt(x)


def _f64_floor(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    return float(math.floor(x))


def _f64_ceil(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    return float(math.ceil(x))


def _f64_trunc(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    return float(math.trunc(x))


def _f32(x: float) -> float:
    if math.isnan(x):
        return float("nan")
    if math.isinf(x):
        return x
    try:
        return float(struct.unpack("<f", struct.pack("<f", float(x)))[0])
    except OverflowError:
        return float("-inf") if x < 0.0 else float("inf")


def _f32_to_bits(x: float) -> int:
    return int(struct.unpack("<I", struct.pack("<f", _f32(x)))[0])


def _f32_from_bits(u: int) -> float:
    return float(struct.unpack("<f", struct.pack("<I", int(u) & 0xFFFFFFFF))[0])


def _f64_to_bits(x: float) -> int:
    return int(struct.unpack("<Q", struct.pack("<d", float(x)))[0])


def _f64_from_bits(u: int) -> float:
    return float(struct.unpack("<d", struct.pack("<Q", int(u) & 0xFFFFFFFFFFFFFFFF))[0])


def _parse_f64(s: Any) -> Any:
    raw = _unwrap_draft(s)
    if type(raw) is not _RilStr:
        return _NONE
    txt = raw.v.strip()
    if not txt or "_" in txt:
        return _NONE
    try:
        val = float(txt)
        if math.isnan(val):
            return _NONE
        return _some(val)
    except ValueError:
        return _NONE


def _parse_f32(s: Any) -> Any:
    raw = _unwrap_draft(s)
    if type(raw) is not _RilStr:
        return _NONE
    txt = raw.v
    if not txt or any(ch.isspace() for ch in txt):
        return _NONE
    try:
        val = _f32(float(txt))
        if not math.isfinite(val):
            return _NONE
        return _some(val)
    except ValueError:
        return _NONE


def _op_trunc(rt: _RilRuntime, v: Any) -> Any:
    if math.isnan(v) or math.isinf(v):
        return _NONE
    return _some(math.trunc(v))


def _op_parse_int_radix(rt: _RilRuntime, s: Any, radix: int) -> Any:
    raw = _unwrap_draft(s)
    if type(raw) is not _RilStr or radix < 2 or radix > 36:
        return _NONE
    txt = raw.v.strip()
    if not txt or "_" in txt:
        return _NONE
    try:
        return _some(int(txt, radix))
    except ValueError:
        return _NONE


def _op_format_int_radix(rt: _RilRuntime, n: int, radix: int) -> _RilStr:
    if radix < 2 or radix > 36:
        rt.raise_panic("invalid radix")
        return _RilStr("")
    if n == 0:
        return _RilStr("0")
    neg = n < 0
    x = -n if neg else n
    digits = "0123456789abcdefghijklmnopqrstuvwxyz"
    chars = []
    while x > 0:
        chars.append(digits[x % radix])
        x //= radix
    if neg:
        chars.append("-")
    chars.reverse()
    return _RilStr("".join(chars))


_register_ops(
    trunc=_op_trunc,
    parse_int_radix=_op_parse_int_radix,
    format_int_radix=_op_format_int_radix,
)
