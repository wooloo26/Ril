"""Float math, IEEE-754 bitcasts, and numeric parsing/formatting."""

from __future__ import annotations

import math
import struct
from fractions import Fraction
from typing import TYPE_CHECKING, Any

from .values import _NONE, _RilStr, _some, _unwrap_draft
from .vm import _copy_bytes_to_sys_dst, _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _math_round(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    # Ril Math::round uses round-half-away-from-zero (matching Rust f64::round)
    if x >= 0.0:
        return math.floor(x + 0.5)
    return math.ceil(x - 0.5)


def _math_asin(x: float) -> float:
    if math.isnan(x) or x < -1.0 or x > 1.0:
        return float("nan")
    return math.asin(x)


def _math_acos(x: float) -> float:
    if math.isnan(x) or x < -1.0 or x > 1.0:
        return float("nan")
    return math.acos(x)


def _math_atan(x: float) -> float:
    return math.atan(x)


def _math_ln(x: float) -> float:
    if x < 0.0:
        return math.nan
    if x == 0.0:
        return -math.inf
    return math.log(x)


def _math_log2(x: float) -> float:
    if math.isnan(x) or x < 0.0:
        return float("nan")
    if x == 0.0:
        return float("-inf")
    return math.log2(x)


def _math_log10(x: float) -> float:
    if math.isnan(x) or x < 0.0:
        return float("nan")
    if x == 0.0:
        return float("-inf")
    return math.log10(x)


def _math_hypot(x: float, y: float) -> float:
    return math.hypot(x, y)


def _math_sinh(x: float) -> float:
    if math.isnan(x) or math.isinf(x):
        return x
    try:
        return math.sinh(x)
    except OverflowError:
        return float("-inf") if x < 0.0 else float("inf")


def _math_cosh(x: float) -> float:
    if math.isnan(x):
        return x
    if math.isinf(x):
        return float("inf")
    try:
        return math.cosh(x)
    except OverflowError:
        return float("inf")


def _math_tanh(x: float) -> float:
    return math.tanh(x)


def _fraction_to_f32(f: Fraction) -> float:
    if f == 0:
        return 0.0
    neg = f < 0
    num = -f.numerator if neg else f.numerator
    den = f.denominator
    exp = num.bit_length() - den.bit_length()
    if (num << max(0, -exp)) < (den << max(0, exp)):
        exp -= 1
    if exp > 127:
        return float("-inf") if neg else float("inf")
    if exp >= -126:
        shift = 23 - exp
        if shift >= 0:
            q, r = divmod(num << shift, den)
        else:
            q, r = divmod(num, den << (-shift))
        twice_r = r << 1
        if twice_r > den or (twice_r == den and (q & 1) != 0):
            q += 1
        if q == (1 << 24):
            q >>= 1
            exp += 1
        if exp > 127:
            return float("-inf") if neg else float("inf")
        bits = ((1 << 31) if neg else 0) | ((exp + 127) << 23) | (q & 0x7FFFFF)
        return _f32_from_bits(bits)
    q, r = divmod(num << 149, den)
    twice_r = r << 1
    if twice_r > den or (twice_r == den and (q & 1) != 0):
        q += 1
    bits = ((1 << 31) if neg else 0) | q
    return _f32_from_bits(bits)


def _math_fma(a: float, b: float, c: float) -> float:
    if not (math.isfinite(a) and math.isfinite(b) and math.isfinite(c)) or a == 0.0 or b == 0.0:
        return a * b + c
    res = Fraction(a) * Fraction(b) + Fraction(c)
    if res == 0:
        return 0.0
    try:
        return float(res)
    except OverflowError:
        return float("-inf") if res < 0 else float("inf")


def _math_fma_f32(a: float, b: float, c: float) -> float:
    fa = _f32(a)
    fb = _f32(b)
    fc = _f32(c)
    if (
        not (math.isfinite(fa) and math.isfinite(fb) and math.isfinite(fc))
        or fa == 0.0
        or fb == 0.0
    ):
        return _f32(fa * fb + fc)
    res = Fraction(fa) * Fraction(fb) + Fraction(fc)
    return _fraction_to_f32(res)


def _f64_div(a: float, b: float) -> float:
    # Python raises for both signs of zero. Ril follows IEEE 754.
    if b != 0.0:
        return a / b
    if a == 0.0 or math.isnan(a):
        return math.nan
    return math.copysign(math.inf, a) * math.copysign(1.0, b)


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


def _format_float_ascii(x: float) -> bytes:
    if math.isnan(x):
        return b"NaN"
    if math.isinf(x):
        return b"-inf" if x < 0.0 else b"inf"
    if x == 0.0:
        return b"-0" if math.copysign(1.0, x) < 0.0 else b"0"
    s = repr(x)
    if s.endswith(".0") and "e" not in s and "E" not in s:
        s = s[:-2]
    return s.encode("ascii")


def _op_sys_format_f64(rt: _RilRuntime, dst: Any, x: float) -> int:
    return _copy_bytes_to_sys_dst(rt, dst, _format_float_ascii(float(x)))


def _op_sys_format_f32(rt: _RilRuntime, dst: Any, x: float) -> int:
    return _copy_bytes_to_sys_dst(rt, dst, _format_float_ascii(_f32(float(x))))


_register_ops(
    trunc=_op_trunc,
    parse_int_radix=_op_parse_int_radix,
    format_int_radix=_op_format_int_radix,
    sys_format_f64=_op_sys_format_f64,
    sys_format_f32=_op_sys_format_f32,
)
