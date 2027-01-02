from __future__ import annotations

import math

from ril_rt import _RilRuntime
from ril_rt.math_fmt import (
    _f32,
    _f32_from_bits,
    _f32_to_bits,
    _f64_div,
    _f64_from_bits,
    _f64_rem,
    _f64_to_bits,
    _math_ln,
    _math_round,
    _op_format_int_radix,
    _op_parse_int_radix,
    _op_trunc,
    _parse_f32,
    _parse_f64,
)
from ril_rt.str_bytes import (
    _decode_utf8,
    _encode_utf8,
    _op_bytes_concat_all,
    _op_bytes_from_array,
    _op_bytes_from_hex,
    _op_bytes_from_u8,
    _op_bytes_slice_utf8,
    _op_bytes_to_hex,
    _op_concat,
    _op_str_from_scalars,
    _op_str_index_of,
    _op_str_last_index_of,
    _op_str_replace,
    _op_str_scalars,
    _op_str_split,
    _op_str_to_ascii_lower,
    _op_str_to_ascii_upper,
    _op_str_trim,
)
from ril_rt.values import _NONE, _mk_arr, _mk_bytes, _mk_str


def test_ieee_zero_divisors_log_and_nan_payloads() -> None:
    assert _f64_div(1.0, 0.0) == math.inf
    assert _f64_div(1.0, -0.0) == -math.inf
    assert _f64_div(-1.0, -0.0) == math.inf
    assert math.isnan(_f64_div(-0.0, 0.0))
    assert math.isnan(_f64_div(math.nan, -0.0))
    assert _math_ln(-0.0) == -math.inf
    assert math.isnan(_math_ln(-1.0))
    assert _f32_to_bits(_f32_from_bits(0x7FC01234)) == 0x7FC01234
    assert _f64_to_bits(_f64_from_bits(0x7FF800000000ABCD)) == 0x7FF800000000ABCD


def test_math_bitcasts_and_parsing() -> None:
    rt = _RilRuntime([], [])
    assert _math_round(2.5) == 3.0
    assert _math_round(-2.5) == -3.0
    assert _f64_rem(7.5, 2.0) == 1.5
    assert _f32_from_bits(_f32_to_bits(-3.25)) == _f32(-3.25)
    assert _f64_from_bits(_f64_to_bits(123.75)) == 123.75

    assert _parse_f64(_mk_str("3.5")).payloads[0] == 3.5
    assert _parse_f64(_mk_str("not_a_float")) is _NONE
    assert _parse_f32(_mk_str("-1.25")).payloads[0] == -1.25

    assert _op_trunc(rt, -2.9).payloads[0] == -2
    assert _op_trunc(rt, math.nan) is _NONE
    assert _op_parse_int_radix(rt, _mk_str("deadbeef"), 16).payloads[0] == 0xDEADBEEF
    assert _op_parse_int_radix(rt, _mk_str("1_000"), 10) is _NONE
    assert _op_format_int_radix(rt, -255, 16).v == "-ff"


def test_unicode_strings_and_bytes() -> None:
    rt = _RilRuntime([], [])
    s = _mk_str("😀a😀b")
    assert _op_str_index_of(rt, s, _mk_str("b")).payloads[0] == 3
    assert _op_str_last_index_of(rt, s, _mk_str("😀")).payloads[0] == 2
    assert _op_str_trim(rt, _mk_str("\u0085 ok \u3000")).v == "ok"
    assert _op_str_replace(rt, _mk_str("😀a"), _mk_str(""), _mk_str("-")).v == "-😀-a-"
    assert _op_str_to_ascii_lower(rt, _mk_str("AbC-İ")).v == "abc-İ"
    assert _op_str_to_ascii_upper(rt, _mk_str("aBc")).v == "ABC"
    assert [x.v for x in _op_str_split(rt, _mk_str("a,b,c"), _mk_str(",")).items] == [
        "a",
        "b",
        "c",
    ]
    assert _op_concat(rt, _mk_str("x="), 42).v == "x=42"

    scalars = _op_str_scalars(rt, _mk_str("A😀"))
    assert scalars.items == [65, 0x1F600]
    assert _op_str_from_scalars(rt, scalars).payloads[0].v == "A😀"
    assert _op_str_from_scalars(rt, _mk_arr([0xD800])) is _NONE

    raw = _encode_utf8(_mk_str("hi😀"))
    assert _decode_utf8(raw).payloads[0].v == "hi😀"
    assert _decode_utf8(_mk_bytes(b"\xff\xfe")) is _NONE
    assert _op_bytes_from_array(rt, _mk_arr([65, 66])).payloads[0].v == b"AB"
    assert _op_bytes_from_array(rt, _mk_arr([256])) is _NONE
    assert _op_bytes_from_u8(rt, _mk_arr([72, 105])).v == b"Hi"
    from ril_rt.collections import _op_slice_view_from_bytes

    bview = _op_slice_view_from_bytes(rt, _mk_bytes(b"XYZ"))
    assert _op_bytes_from_u8(rt, bview).v == b"XYZ"
    assert _op_bytes_from_array(rt, bview).payloads[0].v == b"XYZ"
    joined = _op_bytes_concat_all(rt, _mk_arr([_mk_bytes(b"Hi"), _mk_bytes(b"!")]))
    assert _op_bytes_to_hex(rt, joined).v == "486921"
    assert _op_bytes_from_hex(rt, _mk_str("4869")).payloads[0].v == b"Hi"
    assert _op_bytes_slice_utf8(rt, _mk_bytes(b"hello-ril"), 6, 9).v == "ril"
