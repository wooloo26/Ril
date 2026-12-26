from __future__ import annotations

import math

import pytest

from ril_rt import RilAbortError, _RilRuntime
from ril_rt.values import (
    _NONE,
    _UNIT,
    _UNWIND_PANIC,
    _clone,
    _cmp,
    _eq,
    _f64_eq,
    _inspect_str,
    _int_div,
    _int_rem,
    _int_shl,
    _int_shr,
    _mk_arr,
    _mk_bytes,
    _mk_map,
    _mk_rec,
    _mk_str,
    _mk_sum,
    _mk_tup,
    _ok,
    _some,
    _text,
    _validate_str_utf8,
)


def test_int_arith_truncation_and_shifts() -> None:
    rt = _RilRuntime([], [])
    assert _int_div(rt, -7, 2) == -3
    assert _int_rem(rt, -7, 2) == -1
    assert _int_div(rt, 7, -2) == -3
    assert _int_rem(rt, 7, -2) == 1
    assert _int_shl(rt, 1, 8) == 256
    assert _int_shr(rt, -8, 2) == -2

    _int_div(rt, 5, 0)
    assert rt.fiber.unwind_state == _UNWIND_PANIC


def test_utf8_validation_and_f64_eq() -> None:
    assert _validate_str_utf8("hello 😀")
    assert not _validate_str_utf8("bad_\ud800_surrogate")
    assert _f64_eq(1.5, 1.5)
    assert not _f64_eq(float("nan"), float("nan"))
    assert _f64_eq(-0.0, 0.0)


def test_structural_eq_cmp_and_cyclic_clone() -> None:
    rt = _RilRuntime(["None", "Some", "Ok", "Err"], [[["x", False], ["y", False]]])
    r1 = _mk_rec(0, [1, _mk_str("a")])
    r2 = _mk_rec(0, [1, _mk_str("a")])
    r3 = _mk_rec(0, [2, _mk_str("a")])
    assert _eq(rt, r1, r2)
    assert not _eq(rt, r1, r3)
    assert _cmp(rt, _mk_str("abc"), _mk_str("abd")) < 0
    assert _cmp(rt, _mk_bytes(b"\x01\x02"), _mk_bytes(b"\x01\x03")) < 0
    assert _cmp(rt, 1, 2) < 0
    assert _eq(rt, _mk_tup([1, 2]), _mk_tup([1, 2]))
    assert math.isnan(_cmp(rt, float("nan"), 1.0))
    assert math.isnan(_cmp(rt, float("nan"), float("nan")))

    m1 = _mk_map([[_mk_str("k"), 10], [_mk_str("z"), 20]])
    m2 = _mk_map([[_mk_str("z"), 20], [_mk_str("k"), 10]])
    assert _eq(rt, m1, m2)

    # Cyclic array graph clones cleanly preserving cycle without mutating source
    cyc = _mk_arr([1])
    cyc.items.append(cyc)
    cloned = _clone(rt, cyc)
    assert cloned is not cyc
    assert cloned.items[1] is cloned
    assert cloned.items[0] == 1


def test_inspect_and_text_formatting() -> None:
    rt = _RilRuntime(["None", "Some", "Ok", "Err"], [[["a", False]]])
    assert _text(rt, _mk_str("hi")).v == "hi"
    assert _text(rt, True).v == "true"
    assert _text(rt, False).v == "false"
    assert _text(rt, _UNIT).v == "()"
    assert "Some(42)" in _inspect_str(rt, _some(42))
    assert "None" in _inspect_str(rt, _NONE)
    assert "Ok" in _inspect_str(rt, _ok(_mk_bytes(b"\xab")))
    assert _inspect_str(rt, _mk_sum(1, [math.inf])) == "Some(inf)"

    rt.enter_cleanup()
    with pytest.raises(RilAbortError):
        rt.raise_panic("double_boom")
