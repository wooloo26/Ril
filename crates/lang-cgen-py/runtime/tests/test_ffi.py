from __future__ import annotations

import array
import asyncio
from collections.abc import Generator
from typing import Any

import pytest

from ril_rt import RilBoundaryError, _RilRuntime
from ril_rt.ffi import _ffi_call, _marshal_from_py, _marshal_to_py, _wrap_export
from ril_rt.sys_buf import _op_sys_buf_alloc, _op_sys_buf_free, _op_sys_buf_get, _op_sys_buf_set
from ril_rt.values import _UNIT, _mk_arr, _mk_bytes, _mk_str


def test_ffi_marshal_guards_and_mut_rollback() -> None:
    rt = _RilRuntime(["None", "Some", "Ok", "Err", "TypeMismatch", "HostThrow"], [])

    int_schema: dict[str, Any] = {"kind": "int", "min": 0, "max": 100}
    assert _marshal_from_py(rt, 42, int_schema) == 42
    # Python bool is a subclass of int and must be rejected!
    with pytest.raises(RilBoundaryError):
        _marshal_from_py(rt, True, int_schema)
    with pytest.raises(RilBoundaryError):
        _marshal_from_py(rt, 101, int_schema)

    str_schema: dict[str, Any] = {"kind": "str"}
    with pytest.raises(RilBoundaryError):
        _marshal_from_py(rt, "bad_\ud800", str_schema)

    # Zero-copy bytes passthrough
    raw = b"zero_copy"
    bval = _marshal_from_py(rt, raw, {"kind": "bytes"})
    assert bval.v is raw
    assert _marshal_to_py(rt, _mk_bytes(raw), {"kind": "bytes"}, "plain") is raw

    # Mut array rolls back atomically on host throw
    xs = _mk_arr([1, 2, 3])

    def mut_throw(items: list[int]) -> None:
        items[0] = 999
        raise RuntimeError("boom")

    res = _ffi_call(
        rt,
        {
            "ril_name": "mut_throw",
            "symbol": "mut_throw",
            "is_async": False,
            "returns_ffi_error": True,
            "params": [
                {
                    "name": "xs",
                    "mode": "mut",
                    "schema": {"kind": "array", "elem_mode": "plain", "elem": int_schema},
                }
            ],
            "result": {
                "kind": "result",
                "is_ffi_error": True,
                "ok": {"kind": "unit"},
                "err": {"kind": "any"},
            },
        },
        mut_throw,
        [xs],
    )
    assert res.tag_id == 3  # Err(HostThrow)
    assert xs.items == [1, 2, 3]


def test_ffi_sys_buffer_memoryview_and_wrap_export() -> None:
    rt = _RilRuntime(["None", "Some", "Ok", "Err"], [])

    # Outbound Sys::Buffer<f32> -> writable memoryview, released on call exit
    buf = _op_sys_buf_alloc(rt, 3, 1.0, 4, 6)
    stashed: list[memoryview] = []

    def scale(mv: memoryview) -> None:
        assert not mv.readonly
        assert mv.format == "f"
        stashed.append(mv)
        mv_f32: Any = mv
        for i in range(len(mv)):
            mv_f32[i] = mv_f32[i] * 2.0

    _ffi_call(
        rt,
        {
            "ril_name": "scale",
            "symbol": "scale",
            "is_async": False,
            "returns_ffi_error": False,
            "params": [
                {"name": "b", "mode": "mut", "schema": {"kind": "buffer", "elem_kind": "f32"}}
            ],
            "result": {"kind": "unit"},
        },
        scale,
        [buf],
    )
    assert _op_sys_buf_get(rt, buf, 0) == 2.0
    # Memoryview must be released after host call returns
    with pytest.raises(ValueError, match="released"):
        _ = stashed[0][0]
    _op_sys_buf_free(rt, buf)

    # Inbound exported function with zero-copy array('f')
    def double_fn(r: _RilRuntime, _env: Any, h: int) -> Generator[Any, Any, Any]:
        yield from ()
        for i in range(2):
            _op_sys_buf_set(r, h, i, _op_sys_buf_get(r, h, i) * 2.0)
        return _UNIT

    exported = _wrap_export(
        rt,
        double_fn,
        {
            "name": "double_buf",
            "is_async": False,
            "params": [
                {"name": "b", "mode": "mut", "schema": {"kind": "buffer", "elem_kind": "f32"}}
            ],
            "result": {"kind": "unit"},
        },
    )
    samples = array.array("f", [1.5, -3.0])
    exported(samples)
    assert list(samples) == [3.0, -6.0]

    # Async export wrapper
    def async_echo(_r: _RilRuntime, _env: Any, s: Any) -> Generator[Any, Any, Any]:
        yield from ()
        return _mk_str(s.v + "!")

    exp_async = _wrap_export(
        rt,
        async_echo,
        {
            "name": "echo_async",
            "is_async": True,
            "params": [{"name": "s", "mode": "plain", "schema": {"kind": "str"}}],
            "result": {"kind": "str"},
        },
    )
    assert asyncio.run(exp_async("hi")) == "hi!"
