"""Python FFI module loader, schema marshaling, and library export wrappers."""

from __future__ import annotations

import importlib
import importlib.util
import math
import pathlib
from typing import TYPE_CHECKING, Any

from .values import (
    _NONE,
    _UNIT,
    RilBoundaryError,
    _err,
    _ok,
    _RilArr,
    _RilBytes,
    _RilMap,
    _RilRec,
    _RilStr,
    _RilSum,
    _RilTup,
    _RilUnitTag,
    _some,
    _unit_tag,
    _unwrap_draft,
    _validate_str_utf8,
)

# @ril-section: ASYNC
from .vm import (
    _register_ops,
    _run_async,
    _run_sync,
)

# @ril-end-section

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _op_ffi_same_handle(rt: _RilRuntime, a: Any, b: Any) -> bool:
    return _unwrap_draft(a) is _unwrap_draft(b)


_register_ops(
    ffi_same_handle=_op_ffi_same_handle,
)


def _load_ffi_module(kind: str, spec: str, base_file: str) -> Any:
    if kind == "import":
        return importlib.import_module(spec)
    path = pathlib.Path(base_file).resolve().parent / spec
    mod_name = f"_ril_ffi_{abs(hash(str(path)))}"
    loader_spec = importlib.util.spec_from_file_location(mod_name, str(path))
    if loader_spec is None or loader_spec.loader is None:
        raise ImportError(f"cannot load companion FFI module {path}")
    mod = importlib.util.module_from_spec(loader_spec)
    loader_spec.loader.exec_module(mod)
    return mod


def _marshal_to_py(
    rt: _RilRuntime,
    val: Any,
    schema: dict[str, Any],
    mode: str,
    active_mvs: list[memoryview] | None = None,
) -> Any:
    v = _unwrap_draft(val)
    k = schema["kind"]
    if k == "unit":
        return None
    if k == "bool":
        return bool(v)
    if k == "int":
        return int(v)
    if k == "f64":
        return float(v)
    if k == "str":
        return v.v
    if k == "bytes":
        # Zero-copy immutable Python `bytes`!
        return v.v
    if k == "buffer":
        backing = (
            rt._sys_buf_hooks.get_backing(rt, int(v)) if rt._sys_buf_hooks is not None else None
        )
        if backing is None:
            return v
        mv = memoryview(backing)
        if mode != "mut":
            mv = mv.toreadonly()
        if active_mvs is not None:
            active_mvs.append(mv)
        return mv
    if k in ("handle", "opaque", "any"):
        return v
    if k == "option":
        if schema["flatten_null"]:
            if isinstance(v, _RilUnitTag) and v.tag_id == 0:
                return None
            return _marshal_to_py(rt, v.payloads[0], schema["inner"], mode)
        if isinstance(v, _RilUnitTag) and v.tag_id == 0:
            return {"tag": "None"}
        return {"tag": "Some", "value": _marshal_to_py(rt, v.payloads[0], schema["inner"], mode)}
    if k == "result":
        if v.tag_id == 2:
            return {"tag": "Ok", "value": _marshal_to_py(rt, v.payloads[0], schema["ok"], mode)}
        return {"tag": "Err", "value": _marshal_to_py(rt, v.payloads[0], schema["err"], mode)}
    if k == "array":
        items = [_marshal_to_py(rt, el, schema["elem"], schema["elem_mode"]) for el in v.items]
        return items if mode == "mut" else tuple(items)
    if k == "tuple":
        return tuple(
            _marshal_to_py(rt, el, es, "plain")
            for el, es in zip(v.items, schema["elems"], strict=False)
        )
    if k == "map":
        return {
            _marshal_to_py(rt, mk, schema["key"], "plain"): _marshal_to_py(
                rt, mv, schema["val"], schema["val_mode"]
            )
            for mk, mv in v.entries
        }
    if k == "record":
        return {
            f["name"]: _marshal_to_py(rt, fv, f["schema"], f["mode"])
            for f, fv in zip(schema["fields"], v.fields, strict=False)
        }
    if k == "sum":
        for var in schema["variants"]:
            if (isinstance(v, _RilUnitTag) and v.tag_id == var["tag_id"]) or (
                isinstance(v, _RilSum) and v.tag_id == var["tag_id"]
            ):
                if not var["payloads"]:
                    return var["tag"]
                if isinstance(v, _RilSum):
                    if len(var["payloads"]) == 1:
                        return {
                            "tag": var["tag"],
                            "value": _marshal_to_py(rt, v.payloads[0], var["payloads"][0], "plain"),
                        }
                    return {
                        "tag": var["tag"],
                        "value": tuple(
                            _marshal_to_py(rt, p, ps, "plain")
                            for p, ps in zip(v.payloads, var["payloads"], strict=False)
                        ),
                    }
        raise RilBoundaryError("invalid sum variant")
    if k == "lit_union":
        return v.v if isinstance(v, _RilStr) else v
    if k == "callable":
        clo = v
        is_async = schema["is_async"]
        p_specs = schema["params"]
        res_spec = schema["result"]

        if is_async:
            # @ril-section: ASYNC
            async def _async_cb(*py_args: Any) -> Any:
                ril_args = [
                    _marshal_from_py(rt, a, ps["schema"])
                    for a, ps in zip(py_args, p_specs, strict=False)
                ]
                out = await _run_async(rt, clo.fn, clo.env, ril_args)
                return _marshal_to_py(rt, out, res_spec, "plain")

            return _async_cb
            # @ril-end-section
            raise RilBoundaryError("async FFI callback requires ASYNC runtime feature")

        def _sync_cb(*py_args: Any) -> Any:
            ril_args = [
                _marshal_from_py(rt, a, ps["schema"])
                for a, ps in zip(py_args, p_specs, strict=False)
            ]
            out = _run_sync(rt, clo.fn, clo.env, ril_args)
            return _marshal_to_py(rt, out, res_spec, "plain")

        return _sync_cb
    return v


def _marshal_from_py(
    rt: _RilRuntime,
    raw: Any,
    schema: dict[str, Any],
    mode: str = "plain",
    cleanup_bufs: list[tuple[int, memoryview]] | None = None,
) -> Any:
    k = schema["kind"]
    if k == "unit":
        if raw is not None:
            raise RilBoundaryError(f"expected None for (), got {type(raw).__name__}")
        return _UNIT
    if k == "bool":
        if type(raw) is not bool:
            raise RilBoundaryError(f"expected bool, got {type(raw).__name__}")
        return raw
    if k == "int":
        # CRITICAL: reject bool (`isinstance(True, int)` is True in Python!)
        if type(raw) is not int:
            raise RilBoundaryError(f"expected int (not bool), got {type(raw).__name__}")
        lo = schema["min"]
        hi = schema["max"]
        if lo is not None and raw < lo:
            raise RilBoundaryError(f"int {raw} below minimum {lo}")
        if hi is not None and raw > hi:
            raise RilBoundaryError(f"int {raw} above maximum {hi}")
        return raw
    if k == "f64":
        if type(raw) is float:
            fv = raw
        elif type(raw) is int:
            fv = float(raw)
        else:
            raise RilBoundaryError(f"expected float, got {type(raw).__name__}")
        if schema["finite"] and (math.isnan(fv) or math.isinf(fv)):
            raise RilBoundaryError("expected finite f64")
        if schema["non_nan"] and math.isnan(fv):
            raise RilBoundaryError("expected non-NaN f64")
        if schema["min"] is not None and fv < schema["min"]:
            raise RilBoundaryError(f"f64 {fv} below minimum {schema['min']}")
        if schema["max"] is not None and fv > schema["max"]:
            raise RilBoundaryError(f"f64 {fv} above maximum {schema['max']}")
        return fv
    if k == "str":
        if type(raw) is not str:
            raise RilBoundaryError(f"expected str, got {type(raw).__name__}")
        if not _validate_str_utf8(raw):
            raise RilBoundaryError("str contains invalid UTF-8 lone surrogate")
        return _RilStr(raw)
    if k == "bytes":
        if type(raw) is bytes:
            # Zero-copy immutable `bytes`!
            return _RilBytes(raw)
        if type(raw) is memoryview:
            # Zero-copy ONLY when backing object is immutable `bytes` covering exact slice
            if (
                type(raw.obj) is bytes
                and raw.c_contiguous
                and raw.itemsize == 1
                and raw.nbytes == len(raw.obj)
            ):
                return _RilBytes(raw.obj)
            return _RilBytes(bytes(raw))
        if isinstance(raw, bytearray):
            return _RilBytes(bytes(raw))
        raise RilBoundaryError(f"expected bytes or memoryview, got {type(raw).__name__}")
    if k == "buffer":
        if rt._sys_buf_hooks is None:
            raise RilBoundaryError("Sys::Buffer FFI requires SYS_BUF runtime feature")
        hid, mv = rt._sys_buf_hooks.wrap_inbound(rt, raw, schema["elem_kind"], mode == "mut")
        if cleanup_bufs is not None:
            cleanup_bufs.append((hid, mv))
        return hid
    if k in ("handle", "opaque", "any"):
        return raw
    if k == "option":
        if schema["flatten_null"]:
            if raw is None:
                return _NONE
            return _some(_marshal_from_py(rt, raw, schema["inner"]))
        if isinstance(raw, dict):
            tag = raw.get("tag")
            if tag == "None":
                return _NONE
            if tag == "Some" and "value" in raw:
                return _some(_marshal_from_py(rt, raw["value"], schema["inner"]))
        raise RilBoundaryError("expected Option value")
    if k == "result":
        if schema["is_ffi_error"]:
            return _ok(_marshal_from_py(rt, raw, schema["ok"]))
        if isinstance(raw, dict) and raw.get("tag") in ("Ok", "Err"):
            if raw["tag"] == "Ok":
                return _ok(_marshal_from_py(rt, raw["value"], schema["ok"]))
            return _err(_marshal_from_py(rt, raw["value"], schema["err"]))
        raise RilBoundaryError("expected Result dict")
    if k == "array":
        if not isinstance(raw, (list, tuple)):
            raise RilBoundaryError(f"expected sequence, got {type(raw).__name__}")
        flen = schema["fixed_len"]
        if flen is not None and len(raw) != flen:
            raise RilBoundaryError(f"expected array of length {flen}, got {len(raw)}")
        return _RilArr([_marshal_from_py(rt, el, schema["elem"]) for el in raw])
    if k == "tuple":
        if not isinstance(raw, (list, tuple)) or len(raw) != len(schema["elems"]):
            raise RilBoundaryError("tuple length mismatch")
        return _RilTup(
            [_marshal_from_py(rt, el, es) for el, es in zip(raw, schema["elems"], strict=False)]
        )
    if k == "map":
        if not isinstance(raw, dict):
            raise RilBoundaryError(f"expected dict, got {type(raw).__name__}")
        entries = [
            [_marshal_from_py(rt, mk, schema["key"]), _marshal_from_py(rt, mv, schema["val"])]
            for mk, mv in raw.items()
        ]
        return _RilMap(entries)
    if k == "record":
        if not isinstance(raw, dict):
            raise RilBoundaryError(f"expected dict for record, got {type(raw).__name__}")
        fields = []
        for f in schema["fields"]:
            if f["name"] not in raw:
                raise RilBoundaryError(f"missing record field {f['name']!r}")
            fields.append(_marshal_from_py(rt, raw[f["name"]], f["schema"]))
        return _RilRec(schema["shape_id"], fields)
    if k == "sum":
        if type(raw) is str:
            for var in schema["variants"]:
                if var["tag"] == raw and not var["payloads"]:
                    return _unit_tag(var["tag_id"])
            raise RilBoundaryError(f"unknown sum tag {raw!r}")
        if isinstance(raw, dict) and "tag" in raw:
            tag = raw["tag"]
            for var in schema["variants"]:
                if var["tag"] == tag:
                    if not var["payloads"]:
                        return _unit_tag(var["tag_id"])
                    val = raw.get("value")
                    if len(var["payloads"]) == 1:
                        return _RilSum(
                            var["tag_id"], [_marshal_from_py(rt, val, var["payloads"][0])]
                        )
                    if not isinstance(val, (list, tuple)) or len(val) != len(var["payloads"]):
                        raise RilBoundaryError("sum payload arity mismatch")
                    return _RilSum(
                        var["tag_id"],
                        [
                            _marshal_from_py(rt, p, ps)
                            for p, ps in zip(val, var["payloads"], strict=False)
                        ],
                    )
        raise RilBoundaryError("invalid sum value")
    if k == "lit_union":
        for lt, lv in schema["lits"]:
            if lt == "bool" and type(raw) is bool and raw == lv:
                return raw
            if lt == "int" and type(raw) is int and raw == lv:
                return raw
            if lt == "str" and type(raw) is str and raw == lv:
                return _RilStr(raw)
        raise RilBoundaryError(f"value {raw!r} not in literal union")
    return raw


def _make_ffi_error(rt: _RilRuntime, kind: str, name: str, msg: str) -> _RilSum:
    if kind == "HostThrow":
        tid = rt.tag_id("HostThrow")
        shape_id = 0
        for idx, shape in enumerate(rt.record_shapes):
            if len(shape) == 2 and shape[0][0] == "message" and shape[1][0] == "name":
                shape_id = idx
                break
        return _err(_RilSum(tid, [_RilRec(shape_id, [_RilStr(msg), _RilStr(name)])]))
    tid = rt.tag_id("TypeMismatch")
    shape_id = 0
    for idx, shape in enumerate(rt.record_shapes):
        if (
            len(shape) == 3
            and shape[0][0] == "actual"
            and shape[1][0] == "expected"
            and shape[2][0] == "path"
        ):
            shape_id = idx
            break
    return _err(_RilSum(tid, [_RilRec(shape_id, [_RilStr(msg), _RilStr(name), _RilStr("$")])]))


def _commit_mut_shadows(rt: _RilRuntime, shadows: list[tuple[Any, Any, dict[str, Any]]]) -> None:
    # Two-phase commit: validate ALL shadows first, then apply atomically
    converted = []
    for orig, py_val, schema in shadows:
        converted.append((orig, _marshal_from_py(rt, py_val, schema), schema))
    for orig, new_val, schema in converted:
        target = _unwrap_draft(orig)
        k = schema["kind"]
        if k == "array":
            target.items[:] = new_val.items
        elif k == "record":
            target.fields[:] = new_val.fields
        elif k == "map":
            target.entries[:] = new_val.entries


def _ffi_call(rt: _RilRuntime, meta: dict[str, Any], host_fn: Any, args: list[Any]) -> Any:
    if host_fn is None:
        msg = f"missing Python FFI host function {meta['symbol']!r}"
        if meta["returns_ffi_error"]:
            return _make_ffi_error(rt, "HostThrow", "AttributeError", msg)
        return rt.raise_panic(msg)
    py_args = []
    mut_shadows: list[tuple[Any, Any, dict[str, Any]]] = []
    active_mvs: list[memoryview] = []
    for arg, pmeta in zip(args, meta["params"], strict=False):
        py_val = _marshal_to_py(rt, arg, pmeta["schema"], pmeta["mode"], active_mvs)
        py_args.append(py_val)
        if pmeta["mode"] == "mut" and pmeta["schema"]["kind"] != "buffer":
            mut_shadows.append((arg, py_val, pmeta["schema"]))

    def _release_mvs() -> None:
        for mv in active_mvs:
            try:
                mv.release()
            except Exception:
                pass
        active_mvs.clear()

    def _finish(raw_ret: Any) -> Any:
        try:
            _commit_mut_shadows(rt, mut_shadows)
            return _marshal_from_py(rt, raw_ret, meta["result"])
        except RilBoundaryError as exc:
            if meta["returns_ffi_error"]:
                return _make_ffi_error(rt, "TypeMismatch", "contract", str(exc))
            return rt.raise_panic(f"FFI boundary violation in {meta['ril_name']}: {exc}")

    if meta["is_async"]:

        async def _run_coro() -> Any:
            try:
                raw_ret = await host_fn(*py_args)
            except Exception as exc:
                if meta["returns_ffi_error"]:
                    return _make_ffi_error(rt, "HostThrow", type(exc).__name__, str(exc))
                return rt.raise_panic(f"FFI host error in {meta['ril_name']}: {exc}")
            finally:
                _release_mvs()
            return _finish(raw_ret)

        return _run_coro()

    try:
        raw_ret = host_fn(*py_args)
    except Exception as exc:
        if meta["returns_ffi_error"]:
            return _make_ffi_error(rt, "HostThrow", type(exc).__name__, str(exc))
        return rt.raise_panic(f"FFI host error in {meta['ril_name']}: {exc}")
    finally:
        _release_mvs()
    return _finish(raw_ret)


def _wrap_export(rt: _RilRuntime, fn: Any, meta: dict[str, Any]) -> Any:
    p_specs = meta["params"]
    res_spec = meta["result"]

    def _cleanup_inbound(bufs: list[tuple[int, memoryview]]) -> None:
        for hid, mv in bufs:
            if rt._sys_buf_hooks is not None:
                rt._sys_buf_hooks.release_inbound(rt, hid, mv)
            else:
                try:
                    mv.release()
                except Exception:
                    pass

    # @ril-section: ASYNC
    if meta["is_async"]:

        async def _exported_async(*py_args: Any) -> Any:
            if len(py_args) != len(p_specs):
                raise RilBoundaryError(
                    f"{meta['name']} expects {len(p_specs)} arguments, got {len(py_args)}"
                )
            inbound_bufs: list[tuple[int, memoryview]] = []
            try:
                ril_args = [
                    _marshal_from_py(rt, a, ps["schema"], ps["mode"], inbound_bufs)
                    for a, ps in zip(py_args, p_specs, strict=False)
                ]
                out = await _run_async(rt, fn, _UNIT, ril_args)
                return _marshal_to_py(rt, out, res_spec, "plain")
            finally:
                _cleanup_inbound(inbound_bufs)

        _exported_async.__name__ = meta["name"]
        return _exported_async
    # @ril-end-section

    def _exported_sync(*py_args: Any) -> Any:
        if len(py_args) != len(p_specs):
            raise RilBoundaryError(
                f"{meta['name']} expects {len(p_specs)} arguments, got {len(py_args)}"
            )
        inbound_bufs: list[tuple[int, memoryview]] = []
        try:
            ril_args = [
                _marshal_from_py(rt, a, ps["schema"], ps["mode"], inbound_bufs)
                for a, ps in zip(py_args, p_specs, strict=False)
            ]
            out = _run_sync(rt, fn, _UNIT, ril_args)
            return _marshal_to_py(rt, out, res_spec, "plain")
        finally:
            _cleanup_inbound(inbound_bufs)

    _exported_sync.__name__ = meta["name"]
    return _exported_sync
