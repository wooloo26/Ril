# Auto-embedded Ril Python 3.10+ Runtime
from __future__ import annotations

# @ril-section: SYS_BUF
import array as _array
# @ril-end-section
# @ril-section: ASYNC
import asyncio
import inspect as _py_inspect
# @ril-end-section
# @ril-section: NET
import errno as _errno
import socket
# @ril-end-section
# @ril-section: FFI
import importlib
import importlib.util
# @ril-end-section
import math
# @ril-section: OS_HOST
import os
import shutil
import subprocess
import tempfile
# @ril-end-section
# @ril-section: OS_HOST | FFI
import pathlib
# @ril-end-section
import sys
# @ril-section: PAR_SYNC | CONC
import threading
# @ril-end-section
# @ril-section: CONC
import signal as _signal
# @ril-end-section
# @ril-section: TIME
import time
# @ril-end-section
from typing import Any

_UNIT = object()
_UNWIND_NONE = 0
_UNWIND_PANIC = 1
_UNWIND_ABORT = 2
_UNWIND_OOM = 5

_OP_CALL = 1
_OP_CALL_FN_HANDLER = 2
_OP_WITH_CTL = 3
_OP_PERFORM_CTL = 4
_OP_RESUME_CTL = 5
_OP_ABORT_CTL = 6
_OP_FOREIGN = 7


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
    __slots__ = ("items", "_arena_owner")

    def __init__(self, items: list[Any]) -> None:
        self.items = items
        self._arena_owner: tuple[Any, int] | None = None


# @ril-section: ARENA
class _PyArena:
    __slots__ = ("id", "cap", "used", "fixed")

    def __init__(self, aid: int, cap: int, fixed: bool) -> None:
        self.id = aid
        self.cap = cap
        self.used = 0
        self.fixed = fixed


def _packed_elem_size(kind: int) -> int:
    if kind in (3, 4):
        return 1
    if kind in (5, 6):
        return 2
    if kind in (7, 8, 9):
        return 4
    return 8


def _charge_arena(rt: _RilRuntime, arena: _PyArena | None, nbytes: int) -> bool:
    if arena is None:
        return True
    aligned = (nbytes + 7) & ~7
    nxt = arena.used + aligned
    if arena.fixed and nxt > arena.cap:
        rt.fiber.unwind_state = _UNWIND_OOM
        return False
    arena.used = nxt
    if not arena.fixed and arena.used > arena.cap:
        arena.cap = max(arena.cap * 2, arena.used)
    return True


# @ril-end-section


class _RilTup:
    __slots__ = ("items",)

    def __init__(self, items: list[Any]) -> None:
        self.items = items


class _RilRec:
    __slots__ = ("shape_id", "fields")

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
    __slots__ = ("tag_id", "payloads")

    def __init__(self, tag_id: int, payloads: list[Any]) -> None:
        self.tag_id = tag_id
        self.payloads = payloads


class _RilClo:
    __slots__ = ("fn", "arity", "env")

    def __init__(self, fn: Any, arity: int, env: Any) -> None:
        self.fn = fn
        self.arity = arity
        self.env = env


class _RilDraft:
    __slots__ = ("copy", "active", "origin")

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


# @ril-section: CONC
class _SimContext:
    __slots__ = (
        "rng",
        "now_ms",
        "active_runnable",
        "timers",
        "yields",
        "waiters",
        "pump_scheduled",
        "seq",
    )

    def __init__(self, seed: int, start_ms: int) -> None:
        s = int(seed) & 0xFFFFFFFFFFFFFFFF
        self.rng = s if s != 0 else 1
        self.now_ms = max(0, int(start_ms))
        self.active_runnable = 0
        self.timers: list[tuple[int, int, _FiberState, asyncio.Future[Any]]] = []
        self.yields: list[tuple[_FiberState, asyncio.Future[Any]]] = []
        self.waiters: dict[_FiberState, asyncio.Future[Any]] = {}
        self.pump_scheduled = False
        self.seq = 0

    def next_rand(self) -> int:
        x = self.rng
        if x == 0:
            x = 0x9E3779B97F4A7C15
        x ^= (x >> 12) & 0xFFFFFFFFFFFFFFFF
        x ^= (x << 25) & 0xFFFFFFFFFFFFFFFF
        x ^= (x >> 27) & 0xFFFFFFFFFFFFFFFF
        self.rng = x & 0xFFFFFFFFFFFFFFFF
        return (x * 0x2545F4914F6CDD1D) & 0xFFFFFFFFFFFFFFFF


# @ril-end-section


class _LocalFiber:
    __slots__ = ("fiber",)

    def __init__(self) -> None:
        self.fiber: _FiberState | None = None


class _FiberState:
    __slots__ = (
        "unwind_state",
        "panic_msg",
        "cleanup_depth",
        "handler_stack",
        "active_fn_handlers",
        "saved_unwind",
        "sim_ctx",
        "sim_runnable",
    )

    def __init__(self) -> None:
        self.unwind_state = _UNWIND_NONE
        self.panic_msg: str | None = None
        self.cleanup_depth = 0
        self.handler_stack: list[Any] = []
        self.active_fn_handlers: list[Any] = []
        self.saved_unwind: list[tuple[int, str | None]] = []
        self.sim_ctx: _SimContext | None = None
        self.sim_runnable = False


# @ril-section: SYS_BUF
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
    __slots__ = ("elem_size", "elem_kind", "length", "backing", "values", "record_words")

    def __init__(
        self,
        elem_size: int,
        elem_kind: int,
        length: int,
        backing: Any,
        values: list[Any] | None,
        record_words: int,
    ) -> None:
        self.elem_size = elem_size
        self.elem_kind = elem_kind
        self.length = length
        self.backing = backing
        self.values = values
        self.record_words = record_words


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
# @ril-end-section


class _RilRuntime:
    def __init__(self, tag_names: list[str], record_shapes: list[list[list[Any]]]) -> None:
        self.tag_names = tag_names
        self.record_shapes = record_shapes
        self._tls: Any = _LocalFiber()
        # @ril-section: PAR_SYNC | CONC
        self._tls = threading.local()
        # @ril-end-section
        # @ril-section: OS_HOST
        self._proc_table: dict[int, subprocess.Popen[bytes]] = {}
        self._next_proc_id = 1
        # @ril-end-section
        # @ril-section: NET
        self._net_tcp_streams: dict[int, socket.socket] = {}
        self._net_tcp_listeners: dict[int, socket.socket] = {}
        self._net_udp_sockets: dict[int, socket.socket] = {}
        self._net_unix_streams: dict[int, socket.socket] = {}
        self._net_unix_listeners: dict[int, socket.socket] = {}
        self._next_net_id = 1
        # @ril-end-section
        # @ril-section: TIME
        self._t0_ns = time.monotonic_ns()
        # @ril-end-section
        self._tag_id_by_name = {name: idx for idx, name in enumerate(tag_names)}
        # @ril-section: ARENA
        self._arenas: dict[int, _PyArena] = {}
        self._arena_frames: dict[int, tuple[_PyArena | None, _PyArena, int, bool]] = {}
        self._next_arena_id = 1
        self._active_arena: _PyArena | None = None
        # @ril-end-section
        # @ril-section: ATOMICS
        self._atomics: dict[int, int] = {}
        # @ril-end-section
        # @ril-section: SYS_BUF
        self._sys_bufs: dict[int, _RilSysBuf] = {}
        # @ril-end-section
        # @ril-section: PAR_SYNC
        self._mutexes: dict[int, list[Any]] = {}
        self._channels: dict[int, dict[str, Any]] = {}
        self._shared_cells: dict[int, Any] = {}
        self._shared_cell_lock = threading.Lock()
        # @ril-end-section
        # @ril-section: ATOMICS | PAR_SYNC | SYS_BUF
        self._next_sync_id = 1
        # @ril-end-section
        # @ril-section: CONC
        self._conc_mode: dict[str, Any] = {"kind": "idle", "sim": None}
        self._conc_saved_modes: list[dict[str, Any]] = []
        self._conc_scopes: dict[int, list[int]] = {}
        self._conc_tasks: dict[int, dict[str, Any]] = {}
        self._conc_chans: dict[int, dict[str, Any]] = {}
        self._conc_watches: dict[int, dict[str, Any]] = {}
        self._conc_next_id = 1
        self._sig_refcount = 0
        self._sig_next_token = 1
        self._sig_pending: list[int] = [0, 0, 0, 0, 0]
        self._sig_waiters: list[list[asyncio.Future[Any]]] = [[], [], [], [], []]
        self._sig_installed: list[int] = []
        # @ril-end-section

    @property
    def fiber(self) -> _FiberState:
        st = getattr(self._tls, "fiber", None)
        if st is None:
            st = _FiberState()
            self._tls.fiber = st
        return st

    def set_fiber(self, fiber: _FiberState) -> _FiberState:
        prev = getattr(self._tls, "fiber", None)
        self._tls.fiber = fiber
        return prev

    def raise_panic(self, msg: str) -> Any:
        f = self.fiber
        if f.cleanup_depth > 0:
            raise RilAbortError(f"[RT_ABORT] panic inside defer cleanup: {msg}")
        f.unwind_state = _UNWIND_PANIC
        f.panic_msg = msg
        return _UNIT

    def enter_cleanup(self) -> None:
        f = self.fiber
        f.cleanup_depth += 1
        f.saved_unwind.append((f.unwind_state, f.panic_msg))
        f.unwind_state = _UNWIND_NONE
        f.panic_msg = None

    def leave_cleanup(self) -> None:
        f = self.fiber
        f.cleanup_depth = max(0, f.cleanup_depth - 1)
        if f.saved_unwind:
            st, msg = f.saved_unwind.pop()
            if f.unwind_state == _UNWIND_NONE:
                f.unwind_state = st
                f.panic_msg = msg

    def save_unwind(self) -> tuple[int, str | None]:
        f = self.fiber
        saved = (f.unwind_state, f.panic_msg)
        f.unwind_state = _UNWIND_NONE
        f.panic_msg = None
        return saved

    def restore_unwind(self, saved: tuple[int, str | None]) -> None:
        f = self.fiber
        f.unwind_state, f.panic_msg = saved

    def tag_id(self, name: str) -> int:
        return self._tag_id_by_name.get(name, 0)


def _int_div(rt: _RilRuntime, a: int, b: int) -> int:
    if b == 0:
        rt.raise_panic("division by zero")
        return 0
    q = abs(a) // abs(b)
    if (a < 0) ^ (b < 0):
        q = -q
    return q


def _int_rem(rt: _RilRuntime, a: int, b: int) -> int:
    if b == 0:
        rt.raise_panic("remainder by zero")
        return 0
    q = abs(a) // abs(b)
    if (a < 0) ^ (b < 0):
        q = -q
    return a - q * b


def _int_shl(rt: _RilRuntime, a: int, b: int) -> int:
    if b < 0:
        rt.raise_panic("negative shift amount")
        return 0
    return a << b


def _int_shr(rt: _RilRuntime, a: int, b: int) -> int:
    if b < 0:
        rt.raise_panic("negative shift amount")
        return 0
    return a >> b


# @ril-section: MATH_FMT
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


# @ril-end-section


def _f64_eq(a: float, b: float) -> bool:
    if math.isnan(a) or math.isnan(b):
        return False
    return a == b


# @ril-section: MATH_FMT
def _f32(x: float) -> float:
    import struct
    if math.isnan(x):
        return float("nan")
    if math.isinf(x):
        return x
    try:
        return struct.unpack("<f", struct.pack("<f", float(x)))[0]
    except OverflowError:
        return float("-inf") if x < 0.0 else float("inf")


def _f32_to_bits(x: float) -> int:
    import struct
    return struct.unpack("<I", struct.pack("<f", _f32(x)))[0]


def _f32_from_bits(u: int) -> float:
    import struct
    return struct.unpack("<f", struct.pack("<I", int(u) & 0xFFFFFFFF))[0]


def _f64_to_bits(x: float) -> int:
    import struct
    return struct.unpack("<Q", struct.pack("<d", float(x)))[0]


def _f64_from_bits(u: int) -> float:
    import struct
    return struct.unpack("<d", struct.pack("<Q", int(u) & 0xFFFFFFFFFFFFFFFF))[0]


# @ril-end-section


def _eq(rt: _RilRuntime, a: Any, b: Any) -> bool:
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
            for xi, yi in zip(x.items, y.items):
                stack.append((xi, yi))
        elif tx is _RilRec:
            if x.shape_id != y.shape_id or len(x.fields) != len(y.fields):
                return False
            for xi, yi in zip(x.fields, y.fields):
                stack.append((xi, yi))
        elif tx is _RilSum:
            if x.tag_id != y.tag_id or len(x.payloads) != len(y.payloads):
                return False
            for xi, yi in zip(x.payloads, y.payloads):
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


def _cmp(rt: _RilRuntime, a: Any, b: Any) -> int:
    a = _unwrap_draft(a)
    b = _unwrap_draft(b)
    ta = type(a)
    tb = type(b)
    if ta is int and tb is int:
        return -1 if a < b else (1 if a > b else 0)
    if ta is float and tb is float:
        if math.isnan(a) or math.isnan(b):
            return 0
        return -1 if a < b else (1 if a > b else 0)
    if ta is _RilStr and tb is _RilStr:
        return -1 if a.v < b.v else (1 if a.v > b.v else 0)
    if ta is _RilBytes and tb is _RilBytes:
        return -1 if a.v < b.v else (1 if a.v > b.v else 0)
    if ta is bool and tb is bool:
        return int(a) - int(b)
    rt.raise_panic("incomparable values")
    return 0


# @ril-section: COLLECTIONS
def _clone(rt: _RilRuntime, root: Any) -> Any:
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
        if tv is _RilArr:
            c = _RilArr([None] * len(v.items))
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
        elif ts is _RilRec:
            dst.fields = [_alloc_shallow(el) for el in src.fields]
        elif ts is _RilSum:
            dst.payloads = [_alloc_shallow(el) for el in src.payloads]
        elif ts is _RilMap:
            dst.entries = [[_alloc_shallow(k), _alloc_shallow(v)] for k, v in src.entries]
    return res


# @ril-end-section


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


def _inspect_str(rt: _RilRuntime, root: Any) -> str:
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
            return repr(v.v).replace("'", '"')
        if tv is _RilBytes:
            return "bytes(" + ", ".join(str(b) for b in v.v) + ")"
        if tv is _RilUnitTag:
            return rt.tag_names[v.tag_id] if 0 <= v.tag_id < len(rt.tag_names) else f"Tag#{v.tag_id}"
        if depth > 64 or id(v) in visited:
            return "<cycle>"
        visited.add(id(v))
        try:
            if tv is _RilArr:
                return "[" + ", ".join(_fmt(x, depth + 1) for x in v.items) + "]"
            if tv is _RilTup:
                inner = ", ".join(_fmt(x, depth + 1) for x in v.items)
                if len(v.items) == 1:
                    inner += ","
                return f"({inner})"
            if tv is _RilRec:
                shape = rt.record_shapes[v.shape_id] if 0 <= v.shape_id < len(rt.record_shapes) else []
                parts = []
                for idx, fv in enumerate(v.fields):
                    fname = shape[idx][0] if idx < len(shape) else f"_{idx}"
                    parts.append(f"{fname}: {_fmt(fv, depth + 1)}")
                return ".{ " + ", ".join(parts) + " }"
            if tv is _RilSum:
                tname = rt.tag_names[v.tag_id] if 0 <= v.tag_id < len(rt.tag_names) else f"Tag#{v.tag_id}"
                return f"{tname}(" + ", ".join(_fmt(p, depth + 1) for p in v.payloads) + ")"
            if tv is _RilMap:
                if not v.entries:
                    return "[:]"
                return "[" + ", ".join(f"{_fmt(k, depth + 1)}: {_fmt(val, depth + 1)}" for k, val in v.entries) + "]"
            return str(v)
        finally:
            visited.discard(id(v))

    return _fmt(root, 0)


def _text(rt: _RilRuntime, v: Any) -> _RilStr:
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


# @ril-section: DERIVE
def _draft_begin(rt: _RilRuntime, base: Any) -> _RilDraft:
    return _RilDraft(base, _clone(rt, base))


def _draft_read(rt: _RilRuntime, d: Any) -> Any:
    return d.copy if isinstance(d, _RilDraft) else d


def _draft_commit(rt: _RilRuntime, d: Any) -> Any:
    if isinstance(d, _RilDraft):
        d.active = False
        return d.copy
    return d


def _draft_abort(rt: _RilRuntime, d: Any) -> Any:
    if isinstance(d, _RilDraft):
        d.active = False
    return _UNIT


# @ril-end-section


# @ril-section: MATH_FMT
def _parse_f64(s: Any) -> Any:
    raw = _unwrap_draft(s)
    if type(raw) is not _RilStr:
        return _NONE
    txt = raw.v.strip()
    if not txt:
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


# @ril-end-section


# @ril-section: STR_BYTES
def _encode_utf8(s: Any) -> _RilBytes:
    raw = _unwrap_draft(s)
    return _RilBytes(raw.v.encode("utf-8"))


def _decode_utf8(b: Any) -> Any:
    raw = _unwrap_draft(b)
    try:
        return _some(_RilStr(raw.v.decode("utf-8")))
    except UnicodeDecodeError:
        return _NONE


# @ril-end-section


class _Ops:
    @staticmethod
    def finish(rt: _RilRuntime, val: Any) -> int:
        f = rt.fiber
        if f.unwind_state == _UNWIND_PANIC:
            sys.stderr.write(f"[RT_PANIC] {f.panic_msg or 'panic'}\n")
            return 1
        val = _unwrap_draft(val)
        if isinstance(val, _RilSum) and val.tag_id == 3 and val.payloads:
            msg = _text(rt, val.payloads[0]).v
            sys.stderr.write(msg + "\n")
            return 1
        return 0

    @staticmethod
    def panic(rt: _RilRuntime, msg: Any) -> Any:
        s = _text(rt, msg).v
        return rt.raise_panic(s)

    @staticmethod
    def panic_take(rt: _RilRuntime) -> Any:
        f = rt.fiber
        if f.unwind_state != _UNWIND_PANIC:
            return _UNIT
        msg = f.panic_msg or "panic"
        f.unwind_state = _UNWIND_NONE
        f.panic_msg = None
        return _RilStr(msg)

    # @ril-section: ARENA
    @staticmethod
    def sys_arena_new(rt: _RilRuntime, cap: int) -> int:
        n = int(cap)
        if n <= 0:
            return 0
        aid = rt._next_arena_id
        rt._next_arena_id += 1
        rt._arenas[aid] = _PyArena(aid, max(64, n), False)
        return aid

    @staticmethod
    def sys_arena_used(rt: _RilRuntime, handle: int) -> int:
        a = rt._arenas.get(int(handle))
        return a.used if a is not None else 0

    @staticmethod
    def sys_arena_cap(rt: _RilRuntime, handle: int) -> int:
        a = rt._arenas.get(int(handle))
        return a.cap if a is not None else 0

    @staticmethod
    def sys_arena_free(rt: _RilRuntime, handle: int) -> Any:
        rt._arenas.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def arena_scope_enter(rt: _RilRuntime, handle: int) -> int:
        arena = rt._arenas.get(int(handle))
        if arena is None:
            rt.fiber.unwind_state = _UNWIND_OOM
            return 0
        fid = rt._next_arena_id
        rt._next_arena_id += 1
        rt._arena_frames[fid] = (rt._active_arena, arena, arena.used, False)
        rt._active_arena = arena
        return fid

    @staticmethod
    def arena_fixed_enter(rt: _RilRuntime, backing: Any) -> int:
        b = _unwrap_draft(backing)
        cap = len(b.items) if isinstance(b, _RilArr) else 0
        aid = rt._next_arena_id
        rt._next_arena_id += 1
        arena = _PyArena(aid, cap, True)
        rt._arenas[aid] = arena
        fid = rt._next_arena_id
        rt._next_arena_id += 1
        rt._arena_frames[fid] = (rt._active_arena, arena, 0, True)
        rt._active_arena = arena
        return fid

    @staticmethod
    def arena_scoped_enter(rt: _RilRuntime, cap: int) -> int:
        n = int(cap)
        if n <= 0:
            rt.fiber.unwind_state = _UNWIND_OOM
            return 0
        aid = rt._next_arena_id
        rt._next_arena_id += 1
        arena = _PyArena(aid, max(64, n), False)
        rt._arenas[aid] = arena
        fid = rt._next_arena_id
        rt._next_arena_id += 1
        rt._arena_frames[fid] = (rt._active_arena, arena, 0, True)
        rt._active_arena = arena
        return fid

    @staticmethod
    def arena_scope_abort(rt: _RilRuntime, token: int) -> Any:
        frame = rt._arena_frames.pop(int(token), None)
        if frame is not None:
            prev, arena, saved_used, free_on_abort = frame
            rt._active_arena = prev
            arena.used = saved_used
            if free_on_abort:
                rt._arenas.pop(arena.id, None)
        return _UNIT

    @staticmethod
    def arena_scope_exit(rt: _RilRuntime, token: int, ret_val: Any) -> Any:
        _Ops.arena_scope_abort(rt, token)
        return ret_val

    @staticmethod
    def arena_current(rt: _RilRuntime) -> int:
        return rt._active_arena.id if rt._active_arena is not None else 0

    @staticmethod
    def arena_in_region_enter(rt: _RilRuntime, token: int) -> int:
        prev = rt._active_arena.id if rt._active_arena is not None else 0
        tid = int(token)
        rt._active_arena = None if tid == 0 else rt._arenas.get(tid)
        return prev

    @staticmethod
    def arena_in_region_exit(rt: _RilRuntime, saved_prev: int) -> Any:
        pid = int(saved_prev)
        rt._active_arena = None if pid == 0 else rt._arenas.get(pid)
        return _UNIT

    @staticmethod
    def arena_take_oom(rt: _RilRuntime) -> bool:
        if rt.fiber.unwind_state == _UNWIND_OOM:
            rt.fiber.unwind_state = _UNWIND_NONE
            return True
        return False

    @staticmethod
    def arena_array_new(rt: _RilRuntime, cap: int, elem_size: int) -> Any:
        n = max(0, int(cap))
        if not _charge_arena(rt, rt._active_arena, 40 + n * elem_size):
            return _UNIT
        arr = _mk_arr([])
        if rt._active_arena is not None:
            arr._arena_owner = (rt._active_arena, elem_size)
        return arr

    @staticmethod
    def arena_raw_array_new(rt: _RilRuntime, elem_kind: int, cap: int) -> Any:
        return _Ops.arena_array_new(rt, cap, _packed_elem_size(int(elem_kind)))

    @staticmethod
    def arena_record_new(rt: _RilRuntime, shape_id: int, length: int) -> Any:
        n = max(0, int(length))
        if not _charge_arena(rt, rt._active_arena, 24 + n * 8):
            return _UNIT
        return _Ops.record_new(rt, shape_id, length)

    @staticmethod
    def arena_tuple_new(rt: _RilRuntime, length: int) -> Any:
        n = max(0, int(length))
        if not _charge_arena(rt, rt._active_arena, 24 + n * 8):
            return _UNIT
        return _Ops.tuple_new(rt, length)

    @staticmethod
    def arena_tag_new(rt: _RilRuntime, tag_id: int, length: int) -> Any:
        n = max(0, int(length))
        if n > 0 and not _charge_arena(rt, rt._active_arena, 24 + n * 8):
            return _UNIT
        return _Ops.tag_n_new(rt, tag_id, length)

    # @ril-end-section

    # @ril-section: COLLECTIONS
    @staticmethod
    def len(rt: _RilRuntime, v: Any) -> int:
        v = _unwrap_draft(v)
        tv = type(v)
        if tv is _RilStr:
            return len(v.v)
        if tv is _RilBytes:
            return len(v.v)
        if tv is _RilArr or tv is _RilTup:
            return len(v.items)
        if tv is _RilMap:
            return len(v.entries)
        if tv is _RilRec:
            return len(v.fields)
        rt.raise_panic("len on unsupported value")
        return 0

    # @ril-end-section

    # @ril-section: MATH_FMT
    @staticmethod
    def trunc(rt: _RilRuntime, v: Any) -> Any:
        if math.isnan(v) or math.isinf(v):
            return _NONE
        return _some(int(math.trunc(v)))

    @staticmethod
    def parse_int_radix(rt: _RilRuntime, s: Any, radix: int) -> Any:
        raw = _unwrap_draft(s)
        if type(raw) is not _RilStr or radix < 2 or radix > 36:
            return _NONE
        txt = raw.v.strip()
        if not txt:
            return _NONE
        try:
            return _some(int(txt, radix))
        except ValueError:
            return _NONE

    @staticmethod
    def format_int_radix(rt: _RilRuntime, n: int, radix: int) -> _RilStr:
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

    # @ril-end-section

    # @ril-section: STR_BYTES
    @staticmethod
    def concat(rt: _RilRuntime, a: Any, b: Any) -> _RilStr:
        return _RilStr(_text(rt, a).v + _text(rt, b).v)

    @staticmethod
    def concat_many(rt: _RilRuntime, arr: Any) -> _RilStr:
        a = _unwrap_draft(arr)
        return _RilStr("".join(_text(rt, x).v for x in a.items))

    @staticmethod
    def str_starts_with(rt: _RilRuntime, s: Any, p: Any) -> bool:
        return _unwrap_draft(s).v.startswith(_unwrap_draft(p).v)

    @staticmethod
    def str_ends_with(rt: _RilRuntime, s: Any, p: Any) -> bool:
        return _unwrap_draft(s).v.endswith(_unwrap_draft(p).v)

    @staticmethod
    def str_contains(rt: _RilRuntime, s: Any, p: Any) -> bool:
        return _unwrap_draft(p).v in _unwrap_draft(s).v

    @staticmethod
    def str_index_of(rt: _RilRuntime, s: Any, p: Any) -> Any:
        idx = _unwrap_draft(s).v.find(_unwrap_draft(p).v)
        return _some(idx) if idx >= 0 else _NONE

    @staticmethod
    def str_last_index_of(rt: _RilRuntime, s: Any, p: Any) -> Any:
        idx = _unwrap_draft(s).v.rfind(_unwrap_draft(p).v)
        return _some(idx) if idx >= 0 else _NONE

    @staticmethod
    def str_trim(rt: _RilRuntime, s: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(s).v.strip())

    @staticmethod
    def str_trim_start(rt: _RilRuntime, s: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(s).v.lstrip())

    @staticmethod
    def str_trim_end(rt: _RilRuntime, s: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(s).v.rstrip())

    @staticmethod
    def str_split(rt: _RilRuntime, s: Any, sep: Any) -> _RilArr:
        sv = _unwrap_draft(s).v
        pv = _unwrap_draft(sep).v
        if pv == "":
            return _RilArr([_RilStr(ch) for ch in sv])
        return _RilArr([_RilStr(part) for part in sv.split(pv)])

    @staticmethod
    def str_replace(rt: _RilRuntime, s: Any, old: Any, new: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(s).v.replace(_unwrap_draft(old).v, _unwrap_draft(new).v))

    @staticmethod
    def str_join(rt: _RilRuntime, arr: Any, sep: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(sep).v.join(_text(rt, x).v for x in _unwrap_draft(arr).items))

    @staticmethod
    def str_repeat(rt: _RilRuntime, s: Any, n: int) -> _RilStr:
        return _RilStr(_unwrap_draft(s).v * max(0, n))

    @staticmethod
    def str_to_ascii_lower(rt: _RilRuntime, s: Any) -> _RilStr:
        sv = _unwrap_draft(s).v
        return _RilStr("".join(chr(ord(c) + 32) if "A" <= c <= "Z" else c for c in sv))

    @staticmethod
    def str_to_ascii_upper(rt: _RilRuntime, s: Any) -> _RilStr:
        sv = _unwrap_draft(s).v
        return _RilStr("".join(chr(ord(c) - 32) if "a" <= c <= "z" else c for c in sv))

    @staticmethod
    def str_scalars(rt: _RilRuntime, s: Any) -> _RilArr:
        return _RilArr([ord(c) for c in _unwrap_draft(s).v])

    @staticmethod
    def str_from_scalars(rt: _RilRuntime, arr: Any) -> Any:
        chars = []
        for cp in _unwrap_draft(arr).items:
            if type(cp) is not int or cp < 0 or cp > 0x10FFFF or (0xD800 <= cp <= 0xDFFF):
                return _NONE
            chars.append(chr(cp))
        return _some(_RilStr("".join(chars)))

    @staticmethod
    def str_at(rt: _RilRuntime, s: Any, idx: int) -> _RilStr:
        sv = _unwrap_draft(s).v
        if 0 <= idx < len(sv):
            return _RilStr(sv[idx])
        rt.raise_panic("string index out of bounds")
        return _RilStr("")

    @staticmethod
    def bytes_from_array(rt: _RilRuntime, arr: Any) -> Any:
        out = bytearray()
        for b in _unwrap_draft(arr).items:
            if type(b) is not int or b < 0 or b > 255:
                return _NONE
            out.append(b)
        return _some(_RilBytes(bytes(out)))

    @staticmethod
    def bytes_concat_all(rt: _RilRuntime, arr: Any) -> _RilBytes:
        return _RilBytes(b"".join(_unwrap_draft(x).v for x in _unwrap_draft(arr).items))

    @staticmethod
    def bytes_slice_utf8(rt: _RilRuntime, data: Any, lo: int, hi: int) -> Any:
        dv = _unwrap_draft(data).v
        if lo < 0 or hi < lo or hi > len(dv):
            return _RilStr("")
        try:
            return _RilStr(dv[lo:hi].decode("utf-8"))
        except UnicodeDecodeError:
            return _RilStr("")

    @staticmethod
    def bytes_to_hex(rt: _RilRuntime, data: Any) -> _RilStr:
        return _RilStr(_unwrap_draft(data).v.hex())

    @staticmethod
    def bytes_from_hex(rt: _RilRuntime, s: Any) -> Any:
        try:
            return _some(_RilBytes(bytes.fromhex(_unwrap_draft(s).v)))
        except ValueError:
            return _NONE

    # @ril-end-section

    # @ril-section: COLLECTIONS
    @staticmethod
    def array_get(rt: _RilRuntime, arr: Any, idx: int) -> Any:
        a = _unwrap_draft(arr)
        if 0 <= idx < len(a.items):
            return a.items[idx]
        rt.raise_panic("array index out of bounds")
        return _UNIT

    @staticmethod
    def array_set(rt: _RilRuntime, arr: Any, idx: int, val: Any) -> Any:
        a = _unwrap_draft(arr)
        if 0 <= idx < len(a.items):
            a.items[idx] = val
            return _UNIT
        rt.raise_panic("array index out of bounds")
        return _UNIT

    @staticmethod
    def array_push(rt: _RilRuntime, arr: Any, val: Any) -> Any:
        a = _unwrap_draft(arr)
        # @ril-section: ARENA
        if a._arena_owner is not None:
            owner, es = a._arena_owner
            if not _charge_arena(rt, owner, es):
                return _UNIT
        # @ril-end-section
        a.items.append(val)
        return _UNIT

    @staticmethod
    def array_pop(rt: _RilRuntime, arr: Any) -> Any:
        items = _unwrap_draft(arr).items
        return _some(items.pop()) if items else _NONE

    @staticmethod
    def array_swap(rt: _RilRuntime, arr: Any, i: int, j: int) -> Any:
        items = _unwrap_draft(arr).items
        if 0 <= i < len(items) and 0 <= j < len(items):
            items[i], items[j] = items[j], items[i]
            return _UNIT
        rt.raise_panic("array swap index out of bounds")
        return _UNIT

    @staticmethod
    def array_reverse(rt: _RilRuntime, arr: Any) -> Any:
        _unwrap_draft(arr).items.reverse()
        return _UNIT

    @staticmethod
    def array_sort(rt: _RilRuntime, arr: Any) -> Any:
        from functools import cmp_to_key

        _unwrap_draft(arr).items.sort(key=cmp_to_key(lambda x, y: _cmp(rt, x, y)))
        return _UNIT

    @staticmethod
    def record_new(rt: _RilRuntime, shape_id: int, length: int) -> _RilRec:
        return _RilRec(int(shape_id), [_UNIT] * int(length))

    @staticmethod
    def tuple_new(rt: _RilRuntime, length: int) -> _RilTup:
        return _RilTup([_UNIT] * int(length))

    @staticmethod
    def tag_n_new(rt: _RilRuntime, tag_id: int, length: int) -> _RilSum:
        return _RilSum(int(tag_id), [_UNIT] * int(length))

    @staticmethod
    def is_tag_id(rt: _RilRuntime, val: Any, tag_id: int) -> bool:
        v = _unwrap_draft(val)
        if isinstance(v, (_RilUnitTag, _RilSum)):
            return v.tag_id == tag_id
        return False

    @staticmethod
    def record_get(rt: _RilRuntime, rec: Any, idx: int) -> Any:
        r = _unwrap_draft(rec)
        if isinstance(r, _RilRec):
            return r.fields[idx]
        if isinstance(r, _RilTup):
            return r.items[idx]
        if isinstance(r, _RilSum):
            return r.payloads[idx]
        rt.raise_panic("record_get on non-record")
        return _UNIT

    @staticmethod
    def record_set(rt: _RilRuntime, rec: Any, idx: int, val: Any) -> Any:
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

    @staticmethod
    def map_replace(rt: _RilRuntime, m: Any, k: Any, v: Any) -> Any:
        mp = _unwrap_draft(m)
        for pair in mp.entries:
            if _eq(rt, pair[0], k):
                old = pair[1]
                pair[1] = v
                return _some(old)
        mp.entries.append([k, v])
        return _NONE

    @staticmethod
    def map_remove(rt: _RilRuntime, m: Any, k: Any) -> Any:
        mp = _unwrap_draft(m)
        for idx, pair in enumerate(mp.entries):
            if _eq(rt, pair[0], k):
                mp.entries.pop(idx)
                return _some(pair[1])
        return _NONE

    @staticmethod
    def map_pop_entry(rt: _RilRuntime, m: Any) -> Any:
        mp = _unwrap_draft(m)
        if not mp.entries:
            return _NONE
        pair = mp.entries.pop()
        return _some(_RilTup([pair[0], pair[1]]))

    @staticmethod
    def map_contains(rt: _RilRuntime, m: Any, k: Any) -> bool:
        mp = _unwrap_draft(m)
        return any(_eq(rt, pair[0], k) for pair in mp.entries)

    @staticmethod
    def map_keys(rt: _RilRuntime, m: Any) -> _RilArr:
        return _RilArr([pair[0] for pair in _unwrap_draft(m).entries])

    @staticmethod
    def map_entries(rt: _RilRuntime, m: Any) -> _RilArr:
        return _RilArr([_RilTup([pair[0], pair[1]]) for pair in _unwrap_draft(m).entries])

    @staticmethod
    def load(rt: _RilRuntime, target: Any, key: Any) -> Any:
        t = _unwrap_draft(target)
        tt = type(t)
        if tt is _RilArr:
            if type(key) is int and 0 <= key < len(t.items):
                return t.items[key]
            rt.raise_panic("array index out of bounds")
            return _UNIT
        if tt is _RilTup:
            return t.items[key]
        if tt is _RilRec:
            return t.fields[key]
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

    @staticmethod
    def safe_load(rt: _RilRuntime, target: Any, key: Any) -> Any:
        t = _unwrap_draft(target)
        tt = type(t)
        if tt is _RilArr:
            return _some(t.items[key]) if (type(key) is int and 0 <= key < len(t.items)) else _NONE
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

    @staticmethod
    def store(rt: _RilRuntime, target: Any, key: Any, val: Any) -> Any:
        t = _unwrap_draft(target)
        tt = type(t)
        if tt is _RilArr:
            if type(key) is int and 0 <= key < len(t.items):
                t.items[key] = val
                return _UNIT
            rt.raise_panic("array index out of bounds")
            return _UNIT
        if tt is _RilRec:
            t.fields[key] = val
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

    @staticmethod
    def iter_at(rt: _RilRuntime, target: Any, pos: int) -> Any:
        t = _unwrap_draft(target)
        tt = type(t)
        if tt is _RilArr:
            return t.items[pos]
        if tt is _RilBytes:
            return t.v[pos]
        if tt is _RilStr:
            return _RilStr(t.v[pos])
        if tt is _RilMap:
            pair = t.entries[pos]
            return _RilTup([pair[0], pair[1]])
        rt.raise_panic("iter_at on unsupported collection")
        return _UNIT

    @staticmethod
    def map_key_at(rt: _RilRuntime, target: Any, pos: int) -> Any:
        return _unwrap_draft(target).entries[pos][0]

    @staticmethod
    def slice(rt: _RilRuntime, target: Any, lo: Any, hi: Any, inclusive: bool, safe: bool) -> Any:
        t = _unwrap_draft(target)
        tt = type(t)
        n = len(t.items) if tt is _RilArr else len(t.v)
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
        elif tt is _RilBytes:
            res = _RilBytes(t.v[s:end])
        else:
            res = _RilStr(t.v[s:end])
        return _some(res) if safe else res

    @staticmethod
    def safe_member(rt: _RilRuntime, target: Any, key: Any) -> Any:
        return _Ops.safe_load(rt, target, key)

    # @ril-end-section

    @staticmethod
    def closure(rt: _RilRuntime, fn: Any, arity: int, env: Any) -> _RilClo:
        return _RilClo(fn, int(arity), env)

    @staticmethod
    def closure_address(rt: _RilRuntime, clo: Any, arity: int) -> Any:
        return _unwrap_draft(clo).fn

    @staticmethod
    def closure_environment(rt: _RilRuntime, clo: Any) -> Any:
        return _unwrap_draft(clo).env

    @staticmethod
    def handler_push_fn(rt: _RilRuntime, op_id: int, clo: Any) -> Any:
        rt.fiber.handler_stack.append(("fn", int(op_id), clo))
        return _UNIT

    @staticmethod
    def handler_push_fn_frame(rt: _RilRuntime, entries: Any) -> Any:
        # entries is a flat RilArr [op_id_0, kind_0, clo_0, ...] (stride 3)
        raw = _unwrap_draft(entries).items
        pairs = [(int(raw[i]), raw[i + 2]) for i in range(0, len(raw) - 2, 3)]
        rt.fiber.handler_stack.append(("fn_frame", pairs))
        return _UNIT

    @staticmethod
    def handler_pop(rt: _RilRuntime) -> Any:
        if rt.fiber.handler_stack:
            rt.fiber.handler_stack.pop()
        return _UNIT

    @staticmethod
    def handler_enter_fn(rt: _RilRuntime, op_id: int) -> Any:
        stack = rt.fiber.handler_stack
        for idx in range(len(stack) - 1, -1, -1):
            entry = stack[idx]
            if entry[0] == "fn" and entry[1] == op_id:
                detached = stack[idx:]
                del stack[idx:]
                rt.fiber.active_fn_handlers.append(detached)
                return entry[2]
            if entry[0] == "fn_frame":
                for pid, clo in entry[1]:
                    if pid == op_id:
                        detached = stack[idx:]
                        del stack[idx:]
                        rt.fiber.active_fn_handlers.append(detached)
                        return clo
        rt.raise_panic(f"unhandled effect op {op_id}")
        return _UNIT

    @staticmethod
    def handler_leave_fn(rt: _RilRuntime) -> Any:
        if rt.fiber.active_fn_handlers:
            rt.fiber.handler_stack.extend(rt.fiber.active_fn_handlers.pop())
        return _UNIT

    # @ril-section: FFI
    @staticmethod
    def ffi_same_handle(rt: _RilRuntime, a: Any, b: Any) -> bool:
        return _unwrap_draft(a) is _unwrap_draft(b)

    # @ril-end-section

    # @ril-section: TIME
    @staticmethod
    def time_now_ms(rt: _RilRuntime) -> int:
        return int(time.time() * 1000)

    @staticmethod
    def time_now_ns(rt: _RilRuntime) -> int:
        return time.monotonic_ns() - rt._t0_ns

    # @ril-end-section

    @staticmethod
    def _running_loop() -> Any:
        # @ril-section: ASYNC
        try:
            return asyncio.get_running_loop()
        except RuntimeError:
            return None
        # @ril-end-section
        return None

    # @ril-section: NET
    @staticmethod
    def _map_net_err(exc: OSError) -> int:
        if isinstance(exc, socket.gaierror):
            return 5
        if isinstance(exc, TimeoutError):
            return 6
        if isinstance(exc, ConnectionRefusedError):
            return 0
        if isinstance(exc, ConnectionResetError):
            return 1
        if isinstance(exc, BrokenPipeError):
            return 2
        if isinstance(exc, PermissionError):
            return 7
        if isinstance(exc, BlockingIOError):
            return 11
        code = getattr(exc, "errno", None)
        if code == _errno.ECONNREFUSED:
            return 0
        if code == _errno.ECONNRESET:
            return 1
        if code == _errno.EPIPE:
            return 2
        if code == _errno.EADDRINUSE:
            return 3
        if code == _errno.EADDRNOTAVAIL:
            return 4
        if code == _errno.ENOENT:
            return 5
        if code == _errno.ETIMEDOUT:
            return 6
        if code in (_errno.EACCES, _errno.EPERM):
            return 7
        if code == _errno.EINVAL:
            return 8
        if code in (_errno.EAGAIN, _errno.EWOULDBLOCK):
            return 11
        if isinstance(code, int) and code > 0:
            return -code
        return -1

    # @ril-end-section

    # @ril-section: TIME
    @staticmethod
    def time_sleep_ms(rt: _RilRuntime, ms: int) -> Any:
        if ms <= 0:
            return _UNIT
        # @ril-section: ASYNC
        if _Ops._running_loop() is not None:
            async def _sleep_coro() -> Any:
                await asyncio.sleep(ms / 1000.0)
                return _UNIT
            return _sleep_coro()
        # @ril-end-section
        time.sleep(ms / 1000.0)
        return _UNIT
    # @ril-end-section

    # @ril-section: STDIO
    @staticmethod
    def print(rt: _RilRuntime, val: Any) -> Any:
        sys.stdout.write(_text(rt, val).v)
        sys.stdout.flush()
        return _UNIT

    @staticmethod
    def eprint(rt: _RilRuntime, val: Any) -> Any:
        sys.stderr.write(_text(rt, val).v)
        sys.stderr.flush()
        return _UNIT

    @staticmethod
    def read_stdin_bytes(rt: _RilRuntime) -> _RilBytes:
        return _RilBytes(sys.stdin.buffer.read())

    @staticmethod
    def read_stdin_line(rt: _RilRuntime) -> Any:
        line = sys.stdin.readline()
        if line == "":
            return _NONE
        return _some(_RilStr(line.rstrip("\r\n")))

    @staticmethod
    def read_stdin_exact(rt: _RilRuntime, n: int) -> Any:
        data = sys.stdin.buffer.read(max(0, n))
        if len(data) < n:
            return _err(_RilStr("unexpected EOF"))
        return _ok(_RilBytes(data))

    # @ril-end-section

    # @ril-section: OS_HOST
    @staticmethod
    def env_args(rt: _RilRuntime) -> _RilArr:
        return _RilArr([_RilStr(a) for a in sys.argv])

    @staticmethod
    def env_var(rt: _RilRuntime, name: Any) -> Any:
        v = os.environ.get(_unwrap_draft(name).v)
        return _some(_RilStr(v)) if v is not None else _NONE

    @staticmethod
    def env_vars(rt: _RilRuntime) -> _RilMap:
        return _RilMap([[_RilStr(k), _RilStr(v)] for k, v in os.environ.items()])

    @staticmethod
    def env_current_dir(rt: _RilRuntime) -> Any:
        try:
            return _ok(_RilStr(os.getcwd()))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_read_bytes(rt: _RilRuntime, path: Any) -> Any:
        try:
            return _ok(_RilBytes(pathlib.Path(_unwrap_draft(path).v).read_bytes()))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_write_bytes(rt: _RilRuntime, path: Any, data: Any) -> Any:
        try:
            pathlib.Path(_unwrap_draft(path).v).write_bytes(_unwrap_draft(data).v)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_read_dir(rt: _RilRuntime, path: Any) -> Any:
        try:
            names = sorted(os.listdir(_unwrap_draft(path).v))
            return _ok(_RilArr([_RilStr(n) for n in names]))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_metadata(rt: _RilRuntime, path: Any) -> Any:
        try:
            st = os.stat(_unwrap_draft(path).v)
            is_dir = os.path.isdir(_unwrap_draft(path).v)
            is_file = os.path.isfile(_unwrap_draft(path).v)
            return _ok(_RilTup([is_file, is_dir, int(st.st_size)]))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_canonicalize(rt: _RilRuntime, path: Any) -> Any:
        try:
            return _ok(_RilStr(str(pathlib.Path(_unwrap_draft(path).v).resolve(strict=True))))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_create_dir_all(rt: _RilRuntime, path: Any) -> Any:
        try:
            os.makedirs(_unwrap_draft(path).v, exist_ok=True)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_remove_file(rt: _RilRuntime, path: Any) -> Any:
        try:
            os.remove(_unwrap_draft(path).v)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_remove_dir_all(rt: _RilRuntime, path: Any) -> Any:
        try:
            shutil.rmtree(_unwrap_draft(path).v)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_rename(rt: _RilRuntime, src: Any, dst: Any) -> Any:
        try:
            os.replace(_unwrap_draft(src).v, _unwrap_draft(dst).v)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_make_temp_dir(rt: _RilRuntime, prefix: Any) -> Any:
        try:
            return _ok(_RilStr(tempfile.mkdtemp(prefix=_unwrap_draft(prefix).v)))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_read_link(rt: _RilRuntime, path: Any) -> Any:
        try:
            return _ok(_RilStr(os.readlink(_unwrap_draft(path).v)))
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_symlink(rt: _RilRuntime, target: Any, link: Any) -> Any:
        try:
            os.symlink(_unwrap_draft(target).v, _unwrap_draft(link).v)
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def fs_sync(rt: _RilRuntime, path: Any) -> Any:
        p = _unwrap_draft(path).v
        fd = -1
        try:
            flags = os.O_RDONLY | getattr(os, "O_CLOEXEC", 0)
            fd = os.open(p, flags)
            os.fsync(fd)
            return _ok(_UNIT)
        except OSError as exc:
            if os.path.isdir(p) and exc.errno in (21, 22, 13, 1):
                return _ok(_UNIT)
            return _err(_RilStr(str(exc)))
        finally:
            if fd >= 0:
                try:
                    os.close(fd)
                except OSError:
                    pass

    @staticmethod
    def fs_set_mode(rt: _RilRuntime, path: Any, mode: int) -> Any:
        try:
            os.chmod(_unwrap_draft(path).v, int(mode))
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def sys_random_fill(rt: _RilRuntime, dst: Any) -> int:
        if type(dst) is int and hasattr(rt, "_sys_bufs"):
            entry = rt._sys_bufs.get(dst)
            if entry is None or not isinstance(entry.backing, bytearray):
                return -8
            try:
                raw = os.urandom(entry.length)
                entry.backing[:] = raw
                return 0
            except OSError:
                return -105
        target = _unwrap_draft(dst)
        if not isinstance(target, _RilArr):
            return -8
        try:
            raw = os.urandom(len(target.items))
            for idx, b in enumerate(raw):
                target.items[idx] = b
            return 0
        except OSError:
            return -105

    @staticmethod
    def _proc_output_tuple(returncode: int, timed_out: bool, out: bytes, err: bytes) -> _RilTup:
        if returncode < 0:
            sig = _some(-returncode)
        else:
            sig = _NONE
        return _RilTup([int(returncode), sig, timed_out, _RilBytes(out), _RilBytes(err)])

    @staticmethod
    def proc_run(rt: _RilRuntime, prog: Any, args: Any, cwd: Any, env: Any, clear_env: bool, stdin_val: Any, timeout_ms: Any) -> Any:
        try:
            cmd = [_unwrap_draft(prog).v] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
            cwd_s = _unwrap_draft(cwd.payloads[0]).v if isinstance(cwd, _RilSum) and cwd.tag_id == 1 else None
            env_dict = {} if clear_env else dict(os.environ)
            for k, v in _unwrap_draft(env).entries:
                env_dict[_unwrap_draft(k).v] = _unwrap_draft(v).v
            raw_in = _unwrap_draft(stdin_val)
            in_bytes = raw_in.v if isinstance(raw_in, _RilBytes) and raw_in.v else None
            timeout = (timeout_ms.payloads[0] / 1000.0) if isinstance(timeout_ms, _RilSum) and timeout_ms.tag_id == 1 else None
            try:
                res = subprocess.run(cmd, cwd=cwd_s, env=env_dict, input=in_bytes, capture_output=True, timeout=timeout)
                return _ok(_Ops._proc_output_tuple(int(res.returncode), False, res.stdout or b"", res.stderr or b""))
            except subprocess.TimeoutExpired as exc:
                out_b = exc.stdout if isinstance(exc.stdout, bytes) else b""
                err_b = exc.stderr if isinstance(exc.stderr, bytes) else b""
                return _ok(_Ops._proc_output_tuple(-9, True, out_b, err_b))
        except Exception as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def proc_exit(rt: _RilRuntime, code: int) -> Any:
        sys.exit(int(code))

    @staticmethod
    def proc_spawn(rt: _RilRuntime, prog: Any, args: Any, cwd: Any, env: Any, clear_env: bool, stdin_val: Any) -> Any:
        try:
            cmd = [_unwrap_draft(prog).v] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
            cwd_s = _unwrap_draft(cwd.payloads[0]).v if isinstance(cwd, _RilSum) and cwd.tag_id == 1 else None
            env_dict = {} if clear_env else dict(os.environ)
            for k, v in _unwrap_draft(env).entries:
                env_dict[_unwrap_draft(k).v] = _unwrap_draft(v).v
            raw_in = _unwrap_draft(stdin_val)
            in_bytes = raw_in.v if isinstance(raw_in, _RilBytes) and raw_in.v else None
            p = subprocess.Popen(
                cmd,
                cwd=cwd_s,
                env=env_dict,
                stdin=subprocess.PIPE if in_bytes is not None else subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
            )
            if in_bytes is not None and p.stdin is not None:
                try:
                    p.stdin.write(in_bytes)
                    p.stdin.close()
                except OSError:
                    pass
            pid = rt._next_proc_id
            rt._next_proc_id += 1
            rt._proc_table[pid] = p
            return _ok(pid)
        except Exception as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def proc_wait(rt: _RilRuntime, handle: int, timeout_ms: Any) -> Any:
        p = rt._proc_table.pop(int(handle), None)
        if p is None:
            return _err(_RilStr("invalid process handle"))
        try:
            timeout = (timeout_ms.payloads[0] / 1000.0) if isinstance(timeout_ms, _RilSum) and timeout_ms.tag_id == 1 else None
            try:
                out, err = p.communicate(timeout=timeout)
                return _ok(_Ops._proc_output_tuple(int(p.returncode or 0), False, out or b"", err or b""))
            except subprocess.TimeoutExpired:
                p.kill()
                out, err = p.communicate()
                return _ok(_Ops._proc_output_tuple(int(p.returncode if p.returncode is not None else -9), True, out or b"", err or b""))
        except Exception as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def proc_try_wait(rt: _RilRuntime, handle: int) -> Any:
        p = rt._proc_table.get(int(handle))
        if p is None:
            return _err(_RilStr("invalid process handle"))
        code = p.poll()
        if code is None:
            return _ok(_NONE)
        rt._proc_table.pop(int(handle), None)
        out, err = p.communicate()
        return _ok(_some(_Ops._proc_output_tuple(int(code), False, out or b"", err or b"")))

    @staticmethod
    def proc_kill(rt: _RilRuntime, handle: int) -> Any:
        p = rt._proc_table.pop(int(handle), None)
        if p is None:
            return _ok(_UNIT)
        try:
            p.kill()
            p.wait()
            return _ok(_UNIT)
        except Exception as exc:
            return _err(_RilStr(str(exc)))

    @staticmethod
    def proc_exec(rt: _RilRuntime, prog: Any, args: Any, cwd: Any, env: Any, clear_env: bool) -> Any:
        try:
            prog_s = _unwrap_draft(prog).v
            cmd = [prog_s] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
            cwd_s = _unwrap_draft(cwd.payloads[0]).v if isinstance(cwd, _RilSum) and cwd.tag_id == 1 else None
            env_dict = {} if clear_env else dict(os.environ)
            for k, v in _unwrap_draft(env).entries:
                env_dict[_unwrap_draft(k).v] = _unwrap_draft(v).v
            sys.stdout.flush()
            sys.stderr.flush()
            if cwd_s is not None:
                os.chdir(cwd_s)
            os.execvpe(prog_s, cmd, env_dict)
        except Exception as exc:
            return _err(_RilStr(str(exc)))

    # @ril-end-section

    # @ril-section: NET
    @staticmethod
    def _alloc_net_id(rt: _RilRuntime) -> int:
        nid = rt._next_net_id
        rt._next_net_id += 1
        return nid

    @staticmethod
    def net_dns_resolve(rt: _RilRuntime, host: Any) -> Any:
        h = _unwrap_draft(host).v
        loop = _Ops._running_loop()
        if loop is not None:
            async def _resolve() -> Any:
                try:
                    infos = await loop.getaddrinfo(h, None)
                    seen: list[str] = []
                    for info in infos:
                        ip = str(info[4][0])
                        if ip not in seen:
                            seen.append(ip)
                    return _ok(_RilArr([_RilStr(ip) for ip in seen]))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _resolve()
        try:
            infos = socket.getaddrinfo(h, None)
            seen = []
            for info in infos:
                ip = str(info[4][0])
                if ip not in seen:
                    seen.append(ip)
            return _ok(_RilArr([_RilStr(ip) for ip in seen]))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_connect(rt: _RilRuntime, host: Any, port: int) -> Any:
        h = _unwrap_draft(host).v
        p = int(port)
        loop = _Ops._running_loop()
        if loop is not None:
            async def _connect() -> Any:
                s: socket.socket | None = None
                try:
                    infos = await loop.getaddrinfo(h, p, type=socket.SOCK_STREAM)
                    if not infos:
                        return _err(5)
                    last_exc: OSError | None = None
                    for af, socktype, proto, _, sa in infos:
                        cand = socket.socket(af, socktype, proto)
                        cand.setblocking(False)
                        try:
                            await loop.sock_connect(cand, sa)
                            s = cand
                            break
                        except OSError as exc:
                            cand.close()
                            last_exc = exc
                    if s is None:
                        return _err(_Ops._map_net_err(last_exc) if last_exc is not None else 0)
                    sid = _Ops._alloc_net_id(rt)
                    rt._net_tcp_streams[sid] = s
                    return _ok(sid)
                except OSError as exc:
                    if s is not None:
                        s.close()
                    return _err(_Ops._map_net_err(exc))
            return _connect()
        try:
            s = socket.create_connection((h, p))
            sid = _Ops._alloc_net_id(rt)
            rt._net_tcp_streams[sid] = s
            return _ok(sid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_listen(rt: _RilRuntime, host: Any, port: int) -> Any:
        return _Ops.net_tcp_listen_opts(rt, host, port, True)

    @staticmethod
    def net_tcp_listen_opts(rt: _RilRuntime, host: Any, port: int, reuse_addr: bool) -> Any:
        try:
            h = _unwrap_draft(host).v
            af = socket.AF_INET6 if ":" in h else socket.AF_INET
            s = socket.socket(af, socket.SOCK_STREAM)
            s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1 if reuse_addr else 0)
            s.bind((h, int(port)))
            s.listen(128)
            lid = _Ops._alloc_net_id(rt)
            rt._net_tcp_listeners[lid] = s
            return _ok(lid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_set_options(rt: _RilRuntime, sid: int, nodelay: bool, send_buf: int, recv_buf: int) -> Any:
        s = rt._net_tcp_streams.get(int(sid))
        if s is None:
            return _err(10)
        try:
            s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1 if nodelay else 0)
            if int(send_buf) >= 0:
                s.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, int(send_buf))
            if int(recv_buf) >= 0:
                s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, int(recv_buf))
            return _ok(_UNIT)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_accept(rt: _RilRuntime, lid: int) -> Any:
        listener = rt._net_tcp_listeners.get(int(lid))
        if listener is None:
            return _err(10)
        loop = _Ops._running_loop()
        if loop is not None:
            async def _accept() -> Any:
                try:
                    listener.setblocking(False)
                    conn, addr = await loop.sock_accept(listener)
                    conn.setblocking(False)
                    sid = _Ops._alloc_net_id(rt)
                    rt._net_tcp_streams[sid] = conn
                    return _ok(_RilTup([sid, _RilStr(str(addr[0])), int(addr[1])]))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _accept()
        try:
            conn, addr = listener.accept()
            sid = _Ops._alloc_net_id(rt)
            rt._net_tcp_streams[sid] = conn
            return _ok(_RilTup([sid, _RilStr(str(addr[0])), int(addr[1])]))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_read(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
        s = rt._net_tcp_streams.get(int(sid))
        if s is None:
            return _err(10)
        limit = max(0, int(max_bytes))
        if limit == 0:
            return _ok(_RilBytes(b""))
        loop = _Ops._running_loop()
        if loop is not None:
            async def _read() -> Any:
                try:
                    s.setblocking(False)
                    data = await loop.sock_recv(s, limit)
                    return _ok(_RilBytes(data))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _read()
        try:
            return _ok(_RilBytes(s.recv(limit)))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_write(rt: _RilRuntime, sid: int, data: Any) -> Any:
        s = rt._net_tcp_streams.get(int(sid))
        if s is None:
            return _err(10)
        payload = _unwrap_draft(data).v
        loop = _Ops._running_loop()
        if loop is not None:
            async def _write() -> Any:
                try:
                    s.setblocking(False)
                    await loop.sock_sendall(s, payload)
                    return _ok(len(payload))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _write()
        try:
            n = s.send(payload)
            return _ok(int(n))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_tcp_close(rt: _RilRuntime, sid: int) -> Any:
        s = rt._net_tcp_streams.pop(int(sid), None)
        if s is not None:
            try:
                s.close()
            except OSError:
                pass
        return _UNIT

    @staticmethod
    def net_tcp_listener_close(rt: _RilRuntime, lid: int) -> Any:
        s = rt._net_tcp_listeners.pop(int(lid), None)
        if s is not None:
            try:
                s.close()
            except OSError:
                pass
        return _UNIT

    @staticmethod
    def net_tcp_local_addr(rt: _RilRuntime, lid: int) -> Any:
        s = rt._net_tcp_listeners.get(int(lid))
        if s is None:
            return _err(10)
        try:
            addr = s.getsockname()
            return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_udp_bind(rt: _RilRuntime, host: Any, port: int) -> Any:
        try:
            h = _unwrap_draft(host).v
            af = socket.AF_INET6 if ":" in h else socket.AF_INET
            s = socket.socket(af, socket.SOCK_DGRAM)
            s.bind((h, int(port)))
            sid = _Ops._alloc_net_id(rt)
            rt._net_udp_sockets[sid] = s
            return _ok(sid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_udp_send_to(rt: _RilRuntime, sid: int, data: Any, host: Any, port: int) -> Any:
        s = rt._net_udp_sockets.get(int(sid))
        if s is None:
            return _err(10)
        payload = _unwrap_draft(data).v
        dest = (_unwrap_draft(host).v, int(port))
        loop = _Ops._running_loop()
        if loop is not None:
            async def _sendto() -> Any:
                s.setblocking(False)
                while True:
                    try:
                        n = s.sendto(payload, dest)
                        return _ok(int(n))
                    except BlockingIOError:
                        fut = loop.create_future()
                        fd = s.fileno()
                        def _ready() -> None:
                            if not fut.done():
                                fut.set_result(None)
                        loop.add_writer(fd, _ready)
                        try:
                            await fut
                        finally:
                            loop.remove_writer(fd)
                    except OSError as exc:
                        return _err(_Ops._map_net_err(exc))
            return _sendto()
        try:
            n = s.sendto(payload, dest)
            return _ok(int(n))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_udp_recv_from(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
        s = rt._net_udp_sockets.get(int(sid))
        if s is None:
            return _err(10)
        limit = max(0, int(max_bytes))
        loop = _Ops._running_loop()
        if loop is not None:
            async def _recvfrom() -> Any:
                s.setblocking(False)
                while True:
                    try:
                        payload, addr = s.recvfrom(limit)
                        return _ok(_RilTup([_RilBytes(payload), _RilStr(str(addr[0])), int(addr[1])]))
                    except BlockingIOError:
                        fut = loop.create_future()
                        fd = s.fileno()
                        def _ready() -> None:
                            if not fut.done():
                                fut.set_result(None)
                        loop.add_reader(fd, _ready)
                        try:
                            await fut
                        finally:
                            loop.remove_reader(fd)
                    except OSError as exc:
                        return _err(_Ops._map_net_err(exc))
            return _recvfrom()
        try:
            payload, addr = s.recvfrom(limit)
            return _ok(_RilTup([_RilBytes(payload), _RilStr(str(addr[0])), int(addr[1])]))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_udp_close(rt: _RilRuntime, sid: int) -> Any:
        s = rt._net_udp_sockets.pop(int(sid), None)
        if s is not None:
            try:
                s.close()
            except OSError:
                pass
        return _UNIT

    @staticmethod
    def net_udp_local_addr(rt: _RilRuntime, sid: int) -> Any:
        s = rt._net_udp_sockets.get(int(sid))
        if s is None:
            return _err(10)
        try:
            addr = s.getsockname()
            return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_connect(rt: _RilRuntime, path: Any) -> Any:
        if not hasattr(socket, "AF_UNIX"):
            return _err(13)
        p = _unwrap_draft(path).v
        loop = _Ops._running_loop()
        if loop is not None:
            async def _connect() -> Any:
                s = None
                try:
                    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                    s.setblocking(False)
                    await loop.sock_connect(s, p)
                    sid = _Ops._alloc_net_id(rt)
                    rt._net_unix_streams[sid] = s
                    return _ok(sid)
                except OSError as exc:
                    if s is not None:
                        s.close()
                    return _err(_Ops._map_net_err(exc))
            return _connect()
        try:
            s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            s.connect(p)
            sid = _Ops._alloc_net_id(rt)
            rt._net_unix_streams[sid] = s
            return _ok(sid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_listen(rt: _RilRuntime, path: Any) -> Any:
        if not hasattr(socket, "AF_UNIX"):
            return _err(13)
        try:
            p = _unwrap_draft(path).v
            s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            s.bind(p)
            s.listen(128)
            lid = _Ops._alloc_net_id(rt)
            rt._net_unix_listeners[lid] = s
            return _ok(lid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_accept(rt: _RilRuntime, lid: int) -> Any:
        listener = rt._net_unix_listeners.get(int(lid))
        if listener is None:
            return _err(10)
        loop = _Ops._running_loop()
        if loop is not None:
            async def _accept() -> Any:
                try:
                    listener.setblocking(False)
                    conn, _ = await loop.sock_accept(listener)
                    conn.setblocking(False)
                    sid = _Ops._alloc_net_id(rt)
                    rt._net_unix_streams[sid] = conn
                    return _ok(sid)
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _accept()
        try:
            conn, _ = listener.accept()
            sid = _Ops._alloc_net_id(rt)
            rt._net_unix_streams[sid] = conn
            return _ok(sid)
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_read(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
        s = rt._net_unix_streams.get(int(sid))
        if s is None:
            return _err(10)
        limit = max(0, int(max_bytes))
        if limit == 0:
            return _ok(_RilBytes(b""))
        loop = _Ops._running_loop()
        if loop is not None:
            async def _read() -> Any:
                try:
                    s.setblocking(False)
                    data = await loop.sock_recv(s, limit)
                    return _ok(_RilBytes(data))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _read()
        try:
            return _ok(_RilBytes(s.recv(limit)))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_write(rt: _RilRuntime, sid: int, data: Any) -> Any:
        s = rt._net_unix_streams.get(int(sid))
        if s is None:
            return _err(10)
        payload = _unwrap_draft(data).v
        loop = _Ops._running_loop()
        if loop is not None:
            async def _write() -> Any:
                try:
                    s.setblocking(False)
                    await loop.sock_sendall(s, payload)
                    return _ok(len(payload))
                except OSError as exc:
                    return _err(_Ops._map_net_err(exc))
            return _write()
        try:
            return _ok(int(s.send(payload)))
        except OSError as exc:
            return _err(_Ops._map_net_err(exc))

    @staticmethod
    def net_unix_close(rt: _RilRuntime, sid: int) -> Any:
        s = rt._net_unix_streams.pop(int(sid), None)
        if s is not None:
            try:
                s.close()
            except OSError:
                pass
        return _UNIT

    @staticmethod
    def net_unix_listener_close(rt: _RilRuntime, lid: int) -> Any:
        s = rt._net_unix_listeners.pop(int(lid), None)
        if s is not None:
            try:
                s.close()
            except OSError:
                pass
        return _UNIT

    # @ril-end-section

    # @ril-section: COLLECTIONS
    @staticmethod
    def array_split_view(rt: _RilRuntime, arr: Any, offset: int, length: int) -> Any:
        a = _unwrap_draft(arr)
        o = max(0, int(offset))
        l = max(0, int(length))
        view = _RilArr(list(a.items[o : o + l]))
        return view

    @staticmethod
    def array_split_commit(rt: _RilRuntime, arr: Any, view: Any, offset: int) -> Any:
        a = _unwrap_draft(arr)
        v = _unwrap_draft(view)
        o = max(0, int(offset))
        a.items[o : o + len(v.items)] = v.items
        return _UNIT

    # @ril-end-section

    # @ril-section: SYS_BUF
    @staticmethod
    def sys_buf_alloc(rt: _RilRuntime, count: int, init: Any, elem_size: int, elem_kind: int) -> int:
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
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._sys_bufs[hid] = entry
        return hid

    @staticmethod
    def sys_buf_alloc_f64(rt: _RilRuntime, count: int, init: float) -> int:
        return _Ops.sys_buf_alloc(rt, count, float(init), 8, 2)

    @staticmethod
    def sys_buf_free(rt: _RilRuntime, handle: int) -> Any:
        rt._sys_bufs.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def sys_buf_len(rt: _RilRuntime, handle: int) -> int:
        e = rt._sys_bufs.get(int(handle))
        return e.length if e is not None else 0

    @staticmethod
    def sys_buf_get(rt: _RilRuntime, handle: int, idx: int) -> Any:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        if e is None or i < 0 or i >= e.length:
            return _UNIT
        if e.backing is not None:
            v = e.backing[i]
            return float(v) if e.elem_kind in (2, 6) else int(v)
        assert e.values is not None
        return e.values[i]

    @staticmethod
    def sys_buf_set(rt: _RilRuntime, handle: int, idx: int, val: Any) -> Any:
        e = rt._sys_bufs.get(int(handle))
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

    @staticmethod
    def sys_buf_get_f64(rt: _RilRuntime, handle: int, idx: int) -> float:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        if e is None or i < 0 or i >= e.length or e.backing is None:
            return 0.0
        return float(e.backing[i])

    @staticmethod
    def sys_buf_set_f64(rt: _RilRuntime, handle: int, idx: int, val: float) -> Any:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        if e is not None and 0 <= i < e.length and e.backing is not None:
            e.backing[i] = float(val)
        return _UNIT

    @staticmethod
    def sys_buf_get_word(rt: _RilRuntime, handle: int, idx: int, word_idx: int) -> Any:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        w = int(word_idx)
        if e is None or e.values is None or i < 0 or i >= e.length or w < 0 or w >= e.record_words:
            return _UNIT
        return e.values[i * e.record_words + w]

    @staticmethod
    def sys_buf_get_word_f64(rt: _RilRuntime, handle: int, idx: int, word_idx: int) -> float:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        w = int(word_idx)
        if e is None or e.values is None or i < 0 or i >= e.length or w < 0 or w >= e.record_words:
            return 0.0
        return float(e.values[i * e.record_words + w])

    @staticmethod
    def sys_buf_set_word(rt: _RilRuntime, handle: int, idx: int, word_idx: int, val: Any) -> Any:
        e = rt._sys_bufs.get(int(handle))
        i = int(idx)
        w = int(word_idx)
        if e is not None and e.values is not None and 0 <= i < e.length and 0 <= w < e.record_words:
            e.values[i * e.record_words + w] = val
        return _UNIT

    @staticmethod
    def sys_buf_fill(rt: _RilRuntime, handle: int, val: Any) -> Any:
        e = rt._sys_bufs.get(int(handle))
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

    @staticmethod
    def sys_buf_fill_f64(rt: _RilRuntime, handle: int, val: float) -> Any:
        return _Ops.sys_buf_fill(rt, handle, float(val))

    @staticmethod
    def sys_buf_copy_from(
        rt: _RilRuntime,
        dst_h: int,
        dst_off: int,
        src_h: int,
        src_off: int,
        count: int,
    ) -> bool:
        dst = rt._sys_bufs.get(int(dst_h))
        src = rt._sys_bufs.get(int(src_h))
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

    @staticmethod
    def sys_buf_copy_within(
        rt: _RilRuntime, handle: int, src_off: int, dst_off: int, count: int
    ) -> bool:
        return _Ops.sys_buf_copy_from(rt, handle, dst_off, handle, src_off, count)

    @staticmethod
    def sys_buf_equal(rt: _RilRuntime, a_h: int, b_h: int) -> bool:
        a = rt._sys_bufs.get(int(a_h))
        b = rt._sys_bufs.get(int(b_h))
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
            return all(_eq(rt, av, bv) for av, bv in zip(a.values, b.values))
        return False

    @staticmethod
    def sys_buf_resize(rt: _RilRuntime, handle: int, new_len_v: int, fill: Any) -> bool:
        e = rt._sys_bufs.get(int(handle))
        new_len = int(new_len_v)
        if e is None or new_len < 0:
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

    @staticmethod
    def sys_buf_resize_f64(rt: _RilRuntime, handle: int, new_len_v: int, fill: float) -> bool:
        return _Ops.sys_buf_resize(rt, handle, new_len_v, float(fill))

    # @ril-end-section

    # @ril-section: ATOMICS
    @staticmethod
    def atomic_init_stack(rt: _RilRuntime, slot: Any, raw_init: int, bits: int = 64) -> int:
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._atomics[hid] = int(raw_init) & ((1 << bits) - 1)
        return hid

    @staticmethod
    def atomic_alloc(rt: _RilRuntime, raw_init: int, bits: int = 64) -> int:
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._atomics[hid] = int(raw_init) & ((1 << bits) - 1)
        return hid

    @staticmethod
    def atomic_free(rt: _RilRuntime, handle: int) -> Any:
        rt._atomics.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def atomic_load(rt: _RilRuntime, handle: int, _ord: int, bits: int = 64) -> int:
        return rt._atomics.get(int(handle), 0) & ((1 << bits) - 1)

    @staticmethod
    def atomic_store(rt: _RilRuntime, handle: int, val: int, _ord: int, bits: int = 64) -> Any:
        rt._atomics[int(handle)] = int(val) & ((1 << bits) - 1)
        return _UNIT

    @staticmethod
    def atomic_swap(rt: _RilRuntime, handle: int, val: int, _ord: int, bits: int = 64) -> int:
        mask = (1 << bits) - 1
        h = int(handle)
        prev = rt._atomics.get(h, 0) & mask
        rt._atomics[h] = int(val) & mask
        return prev

    @staticmethod
    def atomic_fetch_add(rt: _RilRuntime, handle: int, delta: int, _ord: int, bits: int = 64) -> int:
        mask = (1 << bits) - 1
        h = int(handle)
        prev = rt._atomics.get(h, 0) & mask
        rt._atomics[h] = (prev + int(delta)) & mask
        return prev

    @staticmethod
    def atomic_fetch_sub(rt: _RilRuntime, handle: int, delta: int, _ord: int, bits: int = 64) -> int:
        mask = (1 << bits) - 1
        h = int(handle)
        prev = rt._atomics.get(h, 0) & mask
        rt._atomics[h] = (prev - int(delta)) & mask
        return prev

    @staticmethod
    def atomic_cas(
        rt: _RilRuntime,
        handle: int,
        expected: int,
        desired: int,
        _ord: int,
        out_prev: list[Any],
        bits: int = 64,
    ) -> bool:
        mask = (1 << bits) - 1
        h = int(handle)
        cur = rt._atomics.get(h, 0) & mask
        out_prev[0] = cur
        if cur == (int(expected) & mask):
            rt._atomics[h] = int(desired) & mask
            return True
        return False

    # @ril-end-section

    # @ril-section: PAR_SYNC
    @staticmethod
    def mutex_new(rt: _RilRuntime, init_val: Any, _payload_bytes: int) -> int:
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._mutexes[hid] = [init_val, False]
        return hid

    @staticmethod
    def mutex_lock(rt: _RilRuntime, handle: int) -> Any:
        entry = rt._mutexes.get(int(handle))
        if entry is None:
            return _UNIT
        if entry[1]:
            return rt.raise_panic("re-entrant Mutex::lock deadlock")
        entry[1] = True
        return entry[0]

    @staticmethod
    def mutex_try_lock(rt: _RilRuntime, handle: int, out_val: list[Any]) -> bool:
        entry = rt._mutexes.get(int(handle))
        if entry is None or entry[1]:
            return False
        entry[1] = True
        out_val[0] = entry[0]
        return True

    @staticmethod
    def mutex_unlock(rt: _RilRuntime, handle: int) -> Any:
        entry = rt._mutexes.get(int(handle))
        if entry is not None:
            entry[1] = False
        return _UNIT

    @staticmethod
    def mutex_set(rt: _RilRuntime, handle: int, val: Any) -> Any:
        entry = rt._mutexes.get(int(handle))
        if entry is None:
            return _UNIT
        if entry[1]:
            return rt.raise_panic("re-entrant Mutex::set deadlock")
        entry[0] = val
        return _UNIT

    @staticmethod
    def mutex_free(rt: _RilRuntime, handle: int) -> Any:
        rt._mutexes.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def chan_new(rt: _RilRuntime, cap: int, _elem_bytes: int) -> int:
        c = int(cap)
        if c <= 0:
            return 0
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._channels[hid] = {"cap": c, "buf": [], "tx_closed": False, "rx_closed": False}
        return hid

    @staticmethod
    def chan_send(rt: _RilRuntime, handle: int, val: Any, mode_flags: int) -> int:
        ch = rt._channels.get(int(handle))
        if ch is None or ch["rx_closed"] or ch["tx_closed"]:
            return 2
        is_try = (int(mode_flags) & 1) != 0
        is_new = (int(mode_flags) & 2) != 0
        if len(ch["buf"]) < ch["cap"]:
            ch["buf"].append((val, is_new))
            return 0
        if is_try:
            return 1
        rt.raise_panic("Channel::send blocked on full channel in single-threaded Python runtime")
        return 2

    @staticmethod
    def chan_recv(rt: _RilRuntime, handle: int, out_buf: list[Any], mode_flags: int) -> int:
        ch = rt._channels.get(int(handle))
        if ch is None:
            return 2
        is_try = (int(mode_flags) & 1) != 0
        is_recv_new = (int(mode_flags) & 2) != 0
        if ch["buf"]:
            val, was_new = ch["buf"].pop(0)
            if is_recv_new and not was_new:
                val = _clone(rt, val)
            out_buf[0] = val
            return 0
        if ch["tx_closed"]:
            return 2
        if is_try:
            return 1
        rt.raise_panic("Channel::recv blocked on empty channel in single-threaded Python runtime")
        return 2

    @staticmethod
    def chan_close_tx(rt: _RilRuntime, handle: int) -> Any:
        ch = rt._channels.get(int(handle))
        if ch is not None:
            ch["tx_closed"] = True
            if ch["rx_closed"]:
                rt._channels.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def chan_close_rx(rt: _RilRuntime, handle: int) -> Any:
        ch = rt._channels.get(int(handle))
        if ch is not None:
            ch["rx_closed"] = True
            ch["buf"].clear()
            if ch["tx_closed"]:
                rt._channels.pop(int(handle), None)
        return _UNIT

    @staticmethod
    def shared_cell_new(rt: _RilRuntime, init_val: Any) -> int:
        with rt._shared_cell_lock:
            cid = rt._next_sync_id
            rt._next_sync_id += 1
            rt._shared_cells[cid] = init_val
            return cid

    @staticmethod
    def shared_cell_load(rt: _RilRuntime, handle: int) -> Any:
        with rt._shared_cell_lock:
            return rt._shared_cells.get(int(handle), _UNIT)

    @staticmethod
    def shared_cell_store(rt: _RilRuntime, handle: int, val: Any) -> Any:
        with rt._shared_cell_lock:
            rt._shared_cells[int(handle)] = val
        return _UNIT

    @staticmethod
    def shared_cell_cas(rt: _RilRuntime, handle: int, expected: Any, next_val: Any) -> bool:
        with rt._shared_cell_lock:
            cid = int(handle)
            cur = rt._shared_cells.get(cid)
            if cur is expected or cur == expected:
                rt._shared_cells[cid] = next_val
                return True
            return False

    # @ril-end-section

    # @ril-section: CONC
    @staticmethod
    def _sim_mark_runnable(fiber: _FiberState, ctx: _SimContext | None) -> None:
        if ctx is None:
            return
        if fiber.sim_ctx is not ctx:
            if fiber.sim_ctx is not None and fiber.sim_runnable:
                fiber.sim_runnable = False
                fiber.sim_ctx.active_runnable = max(0, fiber.sim_ctx.active_runnable - 1)
            fiber.sim_ctx = ctx
        if not fiber.sim_runnable:
            fiber.sim_runnable = True
            ctx.active_runnable += 1

    @staticmethod
    def _sim_mark_parked_or_done(fiber: _FiberState, loop: Any) -> None:
        ctx = fiber.sim_ctx
        if ctx is None:
            return
        if fiber.sim_runnable:
            fiber.sim_runnable = False
            ctx.active_runnable = max(0, ctx.active_runnable - 1)
        if ctx.active_runnable == 0 and loop is not None:
            _Ops._conc_schedule_sim_pump(ctx, loop)

    @staticmethod
    def _conc_schedule_sim_pump(ctx: _SimContext, loop: Any) -> None:
        if ctx.pump_scheduled:
            return
        ctx.pump_scheduled = True

        def _pump() -> None:
            ctx.pump_scheduled = False
            if ctx.active_runnable > 0:
                return
            ctx.yields = [(f, fut) for f, fut in ctx.yields if not fut.done()]
            if ctx.yields:
                idx = ctx.next_rand() % len(ctx.yields) if len(ctx.yields) > 1 else 0
                y_fiber, picked = ctx.yields.pop(idx)
                if not picked.done():
                    _Ops._sim_mark_runnable(y_fiber, ctx)
                    picked.set_result(None)
                return
            ctx.timers = [t for t in ctx.timers if not t[3].done()]
            if ctx.timers:
                best_idx = 0
                for i in range(1, len(ctx.timers)):
                    if (ctx.timers[i][0], ctx.timers[i][1]) < (
                        ctx.timers[best_idx][0],
                        ctx.timers[best_idx][1],
                    ):
                        best_idx = i
                wake_ms, _, t_fiber, fut = ctx.timers.pop(best_idx)
                if wake_ms > ctx.now_ms:
                    ctx.now_ms = wake_ms
                if not fut.done():
                    _Ops._sim_mark_runnable(t_fiber, ctx)
                    fut.set_result(None)
                return
            if ctx.waiters:
                err = RilAbortError(
                    "[RT_PANIC] Conc::sim deadlock: all fibers parked with no runnable tasks or pending timers"
                )
                pending = list(ctx.waiters.items())
                ctx.waiters.clear()
                for w_fiber, w_fut in pending:
                    _Ops._sim_mark_runnable(w_fiber, ctx)
                    if not w_fut.done():
                        w_fut.set_exception(err)

        loop.call_soon(_pump)

    @staticmethod
    def conc_sim_enter(rt: _RilRuntime, seed: int, start_ms: int) -> int:
        idx = len(rt._conc_saved_modes)
        rt._conc_saved_modes.append(rt._conc_mode)
        sim_ctx = _SimContext(seed, start_ms)
        rt._conc_mode = {"kind": "sim", "sim": sim_ctx}
        _Ops._sim_mark_runnable(rt.fiber, sim_ctx)
        return idx

    @staticmethod
    def conc_sim_exit(rt: _RilRuntime, prev: int) -> Any:
        exiting = rt._conc_mode.get("sim")
        if rt._conc_saved_modes:
            rt._conc_mode = rt._conc_saved_modes.pop()
        outer_sim = rt._conc_mode.get("sim")
        if exiting is not None and rt.fiber.sim_ctx is exiting:
            _Ops._sim_mark_parked_or_done(rt.fiber, _Ops._running_loop())
            rt.fiber.sim_ctx = outer_sim
            if outer_sim is not None:
                _Ops._sim_mark_runnable(rt.fiber, outer_sim)
        return _UNIT

    @staticmethod
    def conc_host_enter(rt: _RilRuntime) -> int:
        idx = len(rt._conc_saved_modes)
        rt._conc_saved_modes.append(rt._conc_mode)
        rt._conc_mode = {"kind": "host", "sim": None}
        return idx

    @staticmethod
    def conc_host_exit(rt: _RilRuntime, prev: int) -> Any:
        if rt._conc_saved_modes:
            rt._conc_mode = rt._conc_saved_modes.pop()
        return _UNIT

    @staticmethod
    def conc_clock_ms(rt: _RilRuntime) -> int:
        sim_ctx = rt._conc_mode.get("sim")
        if sim_ctx is not None:
            return int(sim_ctx.now_ms)
        return (time.monotonic_ns() - rt._t0_ns) // 1_000_000

    @staticmethod
    def conc_clock_ns(rt: _RilRuntime) -> int:
        sim_ctx = rt._conc_mode.get("sim")
        if sim_ctx is not None:
            return int(sim_ctx.now_ms) * 1_000_000
        return time.monotonic_ns() - rt._t0_ns

    @staticmethod
    def conc_sleep_ms(rt: _RilRuntime, ms: int) -> Any:
        dur = max(0, int(ms))
        loop = _Ops._running_loop()
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        if sim_ctx is not None:
            if loop is None:
                sim_ctx.now_ms += dur
                return _UNIT
            fiber = rt.fiber
            wake_ms = sim_ctx.now_ms + dur
            sim_ctx.seq += 1
            fut: asyncio.Future[Any] = loop.create_future()
            sim_ctx.timers.append((wake_ms, sim_ctx.seq, fiber, fut))

            async def _wait_sim() -> Any:
                await fut
                return _UNIT

            return _wait_sim()
        return _Ops.time_sleep_ms(rt, dur)

    @staticmethod
    def conc_yield(rt: _RilRuntime) -> Any:
        loop = _Ops._running_loop()
        if loop is None:
            return _UNIT
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        if sim_ctx is not None:
            fiber = rt.fiber
            fut: asyncio.Future[Any] = loop.create_future()
            sim_ctx.yields.append((fiber, fut))

            async def _wait_yield() -> Any:
                await fut
                return _UNIT

            return _wait_yield()

        async def _host_yield() -> Any:
            await asyncio.sleep(0)
            return _UNIT

        return _host_yield()

    @staticmethod
    def conc_scope_enter(rt: _RilRuntime) -> int:
        sid = rt._conc_next_id
        rt._conc_next_id += 1
        rt._conc_scopes[sid] = []
        return sid

    @staticmethod
    def conc_scope_exit(rt: _RilRuntime, scope_id: int) -> Any:
        tids = rt._conc_scopes.pop(int(scope_id), [])
        parent_fiber = rt.fiber
        sim_ctx = parent_fiber.sim_ctx
        pending: list[tuple[asyncio.Task[Any], _FiberState | None]] = []
        for tid in reversed(tids):
            info = rt._conc_tasks.pop(tid, None)
            if info is not None:
                t = info["task"]
                cf: _FiberState | None = info.get("fiber")
                if t is not None and not t.done():
                    if cf is not None and sim_ctx is not None:
                        _Ops._sim_mark_runnable(cf, sim_ctx)
                    t.cancel()
                    pending.append((t, cf))
        if not pending or _Ops._running_loop() is None:
            return _UNIT

        async def _drain() -> Any:
            for t, _ in pending:
                try:
                    await t
                except BaseException:
                    pass
            if sim_ctx is not None:
                _Ops._sim_mark_runnable(parent_fiber, sim_ctx)
            return _UNIT

        return _drain()

    @staticmethod
    def conc_spawn(rt: _RilRuntime, scope_id: int, task_clo: Any) -> int:
        clo = _unwrap_draft(task_clo)
        tid = rt._conc_next_id
        rt._conc_next_id += 1
        inherited = list(rt.fiber.handler_stack)
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        loop = _Ops._running_loop()
        if loop is not None:
            child_fiber = _FiberState()
            child_fiber.handler_stack.extend(inherited)
            if sim_ctx is not None:
                _Ops._sim_mark_runnable(child_fiber, sim_ctx)
            waiters: list[tuple[_FiberState, asyncio.Future[Any]]] = []

            def _on_settled() -> None:
                for w_fiber, w_fut in waiters:
                    if sim_ctx is not None:
                        sim_ctx.waiters.pop(w_fiber, None)
                        _Ops._sim_mark_runnable(w_fiber, sim_ctx)
                    if not w_fut.done():
                        w_fut.set_result(None)
                waiters.clear()

            task = loop.create_task(
                _run_async(
                    rt,
                    clo.fn,
                    clo.env,
                    [],
                    False,
                    None,
                    fiber=child_fiber,
                    on_settled=_on_settled,
                )
            )
            rt._conc_tasks[tid] = {
                "task": task,
                "fiber": child_fiber,
                "waiters": waiters,
                "sync_val": _UNIT,
                "sync_done": False,
            }
        else:
            val = _run_sync(rt, clo.fn, clo.env, [])
            rt._conc_tasks[tid] = {
                "task": None,
                "fiber": None,
                "waiters": [],
                "sync_val": val,
                "sync_done": True,
            }
        sc = rt._conc_scopes.get(int(scope_id))
        if sc is not None:
            sc.append(tid)
        return tid

    @staticmethod
    def conc_join(rt: _RilRuntime, task_id: int) -> Any:
        info = rt._conc_tasks.get(int(task_id))
        if info is None:
            rt.raise_panic("Conc::Task handle no longer exists")
            return _UNIT
        if info["sync_done"]:
            return info["sync_val"]
        task = info["task"]
        parent_fiber = rt.fiber
        sim_ctx = parent_fiber.sim_ctx
        loop = _Ops._running_loop()
        if task.done():
            try:
                return task.result()
            except RilAbortError as exc:
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return _UNIT

        wait_fut: asyncio.Future[Any] | None = None
        if sim_ctx is not None and loop is not None:
            wait_fut = loop.create_future()
            info["waiters"].append((parent_fiber, wait_fut))
            sim_ctx.waiters[parent_fiber] = wait_fut

        async def _await_task() -> Any:
            try:
                if wait_fut is not None:
                    await wait_fut
                return await task
            except RilAbortError as exc:
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return _UNIT
            finally:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)

        return _await_task()

    @staticmethod
    def conc_race(rt: _RilRuntime, first_clo: Any, second_clo: Any, out_slot: list[Any]) -> Any:
        c1 = _unwrap_draft(first_clo)
        c2 = _unwrap_draft(second_clo)
        parent_fiber = rt.fiber
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        inherited = list(parent_fiber.handler_stack)
        loop = _Ops._running_loop()
        if loop is None:
            out_slot[0] = _run_sync(rt, c1.fn, c1.env, [])
            return 0

        f1 = _FiberState()
        f1.handler_stack.extend(inherited)
        f2 = _FiberState()
        f2.handler_stack.extend(inherited)
        if sim_ctx is not None:
            _Ops._sim_mark_runnable(f1, sim_ctx)
            _Ops._sim_mark_runnable(f2, sim_ctx)
        race_fut: asyncio.Future[Any] = loop.create_future()
        if sim_ctx is not None:
            sim_ctx.waiters[parent_fiber] = race_fut
        winner_ref: list[int | None] = [None]

        async def _do_race() -> Any:
            t1: asyncio.Task[Any] | None = None
            t2: asyncio.Task[Any] | None = None

            def _on_done(idx: int) -> None:
                if winner_ref[0] is not None:
                    return
                winner_ref[0] = idx
                other_t = t2 if idx == 0 else t1
                other_f = f2 if idx == 0 else f1
                if other_t is not None and not other_t.done():
                    if sim_ctx is not None:
                        _Ops._sim_mark_runnable(other_f, sim_ctx)
                    other_t.cancel()
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                    _Ops._sim_mark_runnable(parent_fiber, sim_ctx)
                if not race_fut.done():
                    race_fut.set_result(idx)

            t1 = loop.create_task(
                _run_async(
                    rt,
                    c1.fn,
                    c1.env,
                    [],
                    False,
                    None,
                    fiber=f1,
                    on_settled=lambda: _on_done(0),
                )
            )
            t2 = loop.create_task(
                _run_async(
                    rt,
                    c2.fn,
                    c2.env,
                    [],
                    False,
                    None,
                    fiber=f2,
                    on_settled=lambda: _on_done(1),
                )
            )
            try:
                win_idx = await race_fut
            except asyncio.CancelledError:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                for t, cf in ((t2, f2), (t1, f1)):
                    if not t.done():
                        if sim_ctx is not None:
                            _Ops._sim_mark_runnable(cf, sim_ctx)
                        t.cancel()
                for t in (t2, t1):
                    try:
                        await t
                    except BaseException:
                        pass
                raise
            except RilAbortError as exc:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return 0
            winner = t1 if win_idx == 0 else t2
            loser = t2 if win_idx == 0 else t1
            if not loser.done():
                loser_f = f2 if win_idx == 0 else f1
                if sim_ctx is not None:
                    _Ops._sim_mark_runnable(loser_f, sim_ctx)
                loser.cancel()
            try:
                await loser
            except BaseException:
                pass
            if sim_ctx is not None:
                _Ops._sim_mark_runnable(parent_fiber, sim_ctx)
            try:
                out_slot[0] = winner.result()
            except RilAbortError as exc:
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return win_idx
            return win_idx

        return _do_race()

    @staticmethod
    def conc_race_any(rt: _RilRuntime, tasks_arr: Any, out_slot: list[Any]) -> Any:
        arr = _unwrap_draft(tasks_arr)
        if not isinstance(arr, _RilArr) or not arr.items:
            rt.raise_panic("Conc::race_any requires a non-empty task array")
            return 0
        closures = [_unwrap_draft(c) for c in arr.items]
        parent_fiber = rt.fiber
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        inherited = list(parent_fiber.handler_stack)
        loop = _Ops._running_loop()
        if loop is None:
            out_slot[0] = _run_sync(rt, closures[0].fn, closures[0].env, [])
            return 0

        fibers: list[_FiberState] = []
        for _ in closures:
            f = _FiberState()
            f.handler_stack.extend(inherited)
            if sim_ctx is not None:
                _Ops._sim_mark_runnable(f, sim_ctx)
            fibers.append(f)
        race_fut: asyncio.Future[Any] = loop.create_future()
        if sim_ctx is not None:
            sim_ctx.waiters[parent_fiber] = race_fut
        winner_ref: list[int | None] = [None]

        async def _do_race_any() -> Any:
            tasks: list[asyncio.Task[Any]] = []

            def _on_done(idx: int) -> None:
                if winner_ref[0] is not None:
                    return
                winner_ref[0] = idx
                for j in range(len(tasks) - 1, -1, -1):
                    if j != idx and not tasks[j].done():
                        if sim_ctx is not None:
                            _Ops._sim_mark_runnable(fibers[j], sim_ctx)
                        tasks[j].cancel()
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                    _Ops._sim_mark_runnable(parent_fiber, sim_ctx)
                if not race_fut.done():
                    race_fut.set_result(idx)

            for i, (clo, f) in enumerate(zip(closures, fibers)):
                t = loop.create_task(
                    _run_async(
                        rt,
                        clo.fn,
                        clo.env,
                        [],
                        False,
                        None,
                        fiber=f,
                        on_settled=(lambda idx=i: _on_done(idx)),
                    )
                )
                tasks.append(t)
            try:
                win_idx = await race_fut
            except asyncio.CancelledError:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                for j in range(len(tasks) - 1, -1, -1):
                    if not tasks[j].done():
                        if sim_ctx is not None:
                            _Ops._sim_mark_runnable(fibers[j], sim_ctx)
                        tasks[j].cancel()
                for j in range(len(tasks) - 1, -1, -1):
                    try:
                        await tasks[j]
                    except BaseException:
                        pass
                raise
            except RilAbortError as exc:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(parent_fiber, None)
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return 0
            for j in range(len(tasks) - 1, -1, -1):
                if j != win_idx:
                    if not tasks[j].done():
                        if sim_ctx is not None:
                            _Ops._sim_mark_runnable(fibers[j], sim_ctx)
                        tasks[j].cancel()
                    try:
                        await tasks[j]
                    except BaseException:
                        pass
            if sim_ctx is not None:
                _Ops._sim_mark_runnable(parent_fiber, sim_ctx)
            try:
                out_slot[0] = tasks[win_idx].result()
            except RilAbortError as exc:
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return win_idx
            return win_idx

        return _do_race_any()

    @staticmethod
    def _conc_wake_one_waiter(waiters: list[tuple[_FiberState, asyncio.Future[Any]]]) -> None:
        while waiters:
            w_fiber, w_fut = waiters.pop(0)
            if w_fut.done():
                continue
            sctx = w_fiber.sim_ctx
            if sctx is not None:
                sctx.waiters.pop(w_fiber, None)
                _Ops._sim_mark_runnable(w_fiber, sctx)
            w_fut.set_result(None)
            return

    @staticmethod
    def _conc_wake_all_waiters(waiters: list[tuple[_FiberState, asyncio.Future[Any]]]) -> None:
        pending = list(waiters)
        waiters.clear()
        for w_fiber, w_fut in pending:
            if w_fut.done():
                continue
            sctx = w_fiber.sim_ctx
            if sctx is not None:
                sctx.waiters.pop(w_fiber, None)
                _Ops._sim_mark_runnable(w_fiber, sctx)
            w_fut.set_result(None)

    @staticmethod
    def conc_chan_new(rt: _RilRuntime, cap: int) -> int:
        c = max(1, int(cap))
        cid = rt._conc_next_id
        rt._conc_next_id += 1
        rt._conc_chans[cid] = {
            "cap": c,
            "buf": [],
            "tx_closed": False,
            "rx_closed": False,
            "send_waiters": [],
            "recv_waiters": [],
        }
        return cid

    @staticmethod
    def conc_chan_try_send(rt: _RilRuntime, handle: int, val: Any, mode_flags: int) -> int:
        ch = rt._conc_chans.get(int(handle))
        if ch is None or ch["rx_closed"] or ch["tx_closed"]:
            return 2
        if len(ch["buf"]) < ch["cap"]:
            ch["buf"].append((val, (int(mode_flags) & 1) != 0))
            _Ops._conc_wake_one_waiter(ch["recv_waiters"])
            return 0
        return 1

    @staticmethod
    def conc_chan_send(rt: _RilRuntime, handle: int, val: Any, mode_flags: int) -> Any:
        ch = rt._conc_chans.get(int(handle))
        if ch is None or ch["rx_closed"] or ch["tx_closed"]:
            return 2
        is_new = (int(mode_flags) & 1) != 0
        if len(ch["buf"]) < ch["cap"]:
            ch["buf"].append((val, is_new))
            _Ops._conc_wake_one_waiter(ch["recv_waiters"])
            return 0
        loop = _Ops._running_loop()
        if loop is None:
            rt.raise_panic("deadlock in Conc::Channel::send")
            return 2
        fiber = rt.fiber
        sim_ctx = fiber.sim_ctx
        first_fut: asyncio.Future[Any] = loop.create_future()
        ch["send_waiters"].append((fiber, first_fut))
        if sim_ctx is not None:
            sim_ctx.waiters[fiber] = first_fut

        async def _wait_send() -> int:
            cur_fut: asyncio.Future[Any] | None = first_fut
            try:
                while True:
                    if cur_fut is not None:
                        await cur_fut
                        cur_fut = None
                    if ch["rx_closed"] or ch["tx_closed"]:
                        return 2
                    if len(ch["buf"]) < ch["cap"]:
                        ch["buf"].append((val, is_new))
                        _Ops._conc_wake_one_waiter(ch["recv_waiters"])
                        return 0
                    cur_fut = loop.create_future()
                    ch["send_waiters"].append((fiber, cur_fut))
                    if sim_ctx is not None:
                        sim_ctx.waiters[fiber] = cur_fut
                    _Ops._sim_mark_parked_or_done(fiber, loop)
            except asyncio.CancelledError:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                if cur_fut is not None:
                    ch["send_waiters"] = [w for w in ch["send_waiters"] if w[1] is not cur_fut]
                if len(ch["buf"]) < ch["cap"] or ch["rx_closed"] or ch["tx_closed"]:
                    _Ops._conc_wake_one_waiter(ch["send_waiters"])
                raise
            except RilAbortError as exc:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return 2

        return _wait_send()

    @staticmethod
    def conc_chan_try_recv(rt: _RilRuntime, handle: int, out_buf: list[Any]) -> int:
        ch = rt._conc_chans.get(int(handle))
        if ch is None:
            return 2
        if ch["buf"]:
            val, _ = ch["buf"].pop(0)
            out_buf[0] = val
            _Ops._conc_wake_one_waiter(ch["send_waiters"])
            return 0
        return 2 if ch["tx_closed"] else 1

    @staticmethod
    def conc_chan_recv(rt: _RilRuntime, handle: int, out_buf: list[Any], mode_flags: int) -> Any:
        ch = rt._conc_chans.get(int(handle))
        if ch is None:
            return 2
        is_recv_new = (int(mode_flags) & 1) != 0
        if ch["buf"]:
            val, was_new = ch["buf"].pop(0)
            out_buf[0] = _clone(rt, val) if (is_recv_new and not was_new) else val
            _Ops._conc_wake_one_waiter(ch["send_waiters"])
            return 0
        if ch["tx_closed"]:
            return 2
        loop = _Ops._running_loop()
        if loop is None:
            rt.raise_panic("deadlock in Conc::Channel::recv")
            return 2
        fiber = rt.fiber
        sim_ctx = fiber.sim_ctx
        first_fut: asyncio.Future[Any] = loop.create_future()
        ch["recv_waiters"].append((fiber, first_fut))
        if sim_ctx is not None:
            sim_ctx.waiters[fiber] = first_fut

        async def _wait_recv() -> int:
            cur_fut: asyncio.Future[Any] | None = first_fut
            try:
                while True:
                    if cur_fut is not None:
                        await cur_fut
                        cur_fut = None
                    if ch["buf"]:
                        val, was_new = ch["buf"].pop(0)
                        out_buf[0] = _clone(rt, val) if (is_recv_new and not was_new) else val
                        _Ops._conc_wake_one_waiter(ch["send_waiters"])
                        return 0
                    if ch["tx_closed"]:
                        return 2
                    cur_fut = loop.create_future()
                    ch["recv_waiters"].append((fiber, cur_fut))
                    if sim_ctx is not None:
                        sim_ctx.waiters[fiber] = cur_fut
                    _Ops._sim_mark_parked_or_done(fiber, loop)
            except asyncio.CancelledError:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                if cur_fut is not None:
                    ch["recv_waiters"] = [w for w in ch["recv_waiters"] if w[1] is not cur_fut]
                if ch["buf"] or ch["tx_closed"]:
                    _Ops._conc_wake_one_waiter(ch["recv_waiters"])
                raise
            except RilAbortError as exc:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return 2

        return _wait_recv()

    @staticmethod
    def conc_chan_close_tx(rt: _RilRuntime, handle: int) -> Any:
        cid = int(handle)
        ch = rt._conc_chans.get(cid)
        if ch is not None:
            ch["tx_closed"] = True
            _Ops._conc_wake_all_waiters(ch["recv_waiters"])
            if ch["rx_closed"] and not ch["buf"]:
                rt._conc_chans.pop(cid, None)
        return _UNIT

    @staticmethod
    def conc_chan_close_rx(rt: _RilRuntime, handle: int) -> Any:
        cid = int(handle)
        ch = rt._conc_chans.get(cid)
        if ch is not None:
            ch["rx_closed"] = True
            ch["buf"].clear()
            _Ops._conc_wake_all_waiters(ch["send_waiters"])
            if ch["tx_closed"]:
                rt._conc_chans.pop(cid, None)
        return _UNIT

    @staticmethod
    def conc_watch_new(rt: _RilRuntime, init_val: Any) -> int:
        wid = rt._conc_next_id
        rt._conc_next_id += 1
        rt._conc_watches[wid] = {"val": init_val, "ver": 0, "closed": False, "waiters": []}
        return wid

    @staticmethod
    def conc_watch_send(rt: _RilRuntime, handle: int, val: Any) -> Any:
        w = rt._conc_watches.get(int(handle))
        if w is not None and not w["closed"]:
            w["val"] = val
            w["ver"] += 1
            _Ops._conc_wake_all_waiters(w["waiters"])
        return _UNIT

    @staticmethod
    def conc_watch_latest(rt: _RilRuntime, handle: int, out_slot: list[Any]) -> int:
        w = rt._conc_watches.get(int(handle))
        if w is None:
            out_slot[0] = _UNIT
            return 0
        out_slot[0] = w["val"]
        return int(w["ver"])

    @staticmethod
    def conc_watch_changed(rt: _RilRuntime, handle: int, since: int, out_slot: list[Any]) -> Any:
        w = rt._conc_watches.get(int(handle))
        if w is None:
            return -1
        since_ver = int(since)
        if w["ver"] > since_ver:
            out_slot[0] = w["val"]
            return int(w["ver"])
        if w["closed"]:
            return -1
        loop = _Ops._running_loop()
        if loop is None:
            rt.raise_panic("deadlock in Conc::Watch::changed_since")
            return -1
        fiber = rt.fiber
        sim_ctx = fiber.sim_ctx
        first_fut: asyncio.Future[Any] = loop.create_future()
        w["waiters"].append((fiber, first_fut))
        if sim_ctx is not None:
            sim_ctx.waiters[fiber] = first_fut

        async def _wait_watch() -> int:
            cur_fut: asyncio.Future[Any] | None = first_fut
            try:
                while True:
                    if cur_fut is not None:
                        await cur_fut
                        cur_fut = None
                    if w["ver"] > since_ver:
                        out_slot[0] = w["val"]
                        return int(w["ver"])
                    if w["closed"]:
                        return -1
                    cur_fut = loop.create_future()
                    w["waiters"].append((fiber, cur_fut))
                    if sim_ctx is not None:
                        sim_ctx.waiters[fiber] = cur_fut
                    _Ops._sim_mark_parked_or_done(fiber, loop)
            except asyncio.CancelledError:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                if cur_fut is not None:
                    w["waiters"] = [x for x in w["waiters"] if x[1] is not cur_fut]
                raise
            except RilAbortError as exc:
                if sim_ctx is not None:
                    sim_ctx.waiters.pop(fiber, None)
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return -1

        return _wait_watch()

    @staticmethod
    def conc_watch_close(rt: _RilRuntime, handle: int) -> Any:
        w = rt._conc_watches.get(int(handle))
        if w is not None:
            w["closed"] = True
            _Ops._conc_wake_all_waiters(w["waiters"])
        return _UNIT

    @staticmethod
    def proc_signal_enter(rt: _RilRuntime) -> int:
        if rt._sig_refcount == 0:
            rt._sig_pending = [0, 0, 0, 0, 0]
            rt._sig_installed = []
            loop = _Ops._running_loop()
            sig_names = ("SIGINT", "SIGTERM", "SIGHUP", "SIGUSR1", "SIGUSR2")
            if loop is not None:
                for idx, name in enumerate(sig_names):
                    sig_num = getattr(_signal, name, None)
                    if sig_num is None:
                        continue

                    def _on_sig(code: int = idx) -> None:
                        waiters = rt._sig_waiters[code]
                        while waiters:
                            fut = waiters.pop(0)
                            if not fut.done():
                                fut.set_result(None)
                                return
                        rt._sig_pending[code] += 1

                    try:
                        loop.add_signal_handler(sig_num, _on_sig)
                        rt._sig_installed.append(sig_num)
                    except (NotImplementedError, RuntimeError, ValueError, OSError):
                        pass
        rt._sig_refcount += 1
        tok = rt._sig_next_token
        rt._sig_next_token += 1
        return tok

    @staticmethod
    def proc_signal_wait(rt: _RilRuntime, code: int) -> Any:
        idx = int(code)
        if idx < 0 or idx >= 5:
            return _UNIT
        if rt._sig_pending[idx] > 0:
            rt._sig_pending[idx] -= 1
            return _UNIT
        loop = _Ops._running_loop()
        if loop is None:
            rt.raise_panic("Process::with_signal_host requires async event loop")
            return _UNIT
        fut: asyncio.Future[Any] = loop.create_future()
        rt._sig_waiters[idx].append(fut)

        async def _wait_sig() -> Any:
            try:
                await fut
                return _UNIT
            except asyncio.CancelledError:
                rt._sig_waiters[idx] = [f for f in rt._sig_waiters[idx] if f is not fut]
                raise

        return _wait_sig()

    @staticmethod
    def proc_signal_exit(rt: _RilRuntime, _token: int) -> Any:
        if rt._sig_refcount <= 0:
            return _UNIT
        rt._sig_refcount -= 1
        if rt._sig_refcount == 0:
            loop = _Ops._running_loop()
            if loop is not None:
                for sig_num in rt._sig_installed:
                    try:
                        loop.remove_signal_handler(sig_num)
                    except (NotImplementedError, RuntimeError, ValueError, OSError):
                        pass
            rt._sig_installed = []
            rt._sig_pending = [0, 0, 0, 0, 0]
        return _UNIT

    @staticmethod
    def conc_blocking(rt: _RilRuntime, work_clo: Any) -> Any:
        clo = _unwrap_draft(work_clo)
        parent_fiber = rt.fiber
        inherited = list(parent_fiber.handler_stack)
        loop = _Ops._running_loop()
        if loop is None:
            return _run_sync(rt, clo.fn, clo.env, [])
        sim_ctx: _SimContext | None = rt._conc_mode.get("sim")
        if sim_ctx is not None:
            async def _sim_block() -> Any:
                fut: asyncio.Future[Any] = loop.create_future()
                sim_ctx.yields.append((parent_fiber, fut))
                await fut
                child_fiber = _FiberState()
                child_fiber.handler_stack.extend(inherited)
                _Ops._sim_mark_runnable(child_fiber, sim_ctx)
                _Ops._sim_mark_parked_or_done(parent_fiber, loop)
                return await _run_async(
                    rt,
                    clo.fn,
                    clo.env,
                    [],
                    False,
                    None,
                    fiber=child_fiber,
                    on_settled=lambda: _Ops._sim_mark_runnable(parent_fiber, sim_ctx),
                )

            return _sim_block()

        async def _host_block() -> Any:
            def _worker() -> Any:
                f = _FiberState()
                f.handler_stack.extend(inherited)
                prev = rt.set_fiber(f)
                try:
                    frames = [_Frame(clo.fn(rt, clo.env))]
                    _, val = _step_trampoline(rt, frames, None, False)
                    if f.unwind_state == _UNWIND_PANIC:
                        raise RilAbortError(f"[RT_PANIC] {f.panic_msg or 'panic'}")
                    return val
                finally:
                    rt.set_fiber(prev)

            try:
                return await asyncio.to_thread(_worker)
            except RilAbortError as exc:
                msg = str(exc)
                if msg.startswith("[RT_PANIC] "):
                    msg = msg[len("[RT_PANIC] ") :]
                rt.raise_panic(msg)
                return _UNIT

        return _host_block()


    # @ril-end-section


# ---------------- Plain Generator Trampoline + Async Driver ----------------


def _find_fn_handler(fiber: _FiberState, op_id: int) -> Any:
    for idx in range(len(fiber.handler_stack) - 1, -1, -1):
        entry = fiber.handler_stack[idx]
        if entry[0] == "fn" and entry[1] == op_id:
            return (idx, entry[2])
        if entry[0] == "fn_frame":
            for pid, clo in entry[1]:
                if pid == op_id:
                    return (idx, clo)
        if entry[0] == "ctl":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id and arm_kind == 0:
                    return (idx, clo)
    return None


# @ril-section: CTL
def _find_ctl_handler(fiber: _FiberState, op_id: int) -> Any:
    for idx in range(len(fiber.handler_stack) - 1, -1, -1):
        entry = fiber.handler_stack[idx]
        if entry[0] == "ctl":
            for pid, arm_kind, clo in entry[1]:
                if pid == op_id:
                    return (idx, arm_kind, clo, entry[2])
    return None


# @ril-end-section


class _Frame:
    __slots__ = ("gen", "cleanup", "saved_handlers", "ctl_marker")

    def __init__(self, gen: Any, cleanup: bool = False, saved_handlers: Any = None, ctl_marker: int = -1) -> None:
        self.gen = gen
        self.cleanup = cleanup
        self.saved_handlers = saved_handlers
        self.ctl_marker = ctl_marker


def _step_trampoline(rt: _RilRuntime, frames: list[_Frame], pending_send: Any, allow_async: bool) -> tuple[bool, Any]:
    fiber = rt.fiber
    send_val = pending_send
    while frames:
        top = frames[-1]
        try:
            cmd = top.gen.send(send_val)
        except StopIteration as stop:
            val = stop.value
            frames.pop()
            if top.saved_handlers is not None:
                fiber.handler_stack.extend(top.saved_handlers)
            if top.ctl_marker >= 0 and len(fiber.handler_stack) > top.ctl_marker:
                del fiber.handler_stack[top.ctl_marker :]
            u = fiber.unwind_state != _UNWIND_NONE
            if top.cleanup:
                rt.leave_cleanup()
            if not frames:
                return (True, val)
            send_val = (u, val)
            continue

        op = cmd[0]
        if op == _OP_CALL:
            _, fn, env, args, cleanup = cmd
            if cleanup:
                rt.enter_cleanup()
            gen = fn(rt, env, *args)
            frames.append(_Frame(gen, cleanup=cleanup))
            send_val = None
        elif op == _OP_CALL_FN_HANDLER:
            _, op_id, args, cleanup = cmd
            found = _find_fn_handler(fiber, int(op_id))
            if found is None:
                rt.raise_panic(f"unhandled effect op {op_id}")
                send_val = (True, _UNIT)
                continue
            h_idx, clo = found
            saved = fiber.handler_stack[h_idx:]
            del fiber.handler_stack[h_idx:]
            if cleanup:
                rt.enter_cleanup()
            gen = clo.fn(rt, clo.env, *args)
            frames.append(_Frame(gen, cleanup=cleanup, saved_handlers=saved))
            send_val = None
        # @ril-section: CTL
        elif op == _OP_WITH_CTL:
            _, entries_val, body_clo, cleanup = cmd
            raw = _unwrap_draft(entries_val).items
            arms = []
            for i in range(0, len(raw) - 2, 3):
                kind_raw = raw[i + 1]
                arm_kind = (1 if kind_raw else 0) if type(kind_raw) is bool else int(kind_raw)
                arms.append((int(raw[i]), arm_kind, raw[i + 2]))
            if cleanup:
                rt.enter_cleanup()
            marker = len(fiber.handler_stack)
            base_frame_idx = len(frames)
            fiber.handler_stack.append(("ctl", arms, base_frame_idx))
            gen = body_clo.fn(rt, body_clo.env)
            frames.append(_Frame(gen, cleanup=cleanup, ctl_marker=marker))
            send_val = None
        elif op == _OP_PERFORM_CTL:
            _, op_id, args, packed, cleanup = cmd
            found = _find_ctl_handler(fiber, int(op_id))
            if found is None:
                rt.raise_panic(f"unhandled ctl op {op_id}")
                send_val = (True, _UNIT)
                continue
            h_idx, arm_kind, h_clo, base_frame_idx = found
            packed_args = args[0] if packed else (_UNIT if not args else _RilTup(list(args)))
            if arm_kind in (2, 4, 5, 6):
                saved = fiber.handler_stack[h_idx:]
                del fiber.handler_stack[h_idx:]
                if arm_kind == 4:
                    gen = h_clo.fn(rt, h_clo.env, _UNIT)
                elif arm_kind == 5:
                    gen = h_clo.fn(rt, h_clo.env, args[0], _UNIT)
                elif arm_kind == 6:
                    gen = h_clo.fn(rt, h_clo.env, args[0], args[1], _UNIT)
                else:
                    gen = h_clo.fn(rt, h_clo.env, packed_args, _UNIT)
                frames.append(_Frame(gen, cleanup=cleanup, saved_handlers=saved))
                send_val = None
            else:
                captured_frames = frames[base_frame_idx:]
                del frames[base_frame_idx:]
                captured_handlers = fiber.handler_stack[h_idx:]
                del fiber.handler_stack[h_idx:]
                if arm_kind == 3:
                    # Direct abort arm: unwind captured frames LIFO then run handler
                    saved_st = (fiber.unwind_state, fiber.panic_msg)
                    fiber.unwind_state = _UNWIND_PANIC
                    fiber.panic_msg = "__ril_ctl_unwind__"
                    for uf in captured_frames:
                        uf.ctl_marker = -1
                    _step_trampoline(rt, list(captured_frames), (True, _UNIT), False)
                    fiber.unwind_state, fiber.panic_msg = saved_st
                    gen = h_clo.fn(rt, h_clo.env, packed_args, _UNIT)
                    frames.append(_Frame(gen, cleanup=cleanup))
                else:
                    k = _RilCont(captured_frames, captured_handlers)
                    gen = h_clo.fn(rt, h_clo.env, packed_args, k)
                    frames.append(_Frame(gen, cleanup=cleanup))
                send_val = None
        elif op == _OP_RESUME_CTL:
            _, k, val, cleanup = cmd
            if not isinstance(k, _RilCont) or k.used:
                rt.raise_panic("continuation already consumed")
                send_val = (True, _UNIT)
                continue
            k.used = True
            # Re-install captured handlers and frames on top of current stack
            new_base = len(frames)
            for h in k.handlers:
                if h[0] == "ctl":
                    fiber.handler_stack.append(("ctl", h[1], new_base))
                else:
                    fiber.handler_stack.append(h)
            frames.extend(k.frames)
            send_val = (False, val)
        elif op == _OP_ABORT_CTL:
            _, k, cleanup = cmd
            if not isinstance(k, _RilCont) or k.used:
                rt.raise_panic("continuation already consumed")
                send_val = (True, _UNIT)
                continue
            k.used = True
            # Unwind captured frames in LIFO order by delivering unwind signal to trigger `defer`
            saved_st = (fiber.unwind_state, fiber.panic_msg)
            fiber.unwind_state = _UNWIND_PANIC
            fiber.panic_msg = "__ril_ctl_unwind__"
            unwind_frames = list(k.frames)
            for uf in unwind_frames:
                uf.ctl_marker = -1
            # Run captured frames under unwind signal so every armed defer executes LIFO
            _step_trampoline(rt, unwind_frames, (True, _UNIT), False)
            fiber.unwind_state, fiber.panic_msg = saved_st
            send_val = (False, _UNIT)
        # @ril-end-section
        elif op == _OP_FOREIGN:
            _, invoke_fn, args, cleanup = cmd
            if cleanup:
                rt.enter_cleanup()
            res = invoke_fn(rt, *args)
            # @ril-section: ASYNC
            if _py_inspect.isawaitable(res):
                if not allow_async:
                    if cleanup:
                        rt.leave_cleanup()
                    raise RilAbortError("cannot await async FFI call from synchronous context")
                return (False, (res, cleanup))
            # @ril-end-section
            u = fiber.unwind_state != _UNWIND_NONE
            if cleanup:
                rt.leave_cleanup()
            send_val = (u, res)
        else:
            raise RilAbortError(f"unknown trampoline op {op}")
    return (True, _UNIT)


def _run_sync(
    rt: _RilRuntime,
    fn: Any,
    env: Any,
    args: list[Any],
    finish_entry: bool = False,
) -> Any:
    fiber = _FiberState()
    prev = rt.set_fiber(fiber)
    try:
        frames = [_Frame(fn(rt, env, *args))]
        done, val = _step_trampoline(rt, frames, None, False)
        if not done:
            raise RilAbortError("unexpected async suspension in sync runner")
        if finish_entry:
            return _Ops.finish(rt, val)
        if fiber.unwind_state == _UNWIND_PANIC:
            raise RilAbortError(f"[RT_PANIC] {fiber.panic_msg or 'panic'}")
        return val
    finally:
        rt.set_fiber(prev)


# @ril-section: ASYNC
async def _run_async(
    rt: _RilRuntime,
    fn: Any,
    env: Any,
    args: list[Any],
    finish_entry: bool = False,
    initial_handlers: list[Any] | None = None,
    fiber: _FiberState | None = None,
    on_settled: Any = None,
) -> Any:
    if fiber is None:
        fiber = _FiberState()
        if initial_handlers:
            fiber.handler_stack.extend(initial_handlers)
    frames = [_Frame(fn(rt, env, *args))]
    pending_send: Any = None
    loop = _Ops._running_loop()
    try:
        while True:
            prev = rt.set_fiber(fiber)
            try:
                done, payload = _step_trampoline(rt, frames, pending_send, True)
                if done:
                    if finish_entry:
                        return _Ops.finish(rt, payload)
                    if fiber.unwind_state == _UNWIND_PANIC:
                        raise RilAbortError(f"[RT_PANIC] {fiber.panic_msg or 'panic'}")
                    return payload
            finally:
                rt.set_fiber(prev)
            awaitable, cleanup = payload
            # @ril-section: CONC
            _Ops._sim_mark_parked_or_done(fiber, loop)
            # @ril-end-section
            try:
                val = await awaitable
            except asyncio.CancelledError:
                # @ril-section: CONC
                _Ops._sim_mark_runnable(fiber, fiber.sim_ctx)
                # @ril-end-section
                unwind_frames = list(frames)
                for uf in unwind_frames:
                    uf.ctl_marker = -1
                prev = rt.set_fiber(fiber)
                try:
                    if cleanup:
                        rt.leave_cleanup()
                    fiber.unwind_state = _UNWIND_ABORT
                    fiber.panic_msg = None
                finally:
                    rt.set_fiber(prev)
                u_send: Any = (True, _UNIT)
                while unwind_frames:
                    prev = rt.set_fiber(fiber)
                    try:
                        u_done, u_payload = _step_trampoline(rt, unwind_frames, u_send, True)
                    finally:
                        rt.set_fiber(prev)
                    if u_done:
                        break
                    u_await, u_clean = u_payload
                    try:
                        u_val = await u_await
                    except BaseException:
                        u_val = _UNIT
                    prev = rt.set_fiber(fiber)
                    try:
                        u_u = fiber.unwind_state != _UNWIND_NONE
                        if u_clean:
                            rt.leave_cleanup()
                        u_send = (u_u, u_val)
                    finally:
                        rt.set_fiber(prev)
                raise
            # @ril-section: CONC
            _Ops._sim_mark_runnable(fiber, fiber.sim_ctx)
            # @ril-end-section
            prev = rt.set_fiber(fiber)
            try:
                u = fiber.unwind_state != _UNWIND_NONE
                if cleanup:
                    rt.leave_cleanup()
                pending_send = (u, val)
            finally:
                rt.set_fiber(prev)
    finally:
        if on_settled is not None:
            on_settled()
        # @ril-section: CONC
        _Ops._sim_mark_parked_or_done(fiber, loop)
        # @ril-end-section
# @ril-end-section


# @ril-section: FFI
# ---------------- FFI Marshaling, Validation & Companion Loading ----------------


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
        entry = rt._sys_bufs.get(int(v)) if hasattr(rt, "_sys_bufs") else None
        if entry is None or entry.backing is None:
            return v
        mv = memoryview(entry.backing)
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
        return tuple(_marshal_to_py(rt, el, es, "plain") for el, es in zip(v.items, schema["elems"]))
    if k == "map":
        return {_marshal_to_py(rt, mk, schema["key"], "plain"): _marshal_to_py(rt, mv, schema["val"], schema["val_mode"]) for mk, mv in v.entries}
    if k == "record":
        return {f["name"]: _marshal_to_py(rt, fv, f["schema"], f["mode"]) for f, fv in zip(schema["fields"], v.fields)}
    if k == "sum":
        for var in schema["variants"]:
            if (isinstance(v, _RilUnitTag) and v.tag_id == var["tag_id"]) or (isinstance(v, _RilSum) and v.tag_id == var["tag_id"]):
                if not var["payloads"]:
                    return var["tag"]
                if len(var["payloads"]) == 1:
                    return {"tag": var["tag"], "value": _marshal_to_py(rt, v.payloads[0], var["payloads"][0], "plain")}
                return {"tag": var["tag"], "value": tuple(_marshal_to_py(rt, p, ps, "plain") for p, ps in zip(v.payloads, var["payloads"]))}
        raise RilBoundaryError("invalid sum variant")
    if k == "lit_union":
        return v.v if isinstance(v, _RilStr) else v
    if k == "callable":
        clo = v
        is_async = schema["is_async"]
        p_specs = schema["params"]
        res_spec = schema["result"]

        if is_async:
            async def _async_cb(*py_args: Any) -> Any:
                ril_args = [_marshal_from_py(rt, a, ps["schema"]) for a, ps in zip(py_args, p_specs)]
                out = await _run_async(rt, clo.fn, clo.env, ril_args)
                return _marshal_to_py(rt, out, res_spec, "plain")
            return _async_cb

        def _sync_cb(*py_args: Any) -> Any:
            ril_args = [_marshal_from_py(rt, a, ps["schema"]) for a, ps in zip(py_args, p_specs)]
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
            if type(raw.obj) is bytes and raw.c_contiguous and raw.itemsize == 1 and raw.nbytes == len(raw.obj):
                return _RilBytes(raw.obj)
            return _RilBytes(bytes(raw))
        if isinstance(raw, bytearray):
            return _RilBytes(bytes(raw))
        raise RilBoundaryError(f"expected bytes or memoryview, got {type(raw).__name__}")
    if k == "buffer":
        scalar = schema["elem_kind"]
        meta = _SYS_BUF_SCALAR_META.get(scalar)
        if meta is None:
            raise RilBoundaryError(f"unsupported buffer element kind {scalar!r}")
        try:
            mv = memoryview(raw)
        except TypeError as exc:
            raise RilBoundaryError(f"expected buffer-protocol object (memoryview), got {type(raw).__name__}") from exc
        if not _sys_buf_mv_matches(mv, scalar):
            fmt = mv.format
            itemsize = mv.itemsize
            mv.release()
            raise RilBoundaryError(f"memoryview format/itemsize ({fmt!r}, {itemsize}) does not match Sys::Buffer<{scalar}>")
        if mode == "mut" and mv.readonly:
            mv.release()
            raise RilBoundaryError("mut Sys::Buffer requires a writable memoryview")
        es, ek, _ = meta
        hid = rt._next_sync_id
        rt._next_sync_id += 1
        rt._sys_bufs[hid] = _RilSysBuf(es, ek, len(mv), mv, None, 0)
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
        return _RilTup([_marshal_from_py(rt, el, es) for el, es in zip(raw, schema["elems"])])
    if k == "map":
        if not isinstance(raw, dict):
            raise RilBoundaryError(f"expected dict, got {type(raw).__name__}")
        entries = [[_marshal_from_py(rt, mk, schema["key"]), _marshal_from_py(rt, mv, schema["val"])] for mk, mv in raw.items()]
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
                        return _RilSum(var["tag_id"], [_marshal_from_py(rt, val, var["payloads"][0])])
                    if not isinstance(val, (list, tuple)) or len(val) != len(var["payloads"]):
                        raise RilBoundaryError("sum payload arity mismatch")
                    return _RilSum(var["tag_id"], [_marshal_from_py(rt, p, ps) for p, ps in zip(val, var["payloads"])])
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
        if len(shape) == 3 and shape[0][0] == "actual" and shape[1][0] == "expected" and shape[2][0] == "path":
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
    for arg, pmeta in zip(args, meta["params"]):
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
            if hasattr(rt, "_sys_bufs"):
                rt._sys_bufs.pop(hid, None)
            try:
                mv.release()
            except Exception:
                pass

    # @ril-section: ASYNC
    if meta["is_async"]:
        async def _exported_async(*py_args: Any) -> Any:
            if len(py_args) != len(p_specs):
                raise RilBoundaryError(f"{meta['name']} expects {len(p_specs)} arguments, got {len(py_args)}")
            inbound_bufs: list[tuple[int, memoryview]] = []
            try:
                ril_args = [
                    _marshal_from_py(rt, a, ps["schema"], ps["mode"], inbound_bufs)
                    for a, ps in zip(py_args, p_specs)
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
            raise RilBoundaryError(f"{meta['name']} expects {len(p_specs)} arguments, got {len(py_args)}")
        inbound_bufs: list[tuple[int, memoryview]] = []
        try:
            ril_args = [
                _marshal_from_py(rt, a, ps["schema"], ps["mode"], inbound_bufs)
                for a, ps in zip(py_args, p_specs)
            ]
            out = _run_sync(rt, fn, _UNIT, ril_args)
            return _marshal_to_py(rt, out, res_spec, "plain")
        finally:
            _cleanup_inbound(inbound_bufs)
    _exported_sync.__name__ = meta["name"]
    return _exported_sync
# @ril-end-section
