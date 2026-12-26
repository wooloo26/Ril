"""Standard I/O runtime operations (stdout, stderr, stdin)."""

from __future__ import annotations

import sys
from typing import TYPE_CHECKING, Any

from .values import _NONE, _UNIT, _err, _ok, _RilBytes, _RilStr, _some, _text
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _op_print(rt: _RilRuntime, val: Any) -> Any:
    sys.stdout.write(_text(rt, val).v)
    sys.stdout.flush()
    return _UNIT


def _op_eprint(rt: _RilRuntime, val: Any) -> Any:
    sys.stderr.write(_text(rt, val).v)
    sys.stderr.flush()
    return _UNIT


def _op_read_stdin_bytes(rt: _RilRuntime) -> _RilBytes:
    return _RilBytes(sys.stdin.buffer.read())


def _op_read_stdin_line(rt: _RilRuntime) -> Any:
    line = sys.stdin.readline()
    if line == "":
        return _NONE
    return _some(_RilStr(line.rstrip("\r\n")))


def _op_read_stdin_exact(rt: _RilRuntime, n: int) -> Any:
    data = sys.stdin.buffer.read(max(0, n))
    if len(data) < n:
        return _err(_RilStr("unexpected EOF"))
    return _ok(_RilBytes(data))


_register_ops(
    print=_op_print,
    eprint=_op_eprint,
    read_stdin_bytes=_op_read_stdin_bytes,
    read_stdin_line=_op_read_stdin_line,
    read_stdin_exact=_op_read_stdin_exact,
)
