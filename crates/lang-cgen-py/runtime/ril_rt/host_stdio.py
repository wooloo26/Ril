"""Standard I/O runtime operations (stdout, stderr, stdin)."""

from __future__ import annotations

import errno
import sys
from typing import TYPE_CHECKING, Any

from .values import _NONE, _UNIT, _err, _ok, _RilBytes, _RilStr, _RilTup, _some, _text
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


def _io_err(exc: OSError) -> Any:
    en = exc.errno
    code = 99
    if en == errno.EPIPE:
        code = 1
    elif en == errno.EINTR:
        code = 2
    elif en == errno.EINVAL:
        code = 3
    elif en in (errno.EACCES, errno.EPERM):
        code = 4
    elif en in (errno.ENOSYS, getattr(errno, "EOPNOTSUPP", -1)):
        code = 5
    return _err(_RilTup([code, _RilStr(str(exc))]))


def _op_print(rt: _RilRuntime, val: Any) -> Any:
    sys.stdout.write(_text(rt, val).v)
    sys.stdout.flush()
    return _UNIT


def _op_eprint(rt: _RilRuntime, val: Any) -> Any:
    sys.stderr.write(_text(rt, val).v)
    sys.stderr.flush()
    return _UNIT


def _op_read_stdin_bytes(rt: _RilRuntime) -> Any:
    try:
        return _ok(_RilBytes(sys.stdin.buffer.read()))
    except OSError as exc:
        return _io_err(exc)


def _op_read_stdin_line(rt: _RilRuntime) -> Any:
    try:
        line = sys.stdin.readline()
        if line == "":
            return _ok(_NONE)
        return _ok(_some(_RilStr(line)))
    except OSError as exc:
        return _io_err(exc)


def _op_read_stdin_exact(rt: _RilRuntime, n: int) -> Any:
    if n < 0:
        return _err(_RilTup([3, _RilStr("negative byte count")]))
    try:
        data = sys.stdin.buffer.read(n)
        if len(data) < n:
            return _err(_RilTup([0, _RilStr("unexpected EOF")]))
        return _ok(_RilBytes(data))
    except OSError as exc:
        return _io_err(exc)


_register_ops(
    print=_op_print,
    eprint=_op_eprint,
    read_stdin_bytes=_op_read_stdin_bytes,
    read_stdin_line=_op_read_stdin_line,
    read_stdin_exact=_op_read_stdin_exact,
)
