"""Host OS environment, filesystem, subprocess, and CSPRNG operations."""

from __future__ import annotations

import errno
import os
import pathlib
import shutil
import stat
import subprocess
import sys
import tempfile
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import (
    _NONE,
    _UNIT,
    _err,
    _ok,
    _RilArr,
    _RilBytes,
    _RilMap,
    _RilSliceView,
    _RilStr,
    _RilSum,
    _RilTup,
    _some,
    _unwrap_draft,
)
from .vm import _register_ops

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _HostOsState:
    proc_table: dict[int, subprocess.Popen[bytes]] = field(default_factory=dict)
    next_proc_id: int = 1
    file_table: dict[int, int] = field(default_factory=dict)
    next_file_id: int = 1


def _host_os_state(rt: _RilRuntime) -> _HostOsState:
    st = rt._ext.get("host_os")
    if not isinstance(st, _HostOsState):
        st = _HostOsState()
        rt._ext["host_os"] = st
    return st


def _op_env_args(rt: _RilRuntime) -> _RilArr:
    return _RilArr([_RilStr(a) for a in sys.argv])


def _op_env_var(rt: _RilRuntime, name: Any) -> Any:
    v = os.environ.get(_unwrap_draft(name).v)
    return _some(_RilStr(v)) if v is not None else _NONE


def _op_env_vars(rt: _RilRuntime) -> _RilMap:
    return _RilMap([[_RilStr(k), _RilStr(v)] for k, v in os.environ.items()])


def _env_err(exc: BaseException) -> Any:
    en = exc.errno if isinstance(exc, OSError) else None
    code = 99
    if en == errno.ENOENT:
        code = 0
    elif en in (errno.EACCES, errno.EPERM):
        code = 1
    elif en in (errno.ENOSYS, getattr(errno, "EOPNOTSUPP", -1)):
        code = 2
    return _err(_RilTup([code, _RilStr(str(exc))]))


def _fs_err(exc: BaseException) -> Any:
    en = exc.errno if isinstance(exc, OSError) else None
    code = 99
    if en == errno.ENOENT:
        code = 0
    elif en in (errno.EACCES, errno.EPERM):
        code = 1
    elif en == errno.EEXIST:
        code = 2
    elif en == errno.ENOTDIR:
        code = 3
    elif en == errno.EISDIR:
        code = 4
    elif en == errno.ENOTEMPTY:
        code = 5
    elif en in (errno.EINVAL, errno.ENAMETOOLONG):
        code = 6
    elif en == getattr(errno, "ELOOP", -1):
        code = 7
    elif en in (errno.ENOSYS, getattr(errno, "EOPNOTSUPP", -1)):
        code = 8
    return _err(_RilTup([code, _RilStr(str(exc))]))


def _proc_err(exc: BaseException) -> Any:
    en = exc.errno if isinstance(exc, OSError) else None
    code = 99
    if en == errno.ENOENT:
        code = 0
    elif en in (errno.EACCES, errno.EPERM):
        code = 1
    elif en == errno.EINVAL:
        code = 2
    elif en == getattr(errno, "ETIMEDOUT", -1):
        code = 4
    elif en in (errno.ENOSYS, getattr(errno, "EOPNOTSUPP", -1)):
        code = 5
    return _err(_RilTup([code, _RilStr(str(exc))]))


def _op_env_current_dir(rt: _RilRuntime) -> Any:
    try:
        return _ok(_RilStr(os.getcwd()))
    except OSError as exc:
        return _env_err(exc)


def _op_env_temp_dir(rt: _RilRuntime) -> _RilStr:
    return _RilStr(tempfile.gettempdir())


def _op_env_home_dir(rt: _RilRuntime) -> Any:
    home = os.environ.get("HOME") or os.environ.get("USERPROFILE") or ""
    return _some(_RilStr(home)) if home else _NONE


def _op_env_executable_path(rt: _RilRuntime) -> Any:
    if sys.executable:
        return _ok(_RilStr(sys.executable))
    return _err(_RilTup([2, _RilStr("executable path unavailable")]))


def _op_fs_read_bytes(rt: _RilRuntime, path: Any) -> Any:
    try:
        return _ok(_RilBytes(pathlib.Path(_unwrap_draft(path).v).read_bytes()))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_write_bytes(rt: _RilRuntime, path: Any, data: Any) -> Any:
    try:
        pathlib.Path(_unwrap_draft(path).v).write_bytes(_unwrap_draft(data).v)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_read_dir(rt: _RilRuntime, path: Any) -> Any:
    try:
        entries: list[tuple[str, int]] = []
        with os.scandir(_unwrap_draft(path).v) as it:
            for entry in it:
                if entry.is_symlink():
                    kind = 2
                elif entry.is_file(follow_symlinks=False):
                    kind = 0
                elif entry.is_dir(follow_symlinks=False):
                    kind = 1
                else:
                    kind = 3
                entries.append((entry.name, kind))
        entries.sort(key=lambda item: item[0])
        return _ok(_RilArr([_RilTup([_RilStr(name), kind]) for name, kind in entries]))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_metadata(rt: _RilRuntime, path: Any) -> Any:
    try:
        st = os.stat(_unwrap_draft(path).v)
        mode = st.st_mode
        if stat.S_ISREG(mode):
            kind = 0
        elif stat.S_ISDIR(mode):
            kind = 1
        elif stat.S_ISLNK(mode):
            kind = 2
        else:
            kind = 3
        readonly = (mode & 0o222) == 0
        modified_ms = int(st.st_mtime_ns // 1_000_000)
        return _ok(_RilTup([kind, int(st.st_size), readonly, modified_ms]))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_canonicalize(rt: _RilRuntime, path: Any) -> Any:
    try:
        return _ok(_RilStr(str(pathlib.Path(_unwrap_draft(path).v).resolve(strict=True))))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_create_dir_all(rt: _RilRuntime, path: Any) -> Any:
    try:
        os.makedirs(_unwrap_draft(path).v, exist_ok=True)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_remove_file(rt: _RilRuntime, path: Any) -> Any:
    try:
        os.remove(_unwrap_draft(path).v)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_remove_dir_all(rt: _RilRuntime, path: Any) -> Any:
    try:
        shutil.rmtree(_unwrap_draft(path).v)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_rename(rt: _RilRuntime, src: Any, dst: Any) -> Any:
    try:
        os.replace(_unwrap_draft(src).v, _unwrap_draft(dst).v)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_make_temp_dir(rt: _RilRuntime, prefix: Any) -> Any:
    try:
        return _ok(_RilStr(tempfile.mkdtemp(prefix=_unwrap_draft(prefix).v)))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_read_link(rt: _RilRuntime, path: Any) -> Any:
    try:
        return _ok(_RilStr(os.readlink(_unwrap_draft(path).v)))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_symlink(rt: _RilRuntime, target: Any, link: Any) -> Any:
    try:
        os.symlink(_unwrap_draft(target).v, _unwrap_draft(link).v)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_sync(rt: _RilRuntime, path: Any) -> Any:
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
        return _fs_err(exc)
    finally:
        if fd >= 0:
            try:
                os.close(fd)
            except OSError:
                pass


def _op_fs_set_mode(rt: _RilRuntime, path: Any, mode: int) -> Any:
    try:
        os.chmod(_unwrap_draft(path).v, int(mode))
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _encode_stat_result(st: os.stat_result) -> Any:
    mode = st.st_mode
    if stat.S_ISREG(mode):
        kind = 0
    elif stat.S_ISDIR(mode):
        kind = 1
    elif stat.S_ISLNK(mode):
        kind = 2
    else:
        kind = 3
    readonly = (mode & 0o222) == 0
    modified_ms = int(st.st_mtime_ns // 1_000_000)
    return _ok(_RilTup([kind, int(st.st_size), readonly, modified_ms]))


def _op_fs_symlink_metadata(rt: _RilRuntime, path: Any) -> Any:
    try:
        return _encode_stat_result(os.lstat(_unwrap_draft(path).v))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_open(rt: _RilRuntime, path: Any, flags: int) -> Any:
    try:
        fl = int(flags)
        read = (fl & 1) != 0
        write = (fl & 2) != 0
        create = (fl & 4) != 0
        create_new = (fl & 8) != 0
        truncate = (fl & 16) != 0
        append = (fl & 32) != 0
        os_flags = os.O_RDWR if (read and write) else (os.O_WRONLY if write else os.O_RDONLY)
        if create or create_new:
            os_flags |= os.O_CREAT
        if create_new:
            os_flags |= os.O_EXCL
        if truncate:
            os_flags |= os.O_TRUNC
        if append:
            os_flags |= os.O_APPEND
        os_flags |= getattr(os, "O_BINARY", 0)
        os_flags |= getattr(os, "O_CLOEXEC", 0)
        fd = os.open(_unwrap_draft(path).v, os_flags, 0o666)
        st = _host_os_state(rt)
        hid = st.next_file_id
        st.next_file_id += 1
        st.file_table[hid] = fd
        return _ok(hid)
    except OSError as exc:
        return _fs_err(exc)


def _lookup_fd(rt: _RilRuntime, handle: int) -> int | None:
    return _host_os_state(rt).file_table.get(int(handle))


def _op_fs_file_read_chunk(rt: _RilRuntime, handle: int, max_bytes: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        cap = min(max(0, int(max_bytes)), 4 * 1024 * 1024)
        if cap == 0:
            return _ok(_RilBytes(b""))
        return _ok(_RilBytes(os.read(fd, cap)))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_read_at(rt: _RilRuntime, handle: int, file_offset: int, max_bytes: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        off = int(file_offset)
        if off < 0:
            return _err(_RilTup([6, _RilStr("negative file offset")]))
        cap = min(max(0, int(max_bytes)), 4 * 1024 * 1024)
        if cap == 0:
            return _ok(_RilBytes(b""))
        if hasattr(os, "pread"):
            data = os.pread(fd, cap, off)
        else:
            saved = os.lseek(fd, 0, os.SEEK_CUR)
            try:
                os.lseek(fd, off, os.SEEK_SET)
                data = os.read(fd, cap)
            finally:
                os.lseek(fd, saved, os.SEEK_SET)
        return _ok(_RilBytes(data))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_write_chunk(rt: _RilRuntime, handle: int, data: Any) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        raw: bytes = _unwrap_draft(data).v
        if not raw:
            return _ok(0)
        return _ok(int(os.write(fd, raw)))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_write_at(rt: _RilRuntime, handle: int, file_offset: int, data: Any) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        off = int(file_offset)
        if off < 0:
            return _err(_RilTup([6, _RilStr("negative file offset")]))
        raw: bytes = _unwrap_draft(data).v
        if not raw:
            return _ok(0)
        if hasattr(os, "pwrite"):
            n = os.pwrite(fd, raw, off)
        else:
            saved = os.lseek(fd, 0, os.SEEK_CUR)
            try:
                os.lseek(fd, off, os.SEEK_SET)
                n = os.write(fd, raw)
            finally:
                os.lseek(fd, saved, os.SEEK_SET)
        return _ok(int(n))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_seek(rt: _RilRuntime, handle: int, whence: int, offset: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        w = int(whence)
        if w == 0:
            mode = os.SEEK_SET
        elif w == 1:
            mode = os.SEEK_CUR
        elif w == 2:
            mode = os.SEEK_END
        else:
            return _err(_RilTup([6, _RilStr("invalid seek whence")]))
        return _ok(int(os.lseek(fd, int(offset), mode)))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_set_len(rt: _RilRuntime, handle: int, size: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        os.ftruncate(fd, int(size))
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_flush(rt: _RilRuntime, handle: int) -> Any:
    if _lookup_fd(rt, handle) is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    return _ok(_UNIT)


def _op_fs_file_sync(rt: _RilRuntime, handle: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        os.fsync(fd)
        return _ok(_UNIT)
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_metadata(rt: _RilRuntime, handle: int) -> Any:
    fd = _lookup_fd(rt, handle)
    if fd is None:
        return _err(_RilTup([6, _RilStr("file handle is closed or invalid")]))
    try:
        return _encode_stat_result(os.fstat(fd))
    except OSError as exc:
        return _fs_err(exc)


def _op_fs_file_close(rt: _RilRuntime, handle: int) -> Any:
    fd = _host_os_state(rt).file_table.pop(int(handle), None)
    if fd is not None:
        try:
            os.close(fd)
        except OSError:
            pass
    return _UNIT


def _op_sys_random_fill(rt: _RilRuntime, dst: Any) -> int:
    if type(dst) is int and rt._sys_buf_hooks is not None:
        backing = rt._sys_buf_hooks.get_backing(rt, dst)
        if not isinstance(backing, bytearray):
            return -8
        try:
            raw = os.urandom(len(backing))
            backing[:] = raw
            return 0
        except OSError:
            return -105
    target = _unwrap_draft(dst)
    if isinstance(target, _RilSliceView):
        if target.kind == "sysbuf" and rt._sys_buf_hooks is not None:
            backing = rt._sys_buf_hooks.get_backing(rt, int(target.target))
            if not isinstance(backing, bytearray):
                return -8
            try:
                raw = os.urandom(target.length)
                backing[target.off : target.off + target.length] = raw
                return 0
            except OSError:
                return -105
        try:
            raw = os.urandom(target.length)
            for idx, b in enumerate(raw):
                target.set_elem(target.off + idx, b)
            return 0
        except OSError:
            return -105
    if not isinstance(target, _RilArr):
        return -8
    try:
        raw = os.urandom(len(target.items))
        for idx, b in enumerate(raw):
            target.items[idx] = b
        return 0
    except OSError:
        return -105


def _proc_output_tuple(returncode: int, timed_out: bool, out: bytes, err: bytes) -> _RilTup:
    sig: Any = _some(-returncode) if returncode < 0 else _NONE
    return _RilTup([int(returncode), sig, timed_out, _RilBytes(out), _RilBytes(err)])


def _op_proc_run(
    rt: _RilRuntime,
    prog: Any,
    args: Any,
    cwd: Any,
    env: Any,
    clear_env: bool,
    stdin_val: Any,
    timeout_ms: Any,
) -> Any:
    try:
        cmd = [_unwrap_draft(prog).v] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
        cwd_s = (
            _unwrap_draft(cwd.payloads[0]).v
            if isinstance(cwd, _RilSum) and cwd.tag_id == 1
            else None
        )
        env_dict = {} if clear_env else dict(os.environ)
        for k, v in _unwrap_draft(env).entries:
            env_dict[_unwrap_draft(k).v] = _unwrap_draft(v).v
        raw_in = _unwrap_draft(stdin_val)
        in_bytes = raw_in.v if isinstance(raw_in, _RilBytes) and raw_in.v else None
        timeout = (
            (timeout_ms.payloads[0] / 1000.0)
            if isinstance(timeout_ms, _RilSum) and timeout_ms.tag_id == 1
            else None
        )
        try:
            res = subprocess.run(
                cmd, cwd=cwd_s, env=env_dict, input=in_bytes, capture_output=True, timeout=timeout
            )
            return _ok(
                _proc_output_tuple(int(res.returncode), False, res.stdout or b"", res.stderr or b"")
            )
        except subprocess.TimeoutExpired as exc:
            out_b = exc.stdout if isinstance(exc.stdout, bytes) else b""
            err_b = exc.stderr if isinstance(exc.stderr, bytes) else b""
            return _ok(_proc_output_tuple(-9, True, out_b, err_b))
    except Exception as exc:
        return _proc_err(exc)


def _op_proc_exit(rt: _RilRuntime, code: int) -> Any:
    sys.exit(int(code))


def _op_proc_spawn(
    rt: _RilRuntime, prog: Any, args: Any, cwd: Any, env: Any, clear_env: bool, stdin_val: Any
) -> Any:
    try:
        cmd = [_unwrap_draft(prog).v] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
        cwd_s = (
            _unwrap_draft(cwd.payloads[0]).v
            if isinstance(cwd, _RilSum) and cwd.tag_id == 1
            else None
        )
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
        pid = _host_os_state(rt).next_proc_id
        _host_os_state(rt).next_proc_id += 1
        _host_os_state(rt).proc_table[pid] = p
        return _ok(pid)
    except Exception as exc:
        return _proc_err(exc)


def _op_proc_wait(rt: _RilRuntime, handle: int, timeout_ms: Any) -> Any:
    p = _host_os_state(rt).proc_table.pop(int(handle), None)
    if p is None:
        return _err(_RilTup([3, _RilStr("invalid process handle")]))
    try:
        timeout = (
            (timeout_ms.payloads[0] / 1000.0)
            if isinstance(timeout_ms, _RilSum) and timeout_ms.tag_id == 1
            else None
        )
        try:
            out, err = p.communicate(timeout=timeout)
            return _ok(_proc_output_tuple(int(p.returncode or 0), False, out or b"", err or b""))
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
            return _ok(
                _proc_output_tuple(
                    int(p.returncode if p.returncode is not None else -9),
                    True,
                    out or b"",
                    err or b"",
                )
            )
    except Exception as exc:
        return _proc_err(exc)


def _op_proc_try_wait(rt: _RilRuntime, handle: int) -> Any:
    p = _host_os_state(rt).proc_table.get(int(handle))
    if p is None:
        return _err(_RilTup([3, _RilStr("invalid process handle")]))
    code = p.poll()
    if code is None:
        return _ok(_NONE)
    _host_os_state(rt).proc_table.pop(int(handle), None)
    out, err = p.communicate()
    return _ok(_some(_proc_output_tuple(int(code), False, out or b"", err or b"")))


def _op_proc_kill(rt: _RilRuntime, handle: int) -> Any:
    p = _host_os_state(rt).proc_table.pop(int(handle), None)
    if p is None:
        return _ok(_UNIT)
    try:
        p.kill()
        p.wait()
        return _ok(_UNIT)
    except Exception as exc:
        return _proc_err(exc)


def _op_proc_exec(
    rt: _RilRuntime, prog: Any, args: Any, cwd: Any, env: Any, clear_env: bool
) -> Any:
    try:
        prog_s = _unwrap_draft(prog).v
        cmd = [prog_s] + [_unwrap_draft(a).v for a in _unwrap_draft(args).items]
        cwd_s = (
            _unwrap_draft(cwd.payloads[0]).v
            if isinstance(cwd, _RilSum) and cwd.tag_id == 1
            else None
        )
        env_dict = {} if clear_env else dict(os.environ)
        for k, v in _unwrap_draft(env).entries:
            env_dict[_unwrap_draft(k).v] = _unwrap_draft(v).v
        sys.stdout.flush()
        sys.stderr.flush()
        if cwd_s is not None:
            os.chdir(cwd_s)
        os.execvpe(prog_s, cmd, env_dict)
    except Exception as exc:
        return _proc_err(exc)


_register_ops(
    env_args=_op_env_args,
    env_var=_op_env_var,
    env_vars=_op_env_vars,
    env_current_dir=_op_env_current_dir,
    env_temp_dir=_op_env_temp_dir,
    env_home_dir=_op_env_home_dir,
    env_executable_path=_op_env_executable_path,
    fs_read_bytes=_op_fs_read_bytes,
    fs_write_bytes=_op_fs_write_bytes,
    fs_read_dir=_op_fs_read_dir,
    fs_metadata=_op_fs_metadata,
    fs_canonicalize=_op_fs_canonicalize,
    fs_create_dir_all=_op_fs_create_dir_all,
    fs_remove_file=_op_fs_remove_file,
    fs_remove_dir_all=_op_fs_remove_dir_all,
    fs_rename=_op_fs_rename,
    fs_make_temp_dir=_op_fs_make_temp_dir,
    fs_read_link=_op_fs_read_link,
    fs_symlink=_op_fs_symlink,
    fs_sync=_op_fs_sync,
    fs_set_mode=_op_fs_set_mode,
    fs_symlink_metadata=_op_fs_symlink_metadata,
    fs_file_open=_op_fs_file_open,
    fs_file_read_chunk=_op_fs_file_read_chunk,
    fs_file_read_at=_op_fs_file_read_at,
    fs_file_write_chunk=_op_fs_file_write_chunk,
    fs_file_write_at=_op_fs_file_write_at,
    fs_file_seek=_op_fs_file_seek,
    fs_file_set_len=_op_fs_file_set_len,
    fs_file_flush=_op_fs_file_flush,
    fs_file_sync=_op_fs_file_sync,
    fs_file_metadata=_op_fs_file_metadata,
    fs_file_close=_op_fs_file_close,
    sys_random_fill=_op_sys_random_fill,
    proc_run=_op_proc_run,
    proc_exit=_op_proc_exit,
    proc_spawn=_op_proc_spawn,
    proc_wait=_op_proc_wait,
    proc_try_wait=_op_proc_try_wait,
    proc_kill=_op_proc_kill,
    proc_exec=_op_proc_exec,
)
