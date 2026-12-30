"""Host DNS, TCP, UDP, and Unix domain socket operations."""

from __future__ import annotations

import errno as _errno
import socket
from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .values import _UNIT, _err, _ok, _RilArr, _RilBytes, _RilStr, _RilTup, _unwrap_draft
from .vm import _register_ops, _running_loop

if TYPE_CHECKING:
    from .vm import _RilRuntime


@dataclass(slots=True)
class _TcpEntry:
    sock: socket.socket
    split: bool = False
    reader_open: bool = True
    writer_open: bool = True


@dataclass(slots=True)
class _NetState:
    tcp_streams: dict[int, _TcpEntry] = field(default_factory=dict)
    tcp_listeners: dict[int, socket.socket] = field(default_factory=dict)
    udp_sockets: dict[int, socket.socket] = field(default_factory=dict)
    unix_streams: dict[int, socket.socket] = field(default_factory=dict)
    unix_listeners: dict[int, socket.socket] = field(default_factory=dict)
    next_id: int = 1


def _net_state(rt: _RilRuntime) -> _NetState:
    st = rt._ext.get("net")
    if not isinstance(st, _NetState):
        st = _NetState()
        rt._ext["net"] = st
    return st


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


def _alloc_net_id(rt: _RilRuntime) -> int:
    nid = _net_state(rt).next_id
    _net_state(rt).next_id += 1
    return nid


def _op_net_dns_resolve(rt: _RilRuntime, host: Any) -> Any:
    h = _unwrap_draft(host).v
    loop = _running_loop()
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
                return _err(_map_net_err(exc))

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
        return _err(_map_net_err(exc))


def _op_net_tcp_connect(rt: _RilRuntime, host: Any, port: int) -> Any:
    h = _unwrap_draft(host).v
    p = int(port)
    loop = _running_loop()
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
                    return _err(_map_net_err(last_exc) if last_exc is not None else 0)
                sid = _alloc_net_id(rt)
                _net_state(rt).tcp_streams[sid] = _TcpEntry(s)
                return _ok(sid)
            except OSError as exc:
                if s is not None:
                    s.close()
                return _err(_map_net_err(exc))

        return _connect()
    try:
        s = socket.create_connection((h, p))
        sid = _alloc_net_id(rt)
        _net_state(rt).tcp_streams[sid] = _TcpEntry(s)
        return _ok(sid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_listen(rt: _RilRuntime, host: Any, port: int) -> Any:
    return _op_net_tcp_listen_opts(rt, host, port, True)


def _op_net_tcp_listen_opts(rt: _RilRuntime, host: Any, port: int, reuse_addr: bool) -> Any:
    try:
        h = _unwrap_draft(host).v
        af = socket.AF_INET6 if ":" in h else socket.AF_INET
        s = socket.socket(af, socket.SOCK_STREAM)
        s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1 if reuse_addr else 0)
        s.bind((h, int(port)))
        s.listen(128)
        lid = _alloc_net_id(rt)
        _net_state(rt).tcp_listeners[lid] = s
        return _ok(lid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_set_options(
    rt: _RilRuntime,
    sid: int,
    nodelay: bool,
    send_buf: int,
    recv_buf: int,
    keep_alive_ms: int,
) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None:
        return _err(10)
    s = entry.sock
    try:
        s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1 if nodelay else 0)
        if int(send_buf) >= 0:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, int(send_buf))
        if int(recv_buf) >= 0:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, int(recv_buf))
        ka = int(keep_alive_ms)
        if ka >= 0:
            s.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1 if ka > 0 else 0)
            if ka > 0 and hasattr(socket, "TCP_KEEPIDLE"):
                secs = max(1, (ka + 999) // 1000)
                try:
                    s.setsockopt(socket.IPPROTO_TCP, socket.TCP_KEEPIDLE, secs)
                except OSError:
                    pass
        return _ok(_UNIT)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_accept(rt: _RilRuntime, lid: int) -> Any:
    listener = _net_state(rt).tcp_listeners.get(int(lid))
    if listener is None:
        return _err(10)
    loop = _running_loop()
    if loop is not None:

        async def _accept() -> Any:
            try:
                listener.setblocking(False)
                conn, addr = await loop.sock_accept(listener)
                conn.setblocking(False)
                sid = _alloc_net_id(rt)
                _net_state(rt).tcp_streams[sid] = _TcpEntry(conn)
                return _ok(_RilTup([sid, _RilStr(str(addr[0])), int(addr[1])]))
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _accept()
    try:
        conn, addr = listener.accept()
        sid = _alloc_net_id(rt)
        _net_state(rt).tcp_streams[sid] = _TcpEntry(conn)
        return _ok(_RilTup([sid, _RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_read(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None or not entry.reader_open:
        return _err(10)
    s = entry.sock
    limit = min(65536, max(0, int(max_bytes)))
    if limit == 0:
        return _ok(_RilBytes(b""))
    loop = _running_loop()
    if loop is not None:

        async def _read() -> Any:
            try:
                s.setblocking(False)
                data = await loop.sock_recv(s, limit)
                return _ok(_RilBytes(data))
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _read()
    try:
        return _ok(_RilBytes(s.recv(limit)))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_read_buf(
    rt: _RilRuntime, sid: int, buf_handle: int, offset: int, count: int
) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None or not entry.reader_open:
        return _err(10)
    if rt._sys_buf_hooks is None:
        return _err(8)
    backing = rt._sys_buf_hooks.get_backing(rt, int(buf_handle))
    if not isinstance(backing, bytearray):
        return _err(8)
    off = int(offset)
    cnt = int(count)
    if off < 0 or cnt < 0 or off + cnt > len(backing):
        return _err(8)
    if cnt == 0:
        return _ok(0)
    s = entry.sock
    loop = _running_loop()
    if loop is not None:

        async def _read_buf() -> Any:
            try:
                s.setblocking(False)
                data = await loop.sock_recv(s, cnt)
                n = len(data)
                backing[off : off + n] = data
                return _ok(n)
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _read_buf()
    try:
        data = s.recv(cnt)
        n = len(data)
        backing[off : off + n] = data
        return _ok(n)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_write(rt: _RilRuntime, sid: int, data: Any) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None or not entry.writer_open:
        return _err(10)
    s = entry.sock
    payload = _unwrap_draft(data).v
    loop = _running_loop()
    if loop is not None:

        async def _write() -> Any:
            try:
                s.setblocking(False)
                await loop.sock_sendall(s, payload)
                return _ok(len(payload))
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _write()
    try:
        n = s.send(payload)
        return _ok(int(n))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_write_slice(rt: _RilRuntime, sid: int, data: Any, offset: int, count: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None or not entry.writer_open:
        return _err(10)
    payload = _unwrap_draft(data).v
    off = int(offset)
    cnt = int(count)
    if off < 0 or cnt < 0 or off + cnt > len(payload):
        return _err(8)
    if cnt == 0:
        return _ok(0)
    sub = memoryview(payload)[off : off + cnt]
    s = entry.sock
    loop = _running_loop()
    if loop is not None:

        async def _write_slice() -> Any:
            try:
                s.setblocking(False)
                await loop.sock_sendall(s, sub)
                return _ok(cnt)
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _write_slice()
    try:
        n = s.send(sub)
        return _ok(int(n))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_split(rt: _RilRuntime, sid: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is not None and not entry.split:
        entry.split = True
        entry.reader_open = True
        entry.writer_open = True
    return _UNIT


def _op_net_tcp_reunite(rt: _RilRuntime, rid: int, wid: int) -> bool:
    if int(rid) != int(wid):
        return False
    entry = _net_state(rt).tcp_streams.get(int(rid))
    if entry is None or not entry.split or not entry.reader_open or not entry.writer_open:
        return False
    entry.split = False
    return True


def _op_net_tcp_shutdown(rt: _RilRuntime, sid: int, how: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None:
        return _err(10)
    h = int(how)
    if h == 0:
        if not entry.reader_open:
            return _err(10)
        flag = socket.SHUT_RD
    elif h == 1:
        if not entry.writer_open:
            return _err(10)
        flag = socket.SHUT_WR
    elif h == 2:
        flag = socket.SHUT_RDWR
    else:
        return _err(8)
    try:
        entry.sock.shutdown(flag)
        return _ok(_UNIT)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_close(rt: _RilRuntime, sid: int) -> Any:
    entry = _net_state(rt).tcp_streams.pop(int(sid), None)
    if entry is not None:
        try:
            entry.sock.close()
        except OSError:
            pass
    return _UNIT


def _op_net_tcp_close_reader(rt: _RilRuntime, rid: int) -> Any:
    key = int(rid)
    entry = _net_state(rt).tcp_streams.get(key)
    if entry is not None:
        entry.reader_open = False
        if not entry.split or not entry.writer_open:
            _net_state(rt).tcp_streams.pop(key, None)
            try:
                entry.sock.close()
            except OSError:
                pass
    return _UNIT


def _op_net_tcp_close_writer(rt: _RilRuntime, wid: int) -> Any:
    key = int(wid)
    entry = _net_state(rt).tcp_streams.get(key)
    if entry is not None:
        entry.writer_open = False
        if not entry.split or not entry.reader_open:
            _net_state(rt).tcp_streams.pop(key, None)
            try:
                entry.sock.close()
            except OSError:
                pass
        else:
            try:
                entry.sock.shutdown(socket.SHUT_WR)
            except OSError:
                pass
    return _UNIT


def _op_net_tcp_listener_close(rt: _RilRuntime, lid: int) -> Any:
    s = _net_state(rt).tcp_listeners.pop(int(lid), None)
    if s is not None:
        try:
            s.close()
        except OSError:
            pass
    return _UNIT


def _op_net_tcp_local_addr(rt: _RilRuntime, lid: int) -> Any:
    s = _net_state(rt).tcp_listeners.get(int(lid))
    if s is None:
        return _err(10)
    try:
        addr = s.getsockname()
        return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_stream_local_addr(rt: _RilRuntime, sid: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None:
        return _err(10)
    try:
        addr = entry.sock.getsockname()
        return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_tcp_stream_peer_addr(rt: _RilRuntime, sid: int) -> Any:
    entry = _net_state(rt).tcp_streams.get(int(sid))
    if entry is None:
        return _err(10)
    try:
        addr = entry.sock.getpeername()
        return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_udp_bind(rt: _RilRuntime, host: Any, port: int) -> Any:
    try:
        h = _unwrap_draft(host).v
        af = socket.AF_INET6 if ":" in h else socket.AF_INET
        s = socket.socket(af, socket.SOCK_DGRAM)
        s.bind((h, int(port)))
        sid = _alloc_net_id(rt)
        _net_state(rt).udp_sockets[sid] = s
        return _ok(sid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_udp_send_to(rt: _RilRuntime, sid: int, data: Any, host: Any, port: int) -> Any:
    s = _net_state(rt).udp_sockets.get(int(sid))
    if s is None:
        return _err(10)
    payload = _unwrap_draft(data).v
    dest = (_unwrap_draft(host).v, int(port))
    loop = _running_loop()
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

                    def _ready(f: Any = fut) -> None:
                        if not f.done():
                            f.set_result(None)

                    loop.add_writer(fd, _ready)
                    try:
                        await fut
                    finally:
                        loop.remove_writer(fd)
                except OSError as exc:
                    return _err(_map_net_err(exc))

        return _sendto()
    try:
        n = s.sendto(payload, dest)
        return _ok(int(n))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_udp_recv_from(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
    s = _net_state(rt).udp_sockets.get(int(sid))
    if s is None:
        return _err(10)
    limit = max(0, int(max_bytes))
    loop = _running_loop()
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

                    def _ready(f: Any = fut) -> None:
                        if not f.done():
                            f.set_result(None)

                    loop.add_reader(fd, _ready)
                    try:
                        await fut
                    finally:
                        loop.remove_reader(fd)
                except OSError as exc:
                    return _err(_map_net_err(exc))

        return _recvfrom()
    try:
        payload, addr = s.recvfrom(limit)
        return _ok(_RilTup([_RilBytes(payload), _RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_udp_close(rt: _RilRuntime, sid: int) -> Any:
    s = _net_state(rt).udp_sockets.pop(int(sid), None)
    if s is not None:
        try:
            s.close()
        except OSError:
            pass
    return _UNIT


def _op_net_udp_local_addr(rt: _RilRuntime, sid: int) -> Any:
    s = _net_state(rt).udp_sockets.get(int(sid))
    if s is None:
        return _err(10)
    try:
        addr = s.getsockname()
        return _ok(_RilTup([_RilStr(str(addr[0])), int(addr[1])]))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_connect(rt: _RilRuntime, path: Any) -> Any:
    if not getattr(socket, "AF_UNIX", None) is not None:
        return _err(13)
    p = _unwrap_draft(path).v
    loop = _running_loop()
    if loop is not None:

        async def _connect() -> Any:
            s = None
            try:
                s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
                s.setblocking(False)
                await loop.sock_connect(s, p)
                sid = _alloc_net_id(rt)
                _net_state(rt).unix_streams[sid] = s
                return _ok(sid)
            except OSError as exc:
                if s is not None:
                    s.close()
                return _err(_map_net_err(exc))

        return _connect()
    try:
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        s.connect(p)
        sid = _alloc_net_id(rt)
        _net_state(rt).unix_streams[sid] = s
        return _ok(sid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_listen(rt: _RilRuntime, path: Any) -> Any:
    if not getattr(socket, "AF_UNIX", None) is not None:
        return _err(13)
    try:
        p = _unwrap_draft(path).v
        s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        s.bind(p)
        s.listen(128)
        lid = _alloc_net_id(rt)
        _net_state(rt).unix_listeners[lid] = s
        return _ok(lid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_accept(rt: _RilRuntime, lid: int) -> Any:
    listener = _net_state(rt).unix_listeners.get(int(lid))
    if listener is None:
        return _err(10)
    loop = _running_loop()
    if loop is not None:

        async def _accept() -> Any:
            try:
                listener.setblocking(False)
                conn, _ = await loop.sock_accept(listener)
                conn.setblocking(False)
                sid = _alloc_net_id(rt)
                _net_state(rt).unix_streams[sid] = conn
                return _ok(sid)
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _accept()
    try:
        conn, _ = listener.accept()
        sid = _alloc_net_id(rt)
        _net_state(rt).unix_streams[sid] = conn
        return _ok(sid)
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_read(rt: _RilRuntime, sid: int, max_bytes: int) -> Any:
    s = _net_state(rt).unix_streams.get(int(sid))
    if s is None:
        return _err(10)
    limit = max(0, int(max_bytes))
    if limit == 0:
        return _ok(_RilBytes(b""))
    loop = _running_loop()
    if loop is not None:

        async def _read() -> Any:
            try:
                s.setblocking(False)
                data = await loop.sock_recv(s, limit)
                return _ok(_RilBytes(data))
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _read()
    try:
        return _ok(_RilBytes(s.recv(limit)))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_write(rt: _RilRuntime, sid: int, data: Any) -> Any:
    s = _net_state(rt).unix_streams.get(int(sid))
    if s is None:
        return _err(10)
    payload = _unwrap_draft(data).v
    loop = _running_loop()
    if loop is not None:

        async def _write() -> Any:
            try:
                s.setblocking(False)
                await loop.sock_sendall(s, payload)
                return _ok(len(payload))
            except OSError as exc:
                return _err(_map_net_err(exc))

        return _write()
    try:
        return _ok(int(s.send(payload)))
    except OSError as exc:
        return _err(_map_net_err(exc))


def _op_net_unix_close(rt: _RilRuntime, sid: int) -> Any:
    s = _net_state(rt).unix_streams.pop(int(sid), None)
    if s is not None:
        try:
            s.close()
        except OSError:
            pass
    return _UNIT


def _op_net_unix_listener_close(rt: _RilRuntime, lid: int) -> Any:
    s = _net_state(rt).unix_listeners.pop(int(lid), None)
    if s is not None:
        try:
            s.close()
        except OSError:
            pass
    return _UNIT


_register_ops(
    net_dns_resolve=_op_net_dns_resolve,
    net_tcp_connect=_op_net_tcp_connect,
    net_tcp_listen=_op_net_tcp_listen,
    net_tcp_listen_opts=_op_net_tcp_listen_opts,
    net_tcp_set_options=_op_net_tcp_set_options,
    net_tcp_accept=_op_net_tcp_accept,
    net_tcp_read=_op_net_tcp_read,
    net_tcp_read_buf=_op_net_tcp_read_buf,
    net_tcp_write=_op_net_tcp_write,
    net_tcp_write_slice=_op_net_tcp_write_slice,
    net_tcp_split=_op_net_tcp_split,
    net_tcp_reunite=_op_net_tcp_reunite,
    net_tcp_shutdown=_op_net_tcp_shutdown,
    net_tcp_close=_op_net_tcp_close,
    net_tcp_close_reader=_op_net_tcp_close_reader,
    net_tcp_close_writer=_op_net_tcp_close_writer,
    net_tcp_listener_close=_op_net_tcp_listener_close,
    net_tcp_local_addr=_op_net_tcp_local_addr,
    net_tcp_stream_local_addr=_op_net_tcp_stream_local_addr,
    net_tcp_stream_peer_addr=_op_net_tcp_stream_peer_addr,
    net_udp_bind=_op_net_udp_bind,
    net_udp_send_to=_op_net_udp_send_to,
    net_udp_recv_from=_op_net_udp_recv_from,
    net_udp_close=_op_net_udp_close,
    net_udp_local_addr=_op_net_udp_local_addr,
    net_unix_connect=_op_net_unix_connect,
    net_unix_listen=_op_net_unix_listen,
    net_unix_accept=_op_net_unix_accept,
    net_unix_read=_op_net_unix_read,
    net_unix_write=_op_net_unix_write,
    net_unix_close=_op_net_unix_close,
    net_unix_listener_close=_op_net_unix_listener_close,
)
