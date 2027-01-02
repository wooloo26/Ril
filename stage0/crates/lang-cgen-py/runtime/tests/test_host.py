from __future__ import annotations

import asyncio
import sys
from pathlib import Path

from ril_rt import _RilRuntime
from ril_rt.host_net import (
    _op_net_tcp_accept,
    _op_net_tcp_close,
    _op_net_tcp_connect,
    _op_net_tcp_listen,
    _op_net_tcp_listener_close,
    _op_net_tcp_local_addr,
    _op_net_tcp_read,
    _op_net_tcp_write,
    _op_net_udp_bind,
    _op_net_udp_close,
    _op_net_udp_local_addr,
    _op_net_udp_recv_from,
    _op_net_udp_send_to,
)
from ril_rt.host_os import (
    _op_env_current_dir,
    _op_fs_create_dir_all,
    _op_fs_metadata,
    _op_fs_read_bytes,
    _op_fs_read_link,
    _op_fs_set_mode,
    _op_fs_symlink,
    _op_fs_sync,
    _op_fs_write_bytes,
    _op_proc_run,
    _op_sys_random_fill,
)
from ril_rt.host_time import _op_time_now_ms, _op_time_now_ns, _op_time_sleep_ms
from ril_rt.sys_buf import _op_sys_buf_alloc, _op_sys_buf_free, _op_sys_buf_get
from ril_rt.values import _NONE, _mk_arr, _mk_bytes, _mk_map, _mk_str


def test_time_os_fs_proc_and_random(tmp_path: Path) -> None:
    rt = _RilRuntime([], [])

    t0 = _op_time_now_ns(rt)
    _op_time_sleep_ms(rt, 1)
    assert _op_time_now_ns(rt) >= t0
    assert _op_time_now_ms(rt) > 0

    async def check_async_sleep() -> None:
        coro = _op_time_sleep_ms(rt, 1)
        await coro

    asyncio.run(check_async_sleep())

    assert _op_env_current_dir(rt).tag_id == 2  # Ok

    sub = tmp_path / "nested" / "dir"
    assert _op_fs_create_dir_all(rt, _mk_str(str(sub))).tag_id == 2
    fpath = sub / "data.bin"
    assert _op_fs_write_bytes(rt, _mk_str(str(fpath)), _mk_bytes(b"hello")).tag_id == 2
    assert _op_fs_read_bytes(rt, _mk_str(str(fpath))).payloads[0].v == b"hello"
    assert _op_fs_metadata(rt, _mk_str(str(fpath))).tag_id == 2
    assert _op_fs_sync(rt, _mk_str(str(fpath))).tag_id == 2
    assert _op_fs_set_mode(rt, _mk_str(str(fpath)), 0o644).tag_id == 2

    link = tmp_path / "cur"
    assert _op_fs_symlink(rt, _mk_str(str(fpath)), _mk_str(str(link))).tag_id == 2
    assert _op_fs_read_link(rt, _mk_str(str(link))).payloads[0].v == str(fpath)

    # CSPRNG into both Sys::Buffer and RilArr
    buf = _op_sys_buf_alloc(rt, 32, 0, 1, 0)
    assert _op_sys_random_fill(rt, buf) == 0
    assert any(_op_sys_buf_get(rt, buf, i) != 0 for i in range(32))
    _op_sys_buf_free(rt, buf)

    arr = _mk_arr([0] * 32)
    assert _op_sys_random_fill(rt, arr) == 0
    assert any(x != 0 for x in arr.items)

    # Subprocess run
    res = _op_proc_run(
        rt,
        _mk_str(sys.executable),
        _mk_arr([_mk_str("-c"), _mk_str("print('ok')")]),
        _NONE,
        _mk_map([]),
        False,
        _mk_bytes(b""),
        _NONE,
    )
    assert res.tag_id == 2
    out_tup = res.payloads[0]
    assert out_tup.items[0] == 0
    assert out_tup.items[3].v.strip() == b"ok"


def test_net_tcp_and_udp_loopback() -> None:
    rt = _RilRuntime([], [])

    # Sync TCP loopback
    lid_res = _op_net_tcp_listen(rt, _mk_str("127.0.0.1"), 0)
    assert lid_res.tag_id == 2
    lid = lid_res.payloads[0]
    port = _op_net_tcp_local_addr(rt, lid).payloads[0].items[1]

    cli_res = _op_net_tcp_connect(rt, _mk_str("127.0.0.1"), port)
    assert cli_res.tag_id == 2
    cli = cli_res.payloads[0]

    acc_res = _op_net_tcp_accept(rt, lid)
    assert acc_res.tag_id == 2
    srv = acc_res.payloads[0].items[0]

    assert _op_net_tcp_write(rt, cli, _mk_bytes(b"ping")).payloads[0] == 4
    assert _op_net_tcp_read(rt, srv, 16).payloads[0].v == b"ping"
    _op_net_tcp_close(rt, cli)
    _op_net_tcp_close(rt, srv)
    _op_net_tcp_listener_close(rt, lid)

    # Sync UDP loopback
    u1 = _op_net_udp_bind(rt, _mk_str("127.0.0.1"), 0).payloads[0]
    u2 = _op_net_udp_bind(rt, _mk_str("127.0.0.1"), 0).payloads[0]
    p2 = _op_net_udp_local_addr(rt, u2).payloads[0].items[1]
    assert (
        _op_net_udp_send_to(rt, u1, _mk_bytes(b"udp!"), _mk_str("127.0.0.1"), p2).payloads[0] == 4
    )
    pkt = _op_net_udp_recv_from(rt, u2, 64).payloads[0]
    assert pkt.items[0].v == b"udp!"
    _op_net_udp_close(rt, u1)
    _op_net_udp_close(rt, u2)
