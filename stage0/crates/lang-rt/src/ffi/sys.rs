use std::ffi::c_void;

use num_traits::ToPrimitive as _;

use crate::Value;

crate::__define_runtime_functions! {
    fn lrt_time_now_ms(rt) -> Value {
        let ms = rt.now_ms();
        rt.gc.int_i64(ms)
    }
    fn lrt_time_now_ns(rt) -> Value { crate::sys::time_now_ns(rt) }
    fn lrt_time_unix_ms(rt) -> Value { crate::sys::time_unix_ms(rt) }
    fn lrt_time_unix_ns(rt) -> Value { crate::sys::time_unix_ns(rt) }
    fn lrt_time_local_offset_sec(rt, unix_seconds: Value) -> Value {
        crate::sys::time_local_offset_sec(rt, unix_seconds.0 as i64)
    }
    fn lrt_time_sleep_ms(rt, ms: Value) -> Value {
        if let Some(millis) = rt.gc.integer(ms).and_then(|n| n.to_u64())
            && millis > 0
        {
            std::thread::sleep(std::time::Duration::from_millis(millis));
        }
        Value::UNIT
    }
    fn lrt_eprint(rt, value: Value) -> Value { crate::sys::eprint(rt, value) }
    fn lrt_read_stdin_bytes(rt) -> Value { crate::sys::read_stdin_bytes(rt) }
    fn lrt_read_stdin_line(rt) -> Value { crate::sys::read_stdin_line(rt) }
    fn lrt_read_stdin_exact(rt, count: Value) -> Value { crate::sys::read_stdin_exact(rt, count) }
    fn lrt_env_args(rt) -> Value { crate::sys::env_args(rt) }
    fn lrt_env_var(rt, name: Value) -> Value { crate::sys::env_var(rt, name) }
    fn lrt_env_vars(rt) -> Value { crate::sys::env_vars(rt) }
    fn lrt_env_current_dir(rt) -> Value { crate::sys::env_current_dir(rt) }
    fn lrt_env_temp_dir(rt) -> Value { crate::sys::env_temp_dir(rt) }
    fn lrt_env_home_dir(rt) -> Value { crate::sys::env_home_dir(rt) }
    fn lrt_env_executable_path(rt) -> Value { crate::sys::env_executable_path(rt) }
    fn lrt_fs_read_bytes(rt, path: Value) -> Value { crate::sys::fs_read_bytes(rt, path) }
    fn lrt_fs_write_bytes(rt, path: Value, data: Value) -> Value { crate::sys::fs_write_bytes(rt, path, data) }
    fn lrt_fs_read_dir(rt, path: Value) -> Value { crate::sys::fs_read_dir(rt, path) }
    fn lrt_fs_metadata(rt, path: Value) -> Value { crate::sys::fs_metadata(rt, path) }
    fn lrt_fs_canonicalize(rt, path: Value) -> Value { crate::sys::fs_canonicalize(rt, path) }
    fn lrt_fs_create_dir_all(rt, path: Value) -> Value { crate::sys::fs_create_dir_all(rt, path) }
    fn lrt_fs_remove_file(rt, path: Value) -> Value { crate::sys::fs_remove_file(rt, path) }
    fn lrt_fs_remove_dir_all(rt, path: Value) -> Value { crate::sys::fs_remove_dir_all(rt, path) }
    fn lrt_fs_rename(rt, from: Value, to: Value) -> Value { crate::sys::fs_rename(rt, from, to) }
    fn lrt_fs_make_temp_dir(rt, prefix: Value) -> Value { crate::sys::fs_make_temp_dir(rt, prefix) }
    fn lrt_fs_read_link(rt, path: Value) -> Value { crate::sys::fs_read_link(rt, path) }
    fn lrt_fs_symlink(rt, target: Value, link: Value) -> Value { crate::sys::fs_symlink(rt, target, link) }
    fn lrt_fs_sync(rt, path: Value) -> Value { crate::sys::fs_sync(rt, path) }
    fn lrt_fs_set_mode(rt, path: Value, mode: Value) -> Value { crate::sys::fs_set_mode(rt, path, mode) }
    fn lrt_fs_symlink_metadata(rt, path: Value) -> Value { crate::sys::fs_symlink_metadata(rt, path) }
    fn lrt_fs_file_open(rt, path: Value, flags: Value) -> Value { crate::sys::fs_file_open(rt, path, flags) }
    fn lrt_fs_file_read_chunk(rt, handle: Value, max_bytes: Value) -> Value { crate::sys::fs_file_read_chunk(rt, handle, max_bytes) }
    fn lrt_fs_file_read_at(rt, handle: Value, file_offset: Value, max_bytes: Value) -> Value { crate::sys::fs_file_read_at(rt, handle, file_offset, max_bytes) }
    fn lrt_fs_file_write_chunk(rt, handle: Value, data: Value) -> Value { crate::sys::fs_file_write_chunk(rt, handle, data) }
    fn lrt_fs_file_write_at(rt, handle: Value, file_offset: Value, data: Value) -> Value { crate::sys::fs_file_write_at(rt, handle, file_offset, data) }
    fn lrt_fs_file_seek(rt, handle: Value, whence: Value, offset: Value) -> Value { crate::sys::fs_file_seek(rt, handle, whence, offset) }
    fn lrt_fs_file_set_len(rt, handle: Value, size: Value) -> Value { crate::sys::fs_file_set_len(rt, handle, size) }
    fn lrt_fs_file_flush(rt, handle: Value) -> Value { crate::sys::fs_file_flush(rt, handle) }
    fn lrt_fs_file_sync(rt, handle: Value) -> Value { crate::sys::fs_file_sync(rt, handle) }
    fn lrt_fs_file_metadata(rt, handle: Value) -> Value { crate::sys::fs_file_metadata(rt, handle) }
    fn lrt_fs_file_close(rt, handle: Value) -> Value { crate::sys::fs_file_close(rt, handle) }
    fn lrt_proc_run(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value, stdin: Value, timeout_ms: Value) -> Value {
        crate::sys::proc_run(rt, program, args, cwd, env, clear_env, stdin, timeout_ms)
    }
    fn lrt_proc_exit(rt, code: Value) -> Value { crate::sys::proc_exit(rt, code) }
    fn lrt_proc_spawn(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value, stdin: Value) -> Value {
        crate::sys::proc_spawn(rt, program, args, cwd, env, clear_env, stdin)
    }
    fn lrt_proc_wait(rt, handle: Value, timeout_ms: Value) -> Value { crate::sys::proc_wait(rt, handle, timeout_ms) }
    fn lrt_proc_try_wait(rt, handle: Value) -> Value { crate::sys::proc_try_wait(rt, handle) }
    fn lrt_proc_kill(rt, handle: Value) -> Value { crate::sys::proc_kill(rt, handle) }
    fn lrt_proc_spawn_piped(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value, pipe_flags: Value) -> Value {
        crate::sys::proc_spawn_piped(rt, program, args, cwd, env, clear_env, pipe_flags)
    }
    fn lrt_proc_exec(rt, program: Value, args: Value, cwd: Value, env: Value, clear_env: Value) -> Value {
        crate::sys::proc_exec(rt, program, args, cwd, env, clear_env)
    }
    fn lrt_proc_signal_enter(rt) -> Value { crate::sys::proc_signal_enter(rt) }
    fn lrt_proc_signal_wait(rt, code: Value) -> Value { crate::sys::proc_signal_wait(rt, code) }
    fn lrt_proc_signal_exit(rt, token: Value) { crate::sys::proc_signal_exit(rt, token); }
    fn lrt_test_index(rt) -> Value {
        let idx = std::env::var("__TEST_INDEX")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .unwrap_or(0);
        rt.gc.int_i64(idx)
    }
    fn lrt_ffi_same_handle(_rt, a: Value, b: Value) -> Value {
        Value(lang_rt_core::sys_ffi_same_handle(a.0, b.0))
    }
    fn lrt_sys_buf_alloc(_rt, count: Value, init: Value, elem_size: Value, elem_kind: Value) -> Value {
        Value(lang_rt_core::sys_buf_alloc(
            count.0,
            init.0,
            elem_size.0,
            elem_kind.0,
        ))
    }
    fn lrt_sys_buf_alloc_f64(_rt, count: Value, init: f64) -> Value {
        Value(lang_rt_core::sys_buf_alloc_f64(count.0, init))
    }
    fn lrt_sys_buf_free(_rt, handle: Value) -> Value {
        Value(lang_rt_core::sys_buf_free(handle.0))
    }
    fn lrt_sys_buf_len(_rt, handle: Value) -> Value {
        Value(lang_rt_core::sys_buf_len(handle.0))
    }
    fn lrt_sys_buf_get(_rt, handle: Value, idx: Value) -> Value {
        Value(lang_rt_core::sys_buf_get(handle.0, idx.0))
    }
    fn lrt_sys_buf_set(_rt, handle: Value, idx: Value, val: Value) -> Value {
        Value(lang_rt_core::sys_buf_set(handle.0, idx.0, val.0))
    }
    fn lrt_sys_buf_get_f64(_rt, handle: Value, idx: Value) -> f64 {
        lang_rt_core::sys_buf_get_f64(handle.0, idx.0)
    }
    fn lrt_sys_buf_set_f64(_rt, handle: Value, idx: Value, val: f64) -> Value {
        Value(lang_rt_core::sys_buf_set_f64(handle.0, idx.0, val))
    }
    fn lrt_sys_buf_get_word(_rt, handle: Value, idx: Value, word_idx: u64) -> Value {
        Value(lang_rt_core::sys_buf_get_word(handle.0, idx.0, word_idx))
    }
    fn lrt_sys_buf_get_word_f64(_rt, handle: Value, idx: Value, word_idx: u64) -> f64 {
        lang_rt_core::sys_buf_get_word_f64(handle.0, idx.0, word_idx)
    }
    fn lrt_sys_buf_set_word(_rt, handle: Value, idx: Value, word_idx: u64, val: Value) -> Value {
        Value(lang_rt_core::sys_buf_set_word(handle.0, idx.0, word_idx, val.0))
    }
    fn lrt_sys_buf_fill(_rt, handle: Value, val: Value) -> Value {
        Value(lang_rt_core::sys_buf_fill(handle.0, val.0))
    }
    fn lrt_sys_buf_fill_f64(_rt, handle: Value, val: f64) -> Value {
        Value(lang_rt_core::sys_buf_fill_f64(handle.0, val))
    }
    fn lrt_sys_buf_copy_from(_rt, dst: Value, dst_off: Value, src: Value, src_off: Value, count: Value) -> Value {
        Value(lang_rt_core::sys_buf_copy_from(
            dst.0, dst_off.0, src.0, src_off.0, count.0,
        ))
    }
    fn lrt_sys_buf_copy_within(_rt, handle: Value, src_off: Value, dst_off: Value, count: Value) -> Value {
        Value(lang_rt_core::sys_buf_copy_within(
            handle.0, src_off.0, dst_off.0, count.0,
        ))
    }
    fn lrt_sys_buf_equal(_rt, a: Value, b: Value, f64_mask: u64) -> Value {
        Value(lang_rt_core::sys_buf_equal(a.0, b.0, f64_mask))
    }
    fn lrt_sys_buf_resize(_rt, handle: Value, new_len: Value, fill: Value) -> Value {
        Value(lang_rt_core::sys_buf_resize(handle.0, new_len.0, fill.0))
    }
    fn lrt_sys_buf_resize_f64(_rt, handle: Value, new_len: Value, fill: f64) -> Value {
        Value(lang_rt_core::sys_buf_resize_f64(handle.0, new_len.0, fill))
    }
    fn lrt_sys_buf_split_view(_rt, handle: Value, offset: Value, len: Value, dst_buf: u64) -> Value {
        Value(lang_rt_core::sys_buf_split_view(handle.0, offset.0, len.0, dst_buf))
    }
    fn lrt_sys_buf_split_commit(_rt, parent: Value, view: Value, offset: Value) {
        lang_rt_core::sys_buf_split_commit(parent.0, view.0, offset.0);
    }
    fn lrt_sys_arena_new(_rt, cap: Value) -> Value {
        Value(lang_rt_core::sys_arena_new(cap.0))
    }
    fn lrt_sys_arena_used(_rt, handle: Value) -> Value {
        Value(lang_rt_core::sys_arena_used(handle.0))
    }
    fn lrt_sys_arena_cap(_rt, handle: Value) -> Value {
        Value(lang_rt_core::sys_arena_cap(handle.0))
    }
    fn lrt_sys_arena_free(_rt, handle: Value) -> Value {
        Value(lang_rt_core::sys_arena_free(handle.0))
    }
    fn lrt_sys_write_buf(rt, fd: Value, seq: Value, off: Value, count: Value) -> Value {
        if (seq.0 & 1) == 0 {
            let (Some(fd_i), Some(off_i), Some(cnt_i)) = (
                fd.small_int(),
                off.small_int(),
                count.small_int(),
            ) else {
                return rt.gc.int_i64(-8);
            };
            if off_i < 0 || cnt_i < 0 {
                return rt.gc.int_i64(-8);
            }
            let (uoff, ucnt) = (off_i as usize, cnt_i as usize);
            if let Some(crate::ObjRef::Bytes(slice)) = rt.gc.object(seq) {
                let Some(sub) = uoff
                    .checked_add(ucnt)
                    .and_then(|end| slice.get(uoff..end))
                else {
                    return rt.gc.int_i64(-8);
                };
                let rc = lang_rt_core::sys_write_raw_slice(fd_i as i32, sub);
                return rt.gc.int_i64(rc);
            }
        }
        Value(lang_rt_core::sys_write_buf(fd.0, seq.0, off.0, count.0))
    }
    fn lrt_sys_read_buf(_rt, fd: Value, seq: Value, off: Value, count: Value) -> Value {
        Value(lang_rt_core::sys_read_buf(fd.0, seq.0, off.0, count.0))
    }
    fn lrt_sys_fd_open(rt, path: Value, flags: Value, mode: Value) -> Value {
        if (path.0 & 1) == 0
            && let Some(crate::ObjRef::Bytes(slice)) = rt.gc.object(path)
        {
            let (Some(fl), Some(mo)) = (flags.small_int(), mode.small_int()) else {
                return rt.gc.int_i64(-8);
            };
            return rt.gc.int_i64(lang_rt_core::sys_fd_open_raw_slice(slice, fl, mo));
        }
        Value(lang_rt_core::sys_fd_open(path.0, flags.0, mode.0))
    }
    fn lrt_sys_fd_close(_rt, fd: Value) -> Value {
        Value(lang_rt_core::sys_fd_close(fd.0))
    }
    fn lrt_sys_fd_poll(_rt, fd: Value, events: Value, timeout_ms: Value) -> Value {
        Value(lang_rt_core::sys_fd_poll(fd.0, events.0, timeout_ms.0))
    }
    fn lrt_sys_fd_set_nonblocking(_rt, fd: Value, enabled: Value) -> Value {
        Value(lang_rt_core::sys_fd_set_nonblocking(fd.0, enabled.0))
    }
    fn lrt_sys_fd_poll_many(_rt, fds: Value, timeout_ms: Value) -> Value {
        Value(lang_rt_core::sys_fd_poll_many(fds.0, timeout_ms.0))
    }
    fn lrt_sys_fd_ioctl(_rt, fd: Value, request: Value, arg: Value) -> Value {
        Value(lang_rt_core::sys_fd_ioctl(fd.0, request.0, arg.0))
    }
    fn lrt_sys_fd_sync(_rt, fd: Value) -> Value {
        Value(lang_rt_core::sys_fd_sync(fd.0))
    }
    fn lrt_sys_fd_datasync(_rt, fd: Value) -> Value {
        Value(lang_rt_core::sys_fd_datasync(fd.0))
    }
    fn lrt_sys_fd_ioctl_bytes(_rt, fd: Value, request: Value, buf: Value) -> Value {
        Value(lang_rt_core::sys_fd_ioctl_bytes(fd.0, request.0, buf.0))
    }
    fn lrt_sys_fd_seek(_rt, fd: Value, offset: Value, whence: Value) -> Value {
        Value(lang_rt_core::sys_fd_seek(fd.0, offset.0, whence.0))
    }
    fn lrt_sys_fd_read_at(_rt, fd: Value, seq: Value, off: Value, count: Value, file_off: Value) -> Value {
        Value(lang_rt_core::sys_fd_read_at(fd.0, seq.0, off.0, count.0, file_off.0))
    }
    fn lrt_sys_fd_write_at(rt, fd: Value, seq: Value, off: Value, count: Value, file_off: Value) -> Value {
        if (seq.0 & 1) == 0 {
            let (Some(fd_i), Some(off_i), Some(cnt_i), Some(foff_i)) = (
                fd.small_int(),
                off.small_int(),
                count.small_int(),
                file_off.small_int(),
            ) else {
                return rt.gc.int_i64(-8);
            };
            if off_i < 0 || cnt_i < 0 || foff_i < 0 {
                return rt.gc.int_i64(-8);
            }
            let (uoff, ucnt) = (off_i as usize, cnt_i as usize);
            if let Some(crate::ObjRef::Bytes(slice)) = rt.gc.object(seq) {
                let Some(sub) = uoff
                    .checked_add(ucnt)
                    .and_then(|end| slice.get(uoff..end))
                else {
                    return rt.gc.int_i64(-8);
                };
                let rc = lang_rt_core::sys_fd_write_at_raw_slice(fd_i as i32, sub, foff_i);
                return rt.gc.int_i64(rc);
            }
        }
        Value(lang_rt_core::sys_fd_write_at(fd.0, seq.0, off.0, count.0, file_off.0))
    }
    fn lrt_sys_fd_truncate(_rt, fd: Value, size: Value) -> Value {
        Value(lang_rt_core::sys_fd_truncate(fd.0, size.0))
    }
    fn lrt_sys_fd_size(_rt, fd: Value) -> Value {
        Value(lang_rt_core::sys_fd_size(fd.0))
    }
    fn lrt_sys_mmap_fd(_rt, fd: Value, offset: Value, len: Value, writable: Value) -> Value {
        Value(lang_rt_core::sys_mmap_fd(fd.0, offset.0, len.0, writable.0))
    }
    fn lrt_sys_munmap(_rt, id: Value) -> Value {
        Value(lang_rt_core::sys_munmap(id.0))
    }
    fn lrt_sys_mmap_len(_rt, id: Value) -> Value {
        Value(lang_rt_core::sys_mmap_len(id.0))
    }
    fn lrt_sys_mmap_read_into(_rt, id: Value, off: Value, dst: Value, count: Value) -> Value {
        Value(lang_rt_core::sys_mmap_read_into(id.0, off.0, dst.0, count.0))
    }
    fn lrt_sys_mmap_write_from(rt, id: Value, off: Value, src: Value, count: Value) -> Value {
        if (src.0 & 1) == 0
            && let Some(crate::ObjRef::Bytes(slice)) = rt.gc.object(src)
        {
            return Value(lang_rt_core::sys_mmap_write_raw_slice(
                id.0, off.0, slice, count.0,
            ));
        }
        Value(lang_rt_core::sys_mmap_write_from(id.0, off.0, src.0, count.0))
    }
    fn lrt_sys_random_fill(_rt, dst: Value) -> Value {
        Value(lang_rt_core::sys_random_fill(dst.0))
    }
    fn lrt_sys_str_copy_bytes(rt, dst: Value, text: Value) -> Value {
        if (text.0 & 1) == 0
            && let Some(crate::ObjRef::Str(s)) = rt.gc.object(text)
        {
            return Value(lang_rt_core::sys_copy_slice_to_dst(dst.0, s.as_str().as_bytes()));
        }
        Value(lang_rt_core::sys_str_copy_bytes(dst.0, text.0))
    }
    fn lrt_sys_format_f64(_rt, dst: Value, x: f64) -> Value {
        Value(lang_rt_core::sys_format_f64(dst.0, x))
    }
    fn lrt_sys_format_f32(_rt, dst: Value, x: f32) -> Value {
        Value(lang_rt_core::sys_format_f32(dst.0, x))
    }
    fn lrt_net_dns_resolve(rt, host: Value) -> Value { crate::sys::net_dns_resolve(rt, host) }
    fn lrt_net_tcp_connect(rt, host: Value, port: Value) -> Value { crate::sys::net_tcp_connect(rt, host, port) }
    fn lrt_net_tcp_listen(rt, host: Value, port: Value) -> Value { crate::sys::net_tcp_listen(rt, host, port) }
    fn lrt_net_tcp_accept(rt, listener_id: Value) -> Value { crate::sys::net_tcp_accept(rt, listener_id) }
    fn lrt_net_tcp_read(rt, stream_id: Value, max_bytes: Value) -> Value { crate::sys::net_tcp_read(rt, stream_id, max_bytes) }
    fn lrt_net_tcp_write(rt, stream_id: Value, data: Value) -> Value { crate::sys::net_tcp_write(rt, stream_id, data) }
    fn lrt_net_tcp_close(rt, stream_id: Value) -> Value { crate::sys::net_tcp_close(rt, stream_id) }
    fn lrt_net_tcp_listener_close(rt, listener_id: Value) -> Value { crate::sys::net_tcp_listener_close(rt, listener_id) }
    fn lrt_net_tcp_local_addr(rt, listener_id: Value) -> Value { crate::sys::net_tcp_local_addr(rt, listener_id) }
    fn lrt_net_udp_bind(rt, host: Value, port: Value) -> Value { crate::sys::net_udp_bind(rt, host, port) }
    fn lrt_net_udp_send_to(rt, sock_id: Value, data: Value, host: Value, port: Value) -> Value {
        crate::sys::net_udp_send_to(rt, sock_id, data, host, port)
    }
    fn lrt_net_udp_recv_from(rt, sock_id: Value, max_bytes: Value) -> Value {
        crate::sys::net_udp_recv_from(rt, sock_id, max_bytes)
    }
    fn lrt_net_udp_close(rt, sock_id: Value) -> Value { crate::sys::net_udp_close(rt, sock_id) }
    fn lrt_net_udp_local_addr(rt, sock_id: Value) -> Value { crate::sys::net_udp_local_addr(rt, sock_id) }
    fn lrt_net_tcp_listen_opts(rt, host: Value, port: Value, reuse_addr: Value) -> Value {
        crate::sys::net_tcp_listen_opts(rt, host, port, reuse_addr)
    }
    fn lrt_net_tcp_set_options(rt, stream_id: Value, nodelay: Value, send_buf: Value, recv_buf: Value, keep_alive_ms: Value) -> Value {
        crate::sys::net_tcp_set_options(rt, stream_id, nodelay, send_buf, recv_buf, keep_alive_ms)
    }
    fn lrt_net_tcp_into_fd(rt, stream_id: Value, nonblocking: Value) -> Value {
        crate::sys::net_tcp_into_fd(rt, stream_id, nonblocking)
    }
    fn lrt_net_tcp_read_buf(rt, stream_id: Value, buf: Value, offset: Value, count: Value) -> Value {
        crate::sys::net_tcp_read_buf(rt, stream_id, buf, offset, count)
    }
    fn lrt_net_tcp_write_slice(rt, stream_id: Value, data: Value, offset: Value, count: Value) -> Value {
        crate::sys::net_tcp_write_slice(rt, stream_id, data, offset, count)
    }
    fn lrt_net_tcp_split(rt, stream_id: Value) -> Value {
        crate::sys::net_tcp_split(rt, stream_id)
    }
    fn lrt_net_tcp_reunite(rt, reader_id: Value, writer_id: Value) -> Value {
        crate::sys::net_tcp_reunite(rt, reader_id, writer_id)
    }
    fn lrt_net_tcp_shutdown(rt, stream_id: Value, how: Value) -> Value {
        crate::sys::net_tcp_shutdown(rt, stream_id, how)
    }
    fn lrt_net_tcp_close_reader(rt, reader_id: Value) -> Value {
        crate::sys::net_tcp_close_reader(rt, reader_id)
    }
    fn lrt_net_tcp_close_writer(rt, writer_id: Value) -> Value {
        crate::sys::net_tcp_close_writer(rt, writer_id)
    }
    fn lrt_net_tcp_stream_local_addr(rt, stream_id: Value) -> Value {
        crate::sys::net_tcp_stream_local_addr(rt, stream_id)
    }
    fn lrt_net_tcp_stream_peer_addr(rt, stream_id: Value) -> Value {
        crate::sys::net_tcp_stream_peer_addr(rt, stream_id)
    }
    fn lrt_net_unix_connect(rt, path: Value) -> Value { crate::sys::net_unix_connect(rt, path) }
    fn lrt_net_unix_listen(rt, path: Value) -> Value { crate::sys::net_unix_listen(rt, path) }
    fn lrt_net_unix_accept(rt, listener_id: Value) -> Value { crate::sys::net_unix_accept(rt, listener_id) }
    fn lrt_net_unix_read(rt, stream_id: Value, max_bytes: Value) -> Value { crate::sys::net_unix_read(rt, stream_id, max_bytes) }
    fn lrt_net_unix_write(rt, stream_id: Value, data: Value) -> Value { crate::sys::net_unix_write(rt, stream_id, data) }
    fn lrt_net_unix_close(rt, stream_id: Value) -> Value { crate::sys::net_unix_close(rt, stream_id) }
    fn lrt_net_unix_listener_close(rt, listener_id: Value) -> Value { crate::sys::net_unix_listener_close(rt, listener_id) }
    fn lrt_net_unix_into_fd(rt, stream_id: Value, nonblocking: Value) -> Value {
        crate::sys::net_unix_into_fd(rt, stream_id, nonblocking)
    }
    fn lrt_sys_clz_u32(_rt, val: Value) -> Value {
        Value(lang_rt_core::sys_clz_u32(val.0))
    }
    fn lrt_sys_ctz_u32(_rt, val: Value) -> Value {
        Value(lang_rt_core::sys_ctz_u32(val.0))
    }
    fn lrt_sys_popcount_u32(_rt, val: Value) -> Value {
        Value(lang_rt_core::sys_popcount_u32(val.0))
    }
    fn lrt_sys_exit(_rt, code: Value) -> Value {
        Value(lang_rt_core::sys_exit(code.0))
    }
    fn lrt_arena_scope_enter(rt, arena: Value) -> Value {
        // SAFETY: `rt.gc.active_arena` is a valid pointer-sized aligned field.
        let tok = unsafe {
            lang_rt_core::arena_scope_enter(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                arena.0,
            )
        };
        if tok == 0 {
            rt.begin_oom();
        }
        Value(tok)
    }
    fn lrt_arena_fixed_enter(rt, state_buf: u64, backing: Value) -> Value {
        // SAFETY: `rt.gc.active_arena` and `state_buf` are valid.
        Value(unsafe {
            lang_rt_core::arena_fixed_enter(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                state_buf,
                backing.0,
            )
        })
    }
    fn lrt_arena_scoped_enter(rt, cap: Value) -> Value {
        // SAFETY: `rt.gc.active_arena` is a valid pointer-sized aligned field.
        let tok = unsafe {
            lang_rt_core::arena_scoped_enter(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                cap.0,
            )
        };
        if tok == 0 {
            rt.begin_oom();
        }
        Value(tok)
    }
    fn lrt_arena_scope_exit(rt, token: Value, ret_val: Value) -> Value {
        let mut out = ret_val;
        // SAFETY: `token` came from `lrt_arena_scope_enter` and is live until `arena_scope_abort`.
        unsafe {
            if let Some((src_arena, prev_active)) = lang_rt_core::arena_scope_peek(token.0) {
                if prev_active != 0 {
                    if lang_rt_core::is_owned_by_arena(ret_val.0, src_arena) {
                        match lang_rt_core::arena_evacuate_to_arena(
                            ret_val.0,
                            src_arena,
                            prev_active as *mut lang_rt_core::SysArenaHeader,
                        ) {
                            Some(v) => out = Value(v),
                            None => {
                                lang_rt_core::arena_scope_abort(
                                    (&raw mut rt.gc.active_arena).cast::<usize>(),
                                    token.0,
                                );
                                rt.begin_oom();
                                return Value::UNIT;
                            }
                        }
                    }
                } else if lang_rt_core::is_owned_by_arena(ret_val.0, src_arena)
                    || (ret_val.0 != 0
                        && (ret_val.0 & 7) == 0
                        && (*(ret_val.0 as *const u8).add(lang_abi::layout::HDR_FLAGS_OFF)
                            & lang_abi::heap::FLAG_UNMANAGED)
                            != 0)
                {
                    out = rt.gc.clone_graph(ret_val).unwrap_or(ret_val);
                }
            }
            lang_rt_core::arena_scope_abort(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                token.0,
            );
        }
        out
    }
    fn lrt_arena_scope_abort(rt, token: Value) -> Value {
        // SAFETY: `token` came from `lrt_arena_scope_enter`.
        Value(unsafe {
            lang_rt_core::arena_scope_abort(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                token.0,
            )
        })
    }
    fn lrt_arena_current(rt) -> Value {
        // SAFETY: `rt.gc.active_arena` is valid.
        Value(unsafe {
            lang_rt_core::arena_current((&raw const rt.gc.active_arena).cast::<usize>())
        })
    }
    fn lrt_arena_in_region_enter(rt, token: Value) -> Value {
        // SAFETY: `rt.gc.active_arena` is valid.
        Value(unsafe {
            lang_rt_core::arena_in_region_enter(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                token.0,
            )
        })
    }
    fn lrt_arena_in_region_exit(rt, saved_prev: Value) -> Value {
        // SAFETY: `rt.gc.active_arena` is valid.
        Value(unsafe {
            lang_rt_core::arena_in_region_exit(
                (&raw mut rt.gc.active_arena).cast::<usize>(),
                saved_prev.0,
            )
        })
    }
    fn lrt_arena_take_oom(rt) -> Value {
        Value::boolean(rt.take_oom())
    }
    fn lrt_arena_array_new(rt) -> Value {
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_array(Vec::new());
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out = unsafe { lang_rt_core::arena_array_new(rt.gc.active_arena as usize) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_array_with_capacity(rt, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_array(Vec::with_capacity(n));
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out =
            unsafe { lang_rt_core::arena_array_with_capacity(rt.gc.active_arena as usize, n) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_f64_array_new(rt) -> Value {
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_float_array(Vec::new());
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out = unsafe { lang_rt_core::arena_f64_array_new(rt.gc.active_arena as usize) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_f64_array_with_capacity(rt, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_float_array(Vec::with_capacity(n));
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out =
            unsafe { lang_rt_core::arena_f64_array_with_capacity(rt.gc.active_arena as usize, n) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_raw64_array_new(rt, elem_kind: u64) -> Value {
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_packed_array(elem_kind as u32, 0, &[]);
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out = unsafe {
            lang_rt_core::arena_raw64_array_new(rt.gc.active_arena as usize, elem_kind as u32)
        };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_raw64_array_with_capacity(rt, elem_kind: u64, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_packed_array_with_capacity(elem_kind as u32, n);
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out = unsafe {
            lang_rt_core::arena_raw64_array_with_capacity(
                rt.gc.active_arena as usize,
                elem_kind as u32,
                n,
            )
        };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_record_new(rt, shape: u64, len: u64) -> Value {
        if rt.gc.active_arena.is_null() {
            return rt
                .gc
                .alloc_record(shape as u32, &vec![Value::UNIT; len as usize]);
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out =
            unsafe { lang_rt_core::arena_record_new(rt.gc.active_arena as usize, shape, len) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_tuple_new(rt, len: u64) -> Value {
        if rt.gc.active_arena.is_null() {
            return rt.gc.alloc_tuple(&vec![Value::UNIT; len as usize]);
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out = unsafe { lang_rt_core::arena_tuple_new(rt.gc.active_arena as usize, len) };
        if out == 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_tag_new(rt, tag_id: u64, len: u64) -> Value {
        if rt.gc.active_arena.is_null() {
            let n = len as usize;
            return match n {
                0 => Value::from_unit_tag(tag_id as u32),
                1 => rt.gc.alloc(crate::Object::Tag1 {
                    tag: tag_id as u32,
                    payload: Value::UNIT,
                }),
                2 => rt.gc.alloc(crate::Object::Tag2 {
                    tag: tag_id as u32,
                    a: Value::UNIT,
                    b: Value::UNIT,
                }),
                _ => rt.gc.alloc(crate::Object::TagN {
                    tag: tag_id as u32,
                    values: vec![Value::UNIT; n],
                }),
            };
        }
        // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
        let out =
            unsafe { lang_rt_core::arena_tag_new(rt.gc.active_arena as usize, tag_id, len) };
        if out == 0 && len > 0 {
            rt.begin_oom();
            return Value::UNIT;
        }
        Value(out)
    }
    fn lrt_arena_box_f64(rt, val: f64) -> Value {
        if !rt.gc.active_arena.is_null() {
            // SAFETY: `rt.gc.active_arena` is a live `SysArenaHeader`.
            let out = unsafe { lang_rt_core::arena_box_f64(rt.gc.active_arena as usize, val) };
            if out == 0 {
                rt.begin_oom();
                return Value::UNIT;
            }
            Value(out)
        } else {
            rt.gc.alloc_f64(val.to_bits())
        }
    }
    fn lrt_sret_copy(_rt, dst_buf: u64, val: Value) -> Value {
        // SAFETY: caller provides an 8-byte aligned `dst_buf` sized by `flat_sret_bytes`.
        Value(unsafe { lang_rt_core::sret_copy(dst_buf as *mut u8, val.0) })
    }
    fn lrt_promote_to_gc(rt, val: Value) -> Value {
        if val.0 != 0 && (val.0 & 7) == 0 {
            // SAFETY: aligned non-null pointer has valid header.
            let flags = unsafe { *(val.0 as *const u8).add(lang_abi::layout::HDR_FLAGS_OFF) };
            if (flags & lang_abi::heap::FLAG_UNMANAGED) != 0 {
                return rt.gc.clone_graph(val).unwrap_or(val);
            }
        }
        val
    }
    fn lrt_out_buf_read(_rt, buf: u64) -> Value {
        // SAFETY: `buf` is an 8-byte aligned stack slot from `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::out_buf_read(buf) })
    }
    fn lrt_array_split_view(_rt, arr: Value, offset: Value, len: Value, dst_buf: u64) -> Value {
        // SAFETY: `arr` is a live array and `dst_buf` is a 48-byte `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::array_split_view(arr.0, offset.0, len.0, dst_buf) })
    }
    fn lrt_array_split_commit(_rt, arr: Value, view: Value, offset: Value) {
        lang_rt_core::sync::array_split_commit(arr.0, view.0, offset.0);
    }
    fn lrt_slice_view_from_bytes(rt, bytes_val: Value, dst_buf: u64) -> Value {
        if dst_buf == 0 {
            return Value::UNIT;
        }
        if let Some(crate::ObjRef::Bytes(slice)) = rt.gc.object(bytes_val) {
            let view = crate::gc::GcPackedArray {
                header: crate::gc::GcHeader {
                    next: bytes_val.as_ptr().unwrap_or(std::ptr::null_mut()),
                    kind: lang_abi::heap::KIND_PACKED_ARRAY,
                    flags: lang_abi::heap::FLAG_UNMANAGED | lang_abi::heap::FLAG_SLICE_VIEW,
                    age: 0,
                    _pad: 0,
                    aux: lang_abi::heap::PACKED_U8,
                },
                ptr: slice.as_ptr().cast_mut(),
                len: slice.len(),
                cap: slice.len(),
            };
            // SAFETY: `dst_buf` is an 8-byte aligned 48-byte `StackSretBuf`.
            unsafe {
                (dst_buf as *mut crate::gc::GcPackedArray).write(view);
            }
            return Value(dst_buf);
        }
        // SAFETY: `bytes_val` is static bytes and `dst_buf` is a 48-byte `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::slice_view_from_bytes(bytes_val.0, dst_buf) })
    }
    fn lrt_slice_view_from_sys_buf(_rt, handle: Value, dst_buf: u64) -> Value {
        // SAFETY: `handle` is a live `Sys::Buffer<T>` and `dst_buf` is a 48-byte `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::slice_view_from_sys_buf(handle.0, dst_buf) })
    }
    fn lrt_sync_fence(_rt) -> Value {
        Value(lang_rt_core::sync::sync_fence())
    }
    fn lrt_atomic_init_stack_8(_rt, slot_buf: u64, raw_init: u64) -> Value {
        // SAFETY: `slot_buf` is an 8-byte aligned stack slot from MIR `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::atomic_init_stack_8(slot_buf, raw_init) })
    }
    fn lrt_atomic_init_stack_32(_rt, slot_buf: u64, raw_init: u64) -> Value {
        // SAFETY: `slot_buf` is an 8-byte aligned stack slot from MIR `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::atomic_init_stack_32(slot_buf, raw_init) })
    }
    fn lrt_atomic_init_stack_64(_rt, slot_buf: u64, raw_init: u64) -> Value {
        // SAFETY: `slot_buf` is an 8-byte aligned stack slot from MIR `StackSretBuf`.
        Value(unsafe { lang_rt_core::sync::atomic_init_stack_64(slot_buf, raw_init) })
    }
    fn lrt_atomic_alloc_8(_rt, raw_init: u64) -> Value {
        Value(lang_rt_core::sync::atomic_alloc_8(raw_init))
    }
    fn lrt_atomic_alloc_32(_rt, raw_init: u64) -> Value {
        Value(lang_rt_core::sync::atomic_alloc_32(raw_init))
    }
    fn lrt_atomic_alloc_64(_rt, raw_init: u64) -> Value {
        Value(lang_rt_core::sync::atomic_alloc_64(raw_init))
    }
    fn lrt_atomic_free(_rt, handle: Value) {
        // SAFETY: `handle` was allocated by `atomic_alloc_*` and is no longer referenced.
        unsafe { lang_rt_core::sync::atomic_free(handle.0) };
    }
    fn lrt_atomic_load_8(_rt, handle: Value, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 8-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_load_8(handle.0, ord) }
    }
    fn lrt_atomic_load_32(_rt, handle: Value, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 32-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_load_32(handle.0, ord) }
    }
    fn lrt_atomic_load_64(_rt, handle: Value, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 64-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_load_64(handle.0, ord) }
    }
    fn lrt_atomic_store_8(_rt, handle: Value, val: u64, ord: u64) {
        // SAFETY: `handle` points to a live 8-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_store_8(handle.0, val, ord) };
    }
    fn lrt_atomic_store_32(_rt, handle: Value, val: u64, ord: u64) {
        // SAFETY: `handle` points to a live 32-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_store_32(handle.0, val, ord) };
    }
    fn lrt_atomic_store_64(_rt, handle: Value, val: u64, ord: u64) {
        // SAFETY: `handle` points to a live 64-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_store_64(handle.0, val, ord) };
    }
    fn lrt_atomic_swap_8(_rt, handle: Value, val: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 8-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_swap_8(handle.0, val, ord) }
    }
    fn lrt_atomic_swap_32(_rt, handle: Value, val: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 32-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_swap_32(handle.0, val, ord) }
    }
    fn lrt_atomic_swap_64(_rt, handle: Value, val: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 64-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_swap_64(handle.0, val, ord) }
    }
    fn lrt_atomic_fetch_add_8(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 8-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_add_8(handle.0, delta, ord) }
    }
    fn lrt_atomic_fetch_add_32(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 32-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_add_32(handle.0, delta, ord) }
    }
    fn lrt_atomic_fetch_add_64(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 64-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_add_64(handle.0, delta, ord) }
    }
    fn lrt_atomic_fetch_sub_8(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 8-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_sub_8(handle.0, delta, ord) }
    }
    fn lrt_atomic_fetch_sub_32(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 32-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_sub_32(handle.0, delta, ord) }
    }
    fn lrt_atomic_fetch_sub_64(_rt, handle: Value, delta: u64, ord: u64) -> u64 {
        // SAFETY: `handle` points to a live 64-bit atomic cell.
        unsafe { lang_rt_core::sync::atomic_fetch_sub_64(handle.0, delta, ord) }
    }
    fn lrt_atomic_cas_8(_rt, handle: Value, expected: u64, desired: u64, packed_orders: u64, out_prev: u64) -> Value {
        // SAFETY: `handle` points to a live 8-bit atomic cell and `out_prev` is valid.
        Value(unsafe { lang_rt_core::sync::atomic_cas_8(handle.0, expected, desired, packed_orders, out_prev) })
    }
    fn lrt_atomic_cas_32(_rt, handle: Value, expected: u64, desired: u64, packed_orders: u64, out_prev: u64) -> Value {
        // SAFETY: `handle` points to a live 32-bit atomic cell and `out_prev` is valid.
        Value(unsafe { lang_rt_core::sync::atomic_cas_32(handle.0, expected, desired, packed_orders, out_prev) })
    }
    fn lrt_atomic_cas_64(_rt, handle: Value, expected: u64, desired: u64, packed_orders: u64, out_prev: u64) -> Value {
        // SAFETY: `handle` points to a live 64-bit atomic cell and `out_prev` is valid.
        Value(unsafe { lang_rt_core::sync::atomic_cas_64(handle.0, expected, desired, packed_orders, out_prev) })
    }
    fn lrt_atomic_fence(_rt, ord: u64) {
        lang_rt_core::sync::atomic_fence(ord);
    }
    fn lrt_sys_mmio_read_u8(_rt, addr: u64) -> Value {
        // SAFETY: caller supplies a valid MMIO register address.
        Value(unsafe { lang_rt_core::sys_mmio_read_u8(addr) })
    }
    fn lrt_sys_mmio_write_u8(_rt, addr: u64, val: u64) {
        // SAFETY: caller supplies a valid MMIO register address.
        unsafe { lang_rt_core::sys_mmio_write_u8(addr, val) };
    }
    fn lrt_sys_mmio_read_u16(_rt, addr: u64) -> Value {
        // SAFETY: caller proved `Aligned2` and supplies a valid MMIO register address.
        Value(unsafe { lang_rt_core::sys_mmio_read_u16(addr) })
    }
    fn lrt_sys_mmio_write_u16(_rt, addr: u64, val: u64) {
        // SAFETY: caller proved `Aligned2` and supplies a valid MMIO register address.
        unsafe { lang_rt_core::sys_mmio_write_u16(addr, val) };
    }
    fn lrt_sys_mmio_read_u32(_rt, addr: u64) -> Value {
        // SAFETY: caller proved `Aligned4` and supplies a valid MMIO register address.
        Value(unsafe { lang_rt_core::sys_mmio_read_u32(addr) })
    }
    fn lrt_sys_mmio_write_u32(_rt, addr: u64, val: u64) {
        // SAFETY: caller proved `Aligned4` and supplies a valid MMIO register address.
        unsafe { lang_rt_core::sys_mmio_write_u32(addr, val) };
    }
    fn lrt_static_irq_enter(_rt) -> Value {
        // SAFETY: acquires global reentrant critical section for static cells.
        Value(unsafe { lang_rt_core::sync::static_irq_enter() })
    }
    fn lrt_static_irq_exit(_rt, state: Value) {
        // SAFETY: matches a prior `lrt_static_irq_enter` on the current thread.
        unsafe { lang_rt_core::sync::static_irq_exit(state.0) };
    }
    fn lrt_static_critical_addr(_rt, cell: Value) -> Value {
        Value(lang_rt_core::sync::static_critical_addr(cell.0))
    }
    fn lrt_static_critical_get(_rt, cell: Value, out_buf: u64) -> Value {
        // SAFETY: `cell` points to a valid `.bss` critical cell and `out_buf` is sized appropriately.
        Value(unsafe { lang_rt_core::sync::static_critical_get(cell.0, out_buf) })
    }
    fn lrt_static_critical_set(_rt, cell: Value, val: Value, is_record: u64) {
        // SAFETY: `cell` points to a valid `.bss` critical cell matching `val`'s layout.
        unsafe { lang_rt_core::sync::static_critical_set(cell.0, val.0, is_record) };
    }
    fn lrt_static_ring_push(_rt, ring_h: Value, byte_v: Value) -> Value {
        // SAFETY: `ring_h` points to a valid static `StaticIrqRing`.
        Value(unsafe { lang_rt_core::sync::static_ring_push(ring_h.0, byte_v.0) })
    }
    fn lrt_static_ring_pop(_rt, ring_h: Value) -> Value {
        // SAFETY: `ring_h` points to a valid static `StaticIrqRing`.
        Value(unsafe { lang_rt_core::sync::static_ring_pop(ring_h.0) })
    }
    fn lrt_static_ring_len(_rt, ring_h: Value) -> Value {
        // SAFETY: `ring_h` points to a valid static `StaticIrqRing`.
        Value(unsafe { lang_rt_core::sync::static_ring_len(ring_h.0) })
    }
    fn lrt_par_available(_rt) -> Value {
        Value(lang_rt_core::sync::par_available())
    }
    fn lrt_par_join(rt, left_fn: u64, left_env: u64, left_buf: u64, right_fn: u64, right_env: u64, right_buf: u64, flags: u64) -> Value {
        use lang_rt_core::sync::run_par_branch;
        let l_sret = (flags & 1) != 0;
        let r_sret = (flags & 2) != 0;
        let l_thunk = (flags & 4) != 0;
        let r_thunk = (flags & 8) != 0;

        // Output slots live in the caller's raw frame and are read only
        // after every sibling finishes. Even a serial fallback must keep
        // the first result alive while the second branch can allocate.
        use std::sync::{Arc, atomic::Ordering};
        struct ForkGuard(Arc<crate::gc::SharedHeap>);
        impl Drop for ForkGuard {
            fn drop(&mut self) {
                self.0.active_workers.fetch_sub(1, Ordering::AcqRel);
            }
        }
        let fork = ForkGuard(Arc::clone(&rt.gc.shared));
        fork.0.active_workers.fetch_add(1, Ordering::AcqRel);

        #[cfg(not(miri))]
        {
            use std::sync::{OnceLock, atomic::AtomicUsize};

            struct SendWorkerRt(crate::Runtime);
            // SAFETY: `fork_worker` creates a thread-isolated TLAB `Runtime` with empty `ctl`
            // continuations; it is moved exclusively to one scoped worker thread and returned
            // to the parent for `merge_worker` before the scope exits.
            unsafe impl Send for SendWorkerRt {}

            struct ParSlotGuard<'a>(&'a AtomicUsize);
            impl Drop for ParSlotGuard<'_> {
                fn drop(&mut self) {
                    self.0.fetch_sub(1, Ordering::AcqRel);
                }
            }

            static PAR_MAX_WORKERS: OnceLock<usize> = OnceLock::new();
            let max_workers = *PAR_MAX_WORKERS.get_or_init(|| {
                let cpus = std::thread::available_parallelism()
                    .map(std::num::NonZeroUsize::get)
                    .unwrap_or(1);
                cpus.saturating_mul(2).clamp(2, 64)
            });

            let shared = &fork.0;
            let mut acquired = false;
            let mut cur = shared.active_par_workers.load(Ordering::Acquire);
            while cur < max_workers {
                match shared.active_par_workers.compare_exchange_weak(
                    cur,
                    cur + 1,
                    Ordering::AcqRel,
                    Ordering::Acquire,
                ) {
                    Ok(_) => {
                        acquired = true;
                        break;
                    }
                    Err(actual) => cur = actual,
                }
            }

            if acquired {
                let _guard = ParSlotGuard(&shared.active_par_workers);
                let mut worker_rt = SendWorkerRt(rt.fork_worker());
                let raw_rt: *mut crate::Runtime = rt;

                // Run `right` on a parallel OS thread with its own 64 KiB Immix TLAB while
                // running `left` concurrently on the current thread; always wait for `right`
                // to complete even if `left` panics. If OS thread creation fails, fall back
                // cleanly to inline execution.
                let right_done = std::thread::scope(|scope| {
                    let spawned = std::thread::Builder::new().spawn_scoped(scope, move || {
                        // SAFETY: the worker owns its runtime. The right
                        // environment and destination live through the join.
                        unsafe {
                            run_par_branch(&raw mut worker_rt.0, right_fn, right_env, right_buf, r_sret, r_thunk);
                        }
                        let r_panic = worker_rt.0.take_panic();
                        (worker_rt, r_panic)
                    });
                    let Ok(handle) = spawned else {
                        // Worker runtime was not started; caller will fall back inline.
                        return None;
                    };

                    // SAFETY: this thread exclusively executes the left branch.
                    unsafe { run_par_branch(raw_rt, left_fn, left_env, left_buf, l_sret, l_thunk) };

                    // Always join sibling `right` before propagating any unwind from `left`.
                    handle.join().ok()
                });
                if let Some((worker_rt, r_panic)) = right_done {
                    rt.merge_worker(worker_rt.0);
                    if rt.unwinding == 0
                        && let Some(msg) = r_panic
                    {
                        rt.raise(msg);
                    }
                    // Release the thread slot and GC guard after merging.
                    return Value::UNIT;
                }
                // Release the thread slot before falling back inline.
            }
        }

        // Inline fallback (at thread cap, OS spawn failure, or Miri): execute both branches
        // sequentially while preserving `left` panic precedence.
        // SAFETY: both branches run in this runtime in sequence, using
        // the same distinct parent slots and ABIs as the parallel case.
        unsafe { run_par_branch(&raw mut *rt, left_fn, left_env, left_buf, l_sret, l_thunk) };
        let left_unwind = if rt.unwinding != 0 {
            Some(rt.take_unwind_raw())
        } else {
            None
        };
        // SAFETY: the left call has returned and its unwind state is saved.
        unsafe { run_par_branch(&raw mut *rt, right_fn, right_env, right_buf, r_sret, r_thunk) };
        if let Some(saved) = left_unwind {
            rt.restore_unwind_raw(saved);
        }
        Value::UNIT
    }
    fn lrt_mutex_new(_rt, init_val: Value, payload_bytes: u64) -> Value {
        // SAFETY: `init_val` is a valid Ril ABI word.
        Value(unsafe { lang_rt_core::sync::mutex_new(init_val.0, payload_bytes) })
    }
    fn lrt_mutex_lock(_rt, handle: Value) -> Value {
        // SAFETY: `handle` came from `lrt_mutex_new`.
        Value(unsafe { lang_rt_core::sync::mutex_lock(handle.0) })
    }
    fn lrt_mutex_try_lock(_rt, handle: Value, out_val: u64) -> Value {
        // SAFETY: `handle` came from `lrt_mutex_new` and `out_val` is an 8-byte slot.
        Value(unsafe { lang_rt_core::sync::mutex_try_lock(handle.0, out_val) })
    }
    fn lrt_mutex_unlock(_rt, handle: Value) {
        // SAFETY: caller holds `handle`.
        unsafe { lang_rt_core::sync::mutex_unlock(handle.0) };
    }
    fn lrt_mutex_set(_rt, handle: Value, val: Value) {
        // SAFETY: `handle` came from `lrt_mutex_new`.
        unsafe { lang_rt_core::sync::mutex_set(handle.0, val.0) };
    }
    fn lrt_mutex_free(_rt, handle: Value) {
        // SAFETY: `handle` came from `lrt_mutex_new`.
        unsafe { lang_rt_core::sync::mutex_free(handle.0) };
    }
    fn lrt_chan_new(rt, cap: Value, elem_bytes: u64) -> Value {
        crate::conc::adaptive_chan_new(rt, cap, elem_bytes)
    }
    fn lrt_chan_send(rt, handle: Value, val: Value, mode_flags: u64) -> Value {
        crate::conc::adaptive_chan_send(rt, handle, val, mode_flags)
    }
    fn lrt_chan_recv(rt, handle: Value, out_buf: u64, mode_flags: u64) -> Value {
        // SAFETY: `handle` came from `lrt_chan_new` and `out_buf` is a valid stack slot.
        unsafe { crate::conc::adaptive_chan_recv(rt, handle, out_buf, mode_flags) }
    }
    fn lrt_chan_close_tx(rt, handle: Value) {
        crate::conc::adaptive_chan_close_tx(rt, handle);
    }
    fn lrt_chan_close_rx(rt, handle: Value) {
        crate::conc::adaptive_chan_close_rx(rt, handle);
    }
    fn lrt_shared_cell_new(rt, init: Value) -> Value {
        Value(rt.gc.shared.create_cell(init))
    }
    fn lrt_shared_cell_load(_rt, handle: Value) -> Value {
        // SAFETY: `handle` came from `lrt_shared_cell_new`.
        unsafe { crate::gc::SharedHeap::load_cell(handle.0) }
    }
    fn lrt_shared_cell_store(_rt, handle: Value, val: Value) {
        // SAFETY: `handle` came from `lrt_shared_cell_new`.
        unsafe { crate::gc::SharedHeap::store_cell(handle.0, val) };
    }
    fn lrt_shared_cell_cas(_rt, handle: Value, expected: Value, next: Value) -> Value {
        // SAFETY: `handle` came from `lrt_shared_cell_new`.
        Value::boolean(unsafe { crate::gc::SharedHeap::cas_cell(handle.0, expected, next) })
    }
    fn lrt_conc_sim_enter(rt, seed: Value, start_ms: Value) -> Value {
        crate::conc::sim_enter(rt, seed, start_ms)
    }
    fn lrt_conc_sim_exit(rt, prev: Value) {
        crate::conc::sim_exit(rt, prev);
    }
    fn lrt_conc_host_enter(rt) -> Value {
        crate::conc::host_enter(rt)
    }
    fn lrt_conc_host_exit(rt, prev: Value) {
        crate::conc::host_exit(rt, prev);
    }
    fn lrt_conc_clock_ms(rt) -> Value {
        crate::conc::clock_ms(rt)
    }
    fn lrt_conc_clock_ns(rt) -> Value {
        crate::conc::clock_ns(rt)
    }
    fn lrt_conc_sleep_ms(rt, ms: Value) -> Value {
        crate::conc::conc_sleep_ms(rt, ms)
    }
    fn lrt_conc_yield(rt) -> Value {
        crate::conc::conc_yield(rt)
    }
    fn lrt_conc_scope_enter(rt) -> Value {
        crate::conc::scope_enter(rt)
    }
    fn lrt_conc_scope_exit(rt, scope_id: Value) {
        crate::conc::scope_exit(rt, scope_id);
    }
    fn lrt_conc_spawn(rt, scope_id: Value, task_clo: Value) -> Value {
        crate::conc::conc_spawn(rt, scope_id, task_clo)
    }
    fn lrt_conc_join(rt, task_id: Value) -> Value {
        crate::conc::conc_join(rt, task_id)
    }
    fn lrt_conc_race(rt, first_clo: Value, second_clo: Value, out_slot: u64) -> Value {
        // SAFETY: `out_slot` is a valid 8-byte stack slot.
        unsafe { crate::conc::conc_race(rt, first_clo, second_clo, out_slot) }
    }
    fn lrt_conc_race_any(rt, tasks: Value, out_slot: u64) -> Value {
        // SAFETY: `out_slot` is a valid 8-byte stack slot.
        unsafe { crate::conc::conc_race_any(rt, tasks, out_slot) }
    }
    fn lrt_conc_wait_fd(rt, fd: Value, events: Value) -> Value {
        crate::conc::conc_wait_fd(rt, fd, events)
    }
    fn lrt_conc_blocking(rt, work_clo: Value) -> Value {
        crate::conc::conc_blocking(rt, work_clo)
    }
    fn lrt_conc_notify_new(rt) -> Value {
        crate::conc::conc_notify_new(rt)
    }
    fn lrt_conc_notify_epoch(rt, handle: Value) -> Value {
        crate::conc::conc_notify_epoch(rt, handle)
    }
    fn lrt_conc_notify_notify_all(rt, handle: Value) {
        crate::conc::conc_notify_notify_all(rt, handle);
    }
    fn lrt_conc_notify_wait_since(rt, handle: Value, since: Value) -> Value {
        crate::conc::conc_notify_wait_since(rt, handle, since)
    }
    fn lrt_conc_notify_close(rt, handle: Value) {
        crate::conc::conc_notify_close(rt, handle);
    }
    fn lrt_aio_submit_read(_rt, fd: Value, buf: Value) -> Value {
        Value(lang_rt_core::aio::aio_submit_read(fd.0, buf.0))
    }
    fn lrt_aio_submit_write(_rt, fd: Value, buf: Value) -> Value {
        Value(lang_rt_core::aio::aio_submit_write(fd.0, buf.0))
    }
    fn lrt_aio_wait(rt, op_id: Value) -> Value {
        if crate::conc::is_in_host_fiber(rt) {
            while let Some(wait) = lang_rt_core::aio::aio_op_poll_info(op_id.0) {
                match wait {
                    lang_rt_core::aio::AioPollWait::UringFd(ring_fd) => {
                        // Shared Linux `io_uring` fd signals CQE readiness with `POLLIN` (1).
                        // Loop because a woken CQE may belong to a sibling fiber's op; each
                        // iteration re-drains CQEs via `aio_op_poll_info`.
                        if !crate::conc::yield_wait_fd(rt, ring_fd, 1) {
                            break;
                        }
                    }
                    lang_rt_core::aio::AioPollWait::TargetFd(fd, ev) => {
                        let _ = crate::conc::yield_wait_fd(rt, fd, ev);
                        break;
                    }
                }
            }
        }
        Value(lang_rt_core::aio::aio_wait(op_id.0))
    }
    fn lrt_aio_finish(_rt, op_id: Value, out_buf: u64) -> Value {
        // SAFETY: `out_buf` is a valid 8-byte stack slot.
        Value(unsafe { lang_rt_core::aio::aio_finish(op_id.0, out_buf) })
    }
    fn lrt_aio_cancel(_rt, op_id: Value) {
        lang_rt_core::aio::aio_cancel(op_id.0);
    }
}

#[unsafe(no_mangle)]
extern "C" fn lrt_handle_alloc(_rt: *mut c_void, ptr: *mut c_void, type_tag: u32) -> u64 {
    lang_rt_core::sys_handle_alloc(ptr, type_tag)
}

#[unsafe(no_mangle)]
extern "C" fn lrt_handle_get(_rt: *const c_void, packed: u64, expected_tag: u32) -> *mut c_void {
    lang_rt_core::sys_handle_get(packed, expected_tag)
}

#[unsafe(no_mangle)]
extern "C" fn lrt_handle_take(_rt: *mut c_void, packed: u64, expected_tag: u32) -> *mut c_void {
    lang_rt_core::sys_handle_take(packed, expected_tag)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_str_ptr(
    raw: *mut crate::Runtime,
    val: Value,
    out_len: *mut usize,
) -> *const u8 {
    // SAFETY: caller passes a live `Runtime` pointer and valid `out_len` pointer.
    let rt = unsafe { &*raw };
    if let Some(crate::ObjRef::Str(s)) = rt.gc.object(val) {
        let bytes = s.as_str().as_bytes();
        if !out_len.is_null() {
            // SAFETY: caller provided writable `out_len`.
            unsafe { *out_len = bytes.len() };
        }
        bytes.as_ptr()
    } else {
        if !out_len.is_null() {
            // SAFETY: caller provided writable `out_len`.
            unsafe { *out_len = 0 };
        }
        std::ptr::null()
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_str_new(
    raw: *mut crate::Runtime,
    ptr: *const u8,
    len: usize,
) -> Value {
    // SAFETY: caller passes a live `Runtime` pointer and readable `ptr` for `len` bytes when `len > 0`.
    let rt = unsafe { &mut *raw };
    let slice = if len == 0 {
        &[][..]
    } else if ptr.is_null() {
        return Value(0);
    } else {
        // SAFETY: `ptr` is valid for `len` bytes per C11 contract.
        unsafe { std::slice::from_raw_parts(ptr, len) }
    };
    match std::str::from_utf8(slice) {
        Ok(s) => rt
            .gc
            .alloc(crate::Object::Str(crate::RtStr::new(s.to_owned()))),
        Err(_) => Value(0),
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_bytes_ptr(
    raw: *mut crate::Runtime,
    val: Value,
    out_len: *mut usize,
) -> *const u8 {
    // SAFETY: caller passes a live `Runtime` pointer and valid `out_len` pointer.
    let rt = unsafe { &*raw };
    if let Some(crate::ObjRef::Bytes(b)) = rt.gc.object(val) {
        if !out_len.is_null() {
            // SAFETY: caller provided writable `out_len`.
            unsafe { *out_len = b.len() };
        }
        b.as_ptr()
    } else {
        if !out_len.is_null() {
            // SAFETY: caller provided writable `out_len`.
            unsafe { *out_len = 0 };
        }
        std::ptr::null()
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_bytes_new(
    raw: *mut crate::Runtime,
    ptr: *const u8,
    len: usize,
) -> Value {
    // SAFETY: caller passes a live `Runtime` pointer and readable `ptr` for `len` bytes when `len > 0`.
    let rt = unsafe { &mut *raw };
    let vec = if len == 0 {
        Vec::new()
    } else if ptr.is_null() {
        return Value(0);
    } else {
        // SAFETY: `ptr` is valid for `len` bytes per C11 contract.
        unsafe { std::slice::from_raw_parts(ptr, len) }.to_vec()
    };
    rt.gc
        .alloc(crate::Object::Bytes(std::borrow::Cow::Owned(vec)))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_tag_id(raw: *mut crate::Runtime, val: Value) -> u32 {
    if let Some(tid) = val.unit_tag_id() {
        return tid;
    }
    // SAFETY: caller passes a live `Runtime` pointer.
    let rt = unsafe { &*raw };
    match rt.gc.object(val) {
        Some(crate::ObjRef::Tag1 { tag, .. })
        | Some(crate::ObjRef::Tag2 { tag, .. })
        | Some(crate::ObjRef::TagN { tag, .. }) => tag,
        _ => u32::MAX,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_tag_payload(
    raw: *mut crate::Runtime,
    val: Value,
    idx: usize,
) -> Value {
    // SAFETY: caller passes a live `Runtime` pointer.
    let rt = unsafe { &*raw };
    match rt.gc.object(val) {
        Some(crate::ObjRef::Tag1 { payload, .. }) if idx == 0 => payload,
        Some(crate::ObjRef::Tag2 { a, .. }) if idx == 0 => a,
        Some(crate::ObjRef::Tag2 { b, .. }) if idx == 1 => b,
        Some(crate::ObjRef::TagN { values, .. }) => values.get(idx).copied().unwrap_or(Value::UNIT),
        _ => Value::UNIT,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn lrt_ffi_tag_make(
    raw: *mut crate::Runtime,
    tag_id: u32,
    payloads: *const Value,
    count: usize,
) -> Value {
    if count == 0 {
        return Value::from_unit_tag(tag_id);
    }
    // SAFETY: caller passes a live `Runtime` pointer.
    let rt = unsafe { &mut *raw };
    // SAFETY: caller guarantees `payloads` is readable for `count` `Value` elements.
    let slice = unsafe { std::slice::from_raw_parts(payloads, count) };
    match slice {
        [p0] => rt.gc.alloc(crate::Object::Tag1 {
            tag: tag_id,
            payload: *p0,
        }),
        [p0, p1] => rt.gc.alloc(crate::Object::Tag2 {
            tag: tag_id,
            a: *p0,
            b: *p1,
        }),
        many => rt.gc.alloc(crate::Object::TagN {
            tag: tag_id,
            values: many.to_vec(),
        }),
    }
}

#[cfg(test)]
mod par_tests {
    use std::sync::atomic::Ordering;

    use super::{
        lrt_par_join, lrt_shared_cell_cas, lrt_shared_cell_load, lrt_shared_cell_new,
        lrt_shared_cell_store,
    };
    use crate::{Object, Runtime, Value};

    unsafe extern "C" fn allocate(rt: *mut Runtime, _: u64) -> u64 {
        // SAFETY: the join calls the branch with its exclusive runtime.
        let rt = unsafe { &mut *rt };
        rt.gc.alloc(Object::Tuple(vec![Value::UNIT])).0
    }

    unsafe extern "C" fn collect(rt: *mut Runtime, _: u64) -> u64 {
        // SAFETY: the join calls the branch with its exclusive runtime.
        let rt = unsafe { &mut *rt };
        rt.gc.collect_minor(&[]);
        rt.gc.collect(Vec::new());
        Value::UNIT.0
    }

    #[test]
    fn shared_cell_handles_are_immediate_and_only_the_payload_is_traced() {
        let mut rt = Runtime::default();
        let first = rt.gc.alloc(Object::Tuple(vec![Value::TRUE]));
        // SAFETY: the runtime owns the new slot until the end of the test.
        let handle = unsafe { lrt_shared_cell_new(&raw mut rt, first) };
        assert!(handle.small_int().is_some());
        assert!(handle.as_ptr().is_none());
        // A watch endpoint or a capture can embed a handle in a GC object.
        let wrapped = rt.gc.alloc(Object::Tuple(vec![handle]));
        rt.gc.collect_minor(&[wrapped]);
        rt.gc.collect(vec![wrapped]);
        assert_eq!(rt.gc.live_objects(), 2);
        for _ in 0..64 {
            // SAFETY: the same live runtime owns the entire registry.
            unsafe { lrt_shared_cell_new(&raw mut rt, Value::UNIT) };
        }
        let second = rt.gc.alloc(Object::Tuple(vec![Value::FALSE]));
        // SAFETY: `handle` belongs to `rt` and stays stable as the registry grows.
        unsafe {
            assert_eq!(lrt_shared_cell_load(&raw mut rt, handle), first);
            assert_eq!(
                lrt_shared_cell_cas(&raw mut rt, handle, first, second),
                Value::TRUE
            );
            assert_eq!(
                lrt_shared_cell_cas(&raw mut rt, handle, first, first),
                Value::FALSE
            );
        }
        rt.gc.collect(Vec::new());
        assert_eq!(rt.gc.live_objects(), 1);
        // SAFETY: the original handle remains valid after both collections.
        unsafe {
            assert_eq!(lrt_shared_cell_load(&raw mut rt, handle), second);
            lrt_shared_cell_store(&raw mut rt, handle, Value::UNIT);
        }
        rt.gc.collect(Vec::new());
        assert_eq!(rt.gc.live_objects(), 0);
    }

    #[test]
    fn inline_fork_keeps_completed_leaves_until_the_last_branch_returns() {
        let mut rt = Runtime::default();
        // Occupy the scheduler slots without keeping a parent fork active.
        // This also exercises the path taken when spawning a thread fails.
        rt.gc
            .shared
            .active_par_workers
            .store(usize::MAX, Ordering::Release);
        let mut left = 0u64;
        let mut right = 0u64;
        // SAFETY: both functions have the zero-argument branch ABI and both
        // destinations remain live for the entire synchronous call.
        unsafe {
            lrt_par_join(
                &raw mut rt,
                (allocate as *const ()).expose_provenance() as u64,
                0,
                (&raw mut left).expose_provenance() as u64,
                (collect as *const ()).expose_provenance() as u64,
                0,
                (&raw mut right).expose_provenance() as u64,
                0,
            );
        }
        assert_eq!(right, Value::UNIT.0);
        assert_ne!(left, 0);
        assert_eq!(rt.gc.live_objects(), 1);
        assert_eq!(rt.gc.shared.active_workers.load(Ordering::Acquire), 0);
        rt.gc.collect(Vec::new());
        assert_eq!(rt.gc.live_objects(), 0);
    }
}
