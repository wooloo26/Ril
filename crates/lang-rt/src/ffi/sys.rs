use num_traits::ToPrimitive as _;

use crate::Value;

crate::__define_runtime_functions! {
    fn lrt_time_now_ms(rt) -> Value {
        let ms = rt.now_ms();
        rt.gc.int_i64(ms)
    }
    fn lrt_time_now_ns(rt) -> Value { crate::sys::time_now_ns(rt) }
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
    fn lrt_test_index(rt) -> Value {
        let idx = std::env::var("__TEST_INDEX")
            .ok()
            .and_then(|s| s.parse::<i64>().ok())
            .unwrap_or(0);
        rt.gc.int_i64(idx)
    }
    fn lrt_ffi_same_handle(_rt, a: Value, b: Value) -> Value { Value::boolean(a == b) }
    fn lrt_sys_buf_alloc(_rt, count: Value, init: Value) -> Value {
        Value(lang_rt_nogc::sys_buf_alloc(count.0, init.0))
    }
    fn lrt_sys_buf_free(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_buf_free(handle.0))
    }
    fn lrt_sys_buf_len(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_buf_len(handle.0))
    }
    fn lrt_sys_buf_get(_rt, handle: Value, idx: Value) -> Value {
        Value(lang_rt_nogc::sys_buf_get(handle.0, idx.0))
    }
    fn lrt_sys_buf_set(_rt, handle: Value, idx: Value, val: Value) -> Value {
        Value(lang_rt_nogc::sys_buf_set(handle.0, idx.0, val.0))
    }
    fn lrt_sys_arena_new(_rt, cap: Value) -> Value {
        Value(lang_rt_nogc::sys_arena_new(cap.0))
    }
    fn lrt_sys_arena_reset(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_arena_reset(handle.0))
    }
    fn lrt_sys_arena_used(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_arena_used(handle.0))
    }
    fn lrt_sys_arena_cap(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_arena_cap(handle.0))
    }
    fn lrt_sys_arena_free(_rt, handle: Value) -> Value {
        Value(lang_rt_nogc::sys_arena_free(handle.0))
    }
    fn lrt_sys_write_buf(_rt, fd: Value, handle: Value, off: Value, count: Value) -> Value {
        Value(lang_rt_nogc::sys_write_buf(fd.0, handle.0, off.0, count.0))
    }
    fn lrt_sys_read_buf(_rt, fd: Value, handle: Value, off: Value, count: Value) -> Value {
        Value(lang_rt_nogc::sys_read_buf(fd.0, handle.0, off.0, count.0))
    }
    fn lrt_sys_write_byte(_rt, fd: Value, byte: Value) -> Value {
        Value(lang_rt_nogc::sys_write_byte(fd.0, byte.0))
    }
    fn lrt_sys_clz_u32(_rt, val: Value) -> Value {
        Value(lang_rt_nogc::sys_clz_u32(val.0))
    }
    fn lrt_sys_ctz_u32(_rt, val: Value) -> Value {
        Value(lang_rt_nogc::sys_ctz_u32(val.0))
    }
    fn lrt_sys_popcount_u32(_rt, val: Value) -> Value {
        Value(lang_rt_nogc::sys_popcount_u32(val.0))
    }
    fn lrt_sys_exit(_rt, code: Value) -> Value {
        Value(lang_rt_nogc::sys_exit(code.0))
    }
}
