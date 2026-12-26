use crate::{CoreRuntime, ring, sync};

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_array_split_view(
    _rt: *mut CoreRuntime,
    arr: u64,
    offset: u64,
    len: u64,
    dst_buf: u64,
) -> u64 {
    unsafe { sync::array_split_view(arr, offset, len, dst_buf) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_array_split_commit(_rt: *mut CoreRuntime, arr: u64, view: u64, offset: u64) {
    sync::array_split_commit(arr, view, offset);
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sync_fence(_rt: *mut CoreRuntime) -> u64 {
    sync::sync_fence()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_init_stack(
    _rt: *mut CoreRuntime,
    slot_buf: u64,
    raw_init: u64,
) -> u64 {
    unsafe { sync::atomic_init_stack(slot_buf, raw_init) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_alloc(_rt: *mut CoreRuntime, raw_init: u64) -> u64 {
    sync::atomic_alloc(raw_init)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_free(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::atomic_free(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_load(_rt: *mut CoreRuntime, handle: u64, ord: u64) -> u64 {
    unsafe { sync::atomic_load(handle, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_store(_rt: *mut CoreRuntime, handle: u64, val: u64, ord: u64) {
    unsafe { sync::atomic_store(handle, val, ord) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_swap(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_swap(handle, val, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_add(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_add(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_sub(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_sub(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_cas(
    _rt: *mut CoreRuntime,
    handle: u64,
    expected: u64,
    desired: u64,
    packed_orders: u64,
    out_prev: u64,
) -> u64 {
    unsafe { sync::atomic_cas(handle, expected, desired, packed_orders, out_prev) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_fence(_rt: *mut CoreRuntime, ord: u64) {
    sync::atomic_fence(ord);
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_par_available(_rt: *mut CoreRuntime) -> u64 {
    sync::par_available()
}

#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub unsafe extern "C" fn lrt_par_join(
    rt: *mut CoreRuntime,
    left_fn: u64,
    left_env: u64,
    left_buf: u64,
    right_fn: u64,
    right_env: u64,
    right_buf: u64,
    flags: u64,
) -> u64 {
    unsafe {
        sync::par_join_nogc(
            rt, left_fn, left_env, left_buf, right_fn, right_env, right_buf, flags,
        )
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_new(
    _rt: *mut CoreRuntime,
    init_val: u64,
    payload_bytes: u64,
) -> u64 {
    unsafe { sync::mutex_new(init_val, payload_bytes) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_lock(_rt: *mut CoreRuntime, handle: u64) -> u64 {
    unsafe { sync::mutex_lock(handle) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_try_lock(
    _rt: *mut CoreRuntime,
    handle: u64,
    out_val: u64,
) -> u64 {
    unsafe { sync::mutex_try_lock(handle, out_val) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_unlock(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::mutex_unlock(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_set(_rt: *mut CoreRuntime, handle: u64, val: u64) {
    unsafe { sync::mutex_set(handle, val) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_mutex_free(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::mutex_free(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_chan_new(_rt: *mut CoreRuntime, cap_val: u64, elem_bytes: u64) -> u64 {
    unsafe { sync::chan_new(cap_val, elem_bytes) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_chan_send(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    mode_flags: u64,
) -> u64 {
    unsafe { sync::chan_send(handle, val, mode_flags) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_chan_recv(
    _rt: *mut CoreRuntime,
    handle: u64,
    out_buf: u64,
    mode_flags: u64,
) -> u64 {
    unsafe { sync::chan_recv_raw(handle, out_buf, mode_flags).0 }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_chan_close_tx(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::chan_close_tx(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_chan_close_rx(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::chan_close_rx(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_ring_submit_read(_rt: *mut CoreRuntime, fd: u64, buf: u64) -> u64 {
    ring::ring_submit_read(fd, buf)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_ring_submit_write(_rt: *mut CoreRuntime, fd: u64, buf: u64) -> u64 {
    ring::ring_submit_write(fd, buf)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_ring_wait(_rt: *mut CoreRuntime, op_id: u64) -> u64 {
    ring::ring_wait(op_id)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_ring_finish(_rt: *mut CoreRuntime, op_id: u64, out_buf: u64) -> u64 {
    unsafe { ring::ring_finish(op_id, out_buf) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_ring_cancel(_rt: *mut CoreRuntime, op_id: u64) {
    ring::ring_cancel(op_id);
}
