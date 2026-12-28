use crate::{CoreRuntime, aio, sync};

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
pub unsafe extern "C" fn lrt_slice_view_from_bytes(
    _rt: *mut CoreRuntime,
    bytes_val: u64,
    dst_buf: u64,
) -> u64 {
    unsafe { sync::slice_view_from_bytes(bytes_val, dst_buf) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_slice_view_from_sys_buf(
    _rt: *mut CoreRuntime,
    handle: u64,
    dst_buf: u64,
) -> u64 {
    unsafe { sync::slice_view_from_sys_buf(handle, dst_buf) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_sync_fence(_rt: *mut CoreRuntime) -> u64 {
    sync::sync_fence()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_init_stack_8(
    _rt: *mut CoreRuntime,
    slot_buf: u64,
    raw_init: u64,
) -> u64 {
    unsafe { sync::atomic_init_stack_8(slot_buf, raw_init) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_init_stack_32(
    _rt: *mut CoreRuntime,
    slot_buf: u64,
    raw_init: u64,
) -> u64 {
    unsafe { sync::atomic_init_stack_32(slot_buf, raw_init) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_init_stack_64(
    _rt: *mut CoreRuntime,
    slot_buf: u64,
    raw_init: u64,
) -> u64 {
    unsafe { sync::atomic_init_stack_64(slot_buf, raw_init) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_alloc_8(_rt: *mut CoreRuntime, raw_init: u64) -> u64 {
    sync::atomic_alloc_8(raw_init)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_alloc_32(_rt: *mut CoreRuntime, raw_init: u64) -> u64 {
    sync::atomic_alloc_32(raw_init)
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_alloc_64(_rt: *mut CoreRuntime, raw_init: u64) -> u64 {
    sync::atomic_alloc_64(raw_init)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_free(_rt: *mut CoreRuntime, handle: u64) {
    unsafe { sync::atomic_free(handle) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_load_8(_rt: *mut CoreRuntime, handle: u64, ord: u64) -> u64 {
    unsafe { sync::atomic_load_8(handle, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_load_32(_rt: *mut CoreRuntime, handle: u64, ord: u64) -> u64 {
    unsafe { sync::atomic_load_32(handle, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_load_64(_rt: *mut CoreRuntime, handle: u64, ord: u64) -> u64 {
    unsafe { sync::atomic_load_64(handle, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_store_8(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) {
    unsafe { sync::atomic_store_8(handle, val, ord) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_store_32(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) {
    unsafe { sync::atomic_store_32(handle, val, ord) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_store_64(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) {
    unsafe { sync::atomic_store_64(handle, val, ord) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_swap_8(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_swap_8(handle, val, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_swap_32(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_swap_32(handle, val, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_swap_64(
    _rt: *mut CoreRuntime,
    handle: u64,
    val: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_swap_64(handle, val, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_add_8(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_add_8(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_add_32(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_add_32(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_add_64(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_add_64(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_sub_8(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_sub_8(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_sub_32(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_sub_32(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_fetch_sub_64(
    _rt: *mut CoreRuntime,
    handle: u64,
    delta: u64,
    ord: u64,
) -> u64 {
    unsafe { sync::atomic_fetch_sub_64(handle, delta, ord) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_cas_8(
    _rt: *mut CoreRuntime,
    handle: u64,
    expected: u64,
    desired: u64,
    packed_orders: u64,
    out_prev: u64,
) -> u64 {
    unsafe { sync::atomic_cas_8(handle, expected, desired, packed_orders, out_prev) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_cas_32(
    _rt: *mut CoreRuntime,
    handle: u64,
    expected: u64,
    desired: u64,
    packed_orders: u64,
    out_prev: u64,
) -> u64 {
    unsafe { sync::atomic_cas_32(handle, expected, desired, packed_orders, out_prev) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_atomic_cas_64(
    _rt: *mut CoreRuntime,
    handle: u64,
    expected: u64,
    desired: u64,
    packed_orders: u64,
    out_prev: u64,
) -> u64 {
    unsafe { sync::atomic_cas_64(handle, expected, desired, packed_orders, out_prev) }
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_atomic_fence(_rt: *mut CoreRuntime, ord: u64) {
    sync::atomic_fence(ord);
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_irq_enter(_rt: *mut CoreRuntime) -> u64 {
    unsafe { sync::static_irq_enter() }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_irq_exit(_rt: *mut CoreRuntime, state: u64) {
    unsafe { sync::static_irq_exit(state) };
}

#[unsafe(no_mangle)]
pub extern "C" fn lrt_static_critical_addr(_rt: *mut CoreRuntime, cell: u64) -> u64 {
    sync::static_critical_addr(cell)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_critical_get(
    _rt: *mut CoreRuntime,
    cell: u64,
    out_buf: u64,
) -> u64 {
    unsafe { sync::static_critical_get(cell, out_buf) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_critical_set(
    _rt: *mut CoreRuntime,
    cell: u64,
    val: u64,
    is_record: u64,
) {
    unsafe { sync::static_critical_set(cell, val, is_record) };
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_ring_push(
    _rt: *mut CoreRuntime,
    ring_h: u64,
    byte_v: u64,
) -> u64 {
    unsafe { sync::static_ring_push(ring_h, byte_v) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_ring_pop(_rt: *mut CoreRuntime, ring_h: u64) -> u64 {
    unsafe { sync::static_ring_pop(ring_h) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_static_ring_len(_rt: *mut CoreRuntime, ring_h: u64) -> u64 {
    unsafe { sync::static_ring_len(ring_h) }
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
pub unsafe extern "C" fn lrt_aio_submit_read(_rt: *mut CoreRuntime, fd: u64, buf: u64) -> u64 {
    aio::aio_submit_read(fd, buf)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_aio_submit_write(_rt: *mut CoreRuntime, fd: u64, buf: u64) -> u64 {
    aio::aio_submit_write(fd, buf)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_aio_wait(_rt: *mut CoreRuntime, op_id: u64) -> u64 {
    aio::aio_wait(op_id)
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_aio_finish(_rt: *mut CoreRuntime, op_id: u64, out_buf: u64) -> u64 {
    unsafe { aio::aio_finish(op_id, out_buf) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lrt_aio_cancel(_rt: *mut CoreRuntime, op_id: u64) {
    aio::aio_cancel(op_id);
}
