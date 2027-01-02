#include "ril_rt_aio.h"
#include "ril_rt_static_irq.h"
#include "test_common.h"

static void test_aio_pipe_roundtrip_and_cancel(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

#if !defined(_WIN32)
    int fds[2] = {-1, -1};
    ASSERT_TRUE(pipe(fds) == 0);

    uint64_t wbuf = ril_sys_buf_alloc(&rt, ril_tag_int(3), ril_tag_int(65), ril_tag_int(1), ril_tag_int(0));
    uint64_t wop = ril_aio_submit_write(&rt, ril_tag_int(fds[1]), wbuf);
    uint64_t returned_wbuf = 0u;
    int64_t nw = ril_untag_int(ril_aio_finish(&rt, wop, (uint64_t)(uintptr_t)&returned_wbuf));
    ASSERT_EQ_I64(nw, 3);
    ASSERT_EQ_U64(returned_wbuf, wbuf);
    (void)ril_sys_buf_free(&rt, returned_wbuf);

    uint64_t rbuf = ril_sys_buf_alloc(&rt, ril_tag_int(3), ril_tag_int(0), ril_tag_int(1), ril_tag_int(0));
    uint64_t rop = ril_aio_submit_read(&rt, ril_tag_int(fds[0]), rbuf);
    uint64_t returned_rbuf = 0u;
    int64_t nr = ril_untag_int(ril_aio_finish(&rt, rop, (uint64_t)(uintptr_t)&returned_rbuf));
    ASSERT_EQ_I64(nr, 3);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, returned_rbuf, ril_tag_int(0))), 65);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, returned_rbuf, ril_tag_int(2))), 65);
    (void)ril_sys_buf_free(&rt, returned_rbuf);

    /* Cancel frees the attached buffer cleanly (checked by LSan). */
    uint64_t cbuf = ril_sys_buf_alloc(&rt, ril_tag_int(4), ril_tag_int(1), ril_tag_int(1), ril_tag_int(0));
    uint64_t cop = ril_aio_submit_read(&rt, ril_tag_int(fds[0]), cbuf);
    (void)ril_aio_cancel(&rt, cop);

    (void)close(fds[0]);
    (void)close(fds[1]);
#endif

    ril_core_rt_destroy(&rt);
}

static void test_aio_full_table_preserves_buffer(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);
    uint64_t pending[RIL_AIO_CAPACITY];
    const uint64_t one = ril_tag_int(1);
    const uint64_t zero = ril_tag_int(0);
    const uint64_t fd = ril_tag_int(-1);
    for (size_t i = 0; i < RIL_AIO_CAPACITY; i++) {
        uint64_t buf = ril_sys_buf_alloc(&rt, one, zero, one, zero);
        ASSERT_TRUE(buf != zero);
        pending[i] = ril_aio_submit_read(&rt, fd, buf);
        ASSERT_TRUE(pending[i] != zero);
    }
    uint64_t retry = ril_sys_buf_alloc(&rt, one, ril_tag_int(42), one, zero);
    ASSERT_TRUE(retry != zero);
    ASSERT_EQ_U64(ril_aio_submit_write(&rt, fd, retry), zero);
    ASSERT_EQ_U64(ril_sys_buf_get(&rt, retry, zero), ril_tag_int(42));
    for (size_t i = 0; i < RIL_AIO_CAPACITY; i++) {
        (void)ril_aio_cancel(&rt, pending[i]);
    }
    uint64_t op = ril_aio_submit_write(&rt, fd, retry);
    ASSERT_TRUE(op != zero);
    (void)ril_aio_cancel(&rt, op);
    ril_core_rt_destroy(&rt);
}

static void test_static_critical_and_irq_ring(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    _Alignas(8) uint64_t cell = ril_tag_int(1);
    uint64_t cell_h = ril_encode_ptr(&cell);
    ASSERT_EQ_I64(ril_untag_int(ril_static_critical_get(&rt, cell_h, 0u)), 1);
    ril_static_critical_set(&rt, cell_h, ril_tag_int(88), 0u);
    ASSERT_EQ_I64(ril_untag_int(ril_static_critical_get(&rt, cell_h, 0u)), 88);

    uint8_t storage[3] = {0u, 0u, 0u};
    _Alignas(8) RilIrqRing ring;
    ring.data = storage;
    ring.cap = 3u;
    ring.head = 0u;
    ring.tail = 0u;
    ring.len = 0u;
    uint64_t rh = ril_encode_ptr(&ring);

    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), -1);
    ASSERT_EQ_U64(ril_static_ring_push(&rt, rh, ril_tag_int(10)), RIL_TAG_TRUE);
    ASSERT_EQ_U64(ril_static_ring_push(&rt, rh, ril_tag_int(20)), RIL_TAG_TRUE);
    ASSERT_EQ_U64(ril_static_ring_push(&rt, rh, ril_tag_int(30)), RIL_TAG_TRUE);
    ASSERT_EQ_U64(ril_static_ring_push(&rt, rh, ril_tag_int(40)), RIL_TAG_FALSE);
    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_len(&rt, rh)), 3);

    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), 10);
    ASSERT_EQ_U64(ril_static_ring_push(&rt, rh, ril_tag_int(40)), RIL_TAG_TRUE);
    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), 20);
    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), 30);
    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), 40);
    ASSERT_EQ_I64(ril_untag_int(ril_static_ring_pop(&rt, rh)), -1);

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_aio_pipe_roundtrip_and_cancel);
    RUN_TEST(test_aio_full_table_preserves_buffer);
    RUN_TEST(test_static_critical_and_irq_ring);
    FINISH_TESTS("test_aio_static_irq");
}
