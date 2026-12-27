#include "ril_rt_os_host.h"
#include "ril_rt_sys_buf.h"
#include "ril_rt_time.h"
#include "test_common.h"

static void test_monotonic_time_and_sleep(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    int64_t t0 = ril_untag_int(ril_time_now_ns(&rt));
    (void)ril_time_sleep_ms(&rt, ril_tag_int(2));
    int64_t t1 = ril_untag_int(ril_time_now_ns(&rt));
    int64_t ms = ril_untag_int(ril_time_now_ms(&rt));
    ASSERT_TRUE(t1 >= t0);
    ASSERT_TRUE(ms >= 0);

    ril_core_rt_destroy(&rt);
}

static void test_pipe_fd_read_write_poll_and_random(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

#if !defined(_WIN32)
    ASSERT_EQ_I64(ril_sys_norm_errno(ENOENT), -1);
    ASSERT_EQ_I64(ril_sys_norm_errno(EACCES), -2);
    ASSERT_EQ_I64(ril_sys_norm_errno(EEXIST), -3);

    int fds[2] = {-1, -1};
    ASSERT_TRUE(pipe(fds) == 0);

    uint64_t wbuf = ril_sys_buf_alloc(&rt, ril_tag_int(4), ril_tag_int(0), ril_tag_int(1), ril_tag_int(0));
    (void)ril_sys_buf_set(&rt, wbuf, ril_tag_int(0), ril_tag_int('R'));
    (void)ril_sys_buf_set(&rt, wbuf, ril_tag_int(1), ril_tag_int('i'));
    (void)ril_sys_buf_set(&rt, wbuf, ril_tag_int(2), ril_tag_int('l'));
    (void)ril_sys_buf_set(&rt, wbuf, ril_tag_int(3), ril_tag_int('!'));

    int64_t nw = ril_untag_int(
        ril_sys_write_buf(&rt, ril_tag_int(fds[1]), wbuf, ril_tag_int(0), ril_tag_int(4))
    );
    ASSERT_EQ_I64(nw, 4);

    int64_t ready = ril_untag_int(
        ril_sys_fd_poll(&rt, ril_tag_int(fds[0]), ril_tag_int(1), ril_tag_int(50))
    );
    ASSERT_TRUE((ready & 1) != 0);

    uint64_t rbuf = ril_sys_buf_alloc(&rt, ril_tag_int(4), ril_tag_int(0), ril_tag_int(1), ril_tag_int(0));
    int64_t nr = ril_untag_int(
        ril_sys_read_buf(&rt, ril_tag_int(fds[0]), rbuf, ril_tag_int(0), ril_tag_int(4))
    );
    ASSERT_EQ_I64(nr, 4);
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, wbuf, rbuf, 0u), RIL_TAG_TRUE);

    ASSERT_EQ_I64(ril_untag_int(ril_sys_fd_close(&rt, ril_tag_int(fds[0]))), 0);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_fd_close(&rt, ril_tag_int(fds[1]))), 0);

    /* CSPRNG fills a 32-byte Sys::Buffer with non-all-zero entropy. */
    uint64_t rnd = ril_sys_buf_alloc(&rt, ril_tag_int(32), ril_tag_int(0), ril_tag_int(1), ril_tag_int(0));
    ASSERT_EQ_I64(ril_untag_int(ril_sys_random_fill(&rt, rnd)), 0);
    int64_t nonzero = 0;
    for (int64_t i = 0; i < 32; i++) {
        if (ril_untag_int(ril_sys_buf_get(&rt, rnd, ril_tag_int(i))) != 0) {
            nonzero++;
        }
    }
    ASSERT_TRUE(nonzero > 0);

    (void)ril_sys_buf_free(&rt, wbuf);
    (void)ril_sys_buf_free(&rt, rbuf);
    (void)ril_sys_buf_free(&rt, rnd);
#endif

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_monotonic_time_and_sleep);
    RUN_TEST(test_pipe_fd_read_write_poll_and_random);
    FINISH_TESTS("test_os_host_time");
}
