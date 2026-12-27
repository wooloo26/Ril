#include "ril_rt_atomics.h"
#include "ril_rt_par_sync.h"
#include "test_common.h"

static uint64_t par_zero_to_u64(RilParZeroFn fn) {
    union {
        RilParZeroFn f;
        uintptr_t u;
    } cvt;
    cvt.u = 0u;
    cvt.f = fn;
    return (uint64_t)cvt.u;
}

static uint64_t par_left_branch(RilCoreRuntime *rt, uint64_t env) {
    (void)rt;
    return ril_tag_int(ril_untag_int(env) + 10);
}

static uint64_t par_right_branch(RilCoreRuntime *rt, uint64_t env) {
    (void)rt;
    return ril_tag_int(ril_untag_int(env) * 3);
}

static void test_atomics_8_32_64(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    _Alignas(8) uint64_t s8 = 0u;
    uint64_t h8 = ril_atomic_init_stack_8(&rt, (uint64_t)(uintptr_t)&s8, 5u);
    ASSERT_EQ_U64(ril_atomic_load_8(&rt, h8, 4u), 5u);
    ASSERT_EQ_U64(ril_atomic_fetch_add_8(&rt, h8, 7u, 4u), 5u);
    ASSERT_EQ_U64(ril_atomic_load_8(&rt, h8, 4u), 12u);
    uint64_t prev8 = 0u;
    ASSERT_EQ_U64(ril_atomic_cas_8(&rt, h8, 12u, 40u, 0x0404u, (uint64_t)(uintptr_t)&prev8), RIL_TAG_TRUE);
    ASSERT_EQ_U64(prev8, 12u);
    ASSERT_EQ_U64(ril_atomic_cas_8(&rt, h8, 12u, 99u, 0x0404u, (uint64_t)(uintptr_t)&prev8), RIL_TAG_FALSE);
    ASSERT_EQ_U64(prev8, 40u);

    _Alignas(8) uint64_t s32 = 0u;
    uint64_t h32 = ril_atomic_init_stack_32(&rt, (uint64_t)(uintptr_t)&s32, 100u);
    ASSERT_EQ_U64(ril_atomic_swap_32(&rt, h32, 250u, 4u), 100u);
    ASSERT_EQ_U64(ril_atomic_fetch_sub_32(&rt, h32, 50u, 4u), 250u);
    ASSERT_EQ_U64(ril_atomic_load_32(&rt, h32, 4u), 200u);

    _Alignas(8) uint64_t s64 = 0u;
    uint64_t h64 = ril_atomic_init_stack_64(&rt, (uint64_t)(uintptr_t)&s64, UINT64_C(0x100000000));
    ril_atomic_store_64(&rt, h64, UINT64_C(0x200000005), 4u);
    ASSERT_EQ_U64(ril_atomic_load_64(&rt, h64, 4u), UINT64_C(0x200000005));
    ril_atomic_fence(&rt, 4u);
    (void)ril_sync_fence(&rt);

    ril_core_rt_destroy(&rt);
}

static void test_par_join_mutex_and_channel(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    ASSERT_TRUE(ril_untag_int(ril_par_available(&rt)) >= 1);

    _Alignas(8) uint64_t l_out = 0u;
    _Alignas(8) uint64_t r_out = 0u;
    (void)ril_par_join(
        &rt,
        par_zero_to_u64(par_left_branch),
        ril_tag_int(7),
        (uint64_t)(uintptr_t)&l_out,
        par_zero_to_u64(par_right_branch),
        ril_tag_int(9),
        (uint64_t)(uintptr_t)&r_out,
        0u
    );
    ASSERT_EQ_I64(ril_untag_int(l_out), 17);
    ASSERT_EQ_I64(ril_untag_int(r_out), 27);

    /* Mutex lock / try_lock / set / unlock / free */
    uint64_t mu = ril_mutex_new(&rt, ril_tag_int(10), 0u);
    ASSERT_TRUE(ril_untag_int(mu) > 0);
    ASSERT_EQ_I64(ril_untag_int(ril_mutex_lock(&rt, mu)), 10);
    ril_mutex_unlock(&rt, mu);
    ril_mutex_set(&rt, mu, ril_tag_int(55));
    uint64_t mval = 0u;
    ASSERT_EQ_U64(ril_mutex_try_lock(&rt, mu, (uint64_t)(uintptr_t)&mval), RIL_TAG_TRUE);
    ASSERT_EQ_I64(ril_untag_int(mval), 55);
    ril_mutex_unlock(&rt, mu);
    ril_mutex_free(&rt, mu);

    /* Bounded Channel send / try_send / recv / close */
    uint64_t ch = ril_chan_new(&rt, ril_tag_int(2), 0u);
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch, ril_tag_int(11), 1u)), 0);
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch, ril_tag_int(22), 1u)), 0);
    /* Full channel try_send returns 1 (WouldBlock). */
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch, ril_tag_int(33), 1u)), 1);

    uint64_t out_v = 0u;
    ASSERT_EQ_I64(ril_untag_int(ril_chan_recv(&rt, ch, (uint64_t)(uintptr_t)&out_v, 1u)), 0);
    ASSERT_EQ_I64(ril_untag_int(out_v), 11);
    ASSERT_EQ_I64(ril_untag_int(ril_chan_recv(&rt, ch, (uint64_t)(uintptr_t)&out_v, 1u)), 0);
    ASSERT_EQ_I64(ril_untag_int(out_v), 22);
    /* Empty channel try_recv returns 1 (WouldBlock). */
    ASSERT_EQ_I64(ril_untag_int(ril_chan_recv(&rt, ch, (uint64_t)(uintptr_t)&out_v, 1u)), 1);

    ril_chan_close_tx(&rt, ch);
    ril_chan_close_rx(&rt, ch);

    /* Stale tx handle after close_rx returns Closed (2) cleanly with zero UAF/leak,
     * and closing rx without close_tx reclaims RilChanRing immediately. */
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch, ril_tag_int(44), 1u)), 2);
    ASSERT_EQ_I64(ril_untag_int(ril_chan_recv(&rt, ch, (uint64_t)(uintptr_t)&out_v, 1u)), 2);
    ril_chan_close_tx(&rt, ch);

    uint64_t ch2 = ril_chan_new(&rt, ril_tag_int(1), 0u);
    ASSERT_TRUE(ril_untag_int(ch2) > 0);
    ASSERT_TRUE(ch2 != ch);
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch2, ril_tag_int(99), 1u)), 0);
    ril_chan_close_rx(&rt, ch2);
    /* Second send on stale ch2 must see Closed (2) even though close_tx was never called. */
    ASSERT_EQ_I64(ril_untag_int(ril_chan_send(&rt, ch2, ril_tag_int(100), 1u)), 2);

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_atomics_8_32_64);
    RUN_TEST(test_par_join_mutex_and_channel);
    FINISH_TESTS("test_atomics_par_sync");
}
