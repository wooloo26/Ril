#include "ril_rt_ffi.h"
#include "test_common.h"

static void test_handle_lifecycle_and_generations(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    int x = 10;
    int y = 20;

    /* NULL pointer rejected. */
    RilFfiHandle null_h = ril_handle_alloc(&rt, NULL, 1u);
    ASSERT_EQ_U64(null_h.gen, 0u);
    ASSERT_TRUE(ril_handle_get(&rt, null_h, 0u) == NULL);

    RilFfiHandle h1 = ril_handle_alloc(&rt, &x, 7u);
    ASSERT_EQ_U64(h1.slot, 0u);
    ASSERT_EQ_U64(h1.gen, 1u);
    ASSERT_TRUE(ril_handle_get(&rt, h1, 7u) == &x);
    ASSERT_TRUE(ril_handle_get(&rt, h1, 0u) == &x);
    /* Wrong type tag rejected. */
    ASSERT_TRUE(ril_handle_get(&rt, h1, 99u) == NULL);
    ASSERT_TRUE(ril_handle_take(&rt, h1, 99u) == NULL);

    /* Take consumes slot. */
    ASSERT_TRUE(ril_handle_take(&rt, h1, 7u) == &x);
    ASSERT_TRUE(ril_handle_get(&rt, h1, 7u) == NULL);
    ASSERT_TRUE(ril_handle_take(&rt, h1, 7u) == NULL);

    /* Reallocation reuses slot with bumped generation; stale handle fails. */
    RilFfiHandle h2 = ril_handle_alloc(&rt, &y, 7u);
    ASSERT_EQ_U64(h2.slot, 0u);
    ASSERT_EQ_U64(h2.gen, 2u);
    ASSERT_TRUE(ril_handle_get(&rt, h1, 7u) == NULL);
    ASSERT_TRUE(ril_handle_get(&rt, h2, 7u) == &y);

    ril_core_rt_destroy(&rt);
}

static void test_handle_table_growth(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    int vals[40];
    RilFfiHandle handles[40];
    for (int i = 0; i < 40; i++) {
        vals[i] = i * 3;
        handles[i] = ril_handle_alloc(&rt, &vals[i], 1u);
        ASSERT_TRUE(handles[i].gen > 0u);
    }
    for (int i = 0; i < 40; i++) {
        int *p = (int *)ril_handle_get(&rt, handles[i], 1u);
        ASSERT_TRUE(p == &vals[i]);
        ASSERT_EQ_I64(*p, i * 3);
    }
    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_handle_lifecycle_and_generations);
    RUN_TEST(test_handle_table_growth);
    FINISH_TESTS("test_ffi");
}
