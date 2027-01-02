#include "ril_rt_math_fmt.h"
#include "test_common.h"

static void test_f64_math_ops(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    ASSERT_TRUE(ril_f64_sqrt(9.0) == 3.0);
    ASSERT_TRUE(ril_f64_floor(-2.3) == -3.0);
    ASSERT_TRUE(ril_f64_ceil(2.3) == 3.0);
    ASSERT_TRUE(ril_f64_trunc(-2.9) == -2.0);
    ASSERT_TRUE(ril_f64_rem_raw(&rt, 7.5, 2.0) == 1.5);
    ASSERT_TRUE(ril_math_round_raw(&rt, 2.5) == 3.0);
    ASSERT_TRUE(ril_math_round_raw(&rt, -2.5) == -3.0);
    ASSERT_TRUE(ril_math_round_raw(&rt, 0.0) == 0.0);
    ASSERT_TRUE(ril_math_pow_raw(&rt, 2.0, 10.0) == 1024.0);

    ril_core_rt_destroy(&rt);
}

static void test_f32_math_ops(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    ASSERT_TRUE(ril_f32_sqrt(16.0f) == 4.0f);
    ASSERT_TRUE(ril_f32_floor(-1.2f) == -2.0f);
    ASSERT_TRUE(ril_f32_ceil(1.2f) == 2.0f);
    ASSERT_TRUE(ril_f32_trunc(-1.9f) == -1.0f);
    ASSERT_TRUE(ril_f32_rem_raw(&rt, 7.5f, 2.0f) == 1.5f);
    ASSERT_TRUE(ril_math_round_f32_raw(&rt, 2.5f) == 3.0f);
    ASSERT_TRUE(ril_untag_f32(ril_to_f32(&rt, ril_tag_int(-7))) == -7.0f);

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_f64_math_ops);
    RUN_TEST(test_f32_math_ops);
    FINISH_TESTS("test_math_fmt");
}
