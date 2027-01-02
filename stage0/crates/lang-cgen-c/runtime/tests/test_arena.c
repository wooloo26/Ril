#include "ril_rt_arena.h"
#include "ril_rt_sys_buf.h"
#include "test_common.h"

static void test_scoped_arena_growth_and_rewind(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    uint64_t tok = ril_arena_scoped_enter(&rt, ril_tag_int(128));
    ASSERT_TRUE(tok != 0u);
    ASSERT_TRUE(rt.active_arena != NULL);

    /* Allocate enough records to force chunk growth. */
    for (int i = 0; i < 32; i++) {
        uint64_t rec = ril_arena_record_new(&rt, 0u, 4u);
        ASSERT_TRUE(rec != 0u);
        ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_NONE);
    }

    uint64_t ret = ril_arena_scope_exit(&rt, tok, ril_tag_int(123));
    ASSERT_EQ_I64(ril_untag_int(ret), 123);
    ASSERT_TRUE(rt.active_arena == NULL);

    ril_core_rt_destroy(&rt);
}

static void test_fixed_arena_exhaustion_oom(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    uint64_t buf = ril_sys_buf_alloc(&rt, ril_tag_int(96), ril_tag_int(0), ril_tag_int(1), ril_tag_int(0));
    _Alignas(8) RilArenaFixedState st;
    uint64_t tok = ril_arena_fixed_enter(&rt, (uint64_t)(uintptr_t)&st, buf);
    ASSERT_TRUE(tok != 0u);

    uint64_t first = ril_arena_record_new(&rt, 0u, 2u);
    ASSERT_TRUE(first != 0u);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_NONE);

    /* Oversized allocation triggers OOM in fixed arena. */
    (void)ril_arena_record_new(&rt, 0u, 64u);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_OOM);
    ASSERT_EQ_U64(ril_arena_take_oom(&rt), RIL_TAG_TRUE);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_NONE);

    (void)ril_arena_scope_abort(&rt, tok);
    ASSERT_TRUE(rt.active_arena == NULL);
    (void)ril_sys_buf_free(&rt, buf);
    ril_core_rt_destroy(&rt);
}

static void test_nested_arena_and_in_region(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    uint64_t outer_a = ril_sys_arena_new(&rt, ril_tag_int(256));
    uint64_t inner_a = ril_sys_arena_new(&rt, ril_tag_int(256));
    uint64_t t_outer = ril_arena_scope_enter(&rt, outer_a);
    uint64_t outer_tok = ril_arena_current(&rt);

    uint64_t t_inner = ril_arena_scope_enter(&rt, inner_a);
    uint64_t saved = ril_arena_in_region_enter(&rt, outer_tok);
    uint64_t box = ril_arena_box_f64(&rt, 8.5);
    ASSERT_TRUE(ril_unbox_f64(box) == 8.5);
    ASSERT_TRUE(ril_is_owned_by_arena(box, (const RilArenaHeader *)ril_decode_ptr(outer_a)));
    (void)ril_arena_in_region_exit(&rt, saved);

    /* Evacuate inner return value into outer arena on scope exit. */
    uint64_t inner_val = ril_arena_box_f64(&rt, -4.25);
    uint64_t moved = ril_arena_scope_exit(&rt, t_inner, inner_val);
    ASSERT_TRUE(ril_unbox_f64(moved) == -4.25);
    ASSERT_TRUE(ril_is_owned_by_arena(moved, (const RilArenaHeader *)ril_decode_ptr(outer_a)));

    (void)ril_arena_scope_abort(&rt, t_outer);
    (void)ril_sys_arena_free(&rt, inner_a);
    (void)ril_sys_arena_free(&rt, outer_a);
    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_scoped_arena_growth_and_rewind);
    RUN_TEST(test_fixed_arena_exhaustion_oom);
    RUN_TEST(test_nested_arena_and_in_region);
    FINISH_TESTS("test_arena");
}
