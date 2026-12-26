#include "ril_rt_collections.h"
#include "test_common.h"

static void test_packed_arrays_all_widths(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);
    uint64_t tok = ril_arena_scoped_enter(&rt, ril_tag_int(4096));

    const uint32_t kinds[] = {
        RIL_PACKED_U8, RIL_PACKED_I8, RIL_PACKED_U16, RIL_PACKED_I16,
        RIL_PACKED_U32, RIL_PACKED_I32, RIL_PACKED_U64, RIL_PACKED_I64
    };
    for (size_t k = 0; k < sizeof(kinds) / sizeof(kinds[0]); k++) {
        uint64_t arr = ril_arena_raw64_array_new(&rt, (uint64_t)kinds[k]);
        (void)ril_append(&rt, arr, ril_tag_int(12));
        (void)ril_append(&rt, arr, ril_tag_int(34));
        ASSERT_EQ_I64(ril_untag_int(ril_len(&rt, arr)), 2);
        ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, arr, ril_tag_int(0))), 12);
        ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, arr, ril_tag_int(1))), 34);
        (void)ril_store(&rt, arr, ril_tag_int(1), ril_tag_int(56));
        ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, arr, ril_tag_int(1))), 56);
    }

    /* Packed f32 array */
    uint64_t f32a = ril_arena_raw64_array_new(&rt, (uint64_t)RIL_PACKED_F32);
    (void)ril_append(&rt, f32a, ril_tag_f32(2.5f));
    (void)ril_append(&rt, f32a, ril_tag_f32(-7.0f));
    ASSERT_TRUE(ril_untag_f32(ril_load(&rt, f32a, ril_tag_int(0))) == 2.5f);
    ASSERT_TRUE(ril_untag_f32(ril_load(&rt, f32a, ril_tag_int(1))) == -7.0f);

    (void)ril_arena_scope_abort(&rt, tok);
    ril_core_rt_destroy(&rt);
}

static void test_f64_array_and_slice_view_guard(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);
    uint64_t tok = ril_arena_scoped_enter(&rt, ril_tag_int(4096));

    uint64_t fa = ril_arena_f64_array_new(&rt);
    (void)ril_f64_array_push(&rt, fa, 1.25);
    (void)ril_f64_array_push(&rt, fa, 2.5);
    (void)ril_f64_array_push(&rt, fa, 3.75);
    ASSERT_EQ_I64(ril_untag_int(ril_len(&rt, fa)), 3);

    /* Slice view over generic array rejects append by unwinding. */
    uint64_t arr = ril_arena_array_new(&rt);
    for (int64_t i = 0; i < 6; i++) {
        (void)ril_append(&rt, arr, ril_tag_int(i * 10));
    }
    _Alignas(8) RilRawVec view_storage;
    uint64_t view = ril_array_split_view(
        &rt, arr, ril_tag_int(2), ril_tag_int(3), (uint64_t)(uintptr_t)&view_storage
    );
    ASSERT_EQ_I64(ril_untag_int(ril_len(&rt, view)), 3);
    ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, view, ril_tag_int(0))), 20);
    ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, view, ril_tag_int(2))), 40);

    (void)ril_append(&rt, view, ril_tag_int(99));
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_PANIC);
    rt.unwinding = RIL_UNWIND_NONE;

    (void)ril_arena_scope_abort(&rt, tok);
    ril_core_rt_destroy(&rt);
}

static void test_records_and_tags(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);
    uint64_t tok = ril_arena_scoped_enter(&rt, ril_tag_int(2048));

    uint64_t rec = ril_arena_record_new(&rt, 3u, 2u);
    (void)ril_store(&rt, rec, ril_tag_int(0), ril_tag_int(100));
    (void)ril_record_set_f64(&rt, rec, 1u, -5.5);
    ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, rec, ril_tag_int(0))), 100);
    ASSERT_TRUE(ril_record_get_f64(&rt, rec, 1u) == -5.5);

    uint64_t unit_tag = (((uint64_t)5u) << 3) | RIL_UNIT_TAG_BITS;
    ASSERT_EQ_U64(ril_is_tag_id(&rt, unit_tag, 5u), RIL_TAG_TRUE);
    ASSERT_EQ_U64(ril_is_tag_id(&rt, unit_tag, 4u), RIL_TAG_FALSE);

    uint64_t sum = ril_arena_tag_new(&rt, 2u, 1u);
    (void)ril_store(&rt, sum, ril_tag_int(0), ril_tag_int(42));
    ASSERT_EQ_U64(ril_is_tag_id(&rt, sum, 2u), RIL_TAG_TRUE);
    ASSERT_EQ_I64(ril_untag_int(ril_load(&rt, sum, ril_tag_int(0))), 42);

    (void)ril_arena_scope_abort(&rt, tok);
    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_packed_arrays_all_widths);
    RUN_TEST(test_f64_array_and_slice_view_guard);
    RUN_TEST(test_records_and_tags);
    FINISH_TESTS("test_collections");
}
