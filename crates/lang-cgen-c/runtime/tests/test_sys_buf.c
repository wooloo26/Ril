#include "ril_rt_sys_buf.h"
#include "test_common.h"

static void test_u8_buf_ops_and_resize(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    uint64_t a = ril_sys_buf_alloc(&rt, ril_tag_int(4), ril_tag_int(7), ril_tag_int(1), ril_tag_int(0));
    uint64_t b = ril_sys_buf_alloc(&rt, ril_tag_int(4), ril_tag_int(7), ril_tag_int(1), ril_tag_int(0));
    ASSERT_TRUE(ril_untag_int(a) > 0);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_len(&rt, a)), 4);
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, a, b, 0u), RIL_TAG_TRUE);

    (void)ril_sys_buf_set(&rt, a, ril_tag_int(1), ril_tag_int(42));
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, a, ril_tag_int(1))), 42);
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, a, b, 0u), RIL_TAG_FALSE);

    (void)ril_sys_buf_copy_from(&rt, b, ril_tag_int(0), a, ril_tag_int(0), ril_tag_int(4));
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, a, b, 0u), RIL_TAG_TRUE);

    (void)ril_sys_buf_copy_within(&rt, a, ril_tag_int(1), ril_tag_int(2), ril_tag_int(2));
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, a, ril_tag_int(2))), 42);

    ASSERT_EQ_U64(ril_sys_buf_resize(&rt, a, ril_tag_int(6), ril_tag_int(99)), RIL_TAG_TRUE);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_len(&rt, a)), 6);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, a, ril_tag_int(5))), 99);

    (void)ril_sys_buf_free(&rt, a);
    (void)ril_sys_buf_free(&rt, b);
    ril_core_rt_destroy(&rt);
}

static void test_f32_f64_and_record_buffers(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    /* f32 buffer (elem_size=4, elem_kind=6) */
    uint64_t f32b = ril_sys_buf_alloc(
        &rt, ril_tag_int(3), ril_tag_f32(1.5f), ril_tag_int(4), ril_tag_int(6)
    );
    ASSERT_TRUE(ril_untag_int(f32b) > 0);
    ASSERT_TRUE(ril_untag_f32(ril_sys_buf_get(&rt, f32b, ril_tag_int(0))) == 1.5f);
    (void)ril_sys_buf_set(&rt, f32b, ril_tag_int(2), ril_tag_f32(-3.25f));
    ASSERT_TRUE(ril_untag_f32(ril_sys_buf_get(&rt, f32b, ril_tag_int(2))) == -3.25f);
    (void)ril_sys_buf_free(&rt, f32b);

    /* f64 buffer */
    uint64_t f64b = ril_sys_buf_alloc_f64(&rt, ril_tag_int(2), 2.5);
    ASSERT_TRUE(ril_sys_buf_get_f64(&rt, f64b, ril_tag_int(0)) == 2.5);
    (void)ril_sys_buf_set_f64(&rt, f64b, ril_tag_int(1), -9.75);
    ASSERT_EQ_U64(ril_sys_buf_resize_f64(&rt, f64b, ril_tag_int(4), 4.0), RIL_TAG_TRUE);
    ASSERT_TRUE(ril_sys_buf_get_f64(&rt, f64b, ril_tag_int(1)) == -9.75);
    ASSERT_TRUE(ril_sys_buf_get_f64(&rt, f64b, ril_tag_int(3)) == 4.0);
    (void)ril_sys_buf_free(&rt, f64b);

    /* Flat record buffer (elem_size=16, elem_kind=3) */
    struct {
        RilSeqHeader hdr;
        uint64_t fields[2];
    } init_rec;
    ril_memset(&init_rec, 0, sizeof(init_rec));
    init_rec.hdr.header.kind = RIL_KIND_RECORD;
    init_rec.hdr.len = 2u;
    init_rec.fields[0] = ril_tag_int(11);
    init_rec.fields[1] = ril_f64_to_u64(3.5);

    uint64_t recb = ril_sys_buf_alloc(
        &rt,
        ril_tag_int(2),
        (uint64_t)(uintptr_t)&init_rec,
        ril_tag_int(16),
        ril_tag_int(3)
    );
    ASSERT_TRUE(ril_untag_int(recb) > 0);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get_word(&rt, recb, ril_tag_int(1), 0u)), 11);
    ASSERT_TRUE(ril_sys_buf_get_word_f64(&rt, recb, ril_tag_int(1), 1u) == 3.5);
    (void)ril_sys_buf_set_word(&rt, recb, ril_tag_int(0), 0u, ril_tag_int(77));
    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get_word(&rt, recb, ril_tag_int(0), 0u)), 77);

    /* Flat record IEEE-754 float equality: +0.0 == -0.0, NaN != NaN. */
    typedef struct {
        RilSeqHeader hdr;
        uint64_t fields[2];
    } FlatRec2;
    FlatRec2 neg_rec;
    ril_memset(&neg_rec, 0, sizeof(neg_rec));
    neg_rec.hdr.header.kind = RIL_KIND_RECORD;
    neg_rec.hdr.len = 2u;
    neg_rec.fields[0] = ril_tag_f32(-0.0f);
    neg_rec.fields[1] = ril_f64_to_u64(-0.0);
    FlatRec2 pos_rec = neg_rec;
    pos_rec.fields[0] = ril_tag_f32(0.0f);
    pos_rec.fields[1] = ril_f64_to_u64(0.0);
    uint64_t rec_pos = ril_sys_buf_alloc(
        &rt, ril_tag_int(1), (uint64_t)(uintptr_t)&pos_rec, ril_tag_int(16), ril_tag_int(3)
    );
    uint64_t rec_neg = ril_sys_buf_alloc(
        &rt, ril_tag_int(1), (uint64_t)(uintptr_t)&neg_rec, ril_tag_int(16), ril_tag_int(3)
    );
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, rec_pos, rec_neg, UINT64_C(2)), RIL_TAG_TRUE);
    (void)ril_sys_buf_set_word(
        &rt, rec_pos, ril_tag_int(0), 1u, UINT64_C(0x7FF8000000000000)
    );
    ASSERT_EQ_U64(ril_sys_buf_equal(&rt, rec_pos, rec_pos, UINT64_C(2)), RIL_TAG_FALSE);
    (void)ril_sys_buf_free(&rt, rec_pos);
    (void)ril_sys_buf_free(&rt, rec_neg);
    (void)ril_sys_buf_free(&rt, recb);

    ril_core_rt_destroy(&rt);
}

static void test_external_buffer_guards(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    uint8_t backing[4] = {10u, 20u, 30u, 40u};
    _Alignas(8) RilSysBufHeader ext;
    ext.ptr = backing;
    ext.len = 4u;
    ext.elem_size = 1u;
    ext.elem_kind = 0u;
    ext.flags = RIL_BUF_FLAG_EXTERNAL;
    uint64_t h = ril_encode_ptr(&ext);

    ASSERT_EQ_I64(ril_untag_int(ril_sys_buf_get(&rt, h, ril_tag_int(2))), 30);
    /* External buffers refuse resize and are safe no-ops on free. */
    ASSERT_EQ_U64(ril_sys_buf_resize(&rt, h, ril_tag_int(8), ril_tag_int(0)), RIL_TAG_FALSE);
    (void)ril_sys_buf_free(&rt, h);

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_u8_buf_ops_and_resize);
    RUN_TEST(test_f32_f64_and_record_buffers);
    RUN_TEST(test_external_buffer_guards);
    FINISH_TESTS("test_sys_buf");
}
