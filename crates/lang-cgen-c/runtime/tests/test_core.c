#include "ril_rt_core.h"
#include "test_common.h"

static void test_tagged_int_and_arith(void) {
    ASSERT_EQ_I64(ril_untag_int(ril_tag_int(0)), 0);
    ASSERT_EQ_I64(ril_untag_int(ril_tag_int(42)), 42);
    ASSERT_EQ_I64(ril_untag_int(ril_tag_int(-1234567)), -1234567);

    ASSERT_EQ_I64(ril_untag_int(ril_iadd(ril_tag_int(17), ril_tag_int(-5))), 12);
    ASSERT_EQ_I64(ril_untag_int(ril_isub(ril_tag_int(5), ril_tag_int(17))), -12);
    ASSERT_EQ_I64(ril_untag_int(ril_imul(ril_tag_int(-6), ril_tag_int(7))), -42);
    ASSERT_EQ_I64(ril_untag_int(ril_idiv(ril_tag_int(-7), ril_tag_int(2))), -3);
    ASSERT_EQ_I64(ril_untag_int(ril_irem(ril_tag_int(-7), ril_tag_int(2))), -1);
    ASSERT_EQ_I64(ril_untag_int(ril_ineg(ril_tag_int(99))), -99);
    ASSERT_EQ_I64(ril_untag_int(ril_ishl(ril_tag_int(1), ril_tag_int(10))), 1024);
    ASSERT_EQ_I64(ril_untag_int(ril_ishl(ril_tag_int(1), ril_tag_int(63))), 0);
    ASSERT_EQ_I64(ril_untag_int(ril_ishr(ril_tag_int(-8), ril_tag_int(2))), -2);
    ASSERT_EQ_I64(ril_untag_int(ril_ishr(ril_tag_int(-8), ril_tag_int(63))), -1);
    ASSERT_EQ_I64(ril_untag_int(ril_ishr(ril_tag_int(8), ril_tag_int(63))), 0);

    ASSERT_EQ_U64(ril_icmp_lt(ril_tag_int(-5), ril_tag_int(5)), RIL_TAG_TRUE);
    ASSERT_EQ_U64(ril_icmp_gt(ril_tag_int(-5), ril_tag_int(5)), RIL_TAG_FALSE);
}

static void test_f32_and_f64_bitcasts(void) {
    float f = -3.25f;
    uint64_t tf = ril_tag_f32(f);
    ASSERT_TRUE(ril_is_f32(tf));
    ASSERT_TRUE(!ril_is_f32(ril_tag_int(1)));
    ASSERT_TRUE(ril_untag_f32(tf) == f);

    double d = 1234.5;
    ASSERT_TRUE(ril_u64_to_f64(ril_f64_to_u64(d)) == d);

    RilF64Box box;
    ril_memset(&box, 0, sizeof(box));
    box.header.kind = RIL_KIND_F64;
    box.value = -42.25;
    ASSERT_TRUE(ril_unbox_f64((uint64_t)(uintptr_t)&box) == -42.25);
}

static void test_unboxed_int_bitops_and_mmio(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    ASSERT_EQ_I64(ril_untag_int(ril_sys_clz_u32(&rt, ril_tag_int(0))), 32);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_clz_u32(&rt, ril_tag_int(1))), 31);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_ctz_u32(&rt, ril_tag_int(0))), 32);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_ctz_u32(&rt, ril_tag_int(8))), 3);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_popcount_u32(&rt, ril_tag_int(0xF055))), 8);

    ASSERT_EQ_U64(ril_u64_shl(1u, 64u), 0u);
    ASSERT_EQ_U64(ril_u64_shr(1u, 64u), 0u);
    ASSERT_EQ_I64(ril_i64_add(INT64_MAX, 1), INT64_MIN);
    ASSERT_EQ_I64(ril_i32_add(INT32_MAX, 1), INT32_MIN);
    ASSERT_EQ_I64(ril_i32_div(INT32_MIN, -1), 0);
    ASSERT_EQ_I64(ril_i32_rem(INT32_MIN, -1), 0);
    ASSERT_EQ_I64(ril_i32_div(-7, 2), -3);
    ASSERT_EQ_I64(ril_i32_rem(-7, 2), -1);

    volatile uint8_t reg8 = 0u;
    volatile uint16_t reg16 = 0u;
    volatile uint32_t reg32 = 0u;
    ril_sys_mmio_write_u8(&rt, (uint64_t)(uintptr_t)&reg8, 0xABu);
    ril_sys_mmio_write_u16(&rt, (uint64_t)(uintptr_t)&reg16, 0xBEEFu);
    ril_sys_mmio_write_u32(&rt, (uint64_t)(uintptr_t)&reg32, 0xCAFEBABEu);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_mmio_read_u8(&rt, (uint64_t)(uintptr_t)&reg8)), 0xAB);
    ASSERT_EQ_I64(ril_untag_int(ril_sys_mmio_read_u16(&rt, (uint64_t)(uintptr_t)&reg16)), 0xBEEF);
    ASSERT_EQ_U64(
        (uint64_t)ril_untag_int(ril_sys_mmio_read_u32(&rt, (uint64_t)(uintptr_t)&reg32)),
        UINT64_C(0xCAFEBABE)
    );

    ril_core_rt_destroy(&rt);
}

static void test_cleanup_and_panic_unwind(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    ASSERT_EQ_I64(ril_nogc_finish(&rt, RIL_TAG_UNIT), 0);
    (void)ril_panic(&rt, RIL_TAG_UNIT);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_PANIC);
    ASSERT_EQ_I64(ril_nogc_finish(&rt, RIL_TAG_UNIT), 1);

    uint64_t saved = ril_cleanup_enter(&rt);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_NONE);
    (void)ril_cleanup_leave(&rt, saved);
    ASSERT_EQ_U64(rt.unwinding, RIL_UNWIND_PANIC);

    ril_core_rt_destroy(&rt);
}

static void test_sret_copy_nested_and_guards(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    /* Immediate and non-UNMANAGED values pass through unchanged. */
    _Alignas(8) uint8_t dst[256];
    ril_memset(dst, 0, sizeof(dst));
    ASSERT_EQ_U64(ril_sret_copy(&rt, (uint64_t)(uintptr_t)dst, ril_tag_int(77)), ril_tag_int(77));

    RilTag1 managed_tag;
    ril_memset(&managed_tag, 0, sizeof(managed_tag));
    managed_tag.header.kind = RIL_KIND_TAG1;
    managed_tag.header.flags = 0u;
    managed_tag.payload = ril_tag_int(9);
    uint64_t managed_ptr = (uint64_t)(uintptr_t)&managed_tag;
    ASSERT_EQ_U64(ril_sret_copy(&rt, (uint64_t)(uintptr_t)dst, managed_ptr), managed_ptr);

    /* Multi-level nested unmanaged graph: outer Tag1 -> inner F64Box, preceded by ptr_mask. */
    RilF64Box inner_f64;
    ril_memset(&inner_f64, 0, sizeof(inner_f64));
    inner_f64.header.kind = RIL_KIND_F64;
    inner_f64.header.flags = RIL_FLAG_UNMANAGED;
    inner_f64.value = 6.25;

    struct {
        _Alignas(8) uint64_t ptr_mask;
        RilTag1 node;
    } outer;
    ril_memset(&outer, 0, sizeof(outer));
    outer.ptr_mask = UINT64_C(1); /* field 0 (payload) is a nested pointer */
    outer.node.header.kind = RIL_KIND_TAG1;
    outer.node.header.flags = (uint8_t)(RIL_FLAG_UNMANAGED | RIL_FLAG_HAS_NESTED_PTRS);
    outer.node.header.aux = 1u;
    outer.node.payload = (uint64_t)(uintptr_t)&inner_f64;

    uint64_t copied_addr = ril_sret_copy(&rt, (uint64_t)(uintptr_t)dst, (uint64_t)(uintptr_t)&outer.node);
    ASSERT_TRUE(copied_addr != (uint64_t)(uintptr_t)&outer.node);
    ASSERT_EQ_U64(copied_addr, (uint64_t)(uintptr_t)(dst + 8u));

    /* Self-copy guard when val == dst_buf + 8u */
    ASSERT_EQ_U64(ril_sret_copy(&rt, (uint64_t)(uintptr_t)dst, copied_addr), copied_addr);

    const RilTag1 *copied_outer = (const RilTag1 *)(uintptr_t)copied_addr;
    ASSERT_EQ_U64(copied_outer->header.kind, RIL_KIND_TAG1);
    ASSERT_TRUE(copied_outer->header.next == NULL);
    ASSERT_TRUE(copied_outer->payload != (uint64_t)(uintptr_t)&inner_f64);
    ASSERT_TRUE(ril_unbox_f64(copied_outer->payload) == 6.25);

    ril_core_rt_destroy(&rt);
}

int main(void) {
    RUN_TEST(test_tagged_int_and_arith);
    RUN_TEST(test_f32_and_f64_bitcasts);
    RUN_TEST(test_unboxed_int_bitops_and_mmio);
    RUN_TEST(test_cleanup_and_panic_unwind);
    RUN_TEST(test_sret_copy_nested_and_guards);
    FINISH_TESTS("test_core");
}
