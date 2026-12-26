/*
 * Freestanding C11 unit test core compiled with:
 *   -DRIL_FREESTANDING=1 -DRIL_FREESTANDING_SW_ATOMICS -ffreestanding -c
 * Zero hosted libc headers are included in this translation unit.
 */
#include "ril_rt.h"

static uint32_t g_irq_depth = 0u;

uint32_t ril_irq_disable(void) {
    uint32_t prev = g_irq_depth;
    g_irq_depth++;
    return prev;
}

void ril_irq_restore(uint32_t state) {
    g_irq_depth = state;
}

static uint64_t fs_par_left(RilCoreRuntime *rt, uint64_t env) {
    (void)rt;
    return ril_tag_int(ril_untag_int(env) + 5);
}

static uint64_t fs_par_right_unwind(RilCoreRuntime *rt, uint64_t env) {
    (void)env;
    rt->unwinding = RIL_UNWIND_PANIC;
    return RIL_TAG_UNIT;
}

static uint64_t fs_zero_to_u64(RilParZeroFn fn) {
    union {
        RilParZeroFn f;
        uintptr_t u;
    } cvt;
    cvt.u = 0u;
    cvt.f = fn;
    return (uint64_t)cvt.u;
}

int ril_run_freestanding_tests(void);

int ril_run_freestanding_tests(void) {
    RilCoreRuntime rt;
    ril_core_rt_init(&rt);

    /* 1. Freestanding memory primitives (including overlapping forward/backward memmove). */
    uint8_t buf[16];
    (void)ril_memset(buf, 0, sizeof(buf));
    for (uint8_t i = 0u; i < 8u; i++) {
        buf[i] = (uint8_t)(i + 1u);
    }
    (void)ril_memmove(buf + 2u, buf, 8u);
    if (buf[2] != 1u || buf[9] != 8u) {
        return 1;
    }
    (void)ril_memmove(buf, buf + 2u, 8u);
    if (buf[0] != 1u || buf[7] != 8u) {
        return 2;
    }
    uint8_t cmp_ref[4] = {1u, 2u, 3u, 4u};
    if (ril_memcmp(buf, cmp_ref, 4u) != 0) {
        return 3;
    }
    if (ril_alloc_mem(16u) != NULL) {
        return 4;
    }

    /* 2. Freestanding software float math (trunc/floor/ceil/sqrt + special values). */
    if (ril_f64_trunc(-2.9) != -2.0 || ril_f64_floor(-2.3) != -3.0 || ril_f64_ceil(2.3) != 3.0) {
        return 5;
    }
    double sq = ril_f64_sqrt(9.0);
    if (sq < 2.999999 || sq > 3.000001) {
        return 6;
    }
    double neg_sq = ril_f64_sqrt(-1.0);
    if (neg_sq == neg_sq) { /* must be NaN */
        return 7;
    }
    if (ril_f64_sqrt(0.0) != 0.0) {
        return 8;
    }

    /* 3. Software atomics under IRQ-disable hooks. */
    _Alignas(8) uint64_t a32 = 0u;
    uint64_t h32 = ril_atomic_init_stack_32(&rt, (uint64_t)(uintptr_t)&a32, 10u);
    if (ril_atomic_fetch_add_32(&rt, h32, 5u, 4u) != 10u || ril_atomic_load_32(&rt, h32, 4u) != 15u) {
        return 9;
    }
    uint64_t prev = 0u;
    if (ril_atomic_cas_32(&rt, h32, 15u, 30u, 0x0404u, (uint64_t)(uintptr_t)&prev) != RIL_TAG_TRUE) {
        return 10;
    }
    if (g_irq_depth != 0u) {
        return 11;
    }

    /* 4. Fixed stack-backed arena in freestanding mode. */
    _Alignas(8) uint8_t arena_mem[256];
    _Alignas(8) RilSysBufHeader ext;
    ext.ptr = arena_mem;
    ext.len = sizeof(arena_mem);
    ext.elem_size = 1u;
    ext.elem_kind = 0u;
    ext.flags = RIL_BUF_FLAG_EXTERNAL;
    _Alignas(8) RilArenaFixedState fst;
    uint64_t tok = ril_arena_fixed_enter(&rt, (uint64_t)(uintptr_t)&fst, ril_encode_ptr(&ext));
    if (tok == 0u) {
        return 12;
    }
    uint64_t rec = ril_arena_record_new(&rt, 0u, 2u);
    if (rec == 0u) {
        return 13;
    }
    (void)ril_arena_scope_abort(&rt, tok);

    /* 5. Freestanding static critical cell & IRQ ring. */
    _Alignas(8) uint64_t cell = ril_tag_int(3);
    uint64_t ch = ril_encode_ptr(&cell);
    ril_static_critical_set(&rt, ch, ril_tag_int(99), 0u);
    if (ril_untag_int(ril_static_critical_get(&rt, ch, 0u)) != 99) {
        return 14;
    }
    uint8_t rmem[2] = {0u, 0u};
    _Alignas(8) RilIrqRing ring = {rmem, 2u, 0u, 0u, 0u};
    uint64_t rh = ril_encode_ptr(&ring);
    if (ril_static_ring_push(&rt, rh, ril_tag_int(7)) != RIL_TAG_TRUE ||
        ril_untag_int(ril_static_ring_pop(&rt, rh)) != 7) {
        return 15;
    }
    if (g_irq_depth != 0u) {
        return 16;
    }

    /* 6. Freestanding Par::join sequential fallback + right-branch unwind propagation. */
    _Alignas(8) uint64_t l_out = 0u;
    _Alignas(8) uint64_t r_out = 0u;
    (void)ril_par_join(
        &rt,
        fs_zero_to_u64(fs_par_left),
        ril_tag_int(4),
        (uint64_t)(uintptr_t)&l_out,
        fs_zero_to_u64(fs_par_right_unwind),
        RIL_TAG_UNIT,
        (uint64_t)(uintptr_t)&r_out,
        0u
    );
    if (ril_untag_int(l_out) != 9 || rt.unwinding != RIL_UNWIND_PANIC) {
        return 17;
    }
    rt.unwinding = RIL_UNWIND_NONE;

    ril_core_rt_destroy(&rt);
    return 0;
}
