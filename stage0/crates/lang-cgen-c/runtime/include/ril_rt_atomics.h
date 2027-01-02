/*
 * Ril Zero-GC Portable C11 Runtime — Width-Specialized 8/32/64-Bit Atomics & Fences
 */

#ifndef RIL_RT_ATOMICS_H
#define RIL_RT_ATOMICS_H

#include "ril_rt_core.h"

#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))
#include <stdatomic.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --- Width-specialized hardware atomics (8/32/64-bit) --- */

#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))
static inline memory_order ril_rmw_order(uint64_t code) {
    switch (code) {
        case 0u: return memory_order_relaxed;
        case 1u: return memory_order_acquire;
        case 2u: return memory_order_release;
        case 3u: return memory_order_acq_rel;
        default: return memory_order_seq_cst;
    }
}

static inline memory_order ril_load_order(uint64_t code) {
    switch (code) {
        case 0u: return memory_order_relaxed;
        case 1u: return memory_order_acquire;
        default: return memory_order_seq_cst;
    }
}

static inline memory_order ril_store_order(uint64_t code) {
    switch (code) {
        case 0u: return memory_order_relaxed;
        case 2u: return memory_order_release;
        default: return memory_order_seq_cst;
    }
}

static inline uint64_t ril_sync_fence(RilCoreRuntime *rt) {
    (void)rt;
    atomic_thread_fence(memory_order_seq_cst);
    return RIL_TAG_UNIT;
}

#define RIL_DEFINE_C11_ATOMIC_WIDTH(W, T) \
static inline uint64_t ril_atomic_init_stack_##W(RilCoreRuntime *rt, uint64_t slot_buf, uint64_t raw_init) { \
    (void)rt; \
    if (slot_buf == 0u) return ril_tag_int(0); \
    *(uint64_t *)(uintptr_t)slot_buf = 0u; \
    _Atomic T *p = (_Atomic T *)(uintptr_t)slot_buf; \
    atomic_init(p, (T)raw_init); \
    return ril_encode_ptr((void *)(uintptr_t)slot_buf); \
} \
static inline uint64_t ril_atomic_load_##W(RilCoreRuntime *rt, uint64_t handle, uint64_t ord) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p == NULL) return 0u; \
    return (uint64_t)atomic_load_explicit(p, ril_load_order(ord)); \
} \
static inline void ril_atomic_store_##W(RilCoreRuntime *rt, uint64_t handle, uint64_t val, uint64_t ord) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p != NULL) atomic_store_explicit(p, (T)val, ril_store_order(ord)); \
} \
static inline uint64_t ril_atomic_swap_##W(RilCoreRuntime *rt, uint64_t handle, uint64_t val, uint64_t ord) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p == NULL) return 0u; \
    return (uint64_t)atomic_exchange_explicit(p, (T)val, ril_rmw_order(ord)); \
} \
static inline uint64_t ril_atomic_fetch_add_##W(RilCoreRuntime *rt, uint64_t handle, uint64_t delta, uint64_t ord) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p == NULL) return 0u; \
    return (uint64_t)atomic_fetch_add_explicit(p, (T)delta, ril_rmw_order(ord)); \
} \
static inline uint64_t ril_atomic_fetch_sub_##W(RilCoreRuntime *rt, uint64_t handle, uint64_t delta, uint64_t ord) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p == NULL) return 0u; \
    return (uint64_t)atomic_fetch_sub_explicit(p, (T)delta, ril_rmw_order(ord)); \
} \
static inline uint64_t ril_atomic_cas_##W( \
    RilCoreRuntime *rt, uint64_t handle, uint64_t expected, uint64_t desired, \
    uint64_t packed_orders, uint64_t out_prev \
) { \
    (void)rt; \
    _Atomic T *p = (_Atomic T *)ril_decode_ptr(handle); \
    if (p == NULL) { \
        if (out_prev != 0u) *(uint64_t *)(uintptr_t)out_prev = 0u; \
        return RIL_TAG_FALSE; \
    } \
    T exp = (T)expected; \
    bool ok = atomic_compare_exchange_strong_explicit( \
        p, &exp, (T)desired, \
        ril_rmw_order(packed_orders & 0xFFu), \
        ril_load_order((packed_orders >> 8) & 0xFFu) \
    ); \
    if (out_prev != 0u) *(uint64_t *)(uintptr_t)out_prev = (uint64_t)exp; \
    return ok ? RIL_TAG_TRUE : RIL_TAG_FALSE; \
}

RIL_DEFINE_C11_ATOMIC_WIDTH(8, uint8_t)
RIL_DEFINE_C11_ATOMIC_WIDTH(32, uint32_t)
RIL_DEFINE_C11_ATOMIC_WIDTH(64, uint64_t)
#undef RIL_DEFINE_C11_ATOMIC_WIDTH

static inline void ril_atomic_fence(RilCoreRuntime *rt, uint64_t ord) {
    (void)rt;
    atomic_thread_fence(ril_rmw_order(ord));
}
#else
#ifdef RIL_FREESTANDING
#ifndef RIL_IRQ_HOOKS_DECLARED
#define RIL_IRQ_HOOKS_DECLARED
extern uint32_t ril_irq_disable(void);
extern void ril_irq_restore(uint32_t state);
#endif
#define RIL_SW_ATOMIC_ENTER() uint32_t _ril_irq_st = ril_irq_disable()
#define RIL_SW_ATOMIC_EXIT() ril_irq_restore(_ril_irq_st)
#else
#define RIL_SW_ATOMIC_ENTER() ((void)0)
#define RIL_SW_ATOMIC_EXIT() ((void)0)
#endif

static inline uint64_t ril_sync_fence(RilCoreRuntime *rt) { (void)rt; return RIL_TAG_UNIT; }

#define RIL_DEFINE_SW_ATOMIC_WIDTH(W, T, LOCK_RW) \
static inline uint64_t ril_atomic_init_stack_##W(RilCoreRuntime *rt, uint64_t slot_buf, uint64_t raw_init) { \
    (void)rt; \
    if (slot_buf == 0u) return ril_tag_int(0); \
    *(uint64_t *)(uintptr_t)slot_buf = 0u; \
    *(volatile T *)(uintptr_t)slot_buf = (T)raw_init; \
    return ril_encode_ptr((void *)(uintptr_t)slot_buf); \
} \
static inline uint64_t ril_atomic_load_##W(RilCoreRuntime *rt, uint64_t h, uint64_t o) { \
    (void)rt; (void)o; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) return 0u; \
    T v; \
    if (LOCK_RW) { RIL_SW_ATOMIC_ENTER(); v = *p; RIL_SW_ATOMIC_EXIT(); } else { v = *p; } \
    return (uint64_t)v; \
} \
static inline void ril_atomic_store_##W(RilCoreRuntime *rt, uint64_t h, uint64_t v, uint64_t o) { \
    (void)rt; (void)o; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) return; \
    if (LOCK_RW) { RIL_SW_ATOMIC_ENTER(); *p = (T)v; RIL_SW_ATOMIC_EXIT(); } else { *p = (T)v; } \
} \
static inline uint64_t ril_atomic_swap_##W(RilCoreRuntime *rt, uint64_t h, uint64_t v, uint64_t o) { \
    (void)rt; (void)o; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) return 0u; \
    RIL_SW_ATOMIC_ENTER(); \
    T old = *p; \
    *p = (T)v; \
    RIL_SW_ATOMIC_EXIT(); \
    return (uint64_t)old; \
} \
static inline uint64_t ril_atomic_fetch_add_##W(RilCoreRuntime *rt, uint64_t h, uint64_t d, uint64_t o) { \
    (void)rt; (void)o; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) return 0u; \
    RIL_SW_ATOMIC_ENTER(); \
    T old = *p; \
    *p = (T)(old + (T)d); \
    RIL_SW_ATOMIC_EXIT(); \
    return (uint64_t)old; \
} \
static inline uint64_t ril_atomic_fetch_sub_##W(RilCoreRuntime *rt, uint64_t h, uint64_t d, uint64_t o) { \
    (void)rt; (void)o; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) return 0u; \
    RIL_SW_ATOMIC_ENTER(); \
    T old = *p; \
    *p = (T)(old - (T)d); \
    RIL_SW_ATOMIC_EXIT(); \
    return (uint64_t)old; \
} \
static inline uint64_t ril_atomic_cas_##W(RilCoreRuntime *rt, uint64_t h, uint64_t exp, uint64_t des, uint64_t ord, uint64_t out_prev) { \
    (void)rt; (void)ord; \
    volatile T *p = (volatile T *)ril_decode_ptr(h); \
    if (p == NULL) { if (out_prev) *(uint64_t *)(uintptr_t)out_prev = 0u; return RIL_TAG_FALSE; } \
    RIL_SW_ATOMIC_ENTER(); \
    T cur = *p; \
    bool eq = (cur == (T)exp); \
    if (eq) { *p = (T)des; } \
    RIL_SW_ATOMIC_EXIT(); \
    if (out_prev) *(uint64_t *)(uintptr_t)out_prev = (uint64_t)cur; \
    return eq ? RIL_TAG_TRUE : RIL_TAG_FALSE; \
}

RIL_DEFINE_SW_ATOMIC_WIDTH(8, uint8_t, 0)
RIL_DEFINE_SW_ATOMIC_WIDTH(32, uint32_t, 0)
RIL_DEFINE_SW_ATOMIC_WIDTH(64, uint64_t, 1)
#undef RIL_DEFINE_SW_ATOMIC_WIDTH
#undef RIL_SW_ATOMIC_ENTER
#undef RIL_SW_ATOMIC_EXIT

static inline void ril_atomic_fence(RilCoreRuntime *rt, uint64_t o) { (void)rt; (void)o; }
#endif

#ifndef RIL_FREESTANDING
#define RIL_DEFINE_ATOMIC_ALLOC_WIDTH(W, T) \
static inline uint64_t ril_atomic_alloc_##W(RilCoreRuntime *rt, uint64_t raw_init) { \
    (void)rt; \
    void *mem = ril_alloc_mem(sizeof(uint64_t)); \
    if (mem == NULL) return ril_tag_int(0); \
    *(uint64_t *)mem = 0u; \
    return ril_atomic_init_stack_##W(rt, (uint64_t)(uintptr_t)mem, raw_init); \
}

RIL_DEFINE_ATOMIC_ALLOC_WIDTH(8, uint8_t)
RIL_DEFINE_ATOMIC_ALLOC_WIDTH(32, uint32_t)
RIL_DEFINE_ATOMIC_ALLOC_WIDTH(64, uint64_t)
#undef RIL_DEFINE_ATOMIC_ALLOC_WIDTH

static inline void ril_atomic_free(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    void *p = ril_decode_ptr(handle);
    if (p != NULL) ril_free_mem(p);
}

#endif

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_ATOMICS_H */
