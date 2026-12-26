/*
 * Ril Zero-GC Portable C11 Runtime — Static Critical Sections & IRQ Byte Rings
 */

#ifndef RIL_RT_STATIC_IRQ_H
#define RIL_RT_STATIC_IRQ_H

#include "ril_rt_core.h"

#ifndef RIL_FREESTANDING
#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --- Controlled `.bss` static critical sections & IRQ-safe byte rings (`std/sys::Static`) --- */
typedef struct RilIrqRing {
    _Alignas(8) uint8_t *data;
    uint32_t cap;
    uint32_t head;
    uint32_t tail;
    uint32_t len;
} RilIrqRing;

#ifdef RIL_FREESTANDING
#ifndef RIL_IRQ_HOOKS_DECLARED
#define RIL_IRQ_HOOKS_DECLARED
extern uint32_t ril_irq_disable(void);
extern void ril_irq_restore(uint32_t state);
#endif
static inline uint64_t ril_static_irq_enter(RilCoreRuntime *rt) {
    (void)rt;
    return ril_tag_int((int64_t)(uint64_t)ril_irq_disable());
}
static inline void ril_static_irq_exit(RilCoreRuntime *rt, uint64_t state) {
    (void)rt;
    ril_irq_restore((uint32_t)(uint64_t)ril_untag_int(state));
}
#elif defined(_WIN32)
static SRWLOCK ril_static_irq_mu = SRWLOCK_INIT;
static _Thread_local uint32_t ril_static_irq_depth = 0u;
static inline uint64_t ril_static_irq_enter(RilCoreRuntime *rt) {
    (void)rt;
    uint32_t prev = ril_static_irq_depth;
    if (prev == 0u) {
        AcquireSRWLockExclusive(&ril_static_irq_mu);
    }
    ril_static_irq_depth = prev + 1u;
    return ril_tag_int((int64_t)(prev != 0u ? 1 : 0));
}
static inline void ril_static_irq_exit(RilCoreRuntime *rt, uint64_t state) {
    (void)rt;
    (void)state;
    if (ril_static_irq_depth > 0u) {
        ril_static_irq_depth--;
        if (ril_static_irq_depth == 0u) {
            ReleaseSRWLockExclusive(&ril_static_irq_mu);
        }
    }
}
#else
static pthread_mutex_t ril_static_irq_mu = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local uint32_t ril_static_irq_depth = 0u;
static inline uint64_t ril_static_irq_enter(RilCoreRuntime *rt) {
    (void)rt;
    uint32_t prev = ril_static_irq_depth;
    if (prev == 0u) {
        pthread_mutex_lock(&ril_static_irq_mu);
    }
    ril_static_irq_depth = prev + 1u;
    return ril_tag_int((int64_t)(prev != 0u ? 1 : 0));
}
static inline void ril_static_irq_exit(RilCoreRuntime *rt, uint64_t state) {
    (void)rt;
    (void)state;
    if (ril_static_irq_depth > 0u) {
        ril_static_irq_depth--;
        if (ril_static_irq_depth == 0u) {
            pthread_mutex_unlock(&ril_static_irq_mu);
        }
    }
}
#endif

static inline uint64_t ril_static_critical_addr(RilCoreRuntime *rt, uint64_t cell) {
    (void)rt;
    void *p = ril_decode_ptr(cell);
    return p == NULL ? RIL_TAG_UNIT : (uint64_t)(uintptr_t)p;
}

static inline uint64_t ril_static_critical_get(RilCoreRuntime *rt, uint64_t cell, uint64_t out_buf) {
    void *p = ril_decode_ptr(cell);
    if (p == NULL) return RIL_TAG_UNIT;
    uint64_t st = ril_static_irq_enter(rt);
    uint64_t out;
    if (out_buf == 0u) {
        out = *(const uint64_t *)p;
    } else {
        out = ril_sret_copy(rt, out_buf, (uint64_t)(uintptr_t)p);
    }
    ril_static_irq_exit(rt, st);
    return out;
}

static inline void ril_static_critical_set(RilCoreRuntime *rt, uint64_t cell, uint64_t val, uint64_t is_record) {
    void *p = ril_decode_ptr(cell);
    if (p == NULL) return;
    uint64_t st = ril_static_irq_enter(rt);
    if (is_record == 0u) {
        *(uint64_t *)p = val;
    } else if (val != 0u && (val & 7u) == 0u) {
        RilSeqHeader *dst_h = (RilSeqHeader *)p;
        const RilSeqHeader *src_h = (const RilSeqHeader *)(uintptr_t)val;
        size_t n = dst_h->len < src_h->len ? dst_h->len : src_h->len;
        ril_memcpy(
            (uint8_t *)p + sizeof(RilSeqHeader),
            (const uint8_t *)(uintptr_t)val + sizeof(RilSeqHeader),
            n * sizeof(uint64_t)
        );
    }
    ril_static_irq_exit(rt, st);
}

static inline uint64_t ril_static_ring_push(RilCoreRuntime *rt, uint64_t ring_h, uint64_t byte_v) {
    RilIrqRing *r = (RilIrqRing *)ril_decode_ptr(ring_h);
    if (r == NULL) return RIL_TAG_FALSE;
    uint8_t b = (uint8_t)ril_untag_int(byte_v);
    uint64_t st = ril_static_irq_enter(rt);
    bool pushed = false;
    if (r->data != NULL && r->cap > 0u && r->len < r->cap) {
        r->data[r->tail] = b;
        uint32_t next = r->tail + 1u;
        r->tail = (next == r->cap) ? 0u : next;
        r->len++;
        pushed = true;
    }
    ril_static_irq_exit(rt, st);
    return pushed ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_static_ring_pop(RilCoreRuntime *rt, uint64_t ring_h) {
    RilIrqRing *r = (RilIrqRing *)ril_decode_ptr(ring_h);
    if (r == NULL) return ril_tag_int(-1);
    uint64_t st = ril_static_irq_enter(rt);
    int64_t out = -1;
    if (r->data != NULL && r->cap > 0u && r->len > 0u) {
        out = (int64_t)r->data[r->head];
        uint32_t next = r->head + 1u;
        r->head = (next == r->cap) ? 0u : next;
        r->len--;
    }
    ril_static_irq_exit(rt, st);
    return ril_tag_int(out);
}

static inline uint64_t ril_static_ring_len(RilCoreRuntime *rt, uint64_t ring_h) {
    RilIrqRing *r = (RilIrqRing *)ril_decode_ptr(ring_h);
    if (r == NULL) return ril_tag_int(0);
    uint64_t st = ril_static_irq_enter(rt);
    uint32_t n = r->len;
    ril_static_irq_exit(rt, st);
    return ril_tag_int((int64_t)n);
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_STATIC_IRQ_H */
