/*
 * Ril Zero-GC Portable C11 Runtime — Generation-Checked FFI Handle Table
 */

#ifndef RIL_RT_FFI_H
#define RIL_RT_FFI_H

#include "ril_rt_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/* --- Generation-checked Ffi::Handle API --- */
#ifndef RIL_FFI_HANDLE_DEFINED
#define RIL_FFI_HANDLE_DEFINED
typedef struct RilFfiHandle {
    uint32_t slot;
    uint32_t gen;
} RilFfiHandle;
#endif

static inline RilFfiHandle ril_handle_alloc(RilCoreRuntime *rt, void *ptr, uint32_t type_tag) {
    RilFfiHandle invalid = {0u, 0u};
    if (ptr == NULL) {
        return invalid;
    }
    for (size_t i = 0; i < rt->handles.len; i++) {
        if (!rt->handles.entries[i].occupied) {
            uint32_t next_gen = rt->handles.entries[i].gen + 1u;
            if (next_gen == 0u) {
                next_gen = 1u;
            }
            rt->handles.entries[i].ptr = ptr;
            rt->handles.entries[i].gen = next_gen;
            rt->handles.entries[i].type_tag = type_tag;
            rt->handles.entries[i].occupied = 1;
            RilFfiHandle h;
            h.slot = (uint32_t)i;
            h.gen = next_gen;
            return h;
        }
    }
    if (rt->handles.len == rt->handles.cap) {
        size_t next_cap = rt->handles.cap == 0 ? 16 : rt->handles.cap * 2;
        if (next_cap > SIZE_MAX / sizeof(RilHandleEntry)) {
            return invalid;
        }
        RilHandleEntry *next = (RilHandleEntry *)ril_realloc_mem(
            rt->handles.entries, next_cap * sizeof(RilHandleEntry)
        );
        if (next == NULL) {
            return invalid;
        }
        rt->handles.entries = next;
        rt->handles.cap = next_cap;
    }
    size_t idx = rt->handles.len++;
    rt->handles.entries[idx].ptr = ptr;
    rt->handles.entries[idx].gen = 1u;
    rt->handles.entries[idx].type_tag = type_tag;
    rt->handles.entries[idx].occupied = 1;
    RilFfiHandle h;
    h.slot = (uint32_t)idx;
    h.gen = 1u;
    return h;
}

static inline void *ril_handle_get(const RilCoreRuntime *rt, RilFfiHandle h, uint32_t expected_tag) {
    if (h.gen == 0u || (size_t)h.slot >= rt->handles.len) {
        return NULL;
    }
    const RilHandleEntry *e = &rt->handles.entries[h.slot];
    if (!e->occupied || e->gen != h.gen || (expected_tag != 0u && e->type_tag != expected_tag)) {
        return NULL;
    }
    return e->ptr;
}

static inline void *ril_handle_take(RilCoreRuntime *rt, RilFfiHandle h, uint32_t expected_tag) {
    if (h.gen == 0u || (size_t)h.slot >= rt->handles.len) {
        return NULL;
    }
    RilHandleEntry *e = &rt->handles.entries[h.slot];
    if (!e->occupied || e->gen != h.gen || (expected_tag != 0u && e->type_tag != expected_tag)) {
        return NULL;
    }
    void *ptr = e->ptr;
    e->ptr = NULL;
    e->occupied = 0;
    return ptr;
}

static inline uint64_t ril_ffi_same_handle(RilCoreRuntime *rt, uint64_t a, uint64_t b) {
    (void)rt;
    if (a == b) {
        return RIL_TAG_TRUE;
    }
    if (a == 0 || b == 0 || (a & 7u) != 0 || (b & 7u) != 0) {
        return RIL_TAG_FALSE;
    }
    const RilSeqHeader *sa = (const RilSeqHeader *)(uintptr_t)a;
    const RilSeqHeader *sb = (const RilSeqHeader *)(uintptr_t)b;
    if (sa->header.kind != RIL_KIND_RECORD || sb->header.kind != RIL_KIND_RECORD) {
        return RIL_TAG_FALSE;
    }
    if (sa->len != 2 || sb->len != 2) {
        return RIL_TAG_FALSE;
    }
    const uint64_t *fa = (const uint64_t *)((const uint8_t *)sa + sizeof(RilSeqHeader));
    const uint64_t *fb = (const uint64_t *)((const uint8_t *)sb + sizeof(RilSeqHeader));
    return (fa[0] == fb[0] && fa[1] == fb[1]) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_FFI_H */
