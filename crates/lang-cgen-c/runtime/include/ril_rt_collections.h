/*
 * Ril Zero-GC Portable C11 Runtime — Arrays, Packed Arrays, Records, Tuples & Tags
 */

#ifndef RIL_RT_COLLECTIONS_H
#define RIL_RT_COLLECTIONS_H

#include "ril_rt_core.h"
/* @ril-section: ARENA */
#include "ril_rt_arena.h"
/* @ril-end-section */

#ifdef __cplusplus
extern "C" {
#endif

/* --- Array, record, tuple, and tag accessors --- */
static inline uint64_t ril_len(RilCoreRuntime *rt, uint64_t obj) {
    (void)rt;
    if (obj == 0 || (obj & 7u) != 0) {
        return ril_tag_int(0);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    if (h->kind == RIL_KIND_ARRAY || h->kind == RIL_KIND_PACKED_ARRAY) {
        return ril_tag_int((int64_t)((const RilRawVec *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        return ril_tag_int((int64_t)((const RilF64Vec *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        return ril_tag_int((int64_t)((const RilStaticBytes *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_STATIC_STR) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
        if (h->aux != UINT32_MAX) {
            return ril_tag_int((int64_t)h->aux);
        }
        size_t count = 0;
        for (size_t i = 0; i < sb->len; i++) {
            if ((sb->ptr[i] & 0xC0u) != 0x80u) {
                count++;
            }
        }
        return ril_tag_int((int64_t)count);
    }
    if (h->kind == RIL_KIND_RECORD || h->kind == RIL_KIND_TUPLE || h->kind == RIL_KIND_TAG_N) {
        return ril_tag_int((int64_t)((const RilSeqHeader *)(uintptr_t)obj)->len);
    }
    return ril_tag_int(0);
}

static inline uint64_t ril_packed_read_tagged(const RilRawVec *v, size_t idx) {
    const uint8_t *p = (const uint8_t *)(const void *)v->ptr;
    switch (v->header.aux) {
        case RIL_PACKED_U8: return ril_tag_int((int64_t)p[idx]);
        case RIL_PACKED_I8: return ril_tag_int((int64_t)(int8_t)p[idx]);
        case RIL_PACKED_U16: return ril_tag_int((int64_t)((const uint16_t *)(const void *)p)[idx]);
        case RIL_PACKED_I16: return ril_tag_int((int64_t)((const int16_t *)(const void *)p)[idx]);
        case RIL_PACKED_U32: return ril_tag_int((int64_t)((const uint32_t *)(const void *)p)[idx]);
        case RIL_PACKED_I32: return ril_tag_int((int64_t)((const int32_t *)(const void *)p)[idx]);
        case RIL_PACKED_F32: return (((uint64_t)((const uint32_t *)(const void *)p)[idx]) << 32) | RIL_TAG_F32;
        case RIL_PACKED_I64: return ril_tag_int((int64_t)v->ptr[idx]);
        default: return ril_tag_int((int64_t)v->ptr[idx]);
    }
}

static inline void ril_packed_write_tagged(RilRawVec *v, size_t idx, uint64_t val) {
    uint8_t *p = (uint8_t *)(void *)v->ptr;
    if (v->header.aux == RIL_PACKED_F32) {
        ((uint32_t *)(void *)p)[idx] = (uint32_t)(val >> 32);
        return;
    }
    int64_t raw = ril_untag_int(val);
    switch (v->header.aux) {
        case RIL_PACKED_U8:
        case RIL_PACKED_I8: p[idx] = (uint8_t)raw; break;
        case RIL_PACKED_U16:
        case RIL_PACKED_I16: ((uint16_t *)(void *)p)[idx] = (uint16_t)raw; break;
        case RIL_PACKED_U32:
        case RIL_PACKED_I32: ((uint32_t *)(void *)p)[idx] = (uint32_t)raw; break;
        default: v->ptr[idx] = (uint64_t)raw; break;
    }
}

/* @ril-section: ARENA */
static inline uint64_t ril_append(RilCoreRuntime *rt, uint64_t arr, uint64_t item) {
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    if ((v->header.flags & RIL_FLAG_SLICE_VIEW) != 0u) {
        rt->unwinding = 1;
        return RIL_TAG_UNIT;
    }
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        size_t es = ril_packed_elem_size(v->header.aux);
        if (v->len == v->cap) {
            size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
            RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
            if (next_cap > SIZE_MAX / es) {
                rt->unwinding = RIL_UNWIND_OOM;
                return RIL_TAG_UNIT;
            }
            uint8_t *next_ptr = ril_arena_alloc_aligned(owner, next_cap * es, 8u);
            if (next_ptr == NULL) {
                rt->unwinding = RIL_UNWIND_OOM;
                return RIL_TAG_UNIT;
            }
            if (v->len > 0 && v->ptr != NULL) {
                ril_memcpy(next_ptr, v->ptr, v->len * es);
            }
            v->ptr = (uint64_t *)(void *)next_ptr;
            v->cap = next_cap;
        }
        size_t idx = v->len++;
        ril_packed_write_tagged(v, idx, item);
        return RIL_TAG_UNIT;
    }
    if (v->len == v->cap) {
        size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
        RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
        if (next_cap > SIZE_MAX / sizeof(uint64_t)) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw = ril_arena_alloc_aligned(owner, next_cap * sizeof(uint64_t), 8u);
        if (raw == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint64_t *next_ptr = (uint64_t *)(void *)raw;
        if (v->len > 0 && v->ptr != NULL) {
            ril_memcpy(next_ptr, v->ptr, v->len * sizeof(uint64_t));
        }
        v->ptr = next_ptr;
        v->cap = next_cap;
    }
    v->ptr[v->len++] = item;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_f64_array_push(RilCoreRuntime *rt, uint64_t arr, double item) {
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    if (v->len == v->cap) {
        size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
        RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
        if (next_cap > SIZE_MAX / sizeof(double)) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw = ril_arena_alloc_aligned(owner, next_cap * sizeof(double), 8u);
        if (raw == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        double *next_ptr = (double *)(void *)raw;
        if (v->len > 0 && v->ptr != NULL) {
            ril_memcpy(next_ptr, v->ptr, v->len * sizeof(double));
        }
        v->ptr = next_ptr;
        v->cap = next_cap;
    }
    v->ptr[v->len++] = item;
    return RIL_TAG_UNIT;
}

/* @ril-end-section */

static inline uint64_t ril_array_get_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    size_t idx = (size_t)ril_untag_int(idx_v);
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        return ril_packed_read_tagged(v, idx);
    }
    return v->ptr[idx];
}

static inline uint64_t ril_array_get(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("array index out of bounds", 1);
        return RIL_TAG_UNIT;
    }
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        return ril_packed_read_tagged(v, (size_t)idx);
    }
    return v->ptr[(size_t)idx];
}

static inline uint64_t ril_array_set_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    size_t idx = (size_t)ril_untag_int(idx_v);
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        ril_packed_write_tagged(v, idx, val);
        return RIL_TAG_UNIT;
    }
    v->ptr[idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_set(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("array index out of bounds", 1);
        return RIL_TAG_UNIT;
    }
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        ril_packed_write_tagged(v, (size_t)idx, val);
        return RIL_TAG_UNIT;
    }
    v->ptr[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline double ril_f64_array_get_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilF64Vec *v = (const RilF64Vec *)(uintptr_t)arr;
    return v->ptr[(size_t)ril_untag_int(idx_v)];
}

static inline double ril_f64_array_get(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilF64Vec *v = (const RilF64Vec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("f64 array index out of bounds", 1);
        return 0.0;
    }
    return v->ptr[(size_t)idx];
}

static inline uint64_t ril_f64_array_set_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, double val) {
    (void)rt;
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    v->ptr[(size_t)ril_untag_int(idx_v)] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_f64_array_set(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, double val) {
    (void)rt;
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("f64 array index out of bounds", 1);
        return RIL_TAG_UNIT;
    }
    v->ptr[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

/* @ril-section: ARENA */
static inline uint64_t ril_raw64_array_push(RilCoreRuntime *rt, uint64_t arr, uint64_t item) {
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    if (v->len == v->cap) {
        size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
        RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
        if (next_cap > SIZE_MAX / sizeof(uint64_t)) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw = ril_arena_alloc_aligned(owner, next_cap * sizeof(uint64_t), 8u);
        if (raw == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint64_t *next_ptr = (uint64_t *)(void *)raw;
        if (v->len > 0 && v->ptr != NULL) {
            ril_memcpy(next_ptr, v->ptr, v->len * sizeof(uint64_t));
        }
        v->ptr = next_ptr;
        v->cap = next_cap;
    }
    v->ptr[v->len++] = item;
    return RIL_TAG_UNIT;
}

/* @ril-end-section */

static inline uint64_t ril_raw64_array_get_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    return v->ptr[(size_t)ril_untag_int(idx_v)];
}

static inline uint64_t ril_raw64_array_get(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("array index out of bounds", 1);
        return 0u;
    }
    return v->ptr[(size_t)idx];
}

static inline uint64_t ril_raw64_array_set_proved(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    v->ptr[(size_t)ril_untag_int(idx_v)] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_raw64_array_set(RilCoreRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (uint64_t)idx >= (uint64_t)v->len) {
        ril_abort_trap("array index out of bounds", 1);
        return RIL_TAG_UNIT;
    }
    v->ptr[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_truncate(RilCoreRuntime *rt, uint64_t arr, uint64_t new_len_v) {
    if (arr == 0 || (arr & 7u) != 0) {
        return RIL_TAG_UNIT;
    }
    int64_t limit_i = ril_untag_int(new_len_v);
    if (limit_i < 0) {
        return RIL_TAG_UNIT;
    }
    size_t limit = (size_t)limit_i;
    RilHeader *h = (RilHeader *)(uintptr_t)arr;
    if ((h->flags & RIL_FLAG_SLICE_VIEW) != 0u) {
        rt->unwinding = 1;
        return RIL_TAG_UNIT;
    }
    if (h->kind == RIL_KIND_ARRAY || h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (limit < v->len) {
            v->len = limit;
        }
    } else if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        if (limit < v->len) {
            v->len = limit;
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_swap(RilCoreRuntime *rt, uint64_t arr, uint64_t a_v, uint64_t b_v) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)arr;
    size_t i = (size_t)ril_untag_int(a_v);
    size_t j = (size_t)ril_untag_int(b_v);
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        if (i < v->len && j < v->len) {
            double tmp = v->ptr[i];
            v->ptr[i] = v->ptr[j];
            v->ptr[j] = tmp;
        }
    } else if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (i < v->len && j < v->len) {
            size_t es = ril_packed_elem_size(h->aux);
            uint8_t *p = (uint8_t *)(void *)v->ptr;
            uint8_t tmp[8];
            ril_memcpy(tmp, p + i * es, es);
            ril_memcpy(p + i * es, p + j * es, es);
            ril_memcpy(p + j * es, tmp, es);
        }
    } else {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (i < v->len && j < v->len) {
            uint64_t tmp = v->ptr[i];
            v->ptr[i] = v->ptr[j];
            v->ptr[j] = tmp;
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_reverse(RilCoreRuntime *rt, uint64_t arr) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)arr;
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        for (size_t i = 0, j = v->len; i + 1 < j; i++, j--) {
            double tmp = v->ptr[i];
            v->ptr[i] = v->ptr[j - 1];
            v->ptr[j - 1] = tmp;
        }
    } else if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        size_t es = ril_packed_elem_size(h->aux);
        uint8_t *p = (uint8_t *)(void *)v->ptr;
        uint8_t tmp[8];
        for (size_t i = 0, j = v->len; i + 1 < j; i++, j--) {
            ril_memcpy(tmp, p + i * es, es);
            ril_memcpy(p + i * es, p + (j - 1) * es, es);
            ril_memcpy(p + (j - 1) * es, tmp, es);
        }
    } else {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        for (size_t i = 0, j = v->len; i + 1 < j; i++, j--) {
            uint64_t tmp = v->ptr[i];
            v->ptr[i] = v->ptr[j - 1];
            v->ptr[j - 1] = tmp;
        }
    }
    return RIL_TAG_UNIT;
}

static inline void ril_heapsort_u64(uint64_t *a, size_t n) {
    for (size_t start = n / 2; start > 0; start--) {
        size_t root = start - 1;
        while (root * 2 + 1 < n) {
            size_t child = root * 2 + 1;
            if (child + 1 < n && ril_untag_int(a[child]) < ril_untag_int(a[child + 1])) {
                child++;
            }
            if (ril_untag_int(a[root]) < ril_untag_int(a[child])) {
                uint64_t tmp = a[root];
                a[root] = a[child];
                a[child] = tmp;
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n; end > 1; end--) {
        uint64_t tmp = a[end - 1];
        a[end - 1] = a[0];
        a[0] = tmp;
        size_t root = 0;
        size_t limit = end - 1;
        while (root * 2 + 1 < limit) {
            size_t child = root * 2 + 1;
            if (child + 1 < limit && ril_untag_int(a[child]) < ril_untag_int(a[child + 1])) {
                child++;
            }
            if (ril_untag_int(a[root]) < ril_untag_int(a[child])) {
                uint64_t swap = a[root];
                a[root] = a[child];
                a[child] = swap;
                root = child;
            } else {
                break;
            }
        }
    }
}

static inline void ril_heapsort_f64(double *a, size_t n) {
    for (size_t start = n / 2; start > 0; start--) {
        size_t root = start - 1;
        while (root * 2 + 1 < n) {
            size_t child = root * 2 + 1;
            if (child + 1 < n && a[child] < a[child + 1]) {
                child++;
            }
            if (a[root] < a[child]) {
                double tmp = a[root];
                a[root] = a[child];
                a[child] = tmp;
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n; end > 1; end--) {
        double tmp = a[end - 1];
        a[end - 1] = a[0];
        a[0] = tmp;
        size_t root = 0;
        size_t limit = end - 1;
        while (root * 2 + 1 < limit) {
            size_t child = root * 2 + 1;
            if (child + 1 < limit && a[child] < a[child + 1]) {
                child++;
            }
            if (a[root] < a[child]) {
                double swap = a[root];
                a[root] = a[child];
                a[child] = swap;
                root = child;
            } else {
                break;
            }
        }
    }
}

static inline void ril_heapsort_raw_u64(uint64_t *a, size_t n) {
    for (size_t start = n / 2; start > 0; start--) {
        size_t root = start - 1;
        while (root * 2 + 1 < n) {
            size_t child = root * 2 + 1;
            if (child + 1 < n && a[child] < a[child + 1]) {
                child++;
            }
            if (a[root] < a[child]) {
                uint64_t tmp = a[root];
                a[root] = a[child];
                a[child] = tmp;
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n; end > 1; end--) {
        uint64_t tmp = a[end - 1];
        a[end - 1] = a[0];
        a[0] = tmp;
        size_t root = 0;
        size_t limit = end - 1;
        while (root * 2 + 1 < limit) {
            size_t child = root * 2 + 1;
            if (child + 1 < limit && a[child] < a[child + 1]) {
                child++;
            }
            if (a[root] < a[child]) {
                uint64_t swap = a[root];
                a[root] = a[child];
                a[child] = swap;
                root = child;
            } else {
                break;
            }
        }
    }
}

static inline void ril_heapsort_raw_i64(uint64_t *a, size_t n) {
    for (size_t start = n / 2; start > 0; start--) {
        size_t root = start - 1;
        while (root * 2 + 1 < n) {
            size_t child = root * 2 + 1;
            if (child + 1 < n && (int64_t)a[child] < (int64_t)a[child + 1]) {
                child++;
            }
            if ((int64_t)a[root] < (int64_t)a[child]) {
                uint64_t tmp = a[root];
                a[root] = a[child];
                a[child] = tmp;
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n; end > 1; end--) {
        uint64_t tmp = a[end - 1];
        a[end - 1] = a[0];
        a[0] = tmp;
        size_t root = 0;
        size_t limit = end - 1;
        while (root * 2 + 1 < limit) {
            size_t child = root * 2 + 1;
            if (child + 1 < limit && (int64_t)a[child] < (int64_t)a[child + 1]) {
                child++;
            }
            if ((int64_t)a[root] < (int64_t)a[child]) {
                uint64_t swap = a[root];
                a[root] = a[child];
                a[child] = swap;
                root = child;
            } else {
                break;
            }
        }
    }
}

static inline void ril_heapsort_packed_small(RilRawVec *v) {
    size_t n = v->len;
    for (size_t start = n / 2; start > 0; start--) {
        size_t root = start - 1;
        while (root * 2 + 1 < n) {
            size_t child = root * 2 + 1;
            if (child + 1 < n &&
                ril_untag_int(ril_packed_read_tagged(v, child)) <
                    ril_untag_int(ril_packed_read_tagged(v, child + 1))) {
                child++;
            }
            if (ril_untag_int(ril_packed_read_tagged(v, root)) <
                ril_untag_int(ril_packed_read_tagged(v, child))) {
                uint64_t tmp = ril_packed_read_tagged(v, root);
                ril_packed_write_tagged(v, root, ril_packed_read_tagged(v, child));
                ril_packed_write_tagged(v, child, tmp);
                root = child;
            } else {
                break;
            }
        }
    }
    for (size_t end = n; end > 1; end--) {
        uint64_t tmp = ril_packed_read_tagged(v, end - 1);
        ril_packed_write_tagged(v, end - 1, ril_packed_read_tagged(v, 0));
        ril_packed_write_tagged(v, 0, tmp);
        size_t root = 0;
        size_t limit = end - 1;
        while (root * 2 + 1 < limit) {
            size_t child = root * 2 + 1;
            if (child + 1 < limit &&
                ril_untag_int(ril_packed_read_tagged(v, child)) <
                    ril_untag_int(ril_packed_read_tagged(v, child + 1))) {
                child++;
            }
            if (ril_untag_int(ril_packed_read_tagged(v, root)) <
                ril_untag_int(ril_packed_read_tagged(v, child))) {
                uint64_t swap = ril_packed_read_tagged(v, root);
                ril_packed_write_tagged(v, root, ril_packed_read_tagged(v, child));
                ril_packed_write_tagged(v, child, swap);
                root = child;
            } else {
                break;
            }
        }
    }
}

static inline uint64_t ril_array_sort(RilCoreRuntime *rt, uint64_t arr) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)arr;
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        if (v->len > 1) {
            ril_heapsort_f64(v->ptr, v->len);
        }
    } else if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (v->len > 1) {
            if (h->aux == RIL_PACKED_I64) {
                ril_heapsort_raw_i64(v->ptr, v->len);
            } else if (h->aux == RIL_PACKED_U64) {
                ril_heapsort_raw_u64(v->ptr, v->len);
            } else {
                ril_heapsort_packed_small(v);
            }
        }
    } else {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (v->len > 1) {
            ril_heapsort_u64(v->ptr, v->len);
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_record_get(RilCoreRuntime *rt, uint64_t rec, uint64_t idx) {
    (void)rt;
    const uint64_t *fields = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)rec + sizeof(RilSeqHeader));
    return fields[(size_t)idx];
}

static inline uint64_t ril_record_set(RilCoreRuntime *rt, uint64_t rec, uint64_t idx, uint64_t val) {
    (void)rt;
    uint64_t *fields = (uint64_t *)(void *)((uint8_t *)(uintptr_t)rec + sizeof(RilSeqHeader));
    fields[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline double ril_record_get_f64(RilCoreRuntime *rt, uint64_t rec, uint64_t idx) {
    return ril_u64_to_f64(ril_record_get(rt, rec, idx));
}

static inline uint64_t ril_record_set_f64(RilCoreRuntime *rt, uint64_t rec, uint64_t idx, double val) {
    return ril_record_set(rt, rec, idx, ril_f64_to_u64(val));
}

static inline uint64_t ril_load(RilCoreRuntime *rt, uint64_t obj, uint64_t key_v) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    int64_t idx = ril_untag_int(key_v);
    if (h->kind == RIL_KIND_TAG1) {
        return ((const RilTag1 *)(uintptr_t)obj)->payload;
    }
    if (h->kind == RIL_KIND_TAG2) {
        volatile uint64_t tag2_obj = obj;
        const RilTag2 *t = (const RilTag2 *)(uintptr_t)tag2_obj;
        return (idx == 0) ? t->a : t->b;
    }
    if (h->kind == RIL_KIND_ARRAY || h->kind == RIL_KIND_PACKED_ARRAY) {
        volatile uint64_t arr_obj = obj;
        return ril_array_get(rt, arr_obj, key_v);
    }
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        volatile uint64_t sb_obj = obj;
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)sb_obj;
        if (idx < 0 || (uint64_t)idx >= (uint64_t)sb->len) {
            ril_abort_trap("bytes index out of bounds", 1);
            return ril_tag_int(0);
        }
        return ril_tag_int((int64_t)sb->ptr[(size_t)idx]);
    }
    const uint64_t *items = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)obj + sizeof(RilSeqHeader));
    return items[(size_t)idx];
}

static inline uint64_t ril_store(RilCoreRuntime *rt, uint64_t obj, uint64_t key_v, uint64_t val) {
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    int64_t idx = ril_untag_int(key_v);
    if (h->kind == RIL_KIND_TAG1) {
        ((RilTag1 *)(uintptr_t)obj)->payload = val;
        return RIL_TAG_UNIT;
    }
    if (h->kind == RIL_KIND_TAG2) {
        volatile uint64_t tag2_obj = obj;
        RilTag2 *t = (RilTag2 *)(uintptr_t)tag2_obj;
        if (idx == 0) t->a = val; else t->b = val;
        return RIL_TAG_UNIT;
    }
    if (h->kind == RIL_KIND_ARRAY || h->kind == RIL_KIND_PACKED_ARRAY) {
        volatile uint64_t arr_obj = obj;
        return ril_array_set(rt, arr_obj, key_v, val);
    }
    uint64_t *items = (uint64_t *)(void *)((uint8_t *)(uintptr_t)obj + sizeof(RilSeqHeader));
    items[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_is_tag_id(RilCoreRuntime *rt, uint64_t obj, uint64_t expected_tag) {
    (void)rt;
    if ((obj & 7u) == RIL_UNIT_TAG_BITS) {
        return ((obj >> 3) == expected_tag) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
    }
    if (obj == 0 || (obj & 7u) != 0) {
        return RIL_TAG_FALSE;
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    if (h->kind == RIL_KIND_TAG1 || h->kind == RIL_KIND_TAG2 || h->kind == RIL_KIND_TAG_N) {
        return ((uint64_t)h->aux == expected_tag) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
    }
    return RIL_TAG_FALSE;
}

static inline uint64_t ril_array_split_view(
    RilCoreRuntime *rt,
    uint64_t arr,
    uint64_t offset,
    uint64_t len,
    uint64_t dst_buf
) {
    (void)rt;
    if (arr == 0u || (arr & 7u) != 0u || dst_buf == 0u) return RIL_TAG_UNIT;
    int64_t off_i = ril_untag_int(offset);
    int64_t sub_i = ril_untag_int(len);
    size_t off = off_i > 0 ? (size_t)off_i : 0u;
    size_t sub_len = sub_i > 0 ? (size_t)sub_i : 0u;
    const RilRawVec *src = (const RilRawVec *)(uintptr_t)arr;
    size_t elem_bytes = 8u;
    if (src->header.kind == RIL_KIND_PACKED_ARRAY) {
        elem_bytes = ril_packed_elem_size(src->header.aux);
    } else if (src->header.kind != RIL_KIND_ARRAY && src->header.kind != RIL_KIND_FLOAT_ARRAY) {
        return arr;
    }
    if (off > src->len) off = src->len;
    if (sub_len > src->len - off) sub_len = src->len - off;
    RilRawVec *dst = (RilRawVec *)(uintptr_t)dst_buf;
    dst->header.next = NULL;
    dst->header.kind = src->header.kind;
    dst->header.flags = (uint8_t)(RIL_FLAG_UNMANAGED | RIL_FLAG_SLICE_VIEW);
    dst->header.age = 0u;
    dst->header.aux = src->header.aux;
    if (sub_len == 0u || src->ptr == NULL) {
        dst->ptr = src->ptr;
    } else {
        dst->ptr = (uint64_t *)(void *)((uint8_t *)(void *)src->ptr + off * elem_bytes);
    }
    dst->len = sub_len;
    dst->cap = sub_len;
    return dst_buf;
}

static inline void ril_array_split_commit(
    RilCoreRuntime *rt,
    uint64_t arr,
    uint64_t view,
    uint64_t offset
) {
    (void)rt; (void)arr; (void)view; (void)offset;
}

static inline uint64_t ril_slice_view_from_bytes(
    RilCoreRuntime *rt,
    uint64_t bytes_val,
    uint64_t dst_buf
) {
    (void)rt;
    if (bytes_val == 0u || (bytes_val & 7u) != 0u || dst_buf == 0u) return RIL_TAG_UNIT;
    const RilHeader *h = (const RilHeader *)(uintptr_t)bytes_val;
    if (h->kind != RIL_KIND_STATIC_BYTES) return bytes_val;
    const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)bytes_val;
    RilRawVec *dst = (RilRawVec *)(uintptr_t)dst_buf;
    dst->header.next = NULL;
    dst->header.kind = RIL_KIND_PACKED_ARRAY;
    dst->header.flags = (uint8_t)(RIL_FLAG_UNMANAGED | RIL_FLAG_SLICE_VIEW);
    dst->header.age = 0u;
    dst->header.aux = RIL_PACKED_U8;
    dst->ptr = (uint64_t *)(uintptr_t)(const void *)sb->ptr;
    dst->len = sb->len;
    dst->cap = sb->len;
    return dst_buf;
}

static inline uint64_t ril_slice_view_from_sys_buf(
    RilCoreRuntime *rt,
    uint64_t handle,
    uint64_t dst_buf
) {
    (void)rt;
    if (dst_buf == 0u) return RIL_TAG_UNIT;
    const RilSysBufHeader *hdr = (const RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) return RIL_TAG_UNIT;
    uint8_t kind = 0u;
    uint32_t aux = 0u;
    if (hdr->elem_size == 1u && hdr->elem_kind == 0u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_U8;
    } else if (hdr->elem_size == 1u && hdr->elem_kind == 1u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_I8;
    } else if (hdr->elem_size == 2u && hdr->elem_kind == 0u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_U16;
    } else if (hdr->elem_size == 2u && hdr->elem_kind == 1u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_I16;
    } else if (hdr->elem_size == 4u && hdr->elem_kind == 0u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_U32;
    } else if (hdr->elem_size == 4u && hdr->elem_kind == 1u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_I32;
    } else if (hdr->elem_size == 4u && hdr->elem_kind == 6u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_F32;
    } else if (hdr->elem_size == 8u && hdr->elem_kind == 2u) {
        kind = RIL_KIND_FLOAT_ARRAY; aux = 0u;
    } else if (hdr->elem_size == 8u && hdr->elem_kind == 4u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_U64;
    } else if (hdr->elem_size == 8u && hdr->elem_kind == 5u) {
        kind = RIL_KIND_PACKED_ARRAY; aux = RIL_PACKED_I64;
    } else if (hdr->elem_size == 8u && hdr->elem_kind == 0u) {
        kind = RIL_KIND_ARRAY; aux = 0u;
    } else {
        return RIL_TAG_UNIT;
    }
    RilRawVec *dst = (RilRawVec *)(uintptr_t)dst_buf;
    dst->header.next = NULL;
    dst->header.kind = kind;
    dst->header.flags = (uint8_t)(RIL_FLAG_UNMANAGED | RIL_FLAG_SLICE_VIEW);
    dst->header.age = 0u;
    dst->header.aux = aux;
    dst->ptr = (uint64_t *)(void *)hdr->ptr;
    dst->len = hdr->len;
    dst->cap = hdr->len;
    return dst_buf;
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_COLLECTIONS_H */
