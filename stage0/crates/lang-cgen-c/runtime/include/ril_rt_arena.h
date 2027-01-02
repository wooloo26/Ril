/*
 * Ril Zero-GC Portable C11 Runtime — Chunked & Fixed Bump Arenas
 */

#ifndef RIL_RT_ARENA_H
#define RIL_RT_ARENA_H

#include "ril_rt_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/* --- Chunked bump arena (`Sys::Arena::{fixed, frame, scoped, current, in_region}`) --- */
static inline RilArenaChunk *ril_alloc_arena_chunk(size_t cap, RilArenaChunk *prev) {
    if (cap < 64) {
        cap = 64;
    }
    uint8_t *ptr = (uint8_t *)ril_alloc_mem(cap);
    if (ptr == NULL) {
        return NULL;
    }
    RilArenaChunk *chunk = (RilArenaChunk *)ril_alloc_mem(sizeof(RilArenaChunk));
    if (chunk == NULL) {
        ril_free_mem(ptr);
        return NULL;
    }
    chunk->prev = prev;
    chunk->ptr = ptr;
    chunk->cap = cap;
    chunk->pos = 0;
    chunk->is_static = 0;
    return chunk;
}

static inline void ril_free_arena_chunk(RilArenaChunk *chunk) {
    if (chunk != NULL && !chunk->is_static) {
        ril_free_mem(chunk->ptr);
        ril_free_mem(chunk);
    }
}

static inline uint64_t ril_sys_arena_init_static(
    RilArenaHeader *hdr,
    RilArenaChunk *chunk,
    void *buf,
    size_t cap
) {
    uintptr_t raw = (uintptr_t)buf;
    uintptr_t aligned = (raw + 7u) & ~(uintptr_t)7u;
    size_t skew = (size_t)(aligned - raw);
    size_t usable = (cap > skew) ? (cap - skew) : 0u;
    chunk->prev = NULL;
    chunk->ptr = (uint8_t *)aligned;
    chunk->cap = usable;
    chunk->pos = 0;
    chunk->is_static = 1;
    hdr->cur = chunk;
    hdr->prev_used = 0;
    hdr->total_cap = usable;
    hdr->is_static = 1;
    return ril_encode_ptr(hdr);
}

static inline uint8_t *ril_arena_alloc_aligned(RilArenaHeader *hdr, size_t size, size_t align) {
    if (hdr == NULL || hdr->cur == NULL || size == 0) {
        return NULL;
    }
    if (align < 8) {
        align = 8;
    }
    RilArenaChunk *cur = hdr->cur;
    size_t mask = align - 1u;
    if (cur->pos > SIZE_MAX - mask) {
        return NULL;
    }
    size_t aligned_pos = (cur->pos + mask) & ~mask;
    if (aligned_pos > cur->cap || size > cur->cap - aligned_pos) {
        if (hdr->is_static) {
            return NULL;
        }
        size_t next_cap = cur->cap <= SIZE_MAX / 2u ? cur->cap * 2u : SIZE_MAX;
        if (size <= SIZE_MAX - align && next_cap < size + align) {
            next_cap = size + align;
        }
        RilArenaChunk *next = ril_alloc_arena_chunk(next_cap, cur);
        if (next == NULL) {
            return NULL;
        }
        hdr->prev_used += cur->pos;
        hdr->total_cap += next->cap;
        hdr->cur = next;
        cur = next;
        aligned_pos = 0;
    }
    uint8_t *out = cur->ptr + aligned_pos;
    cur->pos = aligned_pos + size;
    return out;
}

static inline uint64_t ril_sys_arena_new(RilCoreRuntime *rt, uint64_t cap_v) {
    (void)rt;
    int64_t cap_i = ril_untag_int(cap_v);
    if (cap_i <= 0 || (uint64_t)cap_i > (uint64_t)SIZE_MAX) {
        return ril_tag_int(0);
    }
    RilArenaChunk *chunk = ril_alloc_arena_chunk((size_t)cap_i, NULL);
    if (chunk == NULL) {
        return ril_tag_int(0);
    }
    RilArenaHeader *hdr = (RilArenaHeader *)ril_alloc_mem(sizeof(RilArenaHeader));
    if (hdr == NULL) {
        ril_free_arena_chunk(chunk);
        return ril_tag_int(0);
    }
    hdr->cur = chunk;
    hdr->prev_used = 0;
    hdr->total_cap = chunk->cap;
    hdr->is_static = 0;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_arena_used(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    size_t used = hdr->prev_used + (hdr->cur != NULL ? hdr->cur->pos : 0);
    return ril_tag_int((int64_t)used);
}

static inline uint64_t ril_sys_arena_cap(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    return ril_tag_int((int64_t)hdr->total_cap);
}

static inline uint64_t ril_sys_arena_free(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr != NULL && !hdr->is_static) {
        RilArenaChunk *cur = hdr->cur;
        while (cur != NULL) {
            RilArenaChunk *prev = cur->prev;
            ril_free_arena_chunk(cur);
            cur = prev;
        }
        ril_free_mem(hdr);
    }
    return RIL_TAG_UNIT;
}

static inline bool ril_is_owned_by_arena(uint64_t val, const RilArenaHeader *arena) {
    if (val == 0 || (val & 7u) != 0 || arena == NULL) {
        return false;
    }
    uintptr_t addr = (uintptr_t)val;
    bool in_chunk = false;
    const RilArenaChunk *cur = arena->cur;
    while (cur != NULL) {
        if (cur->ptr != NULL && cur->pos >= sizeof(RilHeader)) {
            uintptr_t start = (uintptr_t)cur->ptr;
            uintptr_t end = start + cur->pos;
            if (addr >= start && addr + sizeof(RilHeader) <= end) {
                in_chunk = true;
                break;
            }
        }
        cur = cur->prev;
    }
    if (!in_chunk) {
        return false;
    }
    const RilHeader *hdr = (const RilHeader *)(uintptr_t)val;
    return (hdr->flags & RIL_FLAG_ARENA) != 0 && (const void *)hdr->next == (const void *)arena;
}

static inline bool ril_arena_evacuate(
    uint64_t val,
    const RilArenaHeader *src_arena,
    RilArenaHeader *dst_arena,
    uint64_t *out_val
) {
    if (!ril_is_owned_by_arena(val, src_arena)) {
        *out_val = val;
        return true;
    }
    const RilHeader *hdr = (const RilHeader *)(uintptr_t)val;
    if (hdr->kind == RIL_KIND_F64) {
        const RilF64Box *s = (const RilF64Box *)(uintptr_t)val;
        uint8_t *raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilF64Box), 8u);
        if (raw == NULL) {
            return false;
        }
        RilF64Box *d = (RilF64Box *)(void *)raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->value = s->value;
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    if (hdr->kind == RIL_KIND_TAG1) {
        const RilTag1 *s = (const RilTag1 *)(uintptr_t)val;
        uint64_t payload = 0;
        if (!ril_arena_evacuate(s->payload, src_arena, dst_arena, &payload)) {
            return false;
        }
        uint8_t *raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilTag1), 8u);
        if (raw == NULL) {
            return false;
        }
        RilTag1 *d = (RilTag1 *)(void *)raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->payload = payload;
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    if (hdr->kind == RIL_KIND_TAG2) {
        const RilTag2 *s = (const RilTag2 *)(uintptr_t)val;
        uint64_t a = 0;
        uint64_t b = 0;
        if (!ril_arena_evacuate(s->a, src_arena, dst_arena, &a) ||
            !ril_arena_evacuate(s->b, src_arena, dst_arena, &b)) {
            return false;
        }
        uint8_t *raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilTag2), 8u);
        if (raw == NULL) {
            return false;
        }
        RilTag2 *d = (RilTag2 *)(void *)raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->a = a;
        d->b = b;
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    if (hdr->kind == RIL_KIND_RECORD || hdr->kind == RIL_KIND_TUPLE || hdr->kind == RIL_KIND_TAG_N) {
        const RilSeqHeader *s = (const RilSeqHeader *)(uintptr_t)val;
        size_t total = sizeof(RilSeqHeader) + s->len * sizeof(uint64_t);
        uint8_t *raw = ril_arena_alloc_aligned(dst_arena, total, 8u);
        if (raw == NULL) {
            return false;
        }
        RilSeqHeader *d = (RilSeqHeader *)(void *)raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->len = s->len;
        const uint64_t *si = (const uint64_t *)(const void *)((const uint8_t *)s + sizeof(RilSeqHeader));
        uint64_t *di = (uint64_t *)(void *)(raw + sizeof(RilSeqHeader));
        for (size_t i = 0; i < s->len; i++) {
            uint64_t elem = 0;
            if (!ril_arena_evacuate(si[i], src_arena, dst_arena, &elem)) {
                return false;
            }
            di[i] = elem;
        }
        *out_val = (uint64_t)(uintptr_t)raw;
        return true;
    }
    if (hdr->kind == RIL_KIND_ARRAY) {
        const RilRawVec *s = (const RilRawVec *)(uintptr_t)val;
        uint8_t *hdr_raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilRawVec), 8u);
        if (hdr_raw == NULL) return false;
        RilRawVec *d = (RilRawVec *)(void *)hdr_raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->len = s->len;
        d->cap = s->len;
        if (s->len == 0u) {
            d->ptr = NULL;
        } else {
            if (s->len > SIZE_MAX / sizeof(uint64_t)) return false;
            uint8_t *data_raw = ril_arena_alloc_aligned(dst_arena, s->len * sizeof(uint64_t), 8u);
            if (data_raw == NULL) return false;
            uint64_t *di = (uint64_t *)(void *)data_raw;
            for (size_t i = 0u; i < s->len; i++) {
                uint64_t elem = 0u;
                if (!ril_arena_evacuate(s->ptr[i], src_arena, dst_arena, &elem)) return false;
                di[i] = elem;
            }
            d->ptr = di;
        }
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    if (hdr->kind == RIL_KIND_FLOAT_ARRAY) {
        const RilF64Vec *s = (const RilF64Vec *)(uintptr_t)val;
        uint8_t *hdr_raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilF64Vec), 8u);
        if (hdr_raw == NULL) return false;
        RilF64Vec *d = (RilF64Vec *)(void *)hdr_raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->len = s->len;
        d->cap = s->len;
        if (s->len == 0u) {
            d->ptr = NULL;
        } else {
            if (s->len > SIZE_MAX / sizeof(double)) return false;
            uint8_t *data_raw = ril_arena_alloc_aligned(dst_arena, s->len * sizeof(double), 8u);
            if (data_raw == NULL) return false;
            ril_memcpy(data_raw, s->ptr, s->len * sizeof(double));
            d->ptr = (double *)(void *)data_raw;
        }
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    if (hdr->kind == RIL_KIND_PACKED_ARRAY) {
        const RilRawVec *s = (const RilRawVec *)(uintptr_t)val;
        size_t es = ril_packed_elem_size(s->header.aux);
        uint8_t *hdr_raw = ril_arena_alloc_aligned(dst_arena, sizeof(RilRawVec), 8u);
        if (hdr_raw == NULL) return false;
        RilRawVec *d = (RilRawVec *)(void *)hdr_raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->len = s->len;
        d->cap = s->len;
        if (s->len == 0u) {
            d->ptr = NULL;
        } else {
            if (s->len > SIZE_MAX / es) return false;
            uint8_t *data_raw = ril_arena_alloc_aligned(dst_arena, s->len * es, 8u);
            if (data_raw == NULL) return false;
            ril_memcpy(data_raw, s->ptr, s->len * es);
            d->ptr = (uint64_t *)(void *)data_raw;
        }
        *out_val = (uint64_t)(uintptr_t)d;
        return true;
    }
    *out_val = val;
    return true;
}

static inline uint64_t ril_arena_scope_enter_ex(
    RilCoreRuntime *rt,
    uint64_t arena_handle,
    uint8_t free_on_abort
) {
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(arena_handle);
    if (hdr == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return 0;
    }
    RilArenaHeader *prev_active = rt->active_arena;
    RilArenaChunk *saved_cur = hdr->cur;
    size_t saved_pos = saved_cur->pos;
    size_t saved_prev_used = hdr->prev_used;
    size_t saved_total_cap = hdr->total_cap;
    uint8_t *raw = ril_arena_alloc_aligned(hdr, sizeof(RilArenaScopeFrame), 8u);
    if (raw == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return 0;
    }
    RilArenaScopeFrame *frame = (RilArenaScopeFrame *)(void *)raw;
    frame->prev_active_arena = prev_active;
    frame->arena_hdr = hdr;
    frame->saved_cur = saved_cur;
    frame->saved_pos = saved_pos;
    frame->saved_prev_used = saved_prev_used;
    frame->saved_total_cap = saved_total_cap;
    frame->free_on_abort = free_on_abort;
    rt->active_arena = hdr;
    return (uint64_t)(uintptr_t)frame;
}

static inline uint64_t ril_arena_scope_enter(RilCoreRuntime *rt, uint64_t arena_handle) {
    return ril_arena_scope_enter_ex(rt, arena_handle, 0u);
}

static inline uint64_t ril_arena_fixed_enter(
    RilCoreRuntime *rt,
    uint64_t state_buf,
    uint64_t backing
) {
    if (state_buf == 0 || (state_buf & 7u) != 0) {
        return 0;
    }
    uint8_t *raw_ptr = NULL;
    size_t raw_len = 0u;
    if (ril_is_small_int(backing)) {
        RilSysBufHeader *bh = (RilSysBufHeader *)ril_decode_ptr(backing);
        if (bh != NULL && bh->elem_size == 1u && bh->ptr != NULL) {
            raw_ptr = bh->ptr;
            raw_len = bh->len;
        }
    } else if (backing != 0 && (backing & 7u) == 0) {
        const RilHeader *h = (const RilHeader *)(uintptr_t)backing;
        if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
            RilRawVec *v = (RilRawVec *)(uintptr_t)backing;
            if (v->ptr != NULL && v->len > 0u) {
                raw_ptr = (uint8_t *)(void *)v->ptr;
                raw_len = v->len;
            }
        } else if (h->kind == RIL_KIND_ARRAY) {
            RilRawVec *v = (RilRawVec *)(uintptr_t)backing;
            if (v->ptr != NULL && v->len > 0u) {
                raw_ptr = (uint8_t *)(void *)v->ptr;
                raw_len = v->len * sizeof(uint64_t);
            }
        }
    }
    uint8_t *aligned_ptr = NULL;
    size_t usable = 0u;
    if (raw_ptr != NULL && raw_len > 0u) {
        uintptr_t addr = (uintptr_t)raw_ptr;
        uintptr_t aligned = (addr + 7u) & ~(uintptr_t)7u;
        size_t skew = (size_t)(aligned - addr);
        if (raw_len > skew) {
            aligned_ptr = (uint8_t *)aligned;
            usable = raw_len - skew;
        }
    }
    RilArenaFixedState *st = (RilArenaFixedState *)(uintptr_t)state_buf;
    st->chunk.prev = NULL;
    st->chunk.ptr = aligned_ptr;
    st->chunk.cap = usable;
    st->chunk.pos = 0u;
    st->chunk.is_static = 1u;
    st->header.cur = &st->chunk;
    st->header.prev_used = 0u;
    st->header.total_cap = usable;
    st->header.is_static = 1u;
    st->frame.prev_active_arena = rt->active_arena;
    st->frame.arena_hdr = &st->header;
    st->frame.saved_cur = &st->chunk;
    st->frame.saved_pos = 0u;
    st->frame.saved_prev_used = 0u;
    st->frame.saved_total_cap = usable;
    st->frame.free_on_abort = 0u;
    rt->active_arena = &st->header;
    return (uint64_t)(uintptr_t)&st->frame;
}

static inline uint64_t ril_arena_scoped_enter(RilCoreRuntime *rt, uint64_t cap_v) {
    uint64_t h = ril_sys_arena_new(rt, cap_v);
    if (h == ril_tag_int(0)) {
        rt->unwinding = RIL_UNWIND_OOM;
        return 0;
    }
    uint64_t tok = ril_arena_scope_enter_ex(rt, h, 1u);
    if (tok == 0) {
        ril_sys_arena_free(rt, h);
    }
    return tok;
}

static inline uint64_t ril_arena_scope_abort(RilCoreRuntime *rt, uint64_t token) {
    if (token == 0 || (token & 7u) != 0) {
        return RIL_TAG_UNIT;
    }
    RilArenaScopeFrame frame = *(const RilArenaScopeFrame *)(uintptr_t)token;
    rt->active_arena = frame.prev_active_arena;
    RilArenaHeader *h = frame.arena_hdr;
    while (h->cur != NULL && h->cur != frame.saved_cur) {
        RilArenaChunk *overflow = h->cur;
        h->cur = overflow->prev;
        ril_free_arena_chunk(overflow);
    }
    if (frame.saved_cur != NULL) {
        frame.saved_cur->pos = frame.saved_pos;
    }
    h->prev_used = frame.saved_prev_used;
    h->total_cap = frame.saved_total_cap;
    if (frame.free_on_abort) {
        ril_sys_arena_free(rt, ril_encode_ptr(h));
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_arena_scope_exit(RilCoreRuntime *rt, uint64_t token, uint64_t ret_val) {
    uint64_t out = ret_val;
    bool ok = true;
    if (token != 0 && (token & 7u) == 0) {
        const RilArenaScopeFrame *frame = (const RilArenaScopeFrame *)(uintptr_t)token;
        if (frame->prev_active_arena != NULL && ril_is_owned_by_arena(ret_val, frame->arena_hdr)) {
            ok = ril_arena_evacuate(ret_val, frame->arena_hdr, frame->prev_active_arena, &out);
        }
        ril_arena_scope_abort(rt, token);
    }
    if (!ok) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    return out;
}

static inline uint64_t ril_arena_current(RilCoreRuntime *rt) {
    return ril_encode_ptr(rt->active_arena);
}

static inline uint64_t ril_arena_in_region_enter(RilCoreRuntime *rt, uint64_t token) {
    RilArenaHeader *prev = rt->active_arena;
    rt->active_arena = (RilArenaHeader *)ril_decode_ptr(token);
    return ril_encode_ptr(prev);
}

static inline uint64_t ril_arena_in_region_exit(RilCoreRuntime *rt, uint64_t saved_prev) {
    rt->active_arena = (RilArenaHeader *)ril_decode_ptr(saved_prev);
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_arena_take_oom(RilCoreRuntime *rt) {
    if (rt->unwinding == RIL_UNWIND_OOM) {
        rt->unwinding = RIL_UNWIND_NONE;
        return RIL_TAG_TRUE;
    }
    return RIL_TAG_FALSE;
}

static inline uint64_t ril_arena_array_with_capacity(RilCoreRuntime *rt, uint64_t cap_v) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    int64_t cap_i = ril_untag_int(cap_v);
    size_t cap = cap_i > 0 ? (size_t)cap_i : 0u;
    uint64_t *data_ptr = NULL;
    if (cap > 0u) {
        if (cap > SIZE_MAX / sizeof(uint64_t)) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw_data = ril_arena_alloc_aligned(rt->active_arena, cap * sizeof(uint64_t), 8u);
        if (raw_data == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        data_ptr = (uint64_t *)(void *)raw_data;
    }
    uint8_t *raw_hdr = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilRawVec), 8u);
    if (raw_hdr == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilRawVec *v = (RilRawVec *)(void *)raw_hdr;
    v->header.next = (uint8_t *)(void *)rt->active_arena;
    v->header.kind = RIL_KIND_ARRAY;
    v->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    v->header.age = 0;
    v->header.aux = 0;
    v->ptr = data_ptr;
    v->len = 0;
    v->cap = cap;
    return (uint64_t)(uintptr_t)v;
}

static inline uint64_t ril_arena_array_new(RilCoreRuntime *rt) {
    return ril_arena_array_with_capacity(rt, ril_tag_int(0));
}

static inline uint64_t ril_arena_f64_array_with_capacity(RilCoreRuntime *rt, uint64_t cap_v) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    int64_t cap_i = ril_untag_int(cap_v);
    size_t cap = cap_i > 0 ? (size_t)cap_i : 0u;
    double *data_ptr = NULL;
    if (cap > 0u) {
        if (cap > SIZE_MAX / sizeof(double)) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw_data = ril_arena_alloc_aligned(rt->active_arena, cap * sizeof(double), 8u);
        if (raw_data == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        data_ptr = (double *)(void *)raw_data;
    }
    uint8_t *raw_hdr = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilF64Vec), 8u);
    if (raw_hdr == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilF64Vec *v = (RilF64Vec *)(void *)raw_hdr;
    v->header.next = (uint8_t *)(void *)rt->active_arena;
    v->header.kind = RIL_KIND_FLOAT_ARRAY;
    v->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    v->header.age = 0;
    v->header.aux = 0;
    v->ptr = data_ptr;
    v->len = 0;
    v->cap = cap;
    return (uint64_t)(uintptr_t)v;
}

static inline uint64_t ril_arena_f64_array_new(RilCoreRuntime *rt) {
    return ril_arena_f64_array_with_capacity(rt, ril_tag_int(0));
}

static inline uint64_t ril_arena_raw64_array_with_capacity(
    RilCoreRuntime *rt,
    uint64_t elem_kind,
    uint64_t cap_v
) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    int64_t cap_i = ril_untag_int(cap_v);
    size_t cap = cap_i > 0 ? (size_t)cap_i : 0u;
    size_t es = ril_packed_elem_size((uint32_t)elem_kind);
    uint64_t *data_ptr = NULL;
    if (cap > 0u) {
        if (cap > SIZE_MAX / es) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        uint8_t *raw_data = ril_arena_alloc_aligned(rt->active_arena, cap * es, 8u);
        if (raw_data == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        data_ptr = (uint64_t *)(void *)raw_data;
    }
    uint8_t *raw_hdr = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilRawVec), 8u);
    if (raw_hdr == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilRawVec *v = (RilRawVec *)(void *)raw_hdr;
    v->header.next = (uint8_t *)(void *)rt->active_arena;
    v->header.kind = RIL_KIND_PACKED_ARRAY;
    v->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    v->header.age = 0;
    v->header.aux = (uint32_t)elem_kind;
    v->ptr = data_ptr;
    v->len = 0;
    v->cap = cap;
    return (uint64_t)(uintptr_t)v;
}

static inline uint64_t ril_arena_raw64_array_new(RilCoreRuntime *rt, uint64_t elem_kind) {
    return ril_arena_raw64_array_with_capacity(rt, elem_kind, ril_tag_int(0));
}

static inline uint64_t ril_arena_record_new(RilCoreRuntime *rt, uint64_t shape, uint64_t len) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    size_t n = (size_t)len;
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8u);
    if (raw == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_RECORD;
    h->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = (uint32_t)shape;
    h->len = n;
    ril_memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

static inline uint64_t ril_arena_tuple_new(RilCoreRuntime *rt, uint64_t len) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    size_t n = (size_t)len;
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8u);
    if (raw == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_TUPLE;
    h->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = 0;
    h->len = n;
    ril_memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

static inline uint64_t ril_arena_box_f64(RilCoreRuntime *rt, double val) {
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilF64Box), 8u);
    if (raw == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilF64Box *box = (RilF64Box *)(void *)raw;
    box->header.next = (uint8_t *)(void *)rt->active_arena;
    box->header.kind = RIL_KIND_F64;
    box->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    box->header.age = 0;
    box->header.aux = 0;
    box->value = val;
    return (uint64_t)(uintptr_t)box;
}

static inline uint64_t ril_arena_tag_new(RilCoreRuntime *rt, uint64_t tag_id, uint64_t len) {
    size_t n = (size_t)len;
    if (n == 0u) {
        return (tag_id << 3) | RIL_UNIT_TAG_BITS;
    }
    if (rt->active_arena == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    if (n == 1u) {
        uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilTag1), 8u);
        if (raw == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        RilTag1 *t = (RilTag1 *)(void *)raw;
        t->header.next = (uint8_t *)(void *)rt->active_arena;
        t->header.kind = RIL_KIND_TAG1;
        t->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
        t->header.age = 0;
        t->header.aux = (uint32_t)tag_id;
        t->payload = RIL_TAG_UNIT;
        return (uint64_t)(uintptr_t)t;
    }
    if (n == 2u) {
        uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, sizeof(RilTag2), 8u);
        if (raw == NULL) {
            rt->unwinding = RIL_UNWIND_OOM;
            return RIL_TAG_UNIT;
        }
        RilTag2 *t = (RilTag2 *)(void *)raw;
        t->header.next = (uint8_t *)(void *)rt->active_arena;
        t->header.kind = RIL_KIND_TAG2;
        t->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
        t->header.age = 0;
        t->header.aux = (uint32_t)tag_id;
        t->a = RIL_TAG_UNIT;
        t->b = RIL_TAG_UNIT;
        return (uint64_t)(uintptr_t)t;
    }
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8u);
    if (raw == NULL) {
        rt->unwinding = RIL_UNWIND_OOM;
        return RIL_TAG_UNIT;
    }
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_TAG_N;
    h->header.flags = RIL_FLAG_UNMANAGED | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = (uint32_t)tag_id;
    h->len = n;
    ril_memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_ARENA_H */
