/*
 * Ril Zero-GC Portable C11 Runtime — Manual Non-GC Sys::Buffer
 */

#ifndef RIL_RT_SYS_BUF_H
#define RIL_RT_SYS_BUF_H

#include "ril_rt_core.h"

#ifdef __cplusplus
extern "C" {
#endif

/* --- Manual non-GC Sys::Buf implementation --- */
static inline uint64_t ril_sys_buf_alloc(
    RilCoreRuntime *rt,
    uint64_t count_val,
    uint64_t init,
    uint64_t elem_size_val,
    uint64_t elem_kind_val
) {
    (void)rt;
    int64_t count = ril_untag_int(count_val);
    if (count < 0) {
        return ril_tag_int(0);
    }
    int64_t raw_size = ril_untag_int(elem_size_val);
    int64_t raw_kind = ril_untag_int(elem_kind_val);
    if (raw_size <= 0 || raw_kind < 0 || raw_kind > 6) {
        return ril_tag_int(0);
    }
    uint32_t elem_size = (uint32_t)raw_size;
    uint16_t elem_kind = (uint16_t)raw_kind;
    if (elem_kind == 3u) {
        if (elem_size < 8u || (elem_size % 8u) != 0u || elem_size > 512u) {
            return ril_tag_int(0);
        }
    } else if (elem_size != 1u && elem_size != 2u && elem_size != 4u && elem_size != 8u) {
        return ril_tag_int(0);
    }
    size_t len = (size_t)count;
    if (len == 0u) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_alloc_mem(sizeof(RilSysBufHeader));
        if (hdr == NULL) {
            return ril_tag_int(0);
        }
        hdr->ptr = NULL;
        hdr->len = 0u;
        hdr->elem_size = elem_size;
        hdr->elem_kind = elem_kind;
        hdr->flags = 0u;
        return ril_encode_ptr(hdr);
    }
    if ((uint64_t)count > (uint64_t)SIZE_MAX / (uint64_t)elem_size) {
        return ril_tag_int(0);
    }
    uint8_t *data = (uint8_t *)ril_alloc_mem(len * (size_t)elem_size);
    if (data == NULL) {
        return ril_tag_int(0);
    }
    if (elem_kind == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)init + sizeof(RilSeqHeader);
        for (size_t i = 0; i < len; i++) {
            ril_memcpy(data + i * (size_t)elem_size, src, (size_t)elem_size);
        }
    } else if (elem_size == 1u) {
        uint8_t raw = (uint8_t)ril_untag_int(init);
        ril_memset(data, raw, len);
    } else if (elem_size == 2u) {
        uint16_t raw = (uint16_t)ril_untag_int(init);
        uint16_t *dst = (uint16_t *)(void *)data;
        for (size_t i = 0; i < len; i++) {
            dst[i] = raw;
        }
    } else if (elem_size == 4u) {
        uint32_t raw = (elem_kind == 6u) ? (uint32_t)(init >> 32) : (uint32_t)ril_untag_int(init);
        uint32_t *dst = (uint32_t *)(void *)data;
        for (size_t i = 0; i < len; i++) {
            dst[i] = raw;
        }
    } else {
        uint64_t *dst = (uint64_t *)(void *)data;
        for (size_t i = 0; i < len; i++) {
            dst[i] = init;
        }
    }
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_alloc_mem(sizeof(RilSysBufHeader));
    if (hdr == NULL) {
        ril_free_mem(data);
        return ril_tag_int(0);
    }
    hdr->ptr = data;
    hdr->len = len;
    hdr->elem_size = elem_size;
    hdr->elem_kind = elem_kind;
    hdr->flags = 0u;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_buf_alloc_f64(RilCoreRuntime *rt, uint64_t count_val, double init) {
    (void)rt;
    int64_t count = ril_untag_int(count_val);
    if (count < 0) {
        return ril_tag_int(0);
    }
    size_t len = (size_t)count;
    if (len == 0u) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_alloc_mem(sizeof(RilSysBufHeader));
        if (hdr == NULL) {
            return ril_tag_int(0);
        }
        hdr->ptr = NULL;
        hdr->len = 0u;
        hdr->elem_size = 8u;
        hdr->elem_kind = 2u;
        hdr->flags = 0u;
        return ril_encode_ptr(hdr);
    }
    if ((uint64_t)count > (uint64_t)SIZE_MAX / (uint64_t)sizeof(double)) {
        return ril_tag_int(0);
    }
    double *data = (double *)ril_alloc_mem(len * sizeof(double));
    if (data == NULL) {
        return ril_tag_int(0);
    }
    for (size_t i = 0; i < len; i++) {
        data[i] = init;
    }
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_alloc_mem(sizeof(RilSysBufHeader));
    if (hdr == NULL) {
        ril_free_mem(data);
        return ril_tag_int(0);
    }
    hdr->ptr = (uint8_t *)(void *)data;
    hdr->len = len;
    hdr->elem_size = 8u;
    hdr->elem_kind = 2u;
    hdr->flags = 0u;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_buf_free(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr != NULL && (hdr->flags & RIL_BUF_FLAG_EXTERNAL) == 0u) {
        if (hdr->ptr != NULL) {
            ril_free_mem(hdr->ptr);
        }
        ril_free_mem(hdr);
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_len(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    return ril_tag_int((int64_t)hdr->len);
}

static inline uint64_t ril_sys_buf_get(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t i = (size_t)idx;
    if (hdr->elem_size == 1u) {
        uint8_t raw = hdr->ptr[i];
        return ril_tag_int(hdr->elem_kind == 1u ? (int64_t)(int8_t)raw : (int64_t)raw);
    }
    if (hdr->elem_size == 2u) {
        uint16_t raw = ((const uint16_t *)(const void *)hdr->ptr)[i];
        return ril_tag_int(hdr->elem_kind == 1u ? (int64_t)(int16_t)raw : (int64_t)raw);
    }
    if (hdr->elem_size == 4u) {
        uint32_t raw = ((const uint32_t *)(const void *)hdr->ptr)[i];
        if (hdr->elem_kind == 6u) {
            return (((uint64_t)raw) << 32) | RIL_TAG_F32;
        }
        return ril_tag_int(hdr->elem_kind == 1u ? (int64_t)(int32_t)raw : (int64_t)raw);
    }
    return ((const uint64_t *)(const void *)hdr->ptr)[i];
}

static inline uint64_t ril_sys_buf_set(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t i = (size_t)idx;
    if (hdr->elem_kind == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)val + sizeof(RilSeqHeader);
        ril_memcpy(hdr->ptr + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
    } else if (hdr->elem_size == 1u) {
        hdr->ptr[i] = (uint8_t)ril_untag_int(val);
    } else if (hdr->elem_size == 2u) {
        ((uint16_t *)(void *)hdr->ptr)[i] = (uint16_t)ril_untag_int(val);
    } else if (hdr->elem_size == 4u) {
        ((uint32_t *)(void *)hdr->ptr)[i] = (hdr->elem_kind == 6u) ? (uint32_t)(val >> 32) : (uint32_t)ril_untag_int(val);
    } else {
        ((uint64_t *)(void *)hdr->ptr)[i] = val;
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_get_word(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return 0u;
    }
    size_t words = (size_t)hdr->elem_size / 8u;
    if (word_idx >= (uint64_t)words) {
        return 0u;
    }
    const uint64_t *slot = (const uint64_t *)(const void *)(hdr->ptr + (size_t)idx * (size_t)hdr->elem_size);
    return slot[(size_t)word_idx];
}

static inline double ril_sys_buf_get_word_f64(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx) {
    return ril_u64_to_f64(ril_sys_buf_get_word(rt, handle, idx_val, word_idx));
}

static inline uint64_t ril_sys_buf_set_word(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t words = (size_t)hdr->elem_size / 8u;
    if (word_idx < (uint64_t)words) {
        uint64_t *slot = (uint64_t *)(void *)(hdr->ptr + (size_t)idx * (size_t)hdr->elem_size);
        slot[(size_t)word_idx] = val;
    }
    return RIL_TAG_UNIT;
}

static inline double ril_sys_buf_get_f64(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return 0.0;
    }
    return ((const double *)(const void *)hdr->ptr)[(size_t)idx];
}

static inline uint64_t ril_sys_buf_set_f64(RilCoreRuntime *rt, uint64_t handle, uint64_t idx_val, double val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (uint64_t)idx >= (uint64_t)hdr->len) {
        return RIL_TAG_UNIT;
    }
    ((double *)(void *)hdr->ptr)[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_fill(RilCoreRuntime *rt, uint64_t handle, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL || hdr->len == 0u || hdr->ptr == NULL) {
        return RIL_TAG_UNIT;
    }
    if (hdr->elem_kind == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)val + sizeof(RilSeqHeader);
        for (size_t i = 0; i < hdr->len; i++) {
            ril_memcpy(hdr->ptr + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
        }
    } else if (hdr->elem_size == 1u) {
        ril_memset(hdr->ptr, (uint8_t)ril_untag_int(val), hdr->len);
    } else if (hdr->elem_size == 2u) {
        uint16_t raw = (uint16_t)ril_untag_int(val);
        uint16_t *dst = (uint16_t *)(void *)hdr->ptr;
        for (size_t i = 0; i < hdr->len; i++) {
            dst[i] = raw;
        }
    } else if (hdr->elem_size == 4u) {
        uint32_t raw = (hdr->elem_kind == 6u) ? (uint32_t)(val >> 32) : (uint32_t)ril_untag_int(val);
        uint32_t *dst = (uint32_t *)(void *)hdr->ptr;
        for (size_t i = 0; i < hdr->len; i++) {
            dst[i] = raw;
        }
    } else {
        uint64_t *dst = (uint64_t *)(void *)hdr->ptr;
        for (size_t i = 0; i < hdr->len; i++) {
            dst[i] = val;
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_fill_f64(RilCoreRuntime *rt, uint64_t handle, double val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL || hdr->len == 0u || hdr->ptr == NULL) {
        return RIL_TAG_UNIT;
    }
    double *dst = (double *)(void *)hdr->ptr;
    for (size_t i = 0; i < hdr->len; i++) {
        dst[i] = val;
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_copy_from(
    RilCoreRuntime *rt,
    uint64_t dst_h,
    uint64_t dst_off_v,
    uint64_t src_h,
    uint64_t src_off_v,
    uint64_t count_v
) {
    (void)rt;
    RilSysBufHeader *dst = (RilSysBufHeader *)ril_decode_ptr(dst_h);
    RilSysBufHeader *src = (RilSysBufHeader *)ril_decode_ptr(src_h);
    int64_t dst_off = ril_untag_int(dst_off_v);
    int64_t src_off = ril_untag_int(src_off_v);
    int64_t count = ril_untag_int(count_v);
    if (dst == NULL || src == NULL || dst_off < 0 || src_off < 0 || count < 0) {
        return RIL_TAG_FALSE;
    }
    if (dst->elem_size != src->elem_size || dst->elem_kind != src->elem_kind) {
        return RIL_TAG_FALSE;
    }
    if ((uint64_t)dst_off > (uint64_t)dst->len ||
        (uint64_t)count > (uint64_t)dst->len - (uint64_t)dst_off ||
        (uint64_t)src_off > (uint64_t)src->len ||
        (uint64_t)count > (uint64_t)src->len - (uint64_t)src_off) {
        return RIL_TAG_FALSE;
    }
    size_t d_off = (size_t)dst_off;
    size_t s_off = (size_t)src_off;
    size_t n = (size_t)count;
    if (n > 0) {
        size_t es = (size_t)dst->elem_size;
        ril_memmove(dst->ptr + d_off * es, src->ptr + s_off * es, n * es);
    }
    return RIL_TAG_TRUE;
}

static inline uint64_t ril_sys_buf_copy_within(
    RilCoreRuntime *rt,
    uint64_t handle,
    uint64_t src_off_v,
    uint64_t dst_off_v,
    uint64_t count_v
) {
    return ril_sys_buf_copy_from(rt, handle, dst_off_v, handle, src_off_v, count_v);
}

static inline uint64_t ril_sys_buf_equal(
    RilCoreRuntime *rt,
    uint64_t a_h,
    uint64_t b_h,
    uint64_t f64_mask
) {
    (void)rt;
    RilSysBufHeader *a = (RilSysBufHeader *)ril_decode_ptr(a_h);
    RilSysBufHeader *b = (RilSysBufHeader *)ril_decode_ptr(b_h);
    if (a == NULL || b == NULL) {
        return RIL_TAG_FALSE;
    }
    if (a->len != b->len || a->elem_size != b->elem_size || a->elem_kind != b->elem_kind) {
        return RIL_TAG_FALSE;
    }
    if (a->len == 0u) {
        return RIL_TAG_TRUE;
    }
    if (a->elem_kind == 2u) {
        const double *da = (const double *)(const void *)a->ptr;
        const double *db = (const double *)(const void *)b->ptr;
        for (size_t i = 0; i < a->len; i++) {
            if (!(da[i] == db[i])) {
                return RIL_TAG_FALSE;
            }
        }
        return RIL_TAG_TRUE;
    }
    if (a->elem_kind == 6u) {
        const float *fa = (const float *)(const void *)a->ptr;
        const float *fb = (const float *)(const void *)b->ptr;
        for (size_t i = 0; i < a->len; i++) {
            if (!(fa[i] == fb[i])) {
                return RIL_TAG_FALSE;
            }
        }
        return RIL_TAG_TRUE;
    }
    if (a->elem_kind == 3u) {
        size_t words = (size_t)a->elem_size / 8u;
        const uint64_t *wa = (const uint64_t *)(const void *)a->ptr;
        const uint64_t *wb = (const uint64_t *)(const void *)b->ptr;
        for (size_t i = 0; i < a->len; i++) {
            size_t base = i * words;
            for (size_t w = 0; w < words; w++) {
                uint64_t va = wa[base + w];
                uint64_t vb = wb[base + w];
                if (w < 64u && ((f64_mask >> w) & UINT64_C(1)) != UINT64_C(0)) {
                    if (!(ril_u64_to_f64(va) == ril_u64_to_f64(vb))) {
                        return RIL_TAG_FALSE;
                    }
                } else if (ril_is_f32(va) && ril_is_f32(vb)) {
                    if (!(ril_untag_f32(va) == ril_untag_f32(vb))) {
                        return RIL_TAG_FALSE;
                    }
                } else if (va != vb) {
                    return RIL_TAG_FALSE;
                }
            }
        }
        return RIL_TAG_TRUE;
    }
    size_t bytes = a->len * (size_t)a->elem_size;
    return (ril_memcmp(a->ptr, b->ptr, bytes) == 0) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_sys_buf_resize(RilCoreRuntime *rt, uint64_t handle, uint64_t new_len_v, uint64_t fill) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t new_len_i = ril_untag_int(new_len_v);
    if (hdr == NULL || (hdr->flags & RIL_BUF_FLAG_EXTERNAL) != 0u || new_len_i < 0) {
        return RIL_TAG_FALSE;
    }
    size_t new_len = (size_t)new_len_i;
    size_t old_len = hdr->len;
    if (new_len == old_len) {
        return RIL_TAG_TRUE;
    }
    if (new_len == 0u) {
        if (hdr->ptr != NULL) {
            ril_free_mem(hdr->ptr);
        }
        hdr->ptr = NULL;
        hdr->len = 0u;
        return RIL_TAG_TRUE;
    }
    if ((uint64_t)new_len_i > (uint64_t)SIZE_MAX / (uint64_t)hdr->elem_size) {
        return RIL_TAG_FALSE;
    }
    uint8_t *next = (hdr->ptr == NULL)
        ? (uint8_t *)ril_alloc_mem(new_len * (size_t)hdr->elem_size)
        : (uint8_t *)ril_realloc_mem(hdr->ptr, new_len * (size_t)hdr->elem_size);
    if (next == NULL) {
        return RIL_TAG_FALSE;
    }
    hdr->ptr = next;
    hdr->len = new_len;
    if (new_len > old_len) {
        if (hdr->elem_kind == 3u) {
            const uint8_t *src = (const uint8_t *)(uintptr_t)fill + sizeof(RilSeqHeader);
            for (size_t i = old_len; i < new_len; i++) {
                ril_memcpy(next + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
            }
        } else if (hdr->elem_size == 1u) {
            ril_memset(next + old_len, (uint8_t)ril_untag_int(fill), new_len - old_len);
        } else if (hdr->elem_size == 2u) {
            uint16_t raw = (uint16_t)ril_untag_int(fill);
            uint16_t *dst = (uint16_t *)(void *)next;
            for (size_t i = old_len; i < new_len; i++) {
                dst[i] = raw;
            }
        } else if (hdr->elem_size == 4u) {
            uint32_t raw = (hdr->elem_kind == 6u) ? (uint32_t)(fill >> 32) : (uint32_t)ril_untag_int(fill);
            uint32_t *dst = (uint32_t *)(void *)next;
            for (size_t i = old_len; i < new_len; i++) {
                dst[i] = raw;
            }
        } else {
            uint64_t *dst = (uint64_t *)(void *)next;
            for (size_t i = old_len; i < new_len; i++) {
                dst[i] = fill;
            }
        }
    }
    return RIL_TAG_TRUE;
}

static inline uint64_t ril_sys_buf_resize_f64(RilCoreRuntime *rt, uint64_t handle, uint64_t new_len_v, double fill) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t new_len_i = ril_untag_int(new_len_v);
    if (hdr == NULL || (hdr->flags & RIL_BUF_FLAG_EXTERNAL) != 0u || new_len_i < 0) {
        return RIL_TAG_FALSE;
    }
    size_t new_len = (size_t)new_len_i;
    size_t old_len = hdr->len;
    if (new_len == old_len) {
        return RIL_TAG_TRUE;
    }
    if (new_len == 0u) {
        if (hdr->ptr != NULL) {
            ril_free_mem(hdr->ptr);
        }
        hdr->ptr = NULL;
        hdr->len = 0u;
        return RIL_TAG_TRUE;
    }
    if ((uint64_t)new_len_i > (uint64_t)SIZE_MAX / (uint64_t)sizeof(double)) {
        return RIL_TAG_FALSE;
    }
    double *next = (hdr->ptr == NULL)
        ? (double *)ril_alloc_mem(new_len * sizeof(double))
        : (double *)ril_realloc_mem(hdr->ptr, new_len * sizeof(double));
    if (next == NULL) {
        return RIL_TAG_FALSE;
    }
    hdr->ptr = (uint8_t *)(void *)next;
    hdr->len = new_len;
    for (size_t i = old_len; i < new_len; i++) {
        next[i] = fill;
    }
    return RIL_TAG_TRUE;
}

static inline uint64_t ril_sys_buf_split_view(
    RilCoreRuntime *rt,
    uint64_t handle,
    uint64_t offset,
    uint64_t len,
    uint64_t dst_buf
) {
    (void)rt;
    const RilSysBufHeader *src = (const RilSysBufHeader *)ril_decode_ptr(handle);
    if (src == NULL || dst_buf == 0u) {
        return ril_tag_int(0);
    }
    int64_t off_i = ril_untag_int(offset);
    int64_t sub_i = ril_untag_int(len);
    size_t off = off_i > 0 ? (size_t)off_i : 0u;
    size_t sub_len = sub_i > 0 ? (size_t)sub_i : 0u;
    if (off > src->len) {
        off = src->len;
    }
    if (sub_len > src->len - off) {
        sub_len = src->len - off;
    }
    RilSysBufHeader *dst = (RilSysBufHeader *)(uintptr_t)dst_buf;
    dst->ptr = (sub_len == 0u || src->ptr == NULL)
        ? src->ptr
        : (src->ptr + off * (size_t)src->elem_size);
    dst->len = sub_len;
    dst->elem_size = src->elem_size;
    dst->elem_kind = src->elem_kind;
    dst->flags = RIL_BUF_FLAG_EXTERNAL;
    return ril_encode_ptr(dst);
}

static inline void ril_sys_buf_split_commit(
    RilCoreRuntime *rt,
    uint64_t parent,
    uint64_t view,
    uint64_t offset
) {
    (void)rt;
    (void)parent;
    (void)view;
    (void)offset;
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_SYS_BUF_H */
