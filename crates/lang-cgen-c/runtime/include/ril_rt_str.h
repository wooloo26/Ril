/*
 * Ril Zero-GC Portable C11 Runtime — Zero-Alloc UTF-8 String Queries
 */

#ifndef RIL_RT_STR_H
#define RIL_RT_STR_H

#include "ril_rt_core.h"

#ifdef __cplusplus
extern "C" {
#endif

static inline bool ril_read_static_str(uint64_t obj, const uint8_t **out_ptr, size_t *out_len) {
    if (obj == 0u || (obj & 7u) != 0u) {
        return false;
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    if (h->kind != RIL_KIND_STATIC_STR && h->kind != RIL_KIND_STATIC_BYTES) {
        return false;
    }
    const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
    *out_ptr = sb->ptr;
    *out_len = sb->len;
    return true;
}

static inline size_t ril_utf8_count_scalars(const uint8_t *p, size_t n) {
    size_t count = 0u;
    for (size_t i = 0u; i < n; i++) {
        if ((p[i] & 0xC0u) != 0x80u) {
            count++;
        }
    }
    return count;
}

static inline uint64_t ril_bytes_eq(RilCoreRuntime *rt, uint64_t a, uint64_t b) {
    (void)rt;
    if (a == b) {
        return RIL_TAG_TRUE;
    }
    const uint8_t *ap = NULL;
    const uint8_t *bp = NULL;
    size_t an = 0u;
    size_t bn = 0u;
    if (!ril_read_static_str(a, &ap, &an) || !ril_read_static_str(b, &bp, &bn)) {
        return RIL_TAG_FALSE;
    }
    const RilHeader *ha = (const RilHeader *)(uintptr_t)a;
    const RilHeader *hb = (const RilHeader *)(uintptr_t)b;
    if (ha->kind != hb->kind || an != bn) {
        return RIL_TAG_FALSE;
    }
    return (an == 0u || ril_memcmp(ap, bp, an) == 0) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_bytes_cmp(RilCoreRuntime *rt, uint64_t a, uint64_t b) {
    (void)rt;
    if (a == b) {
        return ril_tag_int(0);
    }
    const uint8_t *ap = NULL;
    const uint8_t *bp = NULL;
    size_t an = 0u;
    size_t bn = 0u;
    if (!ril_read_static_str(a, &ap, &an) || !ril_read_static_str(b, &bp, &bn)) {
        return ril_tag_int(0);
    }
    size_t min_n = an < bn ? an : bn;
    int cmp = min_n == 0u ? 0 : ril_memcmp(ap, bp, min_n);
    if (cmp < 0) {
        return ril_tag_int(-1);
    }
    if (cmp > 0) {
        return ril_tag_int(1);
    }
    if (an < bn) {
        return ril_tag_int(-1);
    }
    if (an > bn) {
        return ril_tag_int(1);
    }
    return ril_tag_int(0);
}

static inline uint64_t ril_str_starts_with(RilCoreRuntime *rt, uint64_t text_v, uint64_t pre_v) {
    const uint8_t *tp = NULL;
    const uint8_t *pp = NULL;
    size_t tn = 0u;
    size_t pn = 0u;
    if (!ril_read_static_str(text_v, &tp, &tn) || !ril_read_static_str(pre_v, &pp, &pn)) {
        rt->unwinding = 1;
        return RIL_TAG_FALSE;
    }
    if (pn > tn) {
        return RIL_TAG_FALSE;
    }
    return (pn == 0u || ril_memcmp(tp, pp, pn) == 0) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_str_ends_with(RilCoreRuntime *rt, uint64_t text_v, uint64_t suf_v) {
    const uint8_t *tp = NULL;
    const uint8_t *sp = NULL;
    size_t tn = 0u;
    size_t sn = 0u;
    if (!ril_read_static_str(text_v, &tp, &tn) || !ril_read_static_str(suf_v, &sp, &sn)) {
        rt->unwinding = 1;
        return RIL_TAG_FALSE;
    }
    if (sn > tn) {
        return RIL_TAG_FALSE;
    }
    return (sn == 0u || ril_memcmp(tp + (tn - sn), sp, sn) == 0) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_str_contains(RilCoreRuntime *rt, uint64_t text_v, uint64_t pat_v) {
    const uint8_t *tp = NULL;
    const uint8_t *pp = NULL;
    size_t tn = 0u;
    size_t pn = 0u;
    if (!ril_read_static_str(text_v, &tp, &tn) || !ril_read_static_str(pat_v, &pp, &pn)) {
        rt->unwinding = 1;
        return RIL_TAG_FALSE;
    }
    if (pn == 0u) {
        return RIL_TAG_TRUE;
    }
    if (pn > tn) {
        return RIL_TAG_FALSE;
    }
    size_t limit = tn - pn;
    for (size_t i = 0u; i <= limit; i++) {
        if (tp[i] == pp[0] && ril_memcmp(tp + i, pp, pn) == 0) {
            return RIL_TAG_TRUE;
        }
    }
    return RIL_TAG_FALSE;
}

static inline uint64_t ril_str_index_of_raw(RilCoreRuntime *rt, uint64_t text_v, uint64_t pat_v) {
    const uint8_t *tp = NULL;
    const uint8_t *pp = NULL;
    size_t tn = 0u;
    size_t pn = 0u;
    if (!ril_read_static_str(text_v, &tp, &tn) || !ril_read_static_str(pat_v, &pp, &pn)) {
        rt->unwinding = 1;
        return ril_tag_int(-1);
    }
    if (pn == 0u) {
        return ril_tag_int(0);
    }
    if (pn > tn) {
        return ril_tag_int(-1);
    }
    size_t limit = tn - pn;
    for (size_t i = 0u; i <= limit; i++) {
        if (tp[i] == pp[0] && ril_memcmp(tp + i, pp, pn) == 0) {
            return ril_tag_int((int64_t)ril_utf8_count_scalars(tp, i));
        }
    }
    return ril_tag_int(-1);
}

static inline uint64_t ril_str_last_index_of_raw(
    RilCoreRuntime *rt,
    uint64_t text_v,
    uint64_t pat_v
) {
    const uint8_t *tp = NULL;
    const uint8_t *pp = NULL;
    size_t tn = 0u;
    size_t pn = 0u;
    if (!ril_read_static_str(text_v, &tp, &tn) || !ril_read_static_str(pat_v, &pp, &pn)) {
        rt->unwinding = 1;
        return ril_tag_int(-1);
    }
    if (pn == 0u) {
        return ril_tag_int((int64_t)ril_utf8_count_scalars(tp, tn));
    }
    if (pn > tn) {
        return ril_tag_int(-1);
    }
    size_t limit = tn - pn;
    for (size_t k = limit + 1u; k > 0u; k--) {
        size_t i = k - 1u;
        if (tp[i] == pp[0] && ril_memcmp(tp + i, pp, pn) == 0) {
            return ril_tag_int((int64_t)ril_utf8_count_scalars(tp, i));
        }
    }
    return ril_tag_int(-1);
}

static inline uint64_t ril_str_at(RilCoreRuntime *rt, uint64_t text_v, uint64_t idx_v) {
    const uint8_t *tp = NULL;
    size_t tn = 0u;
    int64_t target = ril_untag_int(idx_v);
    if (!ril_read_static_str(text_v, &tp, &tn) || target < 0) {
        rt->unwinding = 1;
        return ril_tag_int(0);
    }
    size_t want = (size_t)target;
    size_t i = 0u;
    size_t sc = 0u;
    while (i < tn) {
        uint8_t b0 = tp[i];
        uint32_t cp = 0u;
        size_t step = 1u;
        if ((b0 & 0x80u) == 0u) {
            cp = (uint32_t)b0;
            step = 1u;
        } else if ((b0 & 0xE0u) == 0xC0u && i + 1u < tn) {
            cp = (((uint32_t)(b0 & 0x1Fu)) << 6) | (uint32_t)(tp[i + 1u] & 0x3Fu);
            step = 2u;
        } else if ((b0 & 0xF0u) == 0xE0u && i + 2u < tn) {
            cp = (((uint32_t)(b0 & 0x0Fu)) << 12) | (((uint32_t)(tp[i + 1u] & 0x3Fu)) << 6)
                | (uint32_t)(tp[i + 2u] & 0x3Fu);
            step = 3u;
        } else if ((b0 & 0xF8u) == 0xF0u && i + 3u < tn) {
            cp = (((uint32_t)(b0 & 0x07u)) << 18) | (((uint32_t)(tp[i + 1u] & 0x3Fu)) << 12)
                | (((uint32_t)(tp[i + 2u] & 0x3Fu)) << 6) | (uint32_t)(tp[i + 3u] & 0x3Fu);
            step = 4u;
        }
        if (sc == want) {
            return ril_tag_int((int64_t)cp);
        }
        sc++;
        i += step;
    }
    rt->unwinding = 1;
    return ril_tag_int(0);
}

static inline uint64_t ril_sys_str_copy_bytes(RilCoreRuntime *rt, uint64_t dst_v, uint64_t str_v) {
    (void)rt;
    const uint8_t *sp = NULL;
    size_t sn = 0u;
    if (!ril_read_static_str(str_v, &sp, &sn)) {
        return ril_tag_int(-1);
    }
    return ril_sys_copy_bytes_to_dst(dst_v, sp, sn);
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_STR_H */
