/*
 * Ril Zero-GC Portable C11 Runtime — Hosted Console Output (print / eprint)
 */

#ifndef RIL_RT_STDIO_H
#define RIL_RT_STDIO_H

#include "ril_rt_core.h"

#ifdef __cplusplus
extern "C" {
#endif

#ifndef RIL_FREESTANDING
static inline uint64_t ril_print(RilCoreRuntime *rt, uint64_t obj) {
    (void)rt;
    if (obj != 0u && (obj & 7u) == 0u) {
        const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
        if (h->kind == RIL_KIND_STATIC_STR || h->kind == RIL_KIND_STATIC_BYTES) {
            const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
            if (sb->len > 0u && sb->ptr != NULL) {
                (void)fwrite(sb->ptr, 1u, sb->len, stdout);
                (void)fflush(stdout);
            }
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_eprint(RilCoreRuntime *rt, uint64_t obj) {
    (void)rt;
    if (obj != 0u && (obj & 7u) == 0u) {
        const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
        if (h->kind == RIL_KIND_STATIC_STR || h->kind == RIL_KIND_STATIC_BYTES) {
            const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
            if (sb->len > 0u && sb->ptr != NULL) {
                (void)fwrite(sb->ptr, 1u, sb->len, stderr);
                (void)fflush(stderr);
            }
        }
    }
    return RIL_TAG_UNIT;
}
#endif

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_STDIO_H */
