/*
 * Ril Zero-GC Portable C11 Runtime — Core ABI, Values, Arithmetic & MMIO
 */

#ifndef RIL_RT_CORE_H
#define RIL_RT_CORE_H

#if !defined(_WIN32) && !defined(RIL_FREESTANDING) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef RIL_FREESTANDING
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --- Freestanding / hosted libc & trap abstractions --- */
#ifdef RIL_FREESTANDING
static inline void *ril_memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) {
        d[i] = s[i];
    }
    return dst;
}

static inline void *ril_memmove(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    if (d < s) {
        for (size_t i = 0; i < n; i++) {
            d[i] = s[i];
        }
    } else if (d > s) {
        for (size_t i = n; i > 0; i--) {
            d[i - 1] = s[i - 1];
        }
    }
    return dst;
}

static inline void *ril_memset(void *dst, int c, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    uint8_t b = (uint8_t)c;
    for (size_t i = 0; i < n; i++) {
        d[i] = b;
    }
    return dst;
}

static inline int ril_memcmp(const void *a, const void *b, size_t n) {
    const uint8_t *pa = (const uint8_t *)a;
    const uint8_t *pb = (const uint8_t *)b;
    for (size_t i = 0; i < n; i++) {
        if (pa[i] != pb[i]) {
            return (pa[i] < pb[i]) ? -1 : 1;
        }
    }
    return 0;
}

static inline void ril_abort_trap(const char *msg, int code) {
    (void)msg;
#ifdef RIL_FREESTANDING_TRAP
    RIL_FREESTANDING_TRAP(code);
#else
    (void)code;
    for (;;) {
    }
#endif
}

static inline void *ril_alloc_mem(size_t n) {
#ifdef RIL_FREESTANDING_MALLOC
    return RIL_FREESTANDING_MALLOC(n);
#else
    (void)n;
    return NULL;
#endif
}

static inline void *ril_realloc_mem(void *p, size_t n) {
#ifdef RIL_FREESTANDING_REALLOC
    return RIL_FREESTANDING_REALLOC(p, n);
#else
    (void)p;
    (void)n;
    return NULL;
#endif
}

static inline void ril_free_mem(void *p) {
#ifdef RIL_FREESTANDING_FREE
    RIL_FREESTANDING_FREE(p);
#else
    (void)p;
#endif
}
#else
static inline void *ril_memcpy(void *dst, const void *src, size_t n) {
    return memcpy(dst, src, n);
}

static inline void *ril_memmove(void *dst, const void *src, size_t n) {
    return memmove(dst, src, n);
}

static inline void *ril_memset(void *dst, int c, size_t n) {
    return memset(dst, c, n);
}

static inline int ril_memcmp(const void *a, const void *b, size_t n) {
    return memcmp(a, b, n);
}

static inline void ril_abort_trap(const char *msg, int code) {
    if (msg != NULL) {
        fprintf(stderr, "runtime error: %s\n", msg);
    }
    exit(code);
}

static inline void *ril_alloc_mem(size_t n) {
    return malloc(n);
}

static inline void *ril_realloc_mem(void *p, size_t n) {
    return realloc(p, n);
}

static inline void ril_free_mem(void *p) {
    free(p);
}
#endif

/* --- Tagged 64-bit value bit patterns (matching lang-abi) --- */
#define RIL_TAG_UNIT UINT64_C(0)
#define RIL_TAG_FALSE UINT64_C(2)
#define RIL_TAG_TRUE UINT64_C(6)
#define RIL_TAG_F32 UINT64_C(10)
#define RIL_SMALL_INT_TAG UINT64_C(1)
#define RIL_UNIT_TAG_BITS UINT64_C(4)

/* --- Object kinds and header flags (matching lang-abi) --- */
#define RIL_KIND_TAG1 ((uint8_t)1)
#define RIL_KIND_TAG2 ((uint8_t)2)
#define RIL_KIND_F64 ((uint8_t)3)
#define RIL_KIND_RECORD ((uint8_t)4)
#define RIL_KIND_ARRAY ((uint8_t)5)
#define RIL_KIND_FLOAT_ARRAY ((uint8_t)6)
#define RIL_KIND_TUPLE ((uint8_t)9)
#define RIL_KIND_TAG_N ((uint8_t)10)
#define RIL_KIND_STATIC_BYTES ((uint8_t)11)
#define RIL_KIND_PACKED_ARRAY ((uint8_t)12)
#define RIL_KIND_STATIC_STR ((uint8_t)13)
#define RIL_PACKED_U64 ((uint32_t)1)
#define RIL_PACKED_I64 ((uint32_t)2)
#define RIL_PACKED_U8 ((uint32_t)3)
#define RIL_PACKED_I8 ((uint32_t)4)
#define RIL_PACKED_U16 ((uint32_t)5)
#define RIL_PACKED_I16 ((uint32_t)6)
#define RIL_PACKED_U32 ((uint32_t)7)
#define RIL_PACKED_I32 ((uint32_t)8)
#define RIL_PACKED_F32 ((uint32_t)9)

#define RIL_FLAG_UNMANAGED ((uint8_t)0x10)
#define RIL_FLAG_ARENA ((uint8_t)0x20)
#define RIL_FLAG_HAS_NESTED_PTRS ((uint8_t)0x40)
#define RIL_FLAG_SLICE_VIEW ((uint8_t)0x80)

/* --- Value tag/untag and UB-free integer helpers --- */
static inline uint64_t ril_tag_int(int64_t n) {
    uint64_t u = (uint64_t)n;
    return (u << 1) | RIL_SMALL_INT_TAG;
}

static inline int64_t ril_untag_int(uint64_t v) {
    /* Portable arithmetic right shift by 1 (avoids implementation-defined signed shift UB). */
    uint64_t sign = (v >> 63) ? UINT64_C(0x8000000000000000) : UINT64_C(0);
    uint64_t shifted = (v >> 1) | sign;
    return (int64_t)shifted;
}

static inline bool ril_is_small_int(uint64_t v) {
    return (v & RIL_SMALL_INT_TAG) != 0;
}

static inline uint64_t ril_f64_to_u64(double d) {
    uint64_t u = 0;
    ril_memcpy(&u, &d, sizeof(u));
    return u;
}

static inline double ril_u64_to_f64(uint64_t u) {
    double d = 0.0;
    ril_memcpy(&d, &u, sizeof(d));
    return d;
}

static inline uint32_t ril_f32_to_u32(float f) {
    uint32_t u = 0;
    ril_memcpy(&u, &f, sizeof(u));
    return u;
}

static inline float ril_u32_to_f32(uint32_t u) {
    float f = 0.0f;
    ril_memcpy(&f, &u, sizeof(f));
    return f;
}

static inline uint64_t ril_tag_f32(float f) {
    return (((uint64_t)ril_f32_to_u32(f)) << 32) | RIL_TAG_F32;
}

static inline float ril_untag_f32(uint64_t v) {
    return ril_u32_to_f32((uint32_t)(v >> 32));
}

static inline bool ril_is_f32(uint64_t v) {
    return (v & UINT64_C(0xFFFFFFFF)) == RIL_TAG_F32;
}

static inline uint64_t ril_iadd(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    return ril_tag_int((int64_t)((uint64_t)x + (uint64_t)y));
}

static inline uint64_t ril_isub(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    return ril_tag_int((int64_t)((uint64_t)x - (uint64_t)y));
}

static inline uint64_t ril_imul(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    return ril_tag_int((int64_t)((uint64_t)x * (uint64_t)y));
}

static inline uint64_t ril_idiv(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    if (y == 0) {
        ril_abort_trap("division by zero", 1);
        return ril_tag_int(0);
    }
    return ril_tag_int(x / y);
}

static inline uint64_t ril_irem(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    if (y == 0) {
        ril_abort_trap("remainder by zero", 1);
        return ril_tag_int(0);
    }
    return ril_tag_int(x % y);
}

static inline uint64_t ril_iand(uint64_t a, uint64_t b) {
    return ril_tag_int((int64_t)((uint64_t)ril_untag_int(a) & (uint64_t)ril_untag_int(b)));
}

static inline uint64_t ril_ior(uint64_t a, uint64_t b) {
    return ril_tag_int((int64_t)((uint64_t)ril_untag_int(a) | (uint64_t)ril_untag_int(b)));
}

static inline uint64_t ril_ixor(uint64_t a, uint64_t b) {
    return ril_tag_int((int64_t)((uint64_t)ril_untag_int(a) ^ (uint64_t)ril_untag_int(b)));
}

static inline uint64_t ril_ishl(uint64_t a, uint64_t b) {
    int64_t s = ril_untag_int(b);
    if (s < 0 || s >= 63) {
        return ril_tag_int(0);
    }
    uint64_t x = (uint64_t)ril_untag_int(a);
    return ril_tag_int((int64_t)(x << (unsigned)s));
}

static inline uint64_t ril_ishr(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t s = ril_untag_int(b);
    if (s <= 0) {
        return a;
    }
    if (s >= 63) {
        return ril_tag_int(x < 0 ? -1 : 0);
    }
    uint64_t ux = (uint64_t)x;
    uint64_t shifted = ux >> (unsigned)s;
    if (x < 0) {
        shifted |= (~UINT64_C(0)) << (64u - (unsigned)s);
    }
    return ril_tag_int((int64_t)shifted);
}

static inline uint64_t ril_ineg(uint64_t a) {
    int64_t x = ril_untag_int(a);
    return ril_tag_int((int64_t)(UINT64_C(0) - (uint64_t)x));
}

static inline uint64_t ril_ibitnot(uint64_t a) {
    return ril_tag_int((int64_t)(~(uint64_t)ril_untag_int(a)));
}

static inline uint64_t ril_icmp_eq(uint64_t a, uint64_t b) {
    return (a == b) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}
static inline uint64_t ril_icmp_ne(uint64_t a, uint64_t b) {
    return (a != b) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}
static inline uint64_t ril_icmp_lt(uint64_t a, uint64_t b) {
    return (ril_untag_int(a) < ril_untag_int(b)) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}
static inline uint64_t ril_icmp_le(uint64_t a, uint64_t b) {
    return (ril_untag_int(a) <= ril_untag_int(b)) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}
static inline uint64_t ril_icmp_gt(uint64_t a, uint64_t b) {
    return (ril_untag_int(a) > ril_untag_int(b)) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}
static inline uint64_t ril_icmp_ge(uint64_t a, uint64_t b) {
    return (ril_untag_int(a) >= ril_untag_int(b)) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline void ril_unreachable(void) {
#ifdef RIL_FREESTANDING
    ril_abort_trap("unreachable", 1);
#else
    abort();
#endif
}

/* --- Core zero-GC object layouts (8-byte aligned on both 32-bit MCU and 64-bit) --- */
typedef struct RilHeader {
    _Alignas(8) uint8_t *next;
    uint8_t kind;
    uint8_t flags;
    uint16_t age;
    uint32_t aux;
} RilHeader;

typedef struct RilRawVec {
    _Alignas(8) RilHeader header;
    uint64_t *ptr;
    size_t len;
    size_t cap;
} RilRawVec;

typedef struct RilF64Vec {
    _Alignas(8) RilHeader header;
    double *ptr;
    size_t len;
    size_t cap;
} RilF64Vec;

typedef struct RilSeqHeader {
    _Alignas(8) RilHeader header;
    size_t len;
} RilSeqHeader;

typedef struct RilF64Box {
    _Alignas(8) RilHeader header;
    double value;
} RilF64Box;

typedef struct RilTag1 {
    _Alignas(8) RilHeader header;
    uint64_t payload;
} RilTag1;

typedef struct RilTag2 {
    _Alignas(8) RilHeader header;
    uint64_t a;
    uint64_t b;
} RilTag2;

typedef struct RilStaticBytes {
    _Alignas(8) RilHeader header;
    const uint8_t *ptr;
    size_t len;
} RilStaticBytes;

#define RIL_BUF_FLAG_EXTERNAL UINT32_C(1)

typedef struct RilSysBufHeader {
    _Alignas(8) uint8_t *ptr;
    size_t len;
    uint32_t elem_size;
    uint16_t elem_kind; /* 0 = unsigned/word, 1 = signed int, 2 = unboxed f64, 3 = flat record, 4 = raw u64, 5 = raw i64 */
    uint16_t flags;     /* bit 0 = RIL_BUF_FLAG_EXTERNAL (borrowed view, non-resizable/non-freed) */
} RilSysBufHeader;

typedef struct RilArenaChunk {
    _Alignas(8) struct RilArenaChunk *prev;
    uint8_t *ptr;
    size_t cap;
    size_t pos;
    uint8_t is_static;
    uint8_t _pad[7];
} RilArenaChunk;

typedef struct RilArenaHeader {
    _Alignas(8) RilArenaChunk *cur;
    size_t prev_used;
    size_t total_cap;
    uint8_t is_static;
    uint8_t _pad[7];
} RilArenaHeader;

typedef struct RilArenaScopeFrame {
    _Alignas(8) RilArenaHeader *prev_active_arena;
    RilArenaHeader *arena_hdr;
    RilArenaChunk *saved_cur;
    size_t saved_pos;
    size_t saved_prev_used;
    size_t saved_total_cap;
    uint8_t free_on_abort;
    uint8_t _pad[7];
} RilArenaScopeFrame;

typedef struct RilArenaFixedState {
    _Alignas(8) RilArenaHeader header;
    RilArenaChunk chunk;
    RilArenaScopeFrame frame;
} RilArenaFixedState;

_Static_assert(sizeof(RilArenaFixedState) <= 160u, "RilArenaFixedState fits stack slot");

#define RIL_UNWIND_NONE ((uint8_t)0)
#define RIL_UNWIND_PANIC ((uint8_t)1)
#define RIL_UNWIND_OOM ((uint8_t)5)

/* --- Generation-checked FFI handle table --- */
typedef struct RilHandleEntry {
    _Alignas(8) void *ptr;
    uint32_t gen;
    uint32_t type_tag;
    uint8_t occupied;
    uint8_t _pad[7];
} RilHandleEntry;

typedef struct RilHandleTable {
    _Alignas(8) RilHandleEntry *entries;
    size_t len;
    size_t cap;
} RilHandleTable;

typedef struct RilCoreRuntime {
    _Alignas(8) uint8_t unwinding;
    uint8_t _pad0[7];
    uintptr_t top_frame;
    uint8_t has_drafts;
    uint8_t _pad1[7];
    RilArenaHeader *active_arena;
    RilHandleTable handles;
} RilCoreRuntime;

static inline void ril_core_rt_init(RilCoreRuntime *rt) {
    ril_memset(rt, 0, sizeof(*rt));
}

static inline void ril_core_rt_destroy(RilCoreRuntime *rt) {
    if (rt->handles.entries != NULL) {
        ril_free_mem(rt->handles.entries);
        rt->handles.entries = NULL;
        rt->handles.len = 0;
        rt->handles.cap = 0;
    }
}

static inline int32_t ril_nogc_finish(RilCoreRuntime *rt, uint64_t val) {
    if (rt->unwinding) {
        return 1;
    }
    if (val != 0 && (val & 7u) == 0) {
        const RilHeader *h = (const RilHeader *)(uintptr_t)val;
        /* Tag ID 3 is always `Result::Err` in Ril MIR. */
        if (h->kind == RIL_KIND_TAG1 && h->aux == 3u) {
#ifndef RIL_FREESTANDING
            const RilTag1 *t = (const RilTag1 *)(uintptr_t)val;
            if (t->payload != 0 && (t->payload & 7u) == 0) {
                const RilHeader *ph = (const RilHeader *)(uintptr_t)t->payload;
                if (ph->kind == RIL_KIND_STATIC_STR || ph->kind == RIL_KIND_STATIC_BYTES) {
                    const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)t->payload;
                    if (sb->ptr != NULL && sb->len > 0) {
                        fprintf(stderr, "%.*s\n", (int)sb->len, (const char *)sb->ptr);
                    }
                }
            }
#endif
            return 1;
        }
    }
    return 0;
}

static inline uint64_t ril_test_index(RilCoreRuntime *rt) {
    (void)rt;
#ifndef RIL_FREESTANDING
    const char *raw = getenv("__TEST_INDEX");
    if (raw != NULL && raw[0] != '\0') {
        char *end = NULL;
        long long v = strtoll(raw, &end, 10);
        if (end != raw && *end == '\0' && v >= 0) {
            return ril_tag_int((int64_t)v);
        }
    }
#endif
    return ril_tag_int(0);
}

static inline uint64_t ril_cleanup_enter(RilCoreRuntime *rt) {
    uint8_t prev = rt->unwinding;
    rt->unwinding = RIL_UNWIND_NONE;
    return ril_tag_int((int64_t)prev);
}

static inline uint64_t ril_cleanup_leave(RilCoreRuntime *rt, uint64_t saved) {
    if (rt->unwinding == RIL_UNWIND_NONE) {
        int64_t v = ril_untag_int(saved);
        if (v > 0 && v <= 255) {
            rt->unwinding = (uint8_t)v;
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_panic(RilCoreRuntime *rt, uint64_t msg) {
    rt->unwinding = 1;
#ifndef RIL_FREESTANDING
    if (msg != 0 && (msg & 7u) == 0) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)msg;
        if (sb->ptr != NULL && sb->len > 0) {
            fprintf(stderr, "panic: %.*s\n", (int)sb->len, (const char *)sb->ptr);
        }
    }
#else
    (void)msg;
#endif
    return RIL_TAG_UNIT;
}

/* --- Handle encoding/decoding (8-byte aligned pointer in 63-bit SmallInt) --- */
static inline uint64_t ril_encode_ptr(void *ptr) {
    if (ptr == NULL) {
        return ril_tag_int(0);
    }
    uintptr_t addr = (uintptr_t)ptr;
    return ril_tag_int((int64_t)(addr >> 3));
}

static inline void *ril_decode_ptr(uint64_t handle) {
    if (!ril_is_small_int(handle)) {
        return NULL;
    }
    int64_t shifted = ril_untag_int(handle);
    if (shifted <= 0) {
        return NULL;
    }
    uintptr_t addr = ((uintptr_t)(uint64_t)shifted) << 3;
    return (void *)addr;
}

static inline uint64_t ril_sys_copy_bytes_to_dst(uint64_t dst_v, const uint8_t *src, size_t n) {
    if (ril_is_small_int(dst_v)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(dst_v);
        if (hdr == NULL || hdr->elem_size != 1u || n > hdr->len) {
            return ril_tag_int(-1);
        }
        if (n > 0u) {
            ril_memcpy(hdr->ptr, src, n);
        }
        return ril_tag_int((int64_t)n);
    }
    if (dst_v == 0u || (dst_v & 7u) != 0u) {
        return ril_tag_int(-1);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)dst_v;
    if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)dst_v;
        if (n > v->len) {
            return ril_tag_int(-1);
        }
        if (n > 0u) {
            ril_memcpy((uint8_t *)(void *)v->ptr, src, n);
        }
        return ril_tag_int((int64_t)n);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)dst_v;
        if (n > v->len) {
            return ril_tag_int(-1);
        }
        for (size_t i = 0u; i < n; i++) {
            v->ptr[i] = ril_tag_int((int64_t)src[i]);
        }
        return ril_tag_int((int64_t)n);
    }
    return ril_tag_int(-1);
}

static inline double ril_unbox_f64(uint64_t val) {
    double out = 0.0;
    if (val != 0 && (val & 7u) == 0) {
        const RilF64Box *box = (const RilF64Box *)(uintptr_t)val;
        out = box->value;
    }
    return out;
}

static inline uint64_t ril_out_buf_read(RilCoreRuntime *rt, uint64_t buf) {
    (void)rt;
    if (buf == 0u) return RIL_TAG_UNIT;
    return *(const uint64_t *)(uintptr_t)buf;
}

static inline uint64_t ril_sret_copy_inner(uint8_t *dst_buf, size_t *cursor, uint64_t val) {
    if (val == 0u || (val & 7u) != 0u) return val;
    const RilHeader *hdr = (const RilHeader *)(uintptr_t)val;
    if ((hdr->flags & RIL_FLAG_UNMANAGED) == 0u) return val;
    bool has_nested = (hdr->flags & RIL_FLAG_HAS_NESTED_PTRS) != 0u;
    uint64_t ptr_mask = 0u;
    if (has_nested) {
        ril_memcpy(&ptr_mask, (const uint8_t *)(uintptr_t)val - 8u, sizeof(uint64_t));
    }
    size_t node_bytes = 0u;
    size_t fields_off = 0u;
    size_t field_count = 0u;
    if (hdr->kind == RIL_KIND_TAG1) {
        node_bytes = sizeof(RilTag1);
        fields_off = offsetof(RilTag1, payload);
        field_count = 1u;
    } else if (hdr->kind == RIL_KIND_TAG2) {
        node_bytes = sizeof(RilTag2);
        fields_off = offsetof(RilTag2, a);
        field_count = 2u;
    } else if (hdr->kind == RIL_KIND_F64) {
        node_bytes = sizeof(RilF64Box);
    } else if (hdr->kind == RIL_KIND_RECORD || hdr->kind == RIL_KIND_TUPLE ||
               hdr->kind == RIL_KIND_TAG_N) {
        size_t len = ((const RilSeqHeader *)(uintptr_t)val)->len;
        node_bytes = sizeof(RilSeqHeader) + len * sizeof(uint64_t);
        fields_off = sizeof(RilSeqHeader);
        field_count = len;
    } else {
        return val;
    }
    if (has_nested) {
        ril_memcpy(dst_buf + *cursor, &ptr_mask, sizeof(uint64_t));
        *cursor += 8u;
    }
    uint8_t *dst_node = dst_buf + *cursor;
    *cursor += node_bytes;
    ril_memcpy(dst_node, (const void *)(uintptr_t)val, node_bytes);
    RilHeader *dh = (RilHeader *)dst_node;
    dh->flags = (uint8_t)(RIL_FLAG_UNMANAGED | (hdr->flags & RIL_FLAG_HAS_NESTED_PTRS));
    dh->next = NULL;
    if (ptr_mask != 0u && field_count > 0u) {
        uint64_t *fields = (uint64_t *)(dst_node + fields_off);
        size_t lim = field_count < 64u ? field_count : 64u;
        for (size_t i = 0u; i < lim; ++i) {
            if (((ptr_mask >> i) & 1u) != 0u) {
                fields[i] = ril_sret_copy_inner(dst_buf, cursor, fields[i]);
            }
        }
    }
    return (uint64_t)(uintptr_t)dst_node;
}

static inline uint64_t ril_sret_copy(RilCoreRuntime *rt, uint64_t dst_buf, uint64_t val) {
    (void)rt;
    if (dst_buf == 0u || val == 0u || (val & 7u) != 0u) return val;
    if (val == dst_buf || val == dst_buf + 8u) return val;
    size_t cursor = 0u;
    return ril_sret_copy_inner((uint8_t *)(uintptr_t)dst_buf, &cursor, val);
}

static inline size_t ril_packed_elem_size(uint32_t kind) {
    switch (kind) {
        case RIL_PACKED_U8:
        case RIL_PACKED_I8: return 1u;
        case RIL_PACKED_U16:
        case RIL_PACKED_I16: return 2u;
        case RIL_PACKED_U32:
        case RIL_PACKED_I32:
        case RIL_PACKED_F32: return 4u;
        default: return 8u;
    }
}

/* --- Bitops, raw math, raw fd I/O, and exit --- */
static inline uint64_t ril_sys_clz_u32(RilCoreRuntime *rt, uint64_t val) {
    (void)rt;
    uint32_t x = (uint32_t)ril_untag_int(val);
    if (x == 0u) {
        return ril_tag_int(32);
    }
    int64_t n = 0;
    while ((x & UINT32_C(0x80000000)) == 0u) {
        n++;
        x <<= 1;
    }
    return ril_tag_int(n);
}

static inline uint64_t ril_sys_ctz_u32(RilCoreRuntime *rt, uint64_t val) {
    (void)rt;
    uint32_t x = (uint32_t)ril_untag_int(val);
    if (x == 0u) {
        return ril_tag_int(32);
    }
    int64_t n = 0;
    while ((x & 1u) == 0u) {
        n++;
        x >>= 1;
    }
    return ril_tag_int(n);
}

static inline uint64_t ril_sys_popcount_u32(RilCoreRuntime *rt, uint64_t val) {
    (void)rt;
    uint32_t x = (uint32_t)ril_untag_int(val);
    int64_t n = 0;
    while (x != 0u) {
        x &= (x - 1u);
        n++;
    }
    return ril_tag_int(n);
}

/* --- Unboxed 64-bit integer arithmetic & bitops (strict C11, UB-free) --- */
static inline uint64_t ril_u64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t ril_u64_sub(uint64_t a, uint64_t b) { return a - b; }
static inline uint64_t ril_u64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t ril_u64_div(uint64_t a, uint64_t b) { return a / b; }
static inline uint64_t ril_u64_rem(uint64_t a, uint64_t b) { return a % b; }
static inline uint64_t ril_u64_and(uint64_t a, uint64_t b) { return a & b; }
static inline uint64_t ril_u64_or(uint64_t a, uint64_t b) { return a | b; }
static inline uint64_t ril_u64_xor(uint64_t a, uint64_t b) { return a ^ b; }
static inline uint64_t ril_u64_shl(uint64_t a, uint64_t b) { return b >= 64u ? UINT64_C(0) : (a << b); }
static inline uint64_t ril_u64_shr(uint64_t a, uint64_t b) { return b >= 64u ? UINT64_C(0) : (a >> b); }
static inline uint64_t ril_u64_eq(uint64_t a, uint64_t b) { return a == b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u64_ne(uint64_t a, uint64_t b) { return a != b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u64_lt(uint64_t a, uint64_t b) { return a < b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u64_le(uint64_t a, uint64_t b) { return a <= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u64_gt(uint64_t a, uint64_t b) { return a > b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u64_ge(uint64_t a, uint64_t b) { return a >= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }

static inline uint64_t ril_u64_sat_add(uint64_t a, uint64_t b) {
    uint64_t s = a + b;
    return s < a ? UINT64_MAX : s;
}
static inline uint64_t ril_u64_sat_sub(uint64_t a, uint64_t b) {
    return a < b ? UINT64_C(0) : (a - b);
}
static inline uint64_t ril_u64_rotl(uint64_t a, uint64_t b) {
    unsigned s = (unsigned)(b & 63u);
    return s == 0u ? a : ((a << s) | (a >> (64u - s)));
}
static inline uint64_t ril_u64_rotr(uint64_t a, uint64_t b) {
    unsigned s = (unsigned)(b & 63u);
    return s == 0u ? a : ((a >> s) | (a << (64u - s)));
}
static inline uint64_t ril_u64_clz(uint64_t x) {
    if (x == UINT64_C(0)) return ril_tag_int(64);
    int64_t n = 0;
    while ((x & UINT64_C(0x8000000000000000)) == UINT64_C(0)) {
        n++;
        x <<= 1;
    }
    return ril_tag_int(n);
}
static inline uint64_t ril_u64_ctz(uint64_t x) {
    if (x == UINT64_C(0)) return ril_tag_int(64);
    int64_t n = 0;
    while ((x & UINT64_C(1)) == UINT64_C(0)) {
        n++;
        x >>= 1;
    }
    return ril_tag_int(n);
}
static inline uint64_t ril_u64_popcount(uint64_t x) {
    int64_t n = 0;
    while (x != UINT64_C(0)) {
        x &= (x - UINT64_C(1));
        n++;
    }
    return ril_tag_int(n);
}
static inline uint64_t ril_u64_bswap(uint64_t x) {
    return ((x & UINT64_C(0x00000000000000FF)) << 56)
        | ((x & UINT64_C(0x000000000000FF00)) << 40)
        | ((x & UINT64_C(0x0000000000FF0000)) << 24)
        | ((x & UINT64_C(0x00000000FF000000)) << 8)
        | ((x & UINT64_C(0x000000FF00000000)) >> 8)
        | ((x & UINT64_C(0x0000FF0000000000)) >> 24)
        | ((x & UINT64_C(0x00FF000000000000)) >> 40)
        | ((x & UINT64_C(0xFF00000000000000)) >> 56);
}
static inline uint64_t ril_u64_revbits(uint64_t x) {
    uint64_t r = UINT64_C(0);
    for (int i = 0; i < 64; i++) {
        r = (r << 1) | (x & UINT64_C(1));
        x >>= 1;
    }
    return r;
}

static inline uint64_t ril_i64_add(uint64_t a, uint64_t b) { return a + b; }
static inline uint64_t ril_i64_sub(uint64_t a, uint64_t b) { return a - b; }
static inline uint64_t ril_i64_mul(uint64_t a, uint64_t b) { return a * b; }
static inline uint64_t ril_i64_div(uint64_t a, uint64_t b) { return (uint64_t)((int64_t)a / (int64_t)b); }
static inline uint64_t ril_i64_rem(uint64_t a, uint64_t b) { return (uint64_t)((int64_t)a % (int64_t)b); }
static inline uint64_t ril_i64_and(uint64_t a, uint64_t b) { return a & b; }
static inline uint64_t ril_i64_or(uint64_t a, uint64_t b) { return a | b; }
static inline uint64_t ril_i64_xor(uint64_t a, uint64_t b) { return a ^ b; }
static inline uint64_t ril_i64_shl(uint64_t a, uint64_t b) { return b >= 64u ? UINT64_C(0) : (a << b); }
static inline uint64_t ril_i64_shr(uint64_t a, uint64_t b) {
    unsigned s = b > 63u ? 63u : (unsigned)b;
    if ((a & UINT64_C(0x8000000000000000)) != UINT64_C(0)) {
        return s == 0u ? a : ((a >> s) | (~UINT64_C(0) << (64u - s)));
    }
    return a >> s;
}
static inline uint64_t ril_i64_neg(uint64_t a) { return UINT64_C(0) - a; }
static inline uint64_t ril_i64_eq(uint64_t a, uint64_t b) { return a == b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i64_ne(uint64_t a, uint64_t b) { return a != b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i64_lt(uint64_t a, uint64_t b) { return (int64_t)a < (int64_t)b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i64_le(uint64_t a, uint64_t b) { return (int64_t)a <= (int64_t)b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i64_gt(uint64_t a, uint64_t b) { return (int64_t)a > (int64_t)b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i64_ge(uint64_t a, uint64_t b) { return (int64_t)a >= (int64_t)b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }

/* --- Unboxed 32-bit integer arithmetic & bitops (strict C11, UB-free) --- */
static inline uint32_t ril_u32_add(uint32_t a, uint32_t b) { return a + b; }
static inline uint32_t ril_u32_sub(uint32_t a, uint32_t b) { return a - b; }
static inline uint32_t ril_u32_mul(uint32_t a, uint32_t b) { return a * b; }
static inline uint32_t ril_u32_div(uint32_t a, uint32_t b) { return b == 0u ? 0u : (a / b); }
static inline uint32_t ril_u32_rem(uint32_t a, uint32_t b) { return b == 0u ? 0u : (a % b); }
static inline uint32_t ril_u32_and(uint32_t a, uint32_t b) { return a & b; }
static inline uint32_t ril_u32_or(uint32_t a, uint32_t b) { return a | b; }
static inline uint32_t ril_u32_xor(uint32_t a, uint32_t b) { return a ^ b; }
static inline uint32_t ril_u32_shl(uint32_t a, uint32_t b) { return b >= 32u ? UINT32_C(0) : (a << b); }
static inline uint32_t ril_u32_shr(uint32_t a, uint32_t b) { return b >= 32u ? UINT32_C(0) : (a >> b); }
static inline uint64_t ril_u32_eq(uint32_t a, uint32_t b) { return a == b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u32_ne(uint32_t a, uint32_t b) { return a != b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u32_lt(uint32_t a, uint32_t b) { return a < b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u32_le(uint32_t a, uint32_t b) { return a <= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u32_gt(uint32_t a, uint32_t b) { return a > b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_u32_ge(uint32_t a, uint32_t b) { return a >= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }

static inline uint32_t ril_u32_sat_add(uint32_t a, uint32_t b) {
    uint32_t s = a + b;
    return s < a ? UINT32_MAX : s;
}
static inline uint32_t ril_u32_sat_sub(uint32_t a, uint32_t b) {
    return a < b ? UINT32_C(0) : (a - b);
}
static inline uint32_t ril_u32_rotl(uint32_t a, uint32_t b) {
    unsigned s = (unsigned)(b & 31u);
    return s == 0u ? a : ((a << s) | (a >> (32u - s)));
}
static inline uint32_t ril_u32_rotr(uint32_t a, uint32_t b) {
    unsigned s = (unsigned)(b & 31u);
    return s == 0u ? a : ((a >> s) | (a << (32u - s)));
}
static inline uint64_t ril_u32_clz(uint32_t x) {
    if (x == UINT32_C(0)) return ril_tag_int(32);
    int64_t n = 0;
    while ((x & UINT32_C(0x80000000)) == UINT32_C(0)) {
        n++;
        x <<= 1;
    }
    return ril_tag_int(n);
}
static inline uint64_t ril_u32_ctz(uint32_t x) {
    if (x == UINT32_C(0)) return ril_tag_int(32);
    int64_t n = 0;
    while ((x & UINT32_C(1)) == UINT32_C(0)) {
        n++;
        x >>= 1;
    }
    return ril_tag_int(n);
}
static inline uint64_t ril_u32_popcount(uint32_t x) {
    int64_t n = 0;
    while (x != UINT32_C(0)) {
        x &= (x - UINT32_C(1));
        n++;
    }
    return ril_tag_int(n);
}
static inline uint32_t ril_u32_bswap(uint32_t x) {
    return ((x & UINT32_C(0x000000FF)) << 24)
        | ((x & UINT32_C(0x0000FF00)) << 8)
        | ((x & UINT32_C(0x00FF0000)) >> 8)
        | ((x & UINT32_C(0xFF000000)) >> 24);
}
static inline uint32_t ril_u32_revbits(uint32_t x) {
    uint32_t r = UINT32_C(0);
    for (int i = 0; i < 32; i++) {
        r = (r << 1) | (x & UINT32_C(1));
        x >>= 1;
    }
    return r;
}

static inline int32_t ril_i32_add(int32_t a, int32_t b) { return (int32_t)((uint32_t)a + (uint32_t)b); }
static inline int32_t ril_i32_sub(int32_t a, int32_t b) { return (int32_t)((uint32_t)a - (uint32_t)b); }
static inline int32_t ril_i32_mul(int32_t a, int32_t b) { return (int32_t)((uint32_t)a * (uint32_t)b); }
static inline int32_t ril_i32_div(int32_t a, int32_t b) {
    if (b == 0 || (a == INT32_MIN && b == -1)) return 0;
    return a / b;
}
static inline int32_t ril_i32_rem(int32_t a, int32_t b) {
    if (b == 0 || (a == INT32_MIN && b == -1)) return 0;
    return a % b;
}
static inline int32_t ril_i32_and(int32_t a, int32_t b) { return (int32_t)((uint32_t)a & (uint32_t)b); }
static inline int32_t ril_i32_or(int32_t a, int32_t b) { return (int32_t)((uint32_t)a | (uint32_t)b); }
static inline int32_t ril_i32_xor(int32_t a, int32_t b) { return (int32_t)((uint32_t)a ^ (uint32_t)b); }
static inline int32_t ril_i32_shl(int32_t a, int32_t b) {
    if (b < 0 || b >= 32) return 0;
    return (int32_t)(((uint32_t)a) << (unsigned)b);
}
static inline int32_t ril_i32_shr(int32_t a, int32_t b) {
    unsigned s = b <= 0 ? 0u : (b > 31 ? 31u : (unsigned)b);
    uint32_t ua = (uint32_t)a;
    if ((ua & UINT32_C(0x80000000)) != UINT32_C(0)) {
        return (int32_t)(s == 0u ? ua : ((ua >> s) | (~UINT32_C(0) << (32u - s))));
    }
    return (int32_t)(ua >> s);
}
static inline int32_t ril_i32_neg(int32_t a) { return (int32_t)(UINT32_C(0) - (uint32_t)a); }
static inline uint64_t ril_i32_eq(int32_t a, int32_t b) { return a == b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i32_ne(int32_t a, int32_t b) { return a != b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i32_lt(int32_t a, int32_t b) { return a < b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i32_le(int32_t a, int32_t b) { return a <= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i32_gt(int32_t a, int32_t b) { return a > b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }
static inline uint64_t ril_i32_ge(int32_t a, int32_t b) { return a >= b ? RIL_TAG_TRUE : RIL_TAG_FALSE; }

/* --- Volatile MMIO register access (`std/sys::Mmio`, valid on freestanding MCUs) --- */
static inline uint64_t ril_sys_mmio_read_u8(RilCoreRuntime *rt, uint64_t addr) {
    (void)rt;
    return ril_tag_int((int64_t)(*(const volatile uint8_t *)(uintptr_t)addr));
}
static inline void ril_sys_mmio_write_u8(RilCoreRuntime *rt, uint64_t addr, uint64_t val) {
    (void)rt;
    *(volatile uint8_t *)(uintptr_t)addr = (uint8_t)val;
}
static inline uint64_t ril_sys_mmio_read_u16(RilCoreRuntime *rt, uint64_t addr) {
    (void)rt;
    return ril_tag_int((int64_t)(*(const volatile uint16_t *)(uintptr_t)addr));
}
static inline void ril_sys_mmio_write_u16(RilCoreRuntime *rt, uint64_t addr, uint64_t val) {
    (void)rt;
    *(volatile uint16_t *)(uintptr_t)addr = (uint16_t)val;
}
static inline uint64_t ril_sys_mmio_read_u32(RilCoreRuntime *rt, uint64_t addr) {
    (void)rt;
    return ril_tag_int((int64_t)(*(const volatile uint32_t *)(uintptr_t)addr));
}
static inline void ril_sys_mmio_write_u32(RilCoreRuntime *rt, uint64_t addr, uint64_t val) {
    (void)rt;
    *(volatile uint32_t *)(uintptr_t)addr = (uint32_t)val;
}

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_CORE_H */
