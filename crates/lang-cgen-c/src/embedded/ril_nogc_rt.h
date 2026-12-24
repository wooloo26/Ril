/*
 * Ril Zero-GC Portable C11 Runtime (ril_nogc_rt.h)
 *
 * Self-contained single-header runtime for `--target c` (`runtime = "nogc"`).
 * Zero GC, zero BigInt, zero coroutines, strict C11 (-std=c11 -Wall -Wextra -Werror -Wpedantic).
 */
#ifndef RIL_NOGC_RT_H
#define RIL_NOGC_RT_H

#if !defined(_WIN32) && !defined(RIL_FREESTANDING) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 199309L
#endif

#include <math.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
#include <io.h>
#include <windows.h>
#else
#include <errno.h>
#include <time.h>
#include <unistd.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* --- Tagged 64-bit value bit patterns (matching lang-abi) --- */
#define RIL_TAG_UNIT UINT64_C(0)
#define RIL_TAG_FALSE UINT64_C(2)
#define RIL_TAG_TRUE UINT64_C(6)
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

#define RIL_FLAG_NON_GC ((uint8_t)0x10)
#define RIL_FLAG_ARENA ((uint8_t)0x20)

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
    memcpy(&u, &d, sizeof(u));
    return u;
}

static inline double ril_u64_to_f64(uint64_t u) {
    double d = 0.0;
    memcpy(&d, &u, sizeof(d));
    return d;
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
        fprintf(stderr, "runtime error: division by zero\n");
        exit(1);
    }
    return ril_tag_int(x / y);
}

static inline uint64_t ril_irem(uint64_t a, uint64_t b) {
    int64_t x = ril_untag_int(a);
    int64_t y = ril_untag_int(b);
    if (y == 0) {
        fprintf(stderr, "runtime error: remainder by zero\n");
        exit(1);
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
    abort();
}

/* --- Core zero-GC object layouts --- */
typedef struct RilHeader {
    uint8_t *next;
    uint8_t kind;
    uint8_t flags;
    uint16_t age;
    uint32_t aux;
} RilHeader;

typedef struct RilRawVec {
    RilHeader header;
    uint64_t *ptr;
    size_t len;
    size_t cap;
} RilRawVec;

typedef struct RilF64Vec {
    RilHeader header;
    double *ptr;
    size_t len;
    size_t cap;
} RilF64Vec;

typedef struct RilSeqHeader {
    RilHeader header;
    size_t len;
} RilSeqHeader;

typedef struct RilTag1 {
    RilHeader header;
    uint64_t payload;
} RilTag1;

typedef struct RilTag2 {
    RilHeader header;
    uint64_t a;
    uint64_t b;
} RilTag2;

typedef struct RilStaticBytes {
    RilHeader header;
    const uint8_t *ptr;
    size_t len;
} RilStaticBytes;

typedef struct RilSysBufHeader {
    uint8_t *ptr;
    size_t len;
    uint32_t elem_size;
    uint32_t elem_signed; /* 0 = unsigned/word, 1 = signed int, 2 = unboxed f64 */
} RilSysBufHeader;

typedef struct RilArenaChunk {
    struct RilArenaChunk *prev;
    uint8_t *ptr;
    size_t cap;
    size_t pos;
} RilArenaChunk;

typedef struct RilArenaHeader {
    RilArenaChunk *cur;
    size_t prev_used;
    size_t total_cap;
} RilArenaHeader;

typedef struct RilArenaScopeFrame {
    RilArenaHeader *prev_active_arena;
    RilArenaHeader *arena_hdr;
    RilArenaChunk *saved_cur;
    size_t saved_pos;
    size_t saved_prev_used;
    size_t saved_total_cap;
} RilArenaScopeFrame;

/* --- Generation-checked FFI handle table --- */
typedef struct RilHandleEntry {
    void *ptr;
    uint32_t gen;
    uint32_t type_tag;
    uint8_t occupied;
    uint8_t _pad[7];
} RilHandleEntry;

typedef struct RilHandleTable {
    RilHandleEntry *entries;
    size_t len;
    size_t cap;
} RilHandleTable;

typedef struct RilNogcRuntime {
    uint8_t unwinding;
    uint8_t _pad0[7];
    uintptr_t top_frame;
    uint8_t has_drafts;
    uint8_t _pad1[7];
    RilArenaHeader *active_arena;
    RilHandleTable handles;
} RilNogcRuntime;

static inline void ril_nogc_rt_init(RilNogcRuntime *rt) {
    memset(rt, 0, sizeof(*rt));
}

static inline void ril_nogc_rt_destroy(RilNogcRuntime *rt) {
    if (rt->handles.entries != NULL) {
        free(rt->handles.entries);
        rt->handles.entries = NULL;
        rt->handles.len = 0;
        rt->handles.cap = 0;
    }
}

static inline int32_t ril_nogc_finish(RilNogcRuntime *rt, uint64_t val) {
    (void)val;
    return rt->unwinding ? 1 : 0;
}

static inline uint64_t ril_cleanup_enter(RilNogcRuntime *rt) {
    uint8_t prev = rt->unwinding;
    rt->unwinding = 0;
    return prev ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_cleanup_leave(RilNogcRuntime *rt, uint64_t saved) {
    if (saved == RIL_TAG_TRUE) {
        rt->unwinding = 1;
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_panic(RilNogcRuntime *rt, uint64_t msg) {
    rt->unwinding = 1;
    if (msg != 0 && (msg & 7u) == 0) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)msg;
        if (sb->ptr != NULL && sb->len > 0) {
            fprintf(stderr, "panic: %.*s\n", (int)sb->len, (const char *)sb->ptr);
        }
    }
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

/* --- Generation-checked Ffi::Handle API --- */
#ifndef RIL_FFI_HANDLE_DEFINED
#define RIL_FFI_HANDLE_DEFINED
typedef struct RilFfiHandle {
    uint32_t slot;
    uint32_t gen;
} RilFfiHandle;
#endif

static inline RilFfiHandle ril_handle_alloc(RilNogcRuntime *rt, void *ptr, uint32_t type_tag) {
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
        RilHandleEntry *next = (RilHandleEntry *)realloc(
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

static inline void *ril_handle_get(const RilNogcRuntime *rt, RilFfiHandle h, uint32_t expected_tag) {
    if (h.gen == 0u || (size_t)h.slot >= rt->handles.len) {
        return NULL;
    }
    const RilHandleEntry *e = &rt->handles.entries[h.slot];
    if (!e->occupied || e->gen != h.gen || (expected_tag != 0u && e->type_tag != expected_tag)) {
        return NULL;
    }
    return e->ptr;
}

static inline void *ril_handle_take(RilNogcRuntime *rt, RilFfiHandle h, uint32_t expected_tag) {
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

static inline uint64_t ril_ffi_same_handle(RilNogcRuntime *rt, uint64_t a, uint64_t b) {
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

/* --- Manual non-GC Sys::Buf implementation --- */
static inline uint64_t ril_sys_buf_alloc(RilNogcRuntime *rt, uint64_t count_val, uint64_t init, uint64_t spec_val) {
    (void)rt;
    int64_t count = ril_untag_int(count_val);
    if (count <= 0) {
        return ril_tag_int(0);
    }
    int64_t spec = ril_untag_int(spec_val);
    uint32_t elem_size = 8u;
    uint32_t elem_signed = 0u;
    if (spec >= 1024) {
        int64_t words = spec - 1024;
        if (words <= 0 || words > 64) {
            return ril_tag_int(0);
        }
        elem_size = (uint32_t)(words * 8);
        elem_signed = 3u;
    } else {
        switch (spec & 0xFF) {
            case 1: elem_size = 1u; break;
            case 2: elem_size = 2u; break;
            case 4: elem_size = 4u; break;
            default: elem_size = 8u; break;
        }
        elem_signed = (spec & 0x100) ? 1u : 0u;
    }
    size_t len = (size_t)count;
    if (len > SIZE_MAX / elem_size) {
        return ril_tag_int(0);
    }
    uint8_t *data = (uint8_t *)malloc(len * elem_size);
    if (data == NULL) {
        return ril_tag_int(0);
    }
    if (elem_signed == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)init + sizeof(RilSeqHeader);
        for (size_t i = 0; i < len; i++) {
            memcpy(data + i * (size_t)elem_size, src, (size_t)elem_size);
        }
    } else if (elem_size == 1u) {
        uint8_t raw = (uint8_t)ril_untag_int(init);
        memset(data, raw, len);
    } else if (elem_size == 2u) {
        uint16_t raw = (uint16_t)ril_untag_int(init);
        uint16_t *dst = (uint16_t *)(void *)data;
        for (size_t i = 0; i < len; i++) {
            dst[i] = raw;
        }
    } else if (elem_size == 4u) {
        uint32_t raw = (uint32_t)ril_untag_int(init);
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
    RilSysBufHeader *hdr = (RilSysBufHeader *)malloc(sizeof(RilSysBufHeader));
    if (hdr == NULL) {
        free(data);
        return ril_tag_int(0);
    }
    hdr->ptr = data;
    hdr->len = len;
    hdr->elem_size = elem_size;
    hdr->elem_signed = elem_signed;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_buf_alloc_f64(RilNogcRuntime *rt, uint64_t count_val, double init) {
    (void)rt;
    int64_t count = ril_untag_int(count_val);
    if (count <= 0) {
        return ril_tag_int(0);
    }
    size_t len = (size_t)count;
    if (len > SIZE_MAX / sizeof(double)) {
        return ril_tag_int(0);
    }
    double *data = (double *)malloc(len * sizeof(double));
    if (data == NULL) {
        return ril_tag_int(0);
    }
    for (size_t i = 0; i < len; i++) {
        data[i] = init;
    }
    RilSysBufHeader *hdr = (RilSysBufHeader *)malloc(sizeof(RilSysBufHeader));
    if (hdr == NULL) {
        free(data);
        return ril_tag_int(0);
    }
    hdr->ptr = (uint8_t *)(void *)data;
    hdr->len = len;
    hdr->elem_size = 8u;
    hdr->elem_signed = 2u;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_buf_free(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr != NULL) {
        free(hdr->ptr);
        free(hdr);
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_len(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    return ril_tag_int((int64_t)hdr->len);
}

static inline uint64_t ril_sys_buf_get(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t i = (size_t)idx;
    if (hdr->elem_size == 1u) {
        uint8_t raw = hdr->ptr[i];
        return ril_tag_int(hdr->elem_signed ? (int64_t)(int8_t)raw : (int64_t)raw);
    }
    if (hdr->elem_size == 2u) {
        uint16_t raw = ((const uint16_t *)(const void *)hdr->ptr)[i];
        return ril_tag_int(hdr->elem_signed ? (int64_t)(int16_t)raw : (int64_t)raw);
    }
    if (hdr->elem_size == 4u) {
        uint32_t raw = ((const uint32_t *)(const void *)hdr->ptr)[i];
        return ril_tag_int(hdr->elem_signed ? (int64_t)(int32_t)raw : (int64_t)raw);
    }
    return ((const uint64_t *)(const void *)hdr->ptr)[i];
}

static inline uint64_t ril_sys_buf_set(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t i = (size_t)idx;
    if (hdr->elem_signed == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)val + sizeof(RilSeqHeader);
        memcpy(hdr->ptr + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
    } else if (hdr->elem_size == 1u) {
        hdr->ptr[i] = (uint8_t)ril_untag_int(val);
    } else if (hdr->elem_size == 2u) {
        ((uint16_t *)(void *)hdr->ptr)[i] = (uint16_t)ril_untag_int(val);
    } else if (hdr->elem_size == 4u) {
        ((uint32_t *)(void *)hdr->ptr)[i] = (uint32_t)ril_untag_int(val);
    } else {
        ((uint64_t *)(void *)hdr->ptr)[i] = val;
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_get_word(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return 0u;
    }
    size_t words = (size_t)hdr->elem_size / 8u;
    if ((size_t)word_idx >= words) {
        return 0u;
    }
    const uint64_t *slot = (const uint64_t *)(const void *)(hdr->ptr + (size_t)idx * (size_t)hdr->elem_size);
    return slot[(size_t)word_idx];
}

static inline double ril_sys_buf_get_word_f64(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx) {
    return ril_u64_to_f64(ril_sys_buf_get_word(rt, handle, idx_val, word_idx));
}

static inline uint64_t ril_sys_buf_set_word(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val, uint64_t word_idx, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return RIL_TAG_UNIT;
    }
    size_t words = (size_t)hdr->elem_size / 8u;
    if ((size_t)word_idx < words) {
        uint64_t *slot = (uint64_t *)(void *)(hdr->ptr + (size_t)idx * (size_t)hdr->elem_size);
        slot[(size_t)word_idx] = val;
    }
    return RIL_TAG_UNIT;
}

static inline double ril_sys_buf_get_f64(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return 0.0;
    }
    return ((const double *)(const void *)hdr->ptr)[(size_t)idx];
}

static inline uint64_t ril_sys_buf_set_f64(RilNogcRuntime *rt, uint64_t handle, uint64_t idx_val, double val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t idx = ril_untag_int(idx_val);
    if (hdr == NULL || idx < 0 || (size_t)idx >= hdr->len) {
        return RIL_TAG_UNIT;
    }
    ((double *)(void *)hdr->ptr)[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_fill(RilNogcRuntime *rt, uint64_t handle, uint64_t val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return RIL_TAG_UNIT;
    }
    if (hdr->elem_signed == 3u) {
        const uint8_t *src = (const uint8_t *)(uintptr_t)val + sizeof(RilSeqHeader);
        for (size_t i = 0; i < hdr->len; i++) {
            memcpy(hdr->ptr + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
        }
    } else if (hdr->elem_size == 1u) {
        memset(hdr->ptr, (uint8_t)ril_untag_int(val), hdr->len);
    } else if (hdr->elem_size == 2u) {
        uint16_t raw = (uint16_t)ril_untag_int(val);
        uint16_t *dst = (uint16_t *)(void *)hdr->ptr;
        for (size_t i = 0; i < hdr->len; i++) {
            dst[i] = raw;
        }
    } else if (hdr->elem_size == 4u) {
        uint32_t raw = (uint32_t)ril_untag_int(val);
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

static inline uint64_t ril_sys_buf_fill_f64(RilNogcRuntime *rt, uint64_t handle, double val) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return RIL_TAG_UNIT;
    }
    double *dst = (double *)(void *)hdr->ptr;
    for (size_t i = 0; i < hdr->len; i++) {
        dst[i] = val;
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_buf_copy_from(
    RilNogcRuntime *rt,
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
    if (dst->elem_size != src->elem_size || dst->elem_signed != src->elem_signed) {
        return RIL_TAG_FALSE;
    }
    size_t d_off = (size_t)dst_off;
    size_t s_off = (size_t)src_off;
    size_t n = (size_t)count;
    if (d_off > dst->len || n > dst->len - d_off || s_off > src->len || n > src->len - s_off) {
        return RIL_TAG_FALSE;
    }
    if (n > 0) {
        size_t es = (size_t)dst->elem_size;
        memmove(dst->ptr + d_off * es, src->ptr + s_off * es, n * es);
    }
    return RIL_TAG_TRUE;
}

static inline uint64_t ril_sys_buf_copy_within(
    RilNogcRuntime *rt,
    uint64_t handle,
    uint64_t src_off_v,
    uint64_t dst_off_v,
    uint64_t count_v
) {
    return ril_sys_buf_copy_from(rt, handle, dst_off_v, handle, src_off_v, count_v);
}

static inline uint64_t ril_sys_buf_equal(RilNogcRuntime *rt, uint64_t a_h, uint64_t b_h) {
    (void)rt;
    RilSysBufHeader *a = (RilSysBufHeader *)ril_decode_ptr(a_h);
    RilSysBufHeader *b = (RilSysBufHeader *)ril_decode_ptr(b_h);
    if (a == NULL || b == NULL) {
        return RIL_TAG_FALSE;
    }
    if (a->len != b->len || a->elem_size != b->elem_size || a->elem_signed != b->elem_signed) {
        return RIL_TAG_FALSE;
    }
    if (a->elem_signed == 2u) {
        const double *da = (const double *)(const void *)a->ptr;
        const double *db = (const double *)(const void *)b->ptr;
        for (size_t i = 0; i < a->len; i++) {
            if (!(da[i] == db[i])) {
                return RIL_TAG_FALSE;
            }
        }
        return RIL_TAG_TRUE;
    }
    size_t bytes = a->len * (size_t)a->elem_size;
    return (memcmp(a->ptr, b->ptr, bytes) == 0) ? RIL_TAG_TRUE : RIL_TAG_FALSE;
}

static inline uint64_t ril_sys_buf_resize(RilNogcRuntime *rt, uint64_t handle, uint64_t new_len_v, uint64_t fill) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t new_len_i = ril_untag_int(new_len_v);
    if (hdr == NULL || new_len_i <= 0) {
        return RIL_TAG_FALSE;
    }
    size_t new_len = (size_t)new_len_i;
    size_t old_len = hdr->len;
    if (new_len == old_len) {
        return RIL_TAG_TRUE;
    }
    if (new_len > SIZE_MAX / hdr->elem_size) {
        return RIL_TAG_FALSE;
    }
    uint8_t *next = (uint8_t *)realloc(hdr->ptr, new_len * (size_t)hdr->elem_size);
    if (next == NULL) {
        return RIL_TAG_FALSE;
    }
    hdr->ptr = next;
    hdr->len = new_len;
    if (new_len > old_len) {
        if (hdr->elem_signed == 3u) {
            const uint8_t *src = (const uint8_t *)(uintptr_t)fill + sizeof(RilSeqHeader);
            for (size_t i = old_len; i < new_len; i++) {
                memcpy(next + i * (size_t)hdr->elem_size, src, (size_t)hdr->elem_size);
            }
        } else if (hdr->elem_size == 1u) {
            memset(next + old_len, (uint8_t)ril_untag_int(fill), new_len - old_len);
        } else if (hdr->elem_size == 2u) {
            uint16_t raw = (uint16_t)ril_untag_int(fill);
            uint16_t *dst = (uint16_t *)(void *)next;
            for (size_t i = old_len; i < new_len; i++) {
                dst[i] = raw;
            }
        } else if (hdr->elem_size == 4u) {
            uint32_t raw = (uint32_t)ril_untag_int(fill);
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

static inline uint64_t ril_sys_buf_resize_f64(RilNogcRuntime *rt, uint64_t handle, uint64_t new_len_v, double fill) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int64_t new_len_i = ril_untag_int(new_len_v);
    if (hdr == NULL || new_len_i <= 0) {
        return RIL_TAG_FALSE;
    }
    size_t new_len = (size_t)new_len_i;
    size_t old_len = hdr->len;
    if (new_len == old_len) {
        return RIL_TAG_TRUE;
    }
    if (new_len > SIZE_MAX / sizeof(double)) {
        return RIL_TAG_FALSE;
    }
    double *next = (double *)realloc(hdr->ptr, new_len * sizeof(double));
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

/* --- Chunked bump arena (`Sys::Arena` + `Sys::Arena::scope`) --- */
static inline RilArenaChunk *ril_alloc_arena_chunk(size_t cap, RilArenaChunk *prev) {
    if (cap < 64) {
        cap = 64;
    }
    uint8_t *ptr = (uint8_t *)malloc(cap);
    if (ptr == NULL) {
        return NULL;
    }
    RilArenaChunk *chunk = (RilArenaChunk *)malloc(sizeof(RilArenaChunk));
    if (chunk == NULL) {
        free(ptr);
        return NULL;
    }
    chunk->prev = prev;
    chunk->ptr = ptr;
    chunk->cap = cap;
    chunk->pos = 0;
    return chunk;
}

static inline void ril_free_arena_chunk(RilArenaChunk *chunk) {
    if (chunk != NULL) {
        free(chunk->ptr);
        free(chunk);
    }
}

static inline uint8_t *ril_arena_alloc_aligned(RilArenaHeader *hdr, size_t size, size_t align) {
    if (align < 8) {
        align = 8;
    }
    if (size == 0) {
        size = 8;
    }
    RilArenaChunk *cur = hdr->cur;
    size_t aligned_pos = (cur->pos + (align - 1)) & ~(align - 1);
    if (aligned_pos > cur->cap || size > cur->cap - aligned_pos) {
        size_t next_cap = cur->cap * 2;
        if (next_cap < size + align) {
            next_cap = size + align;
        }
        RilArenaChunk *next = ril_alloc_arena_chunk(next_cap, cur);
        if (next == NULL) {
            fprintf(stderr, "runtime error: out of memory growing Sys::Arena\n");
            exit(12);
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

static inline uint64_t ril_sys_arena_new(RilNogcRuntime *rt, uint64_t cap_v) {
    (void)rt;
    int64_t cap_i = ril_untag_int(cap_v);
    if (cap_i <= 0) {
        return ril_tag_int(0);
    }
    RilArenaChunk *chunk = ril_alloc_arena_chunk((size_t)cap_i, NULL);
    if (chunk == NULL) {
        return ril_tag_int(0);
    }
    RilArenaHeader *hdr = (RilArenaHeader *)malloc(sizeof(RilArenaHeader));
    if (hdr == NULL) {
        ril_free_arena_chunk(chunk);
        return ril_tag_int(0);
    }
    hdr->cur = chunk;
    hdr->prev_used = 0;
    hdr->total_cap = chunk->cap;
    return ril_encode_ptr(hdr);
}

static inline uint64_t ril_sys_arena_reset(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr != NULL) {
        while (hdr->cur != NULL && hdr->cur->prev != NULL) {
            RilArenaChunk *overflow = hdr->cur;
            hdr->cur = overflow->prev;
            ril_free_arena_chunk(overflow);
        }
        if (hdr->cur != NULL) {
            hdr->cur->pos = 0;
            hdr->prev_used = 0;
            hdr->total_cap = hdr->cur->cap;
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_sys_arena_used(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    size_t used = hdr->prev_used + (hdr->cur != NULL ? hdr->cur->pos : 0);
    return ril_tag_int((int64_t)used);
}

static inline uint64_t ril_sys_arena_cap(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr == NULL) {
        return ril_tag_int(0);
    }
    return ril_tag_int((int64_t)hdr->total_cap);
}

static inline uint64_t ril_sys_arena_free(RilNogcRuntime *rt, uint64_t handle) {
    (void)rt;
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(handle);
    if (hdr != NULL) {
        RilArenaChunk *cur = hdr->cur;
        while (cur != NULL) {
            RilArenaChunk *prev = cur->prev;
            ril_free_arena_chunk(cur);
            cur = prev;
        }
        free(hdr);
    }
    return RIL_TAG_UNIT;
}

static inline bool ril_is_owned_by_arena(uint64_t val, const RilArenaHeader *arena) {
    if (val == 0 || (val & 7u) != 0) {
        return false;
    }
    const RilHeader *hdr = (const RilHeader *)(uintptr_t)val;
    return (hdr->flags & RIL_FLAG_ARENA) != 0 && (const void *)hdr->next == (const void *)arena;
}

static inline uint64_t ril_arena_evacuate(
    uint64_t val,
    const RilArenaHeader *src_arena,
    RilArenaHeader *dst_arena
) {
    if (!ril_is_owned_by_arena(val, src_arena)) {
        return val;
    }
    const RilHeader *hdr = (const RilHeader *)(uintptr_t)val;
    if (hdr->kind == RIL_KIND_TAG1) {
        const RilTag1 *s = (const RilTag1 *)(uintptr_t)val;
        uint64_t payload = ril_arena_evacuate(s->payload, src_arena, dst_arena);
        RilTag1 *d = (RilTag1 *)(void *)ril_arena_alloc_aligned(dst_arena, sizeof(RilTag1), 8);
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->payload = payload;
        return (uint64_t)(uintptr_t)d;
    }
    if (hdr->kind == RIL_KIND_TAG2) {
        const RilTag2 *s = (const RilTag2 *)(uintptr_t)val;
        uint64_t a = ril_arena_evacuate(s->a, src_arena, dst_arena);
        uint64_t b = ril_arena_evacuate(s->b, src_arena, dst_arena);
        RilTag2 *d = (RilTag2 *)(void *)ril_arena_alloc_aligned(dst_arena, sizeof(RilTag2), 8);
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->a = a;
        d->b = b;
        return (uint64_t)(uintptr_t)d;
    }
    if (hdr->kind == RIL_KIND_RECORD || hdr->kind == RIL_KIND_TUPLE || hdr->kind == RIL_KIND_TAG_N) {
        const RilSeqHeader *s = (const RilSeqHeader *)(uintptr_t)val;
        size_t total = sizeof(RilSeqHeader) + s->len * sizeof(uint64_t);
        uint8_t *raw = ril_arena_alloc_aligned(dst_arena, total, 8);
        RilSeqHeader *d = (RilSeqHeader *)(void *)raw;
        d->header = s->header;
        d->header.next = (uint8_t *)(void *)dst_arena;
        d->len = s->len;
        const uint64_t *si = (const uint64_t *)(const void *)((const uint8_t *)s + sizeof(RilSeqHeader));
        uint64_t *di = (uint64_t *)(void *)(raw + sizeof(RilSeqHeader));
        for (size_t i = 0; i < s->len; i++) {
            di[i] = ril_arena_evacuate(si[i], src_arena, dst_arena);
        }
        return (uint64_t)(uintptr_t)raw;
    }
    return val;
}

static inline uint64_t ril_arena_scope_enter(RilNogcRuntime *rt, uint64_t arena_handle) {
    RilArenaHeader *hdr = (RilArenaHeader *)ril_decode_ptr(arena_handle);
    if (hdr == NULL) {
        return 0;
    }
    RilArenaHeader *prev_active = rt->active_arena;
    RilArenaChunk *saved_cur = hdr->cur;
    size_t saved_pos = saved_cur->pos;
    size_t saved_prev_used = hdr->prev_used;
    size_t saved_total_cap = hdr->total_cap;
    RilArenaScopeFrame *frame = (RilArenaScopeFrame *)(void *)ril_arena_alloc_aligned(
        hdr, sizeof(RilArenaScopeFrame), 8
    );
    frame->prev_active_arena = prev_active;
    frame->arena_hdr = hdr;
    frame->saved_cur = saved_cur;
    frame->saved_pos = saved_pos;
    frame->saved_prev_used = saved_prev_used;
    frame->saved_total_cap = saved_total_cap;
    rt->active_arena = hdr;
    return (uint64_t)(uintptr_t)frame;
}

static inline uint64_t ril_arena_scope_abort(RilNogcRuntime *rt, uint64_t token) {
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
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_arena_scope_exit(RilNogcRuntime *rt, uint64_t token, uint64_t ret_val) {
    uint64_t out = ret_val;
    if (token != 0 && (token & 7u) == 0) {
        const RilArenaScopeFrame *frame = (const RilArenaScopeFrame *)(uintptr_t)token;
        if (frame->prev_active_arena != NULL && ril_is_owned_by_arena(ret_val, frame->arena_hdr)) {
            out = ril_arena_evacuate(ret_val, frame->arena_hdr, frame->prev_active_arena);
        }
        ril_arena_scope_abort(rt, token);
    }
    return out;
}

static inline uint64_t ril_arena_array_new(RilNogcRuntime *rt) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena array allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    RilRawVec *v = (RilRawVec *)(void *)ril_arena_alloc_aligned(rt->active_arena, sizeof(RilRawVec), 8);
    v->header.next = (uint8_t *)(void *)rt->active_arena;
    v->header.kind = RIL_KIND_ARRAY;
    v->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    v->header.age = 0;
    v->header.aux = 0;
    v->ptr = NULL;
    v->len = 0;
    v->cap = 0;
    return (uint64_t)(uintptr_t)v;
}

static inline uint64_t ril_arena_f64_array_new(RilNogcRuntime *rt) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena f64 array allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    RilF64Vec *v = (RilF64Vec *)(void *)ril_arena_alloc_aligned(rt->active_arena, sizeof(RilF64Vec), 8);
    v->header.next = (uint8_t *)(void *)rt->active_arena;
    v->header.kind = RIL_KIND_FLOAT_ARRAY;
    v->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    v->header.age = 0;
    v->header.aux = 0;
    v->ptr = NULL;
    v->len = 0;
    v->cap = 0;
    return (uint64_t)(uintptr_t)v;
}

static inline uint64_t ril_arena_record_new(RilNogcRuntime *rt, uint64_t shape, uint64_t len) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena record allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    size_t n = (size_t)len;
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8);
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_RECORD;
    h->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = (uint32_t)shape;
    h->len = n;
    memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

static inline uint64_t ril_arena_tuple_new(RilNogcRuntime *rt, uint64_t len) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena tuple allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    size_t n = (size_t)len;
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8);
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_TUPLE;
    h->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = 0;
    h->len = n;
    memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

static inline uint64_t ril_arena_box_f64(RilNogcRuntime *rt, double val) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena f64 box allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, 24u, 8u);
    RilHeader *h = (RilHeader *)(void *)raw;
    h->next = (uint8_t *)(void *)rt->active_arena;
    h->kind = RIL_KIND_F64;
    h->flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    h->age = 0;
    h->aux = 0;
    memcpy(raw + 16u, &val, sizeof(double));
    return (uint64_t)(uintptr_t)raw;
}

static inline double ril_unbox_f64(uint64_t val) {
    double out = 0.0;
    if (val != 0 && (val & 7u) == 0) {
        memcpy(&out, (const uint8_t *)(uintptr_t)val + 16u, sizeof(double));
    }
    return out;
}

static inline uint64_t ril_arena_tag_new(RilNogcRuntime *rt, uint64_t tag_id, uint64_t len) {
    if (rt->active_arena == NULL) {
        fprintf(stderr, "runtime error: arena tag allocation outside Sys::Arena::scope\n");
        exit(1);
    }
    size_t n = (size_t)len;
    if (n == 1) {
        RilTag1 *t = (RilTag1 *)(void *)ril_arena_alloc_aligned(rt->active_arena, sizeof(RilTag1), 8);
        t->header.next = (uint8_t *)(void *)rt->active_arena;
        t->header.kind = RIL_KIND_TAG1;
        t->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
        t->header.age = 0;
        t->header.aux = (uint32_t)tag_id;
        t->payload = RIL_TAG_UNIT;
        return (uint64_t)(uintptr_t)t;
    }
    if (n == 2) {
        RilTag2 *t = (RilTag2 *)(void *)ril_arena_alloc_aligned(rt->active_arena, sizeof(RilTag2), 8);
        t->header.next = (uint8_t *)(void *)rt->active_arena;
        t->header.kind = RIL_KIND_TAG2;
        t->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
        t->header.age = 0;
        t->header.aux = (uint32_t)tag_id;
        t->a = RIL_TAG_UNIT;
        t->b = RIL_TAG_UNIT;
        return (uint64_t)(uintptr_t)t;
    }
    size_t total = sizeof(RilSeqHeader) + n * sizeof(uint64_t);
    uint8_t *raw = ril_arena_alloc_aligned(rt->active_arena, total, 8);
    RilSeqHeader *h = (RilSeqHeader *)(void *)raw;
    h->header.next = (uint8_t *)(void *)rt->active_arena;
    h->header.kind = RIL_KIND_TAG_N;
    h->header.flags = RIL_FLAG_NON_GC | RIL_FLAG_ARENA;
    h->header.age = 0;
    h->header.aux = (uint32_t)tag_id;
    h->len = n;
    memset(raw + sizeof(RilSeqHeader), 0, n * sizeof(uint64_t));
    return (uint64_t)(uintptr_t)raw;
}

/* --- Array, record, tuple, and tag accessors --- */
static inline uint64_t ril_len(RilNogcRuntime *rt, uint64_t obj) {
    (void)rt;
    if (obj == 0 || (obj & 7u) != 0) {
        return ril_tag_int(0);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    if (h->kind == RIL_KIND_ARRAY) {
        return ril_tag_int((int64_t)((const RilRawVec *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        return ril_tag_int((int64_t)((const RilF64Vec *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        return ril_tag_int((int64_t)((const RilStaticBytes *)(uintptr_t)obj)->len);
    }
    if (h->kind == RIL_KIND_RECORD || h->kind == RIL_KIND_TUPLE || h->kind == RIL_KIND_TAG_N) {
        return ril_tag_int((int64_t)((const RilSeqHeader *)(uintptr_t)obj)->len);
    }
    return ril_tag_int(0);
}

static inline uint64_t ril_append(RilNogcRuntime *rt, uint64_t arr, uint64_t item) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    if (v->len == v->cap) {
        size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
        RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
        uint64_t *next_ptr = (uint64_t *)(void *)ril_arena_alloc_aligned(
            owner, next_cap * sizeof(uint64_t), 8
        );
        if (v->len > 0 && v->ptr != NULL) {
            memcpy(next_ptr, v->ptr, v->len * sizeof(uint64_t));
        }
        v->ptr = next_ptr;
        v->cap = next_cap;
    }
    v->ptr[v->len++] = item;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_f64_array_push(RilNogcRuntime *rt, uint64_t arr, double item) {
    (void)rt;
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    if (v->len == v->cap) {
        size_t next_cap = v->cap == 0 ? 4 : v->cap * 2;
        RilArenaHeader *owner = (RilArenaHeader *)(void *)v->header.next;
        double *next_ptr = (double *)(void *)ril_arena_alloc_aligned(
            owner, next_cap * sizeof(double), 8
        );
        if (v->len > 0 && v->ptr != NULL) {
            memcpy(next_ptr, v->ptr, v->len * sizeof(double));
        }
        v->ptr = next_ptr;
        v->cap = next_cap;
    }
    v->ptr[v->len++] = item;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_get_proved(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    return v->ptr[(size_t)ril_untag_int(idx_v)];
}

static inline uint64_t ril_array_get(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilRawVec *v = (const RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (size_t)idx >= v->len) {
        fprintf(stderr, "runtime error: array index out of bounds\n");
        exit(1);
    }
    return v->ptr[(size_t)idx];
}

static inline uint64_t ril_array_set_proved(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    v->ptr[(size_t)ril_untag_int(idx_v)] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_set(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v, uint64_t val) {
    (void)rt;
    RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (size_t)idx >= v->len) {
        fprintf(stderr, "runtime error: array index out of bounds\n");
        exit(1);
    }
    v->ptr[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline double ril_f64_array_get_proved(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilF64Vec *v = (const RilF64Vec *)(uintptr_t)arr;
    return v->ptr[(size_t)ril_untag_int(idx_v)];
}

static inline double ril_f64_array_get(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v) {
    (void)rt;
    const RilF64Vec *v = (const RilF64Vec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (size_t)idx >= v->len) {
        fprintf(stderr, "runtime error: f64 array index out of bounds\n");
        exit(1);
    }
    return v->ptr[(size_t)idx];
}

static inline uint64_t ril_f64_array_set_proved(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v, double val) {
    (void)rt;
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    v->ptr[(size_t)ril_untag_int(idx_v)] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_f64_array_set(RilNogcRuntime *rt, uint64_t arr, uint64_t idx_v, double val) {
    (void)rt;
    RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
    int64_t idx = ril_untag_int(idx_v);
    if (idx < 0 || (size_t)idx >= v->len) {
        fprintf(stderr, "runtime error: f64 array index out of bounds\n");
        exit(1);
    }
    v->ptr[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_array_swap(RilNogcRuntime *rt, uint64_t arr, uint64_t a_v, uint64_t b_v) {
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

static inline uint64_t ril_array_reverse(RilNogcRuntime *rt, uint64_t arr) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)arr;
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        for (size_t i = 0, j = v->len; i + 1 < j; i++, j--) {
            double tmp = v->ptr[i];
            v->ptr[i] = v->ptr[j - 1];
            v->ptr[j - 1] = tmp;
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

static inline int ril_cmp_small_int_qsort(const void *pa, const void *pb) {
    int64_t a = ril_untag_int(*(const uint64_t *)pa);
    int64_t b = ril_untag_int(*(const uint64_t *)pb);
    return (a > b) - (a < b);
}

static inline int ril_cmp_f64_qsort(const void *pa, const void *pb) {
    double a = *(const double *)pa;
    double b = *(const double *)pb;
    if (a < b) return -1;
    if (a > b) return 1;
    return 0;
}

static inline uint64_t ril_array_sort(RilNogcRuntime *rt, uint64_t arr) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)arr;
    if (h->kind == RIL_KIND_FLOAT_ARRAY) {
        RilF64Vec *v = (RilF64Vec *)(uintptr_t)arr;
        if (v->len > 1) {
            qsort(v->ptr, v->len, sizeof(double), ril_cmp_f64_qsort);
        }
    } else {
        RilRawVec *v = (RilRawVec *)(uintptr_t)arr;
        if (v->len > 1) {
            qsort(v->ptr, v->len, sizeof(uint64_t), ril_cmp_small_int_qsort);
        }
    }
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_record_get(RilNogcRuntime *rt, uint64_t rec, uint64_t idx) {
    (void)rt;
    const uint64_t *fields = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)rec + sizeof(RilSeqHeader));
    return fields[(size_t)idx];
}

static inline uint64_t ril_record_set(RilNogcRuntime *rt, uint64_t rec, uint64_t idx, uint64_t val) {
    (void)rt;
    uint64_t *fields = (uint64_t *)(void *)((uint8_t *)(uintptr_t)rec + sizeof(RilSeqHeader));
    fields[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline double ril_record_get_f64(RilNogcRuntime *rt, uint64_t rec, uint64_t idx) {
    return ril_u64_to_f64(ril_record_get(rt, rec, idx));
}

static inline uint64_t ril_record_set_f64(RilNogcRuntime *rt, uint64_t rec, uint64_t idx, double val) {
    return ril_record_set(rt, rec, idx, ril_f64_to_u64(val));
}

static inline uint64_t ril_load(RilNogcRuntime *rt, uint64_t obj, uint64_t key_v) {
    (void)rt;
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    int64_t idx = ril_untag_int(key_v);
    if (h->kind == RIL_KIND_TAG1) {
        return ((const RilTag1 *)(uintptr_t)obj)->payload;
    }
    if (h->kind == RIL_KIND_TAG2) {
        const RilTag2 *t = (const RilTag2 *)(uintptr_t)obj;
        return (idx == 0) ? t->a : t->b;
    }
    if (h->kind == RIL_KIND_ARRAY) {
        return ril_array_get(rt, obj, key_v);
    }
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
        if (idx < 0 || (size_t)idx >= sb->len) {
            fprintf(stderr, "runtime error: bytes index out of bounds\n");
            exit(1);
        }
        return ril_tag_int((int64_t)sb->ptr[(size_t)idx]);
    }
    const uint64_t *items = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)obj + sizeof(RilSeqHeader));
    return items[(size_t)idx];
}

static inline uint64_t ril_store(RilNogcRuntime *rt, uint64_t obj, uint64_t key_v, uint64_t val) {
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    int64_t idx = ril_untag_int(key_v);
    if (h->kind == RIL_KIND_TAG1) {
        ((RilTag1 *)(uintptr_t)obj)->payload = val;
        return RIL_TAG_UNIT;
    }
    if (h->kind == RIL_KIND_TAG2) {
        RilTag2 *t = (RilTag2 *)(uintptr_t)obj;
        if (idx == 0) t->a = val; else t->b = val;
        return RIL_TAG_UNIT;
    }
    if (h->kind == RIL_KIND_ARRAY) {
        return ril_array_set(rt, obj, key_v, val);
    }
    uint64_t *items = (uint64_t *)(void *)((uint8_t *)(uintptr_t)obj + sizeof(RilSeqHeader));
    items[(size_t)idx] = val;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_is_tag_id(RilNogcRuntime *rt, uint64_t obj, uint64_t expected_tag) {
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

/* --- Bitops, raw math, raw fd I/O, and exit --- */
static inline uint64_t ril_sys_clz_u32(RilNogcRuntime *rt, uint64_t val) {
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

static inline uint64_t ril_sys_ctz_u32(RilNogcRuntime *rt, uint64_t val) {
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

static inline uint64_t ril_sys_popcount_u32(RilNogcRuntime *rt, uint64_t val) {
    (void)rt;
    uint32_t x = (uint32_t)ril_untag_int(val);
    int64_t n = 0;
    while (x != 0u) {
        x &= (x - 1u);
        n++;
    }
    return ril_tag_int(n);
}

static inline uint64_t ril_sys_write_byte(RilNogcRuntime *rt, uint64_t fd_v, uint64_t byte_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    uint8_t b = (uint8_t)ril_untag_int(byte_v);
#if defined(_WIN32)
    int n = _write(fd, &b, 1u);
    return ril_tag_int(n >= 0 ? (int64_t)n : -1);
#else
    ssize_t n = write(fd, &b, 1u);
    return ril_tag_int(n >= 0 ? (int64_t)n : -(int64_t)errno);
#endif
}

static inline uint64_t ril_sys_write_buf(
    RilNogcRuntime *rt,
    uint64_t fd_v,
    uint64_t handle,
    uint64_t off_v,
    uint64_t count_v
) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    if (hdr == NULL || off < 0 || count < 0) {
        return ril_tag_int(-1);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (uoff > hdr->len || ucnt > hdr->len - uoff) {
        return ril_tag_int(-1);
    }
    if (ucnt == 0) {
        return ril_tag_int(0);
    }
#if defined(_WIN32)
    int n = _write(fd, hdr->ptr + uoff, (unsigned int)ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : -1);
#else
    ssize_t n = write(fd, hdr->ptr + uoff, ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : -(int64_t)errno);
#endif
}

static inline uint64_t ril_sys_read_buf(
    RilNogcRuntime *rt,
    uint64_t fd_v,
    uint64_t handle,
    uint64_t off_v,
    uint64_t count_v
) {
    (void)rt;
    RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(handle);
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    if (hdr == NULL || off < 0 || count < 0) {
        return ril_tag_int(-1);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (uoff > hdr->len || ucnt > hdr->len - uoff) {
        return ril_tag_int(-1);
    }
    if (ucnt == 0) {
        return ril_tag_int(0);
    }
#if defined(_WIN32)
    int n = _read(fd, hdr->ptr + uoff, (unsigned int)ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : -1);
#else
    ssize_t n = read(fd, hdr->ptr + uoff, ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : -(int64_t)errno);
#endif
}

static inline uint64_t ril_sys_exit(RilNogcRuntime *rt, uint64_t code_v) {
    ril_nogc_rt_destroy(rt);
    exit((int)ril_untag_int(code_v));
    return RIL_TAG_UNIT;
}

#ifndef RIL_FREESTANDING
static inline uint64_t ril_time_now_ns(RilNogcRuntime *rt) {
    (void)rt;
    static uint64_t origin_ns = 0u;
    static bool origin_init = false;
    uint64_t cur_ns = 0u;
#if defined(_WIN32)
    LARGE_INTEGER freq, cnt;
    QueryPerformanceFrequency(&freq);
    QueryPerformanceCounter(&cnt);
    if (freq.QuadPart > 0) {
        cur_ns = (uint64_t)cnt.QuadPart * UINT64_C(1000000000) / (uint64_t)freq.QuadPart;
    }
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
        cur_ns = (uint64_t)ts.tv_sec * UINT64_C(1000000000) + (uint64_t)ts.tv_nsec;
    }
#endif
    if (!origin_init) {
        origin_ns = cur_ns;
        origin_init = true;
    }
    uint64_t diff = cur_ns >= origin_ns ? (cur_ns - origin_ns) : 0u;
    if (diff > UINT64_C(4611686018427387903)) {
        diff = UINT64_C(4611686018427387903);
    }
    return ril_tag_int((int64_t)diff);
}

static inline uint64_t ril_time_now_ms(RilNogcRuntime *rt) {
    int64_t ns = ril_untag_int(ril_time_now_ns(rt));
    return ril_tag_int(ns / INT64_C(1000000));
}

static inline uint64_t ril_time_sleep_ms(RilNogcRuntime *rt, uint64_t ms_v) {
    (void)rt;
    int64_t ms = ril_untag_int(ms_v);
    if (ms <= 0) {
        return RIL_TAG_UNIT;
    }
#if defined(_WIN32)
    Sleep((DWORD)ms);
#else
    struct timespec req;
    req.tv_sec = (time_t)(ms / 1000);
    req.tv_nsec = (long)((ms % 1000) * 1000000);
    (void)nanosleep(&req, NULL);
#endif
    return RIL_TAG_UNIT;
}
#endif

static inline double ril_f64_rem_raw(RilNogcRuntime *rt, double a, double b) { (void)rt; return fmod(a, b); }
static inline double ril_math_round_raw(RilNogcRuntime *rt, double a) { (void)rt; return round(a); }
static inline double ril_math_pow_raw(RilNogcRuntime *rt, double a, double b) { (void)rt; return pow(a, b); }
static inline double ril_math_exp_raw(RilNogcRuntime *rt, double a) { (void)rt; return exp(a); }
static inline double ril_math_ln_raw(RilNogcRuntime *rt, double a) { (void)rt; return log(a); }
static inline double ril_math_sin_raw(RilNogcRuntime *rt, double a) { (void)rt; return sin(a); }
static inline double ril_math_cos_raw(RilNogcRuntime *rt, double a) { (void)rt; return cos(a); }
static inline double ril_math_tan_raw(RilNogcRuntime *rt, double a) { (void)rt; return tan(a); }
static inline double ril_math_atan2_raw(RilNogcRuntime *rt, double y, double x) { (void)rt; return atan2(y, x); }

#ifdef __cplusplus
}
#endif

#endif /* RIL_NOGC_RT_H */
