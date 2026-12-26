/*
 * Ril Zero-GC Portable C11 Runtime (ril_core_rt.h)
 *
 * Self-contained single-header runtime for `--target c` (`no = ["gc"]`).
 * Zero GC, zero BigInt, zero coroutines, strict C11 (-std=c11 -Wall -Wextra -Werror -Wpedantic).
 */
#ifndef RIL_CORE_RT_H
#define RIL_CORE_RT_H

#if !defined(_WIN32) && !defined(RIL_FREESTANDING) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 199309L
#endif

#include <limits.h>
#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
/* @ril-section: ATOMICS */
#if !defined(__STDC_NO_ATOMICS__) && !(defined(RIL_FREESTANDING) && defined(RIL_FREESTANDING_SW_ATOMICS))
#include <stdatomic.h>
#endif
/* @ril-end-section */

#ifndef RIL_FREESTANDING
/* @ril-section: MATH_FMT */
#include <math.h>
/* @ril-end-section */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#if defined(_WIN32)
/* @ril-section: OS_HOST | AIO */
#include <io.h>
/* @ril-end-section */
/* @ril-section: TIME | PAR_SYNC | STATIC_IRQ */
#include <windows.h>
/* @ril-end-section */
#else
/* @ril-section: OS_HOST | AIO */
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
/* @ril-end-section */
/* @ril-section: PAR_SYNC | STATIC_IRQ */
#include <pthread.h>
/* @ril-end-section */
/* @ril-section: TIME */
#include <time.h>
/* @ril-end-section */
/* @ril-section: OS_HOST | PAR_SYNC | AIO */
#include <unistd.h>
/* @ril-end-section */
#endif
#elif defined(RIL_FREESTANDING_LIBM)
/* @ril-section: MATH_FMT */
#include <math.h>
/* @ril-end-section */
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

/* @ril-section: MATH_FMT */
#ifndef RIL_FREESTANDING
static inline double ril_f64_sqrt(double x) { return sqrt(x); }
static inline double ril_f64_floor(double x) { return floor(x); }
static inline double ril_f64_ceil(double x) { return ceil(x); }
static inline double ril_f64_trunc(double x) { return trunc(x); }
#else
static inline double ril_f64_trunc(double x) {
    uint64_t bits = ril_f64_to_u64(x);
    int exp = (int)((bits >> 52) & UINT64_C(0x7FF)) - 1023;
    if (exp < 0) {
        return ril_u64_to_f64(bits & UINT64_C(0x8000000000000000));
    }
    if (exp >= 52) {
        return x;
    }
    uint64_t mask = (UINT64_C(1) << (unsigned)(52 - exp)) - UINT64_C(1);
    return ril_u64_to_f64(bits & ~mask);
}

static inline double ril_f64_floor(double x) {
    double t = ril_f64_trunc(x);
    return (t > x) ? (t - 1.0) : t;
}

static inline double ril_f64_ceil(double x) {
    double t = ril_f64_trunc(x);
    return (t < x) ? (t + 1.0) : t;
}

static inline double ril_f64_sqrt(double x) {
    if (x != x || x < 0.0) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    if (x == 0.0 || x == ril_u64_to_f64(UINT64_C(0x7FF0000000000000))) {
        return x;
    }
    uint64_t bits = ril_f64_to_u64(x);
    uint64_t guess_bits = (bits >> 1) + (UINT64_C(1023) << 51);
    double g = ril_u64_to_f64(guess_bits);
    for (int i = 0; i < 8; i++) {
        g = 0.5 * (g + x / g);
    }
    return g;
}
#endif

#ifndef RIL_FREESTANDING
static inline float ril_f32_sqrt(float x) { return sqrtf(x); }
static inline float ril_f32_floor(float x) { return floorf(x); }
static inline float ril_f32_ceil(float x) { return ceilf(x); }
static inline float ril_f32_trunc(float x) { return truncf(x); }
#else
static inline float ril_f32_trunc(float x) { return (float)ril_f64_trunc((double)x); }
static inline float ril_f32_floor(float x) { return (float)ril_f64_floor((double)x); }
static inline float ril_f32_ceil(float x) { return (float)ril_f64_ceil((double)x); }
static inline float ril_f32_sqrt(float x) { return (float)ril_f64_sqrt((double)x); }
#endif
/* @ril-end-section */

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
    (void)val;
    return rt->unwinding ? 1 : 0;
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
        node_bytes = 24u;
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

/* @ril-section: FFI */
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

/* @ril-end-section */

/* @ril-section: SYS_BUF */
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

static inline uint64_t ril_sys_buf_equal(RilCoreRuntime *rt, uint64_t a_h, uint64_t b_h) {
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

/* @ril-end-section */

/* @ril-section: ARENA | COLLECTIONS */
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
/* @ril-end-section */

/* @ril-section: ARENA */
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

/* @ril-end-section */

/* @ril-section: COLLECTIONS */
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

/* @ril-end-section */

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

/* @ril-section: OS_HOST */
#ifndef RIL_FREESTANDING
static inline int64_t ril_sys_norm_errno(int err) {
    switch (err) {
#ifdef ENOENT
        case ENOENT: return -1;
#endif
#ifdef EACCES
        case EACCES: return -2;
#endif
#ifdef EPERM
        case EPERM: return -2;
#endif
#ifdef EEXIST
        case EEXIST: return -3;
#endif
#ifdef EPIPE
        case EPIPE: return -4;
#endif
#ifdef EINTR
        case EINTR: return -5;
#endif
#ifdef EAGAIN
        case EAGAIN: return -6;
#endif
#if defined(EWOULDBLOCK) && (!defined(EAGAIN) || (EWOULDBLOCK != EAGAIN))
        case EWOULDBLOCK: return -6;
#endif
#ifdef EBADF
        case EBADF: return -7;
#endif
#ifdef EINVAL
        case EINVAL: return -8;
#endif
#ifdef ENOSYS
        case ENOSYS: return -9;
#endif
#ifdef EOPNOTSUPP
        case EOPNOTSUPP: return -9;
#endif
        default: return -100 - (int64_t)(err > 0 ? err : 0);
    }
}

static inline uint64_t ril_sys_fd_open_raw_bytes(
    const uint8_t *bytes,
    size_t n,
    int64_t flags,
    int64_t mode
) {
    if (bytes == NULL || n == 0u || n == SIZE_MAX) {
        return ril_tag_int(-8);
    }
    char *cpath = (char *)malloc(n + 1u);
    if (cpath == NULL) {
        return ril_tag_int(-112);
    }
    for (size_t i = 0; i < n; i++) {
        if (bytes[i] == 0u) {
            free(cpath);
            return ril_tag_int(-8);
        }
        cpath[i] = (char)bytes[i];
    }
    cpath[n] = '\0';
#if defined(_WIN32)
    free(cpath);
    (void)flags;
    (void)mode;
    return ril_tag_int(-9);
#else
    int os_flags = (int)(flags & 3);
    if ((flags & 64) != 0) os_flags |= O_CREAT;
    if ((flags & 512) != 0) os_flags |= O_TRUNC;
    if ((flags & 2048) != 0) os_flags |= O_NONBLOCK;
    int fd = open(cpath, os_flags, (mode_t)mode);
    int err = errno;
    free(cpath);
    return ril_tag_int(fd >= 0 ? (int64_t)fd : ril_sys_norm_errno(err));
#endif
}

static inline uint64_t ril_sys_fd_open(
    RilCoreRuntime *rt,
    uint64_t path_val,
    uint64_t flags_v,
    uint64_t mode_v
) {
    (void)rt;
    int64_t flags = ril_untag_int(flags_v);
    int64_t mode = ril_untag_int(mode_v);
    if (ril_is_small_int(path_val)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(path_val);
        if (hdr == NULL || hdr->elem_size != 1u) {
            return ril_tag_int(-8);
        }
        return ril_sys_fd_open_raw_bytes(hdr->ptr, hdr->len, flags, mode);
    }
    if (path_val == 0 || (path_val & 7u) != 0) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)path_val;
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)path_val;
        return ril_sys_fd_open_raw_bytes(sb->ptr, sb->len, flags, mode);
    }
    if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
        const RilRawVec *v = (const RilRawVec *)(uintptr_t)path_val;
        return ril_sys_fd_open_raw_bytes((const uint8_t *)(const void *)v->ptr, v->len, flags, mode);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        const RilRawVec *v = (const RilRawVec *)(uintptr_t)path_val;
        if (v->len == 0u || v->len == SIZE_MAX) {
            return ril_tag_int(-8);
        }
        uint8_t *tmp = (uint8_t *)malloc(v->len);
        if (tmp == NULL) {
            return ril_tag_int(-112);
        }
        for (size_t i = 0; i < v->len; i++) {
            tmp[i] = (uint8_t)ril_untag_int(v->ptr[i]);
        }
        uint64_t rc = ril_sys_fd_open_raw_bytes(tmp, v->len, flags, mode);
        free(tmp);
        return rc;
    }
    return ril_tag_int(-8);
}

static inline uint64_t ril_sys_fd_close(RilCoreRuntime *rt, uint64_t fd_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 3) {
        return ril_tag_int(-9);
    }
#if defined(_WIN32)
    return ril_tag_int(-38);
#else
    int rc = close(fd);
    return ril_tag_int(rc == 0 ? 0 : -(int64_t)errno);
#endif
}

static inline uint64_t ril_sys_fd_poll(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t events_v,
    uint64_t timeout_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int events = (int)ril_untag_int(events_v);
    int timeout_ms = (int)ril_untag_int(timeout_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    (void)events;
    (void)timeout_ms;
    return ril_tag_int(-9);
#else
    struct pollfd pfd;
    pfd.fd = fd;
    pfd.events = (short)events;
    pfd.revents = 0;
    int rc = poll(&pfd, 1, timeout_ms);
    if (rc < 0) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    return ril_tag_int(rc == 0 ? 0 : (int64_t)pfd.revents);
#endif
}

static inline uint64_t ril_sys_fd_set_nonblocking(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t enabled_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    bool enabled = (enabled_v == RIL_TAG_TRUE);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    (void)enabled;
    return ril_tag_int(-9);
#else
    int cur = fcntl(fd, F_GETFL);
    if (cur < 0) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    int next = enabled ? (cur | O_NONBLOCK) : (cur & ~O_NONBLOCK);
    if (fcntl(fd, F_SETFL, next) < 0) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    return ril_tag_int(0);
#endif
}

static inline uint64_t ril_sys_fd_poll_many(
    RilCoreRuntime *rt,
    uint64_t fds_v,
    uint64_t timeout_v
) {
    (void)rt;
    int timeout_ms = (int)ril_untag_int(timeout_v);
    if (fds_v == 0 || (fds_v & 7u) != 0) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)fds_v;
    if (h->kind != RIL_KIND_ARRAY) {
        return ril_tag_int(-8);
    }
    const RilRawVec *vec = (const RilRawVec *)(uintptr_t)fds_v;
    size_t n = vec->len;
    if (n == 0u) {
        return ril_tag_int(0);
    }
#if defined(_WIN32)
    (void)timeout_ms;
    return ril_tag_int(-9);
#else
    struct pollfd stack_pfds[64];
    struct pollfd *pfds = stack_pfds;
    bool heap_alloc = false;
    if (n > 64u) {
        if (n > SIZE_MAX / sizeof(struct pollfd)) {
            return ril_tag_int(-112);
        }
        pfds = (struct pollfd *)malloc(n * sizeof(struct pollfd));
        if (pfds == NULL) {
            return ril_tag_int(-112);
        }
        heap_alloc = true;
    }
    for (size_t i = 0; i < n; i++) {
        uint64_t rec_v = vec->ptr[i];
        if (rec_v == 0 || (rec_v & 7u) != 0) {
            if (heap_alloc) free(pfds);
            return ril_tag_int(-8);
        }
        const RilSeqHeader *rh = (const RilSeqHeader *)(uintptr_t)rec_v;
        if (rh->header.kind != RIL_KIND_RECORD || rh->len < 3u) {
            if (heap_alloc) free(pfds);
            return ril_tag_int(-8);
        }
        const uint64_t *fields = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)rec_v + sizeof(RilSeqHeader));
        /* Alphabetical field order: slot 0 = events, slot 1 = fd, slot 2 = revents */
        pfds[i].events = (short)ril_untag_int(fields[0]);
        pfds[i].fd = (int)ril_untag_int(fields[1]);
        pfds[i].revents = 0;
    }
    int rc = poll(pfds, (nfds_t)n, timeout_ms);
    int err = errno;
    if (rc >= 0) {
        for (size_t i = 0; i < n; i++) {
            uint64_t rec_v = vec->ptr[i];
            uint64_t *fields = (uint64_t *)(void *)((uint8_t *)(uintptr_t)rec_v + sizeof(RilSeqHeader));
            fields[2] = ril_tag_int((int64_t)pfds[i].revents);
        }
    }
    if (heap_alloc) free(pfds);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(err) : (int64_t)rc);
#endif
}

static inline uint64_t ril_sys_fd_ioctl(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t req_raw,
    uint64_t arg_raw
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 0) {
        return ril_tag_int(-9);
    }
#if defined(_WIN32)
    (void)req_raw;
    (void)arg_raw;
    return ril_tag_int(-38);
#elif defined(__GLIBC__) || defined(__APPLE__)
    int rc = ioctl(fd, (unsigned long)req_raw, (uintptr_t)arg_raw);
    return ril_tag_int(rc >= 0 ? (int64_t)rc : -(int64_t)errno);
#else
    int rc = ioctl(fd, (int)req_raw, (uintptr_t)arg_raw);
    return ril_tag_int(rc >= 0 ? (int64_t)rc : -(int64_t)errno);
#endif
}

static inline uint64_t ril_sys_fd_sync(RilCoreRuntime *rt, uint64_t fd_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    return ril_tag_int(-9);
#else
    int rc = fsync(fd);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : 0);
#endif
}

static inline uint64_t ril_sys_fd_datasync(RilCoreRuntime *rt, uint64_t fd_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    return ril_tag_int(-9);
#elif defined(__APPLE__)
    int rc = fsync(fd);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : 0);
#else
    int rc = fdatasync(fd);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : 0);
#endif
}

static inline uint64_t ril_sys_fd_ioctl_bytes(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t req_raw,
    uint64_t buf_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    (void)req_raw;
    (void)buf_v;
    return ril_tag_int(-9);
#else
    if ((buf_v & RIL_SMALL_INT_TAG) != 0u) {
        RilSysBufHeader *bh = (RilSysBufHeader *)ril_decode_ptr(buf_v);
        if (!bh || bh->elem_size != 1u || (bh->len > 0u && !bh->ptr)) {
            return ril_tag_int(-8);
        }
#if defined(__GLIBC__) || defined(__APPLE__)
        int rc = ioctl(fd, (unsigned long)req_raw, bh->ptr);
#else
        int rc = ioctl(fd, (int)req_raw, bh->ptr);
#endif
        return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : (int64_t)rc);
    }
    if (buf_v == 0u || (buf_v & 7u) != 0u) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)buf_v;
    if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)buf_v;
        if (vec->header.aux != RIL_PACKED_U8) {
            return ril_tag_int(-8);
        }
#if defined(__GLIBC__) || defined(__APPLE__)
        int rc = ioctl(fd, (unsigned long)req_raw, (uint8_t *)(void *)vec->ptr);
#else
        int rc = ioctl(fd, (int)req_raw, (uint8_t *)(void *)vec->ptr);
#endif
        return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : (int64_t)rc);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)buf_v;
        size_t n = vec->len;
        uint8_t stack_buf[4096];
        uint8_t *heap_buf = NULL;
        uint8_t *ptr = stack_buf;
        if (n > sizeof(stack_buf)) {
            heap_buf = (uint8_t *)malloc(n);
            if (!heap_buf) {
                return ril_tag_int(-112);
            }
            ptr = heap_buf;
        }
        for (size_t i = 0u; i < n; i++) {
            ptr[i] = (uint8_t)ril_untag_int(vec->ptr[i]);
        }
#if defined(__GLIBC__) || defined(__APPLE__)
        int rc = ioctl(fd, (unsigned long)req_raw, ptr);
#else
        int rc = ioctl(fd, (int)req_raw, ptr);
#endif
        int err = rc < 0 ? errno : 0;
        if (rc >= 0) {
            for (size_t i = 0u; i < n; i++) {
                vec->ptr[i] = ril_tag_int((int64_t)ptr[i]);
            }
        }
        if (heap_buf) {
            free(heap_buf);
        }
        return ril_tag_int(rc < 0 ? ril_sys_norm_errno(err) : (int64_t)rc);
    }
    return ril_tag_int(-8);
#endif
}

typedef struct {
    int in_use;
    uint8_t *ptr;
    size_t len;
    int writable;
} RilMmapSlot;

#define RIL_MAX_MMAP_SLOTS 64u
static RilMmapSlot ril_mmap_slots[RIL_MAX_MMAP_SLOTS];

static inline uint64_t ril_sys_mmap_fd(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t off_raw,
    uint64_t len_v,
    uint64_t writable_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t len_i = ril_untag_int(len_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
    if (len_i <= 0) {
        return ril_tag_int(-8);
    }
    int writable = writable_v == RIL_TAG_TRUE ? 1 : 0;
#if defined(_WIN32)
    (void)off_raw;
    (void)writable;
    return ril_tag_int(-9);
#else
    int prot = writable ? (PROT_READ | PROT_WRITE) : PROT_READ;
    void *p = mmap(NULL, (size_t)len_i, prot, MAP_SHARED, fd, (off_t)off_raw);
    if (p == MAP_FAILED) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    for (size_t i = 0u; i < RIL_MAX_MMAP_SLOTS; i++) {
        if (!ril_mmap_slots[i].in_use) {
            ril_mmap_slots[i].in_use = 1;
            ril_mmap_slots[i].ptr = (uint8_t *)p;
            ril_mmap_slots[i].len = (size_t)len_i;
            ril_mmap_slots[i].writable = writable;
            return ril_tag_int((int64_t)(i + 1u));
        }
    }
    (void)munmap(p, (size_t)len_i);
    return ril_tag_int(-112);
#endif
}

static inline uint64_t ril_sys_munmap(RilCoreRuntime *rt, uint64_t id_v) {
    (void)rt;
    int64_t id = ril_untag_int(id_v);
    if (id < 1 || (size_t)id > RIL_MAX_MMAP_SLOTS) {
        return ril_tag_int(-8);
    }
    RilMmapSlot *slot = &ril_mmap_slots[(size_t)(id - 1)];
    if (!slot->in_use) {
        return ril_tag_int(-7);
    }
    uint8_t *p = slot->ptr;
    size_t len = slot->len;
    slot->in_use = 0;
    slot->ptr = NULL;
    slot->len = 0u;
    slot->writable = 0;
#if defined(_WIN32)
    (void)p;
    (void)len;
    return ril_tag_int(-9);
#else
    int rc = munmap((void *)p, len);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : 0);
#endif
}

static inline uint64_t ril_sys_mmap_len(RilCoreRuntime *rt, uint64_t id_v) {
    (void)rt;
    int64_t id = ril_untag_int(id_v);
    if (id < 1 || (size_t)id > RIL_MAX_MMAP_SLOTS) {
        return ril_tag_int(0);
    }
    const RilMmapSlot *slot = &ril_mmap_slots[(size_t)(id - 1)];
    return ril_tag_int(slot->in_use ? (int64_t)slot->len : 0);
}

static inline uint64_t ril_sys_mmap_read_into(
    RilCoreRuntime *rt,
    uint64_t id_v,
    uint64_t off_v,
    uint64_t dst_v,
    uint64_t count_v
) {
    (void)rt;
    int64_t id = ril_untag_int(id_v);
    int64_t off_i = ril_untag_int(off_v);
    int64_t cnt_i = ril_untag_int(count_v);
    if (id < 1 || (size_t)id > RIL_MAX_MMAP_SLOTS || off_i < 0 || cnt_i < 0) {
        return ril_tag_int(-8);
    }
    const RilMmapSlot *slot = &ril_mmap_slots[(size_t)(id - 1)];
    if (!slot->in_use) {
        return ril_tag_int(-7);
    }
    size_t off = (size_t)off_i;
    size_t cnt = (size_t)cnt_i;
    if (off > slot->len || cnt > slot->len - off) {
        return ril_tag_int(-8);
    }
    const volatile uint8_t *src = (const volatile uint8_t *)(slot->ptr + off);
    if ((dst_v & RIL_SMALL_INT_TAG) != 0u) {
        RilSysBufHeader *bh = (RilSysBufHeader *)ril_decode_ptr(dst_v);
        if (!bh || bh->elem_size != 1u || cnt > bh->len) {
            return ril_tag_int(-8);
        }
        for (size_t i = 0u; i < cnt; i++) {
            bh->ptr[i] = src[i];
        }
        return ril_tag_int((int64_t)cnt);
    }
    if (dst_v == 0u || (dst_v & 7u) != 0u) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)dst_v;
    if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)dst_v;
        if (vec->header.aux != RIL_PACKED_U8 || cnt > vec->len) {
            return ril_tag_int(-8);
        }
        uint8_t *vp = (uint8_t *)(void *)vec->ptr;
        for (size_t i = 0u; i < cnt; i++) {
            vp[i] = src[i];
        }
        return ril_tag_int((int64_t)cnt);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)dst_v;
        if (cnt > vec->len) {
            return ril_tag_int(-8);
        }
        for (size_t i = 0u; i < cnt; i++) {
            vec->ptr[i] = ril_tag_int((int64_t)src[i]);
        }
        return ril_tag_int((int64_t)cnt);
    }
    return ril_tag_int(-8);
}

static inline uint64_t ril_sys_mmap_write_from(
    RilCoreRuntime *rt,
    uint64_t id_v,
    uint64_t off_v,
    uint64_t src_v,
    uint64_t count_v
) {
    (void)rt;
    int64_t id = ril_untag_int(id_v);
    int64_t off_i = ril_untag_int(off_v);
    int64_t cnt_i = ril_untag_int(count_v);
    if (id < 1 || (size_t)id > RIL_MAX_MMAP_SLOTS || off_i < 0 || cnt_i < 0) {
        return ril_tag_int(-8);
    }
    const RilMmapSlot *slot = &ril_mmap_slots[(size_t)(id - 1)];
    if (!slot->in_use) {
        return ril_tag_int(-7);
    }
    if (!slot->writable) {
        return ril_tag_int(-2);
    }
    size_t off = (size_t)off_i;
    size_t cnt = (size_t)cnt_i;
    if (off > slot->len || cnt > slot->len - off) {
        return ril_tag_int(-8);
    }
    volatile uint8_t *dst = (volatile uint8_t *)(slot->ptr + off);
    if ((src_v & RIL_SMALL_INT_TAG) != 0u) {
        const RilSysBufHeader *bh = (const RilSysBufHeader *)ril_decode_ptr(src_v);
        if (!bh || bh->elem_size != 1u || cnt > bh->len) {
            return ril_tag_int(-8);
        }
        for (size_t i = 0u; i < cnt; i++) {
            dst[i] = bh->ptr[i];
        }
        return ril_tag_int((int64_t)cnt);
    }
    if (src_v == 0u || (src_v & 7u) != 0u) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)src_v;
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)src_v;
        if (cnt > sb->len) {
            return ril_tag_int(-8);
        }
        for (size_t i = 0u; i < cnt; i++) {
            dst[i] = sb->ptr[i];
        }
        return ril_tag_int((int64_t)cnt);
    }
    if (h->kind == RIL_KIND_PACKED_ARRAY) {
        const RilRawVec *vec = (const RilRawVec *)(uintptr_t)src_v;
        if (vec->header.aux != RIL_PACKED_U8 || cnt > vec->len) {
            return ril_tag_int(-8);
        }
        const uint8_t *vp = (const uint8_t *)(const void *)vec->ptr;
        for (size_t i = 0u; i < cnt; i++) {
            dst[i] = vp[i];
        }
        return ril_tag_int((int64_t)cnt);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        const RilRawVec *vec = (const RilRawVec *)(uintptr_t)src_v;
        if (cnt > vec->len) {
            return ril_tag_int(-8);
        }
        for (size_t i = 0u; i < cnt; i++) {
            dst[i] = (uint8_t)ril_untag_int(vec->ptr[i]);
        }
        return ril_tag_int((int64_t)cnt);
    }
    return ril_tag_int(-8);
}

static inline int64_t ril_sys_random_fill_slice(uint8_t *dst, size_t len) {
    if (len == 0u) {
        return 0;
    }
#if defined(_WIN32)
    (void)dst;
    return -9;
#else
    int flags = O_RDONLY;
#ifdef O_CLOEXEC
    flags |= O_CLOEXEC;
#endif
    int fd = open("/dev/urandom", flags);
    if (fd < 0) {
        return ril_sys_norm_errno(errno);
    }
    size_t filled = 0u;
    int64_t rc = 0;
    while (filled < len) {
        ssize_t n = read(fd, dst + filled, len - filled);
        if (n > 0) {
            filled += (size_t)n;
        } else if (n == 0) {
            rc = -8;
            break;
        } else if (errno == EINTR) {
            continue;
        } else {
            rc = ril_sys_norm_errno(errno);
            break;
        }
    }
    (void)close(fd);
    return rc;
#endif
}

static inline uint64_t ril_sys_random_fill(RilCoreRuntime *rt, uint64_t dst_v) {
    (void)rt;
    if ((dst_v & RIL_SMALL_INT_TAG) != 0u) {
        RilSysBufHeader *bh = (RilSysBufHeader *)ril_decode_ptr(dst_v);
        if (!bh || bh->elem_size != 1u) {
            return ril_tag_int(-8);
        }
        return ril_tag_int(ril_sys_random_fill_slice(bh->ptr, bh->len));
    }
    if (dst_v == 0u || (dst_v & 7u) != 0u) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)dst_v;
    if (h->kind == RIL_KIND_PACKED_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)dst_v;
        if (vec->header.aux != RIL_PACKED_U8) {
            return ril_tag_int(-8);
        }
        return ril_tag_int(ril_sys_random_fill_slice((uint8_t *)(void *)vec->ptr, vec->len));
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *vec = (RilRawVec *)(uintptr_t)dst_v;
        uint8_t chunk[4096];
        size_t off = 0u;
        while (off < vec->len) {
            size_t n = vec->len - off;
            if (n > sizeof(chunk)) {
                n = sizeof(chunk);
            }
            int64_t rc = ril_sys_random_fill_slice(chunk, n);
            if (rc < 0) {
                return ril_tag_int(rc);
            }
            for (size_t i = 0u; i < n; i++) {
                vec->ptr[off + i] = ril_tag_int((int64_t)chunk[i]);
            }
            off += n;
        }
        return ril_tag_int(0);
    }
    return ril_tag_int(-8);
}

static inline uint64_t ril_sys_write_raw_bytes(int fd, const uint8_t *ptr, size_t ucnt) {
    if (ucnt == 0u) {
        return ril_tag_int(0);
    }
#if defined(_WIN32)
    int n = _write(fd, ptr, (unsigned int)ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : ril_sys_norm_errno(errno));
#else
    ssize_t n = write(fd, ptr, ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : ril_sys_norm_errno(errno));
#endif
}

static inline uint64_t ril_sys_read_raw_bytes(int fd, uint8_t *ptr, size_t ucnt) {
    if (ucnt == 0u) {
        return ril_tag_int(0);
    }
#if defined(_WIN32)
    int n = _read(fd, ptr, (unsigned int)ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : ril_sys_norm_errno(errno));
#else
    ssize_t n = read(fd, ptr, ucnt);
    return ril_tag_int(n >= 0 ? (int64_t)n : ril_sys_norm_errno(errno));
#endif
}

static inline uint64_t ril_sys_write_buf(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t seq_val,
    uint64_t off_v,
    uint64_t count_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    if (off < 0 || count < 0) {
        return ril_tag_int(-8);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (ril_is_small_int(seq_val)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(seq_val);
        if (hdr == NULL || (uint64_t)off > (uint64_t)hdr->len ||
            (uint64_t)count > (uint64_t)hdr->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_sys_write_raw_bytes(fd, hdr->ptr + uoff, ucnt);
    }
    if (seq_val == 0 || (seq_val & 7u) != 0) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)seq_val;
    if (h->kind == RIL_KIND_STATIC_BYTES) {
        const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)sb->len || (uint64_t)count > (uint64_t)sb->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_sys_write_raw_bytes(fd, sb->ptr + uoff, ucnt);
    }
    if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
        const RilRawVec *v = (const RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_sys_write_raw_bytes(fd, ((const uint8_t *)(const void *)v->ptr) + uoff, ucnt);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        const RilRawVec *v = (const RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        uint8_t chunk[4096];
        size_t done = 0u;
        while (done < ucnt) {
            size_t n = (ucnt - done) < sizeof(chunk) ? (ucnt - done) : sizeof(chunk);
            for (size_t i = 0; i < n; i++) {
                chunk[i] = (uint8_t)ril_untag_int(v->ptr[uoff + done + i]);
            }
            int64_t w = ril_untag_int(ril_sys_write_raw_bytes(fd, chunk, n));
            if (w < 0) {
                return ril_tag_int(w);
            }
            if (w == 0) {
                break;
            }
            done += (size_t)w;
        }
        return ril_tag_int((int64_t)done);
    }
    return ril_tag_int(-8);
}

static inline uint64_t ril_sys_read_buf(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t seq_val,
    uint64_t off_v,
    uint64_t count_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    if (off < 0 || count < 0) {
        return ril_tag_int(-8);
    }
    if (fd < 0 || fd == 1 || fd == 2) {
        return ril_tag_int(-7);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (ril_is_small_int(seq_val)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(seq_val);
        if (hdr == NULL || (uint64_t)off > (uint64_t)hdr->len ||
            (uint64_t)count > (uint64_t)hdr->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_sys_read_raw_bytes(fd, hdr->ptr + uoff, ucnt);
    }
    if (seq_val == 0 || (seq_val & 7u) != 0) {
        return ril_tag_int(-8);
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)seq_val;
    if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_sys_read_raw_bytes(fd, ((uint8_t *)(void *)v->ptr) + uoff, ucnt);
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        uint8_t chunk[4096];
        size_t to_read = ucnt < sizeof(chunk) ? ucnt : sizeof(chunk);
        int64_t nr = ril_untag_int(ril_sys_read_raw_bytes(fd, chunk, to_read));
        if (nr > 0) {
            for (size_t i = 0; i < (size_t)nr; i++) {
                v->ptr[uoff + i] = ril_tag_int((int64_t)chunk[i]);
            }
        }
        return ril_tag_int(nr);
    }
    return ril_tag_int(-22);
}

static inline uint64_t ril_sys_exit(RilCoreRuntime *rt, uint64_t code_v) {
    ril_core_rt_destroy(rt);
    exit((int)ril_untag_int(code_v));
    return RIL_TAG_UNIT;
}

#endif /* !RIL_FREESTANDING */
/* @ril-end-section */

/* @ril-section: TIME */
#ifndef RIL_FREESTANDING
static inline uint64_t ril_time_now_ns(RilCoreRuntime *rt) {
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

static inline uint64_t ril_time_now_ms(RilCoreRuntime *rt) {
    int64_t ns = ril_untag_int(ril_time_now_ns(rt));
    return ril_tag_int(ns / INT64_C(1000000));
}

static inline uint64_t ril_time_sleep_ms(RilCoreRuntime *rt, uint64_t ms_v) {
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
#endif /* !RIL_FREESTANDING */
/* @ril-end-section */

/* @ril-section: MATH_FMT */
#if !defined(RIL_FREESTANDING) || defined(RIL_FREESTANDING_LIBM)
static inline double ril_f64_rem_raw(RilCoreRuntime *rt, double a, double b) { (void)rt; return fmod(a, b); }
static inline double ril_math_round_raw(RilCoreRuntime *rt, double a) { (void)rt; return round(a); }
static inline double ril_math_pow_raw(RilCoreRuntime *rt, double a, double b) { (void)rt; return pow(a, b); }
static inline double ril_math_exp_raw(RilCoreRuntime *rt, double a) { (void)rt; return exp(a); }
static inline double ril_math_ln_raw(RilCoreRuntime *rt, double a) { (void)rt; return log(a); }
static inline double ril_math_sin_raw(RilCoreRuntime *rt, double a) { (void)rt; return sin(a); }
static inline double ril_math_cos_raw(RilCoreRuntime *rt, double a) { (void)rt; return cos(a); }
static inline double ril_math_tan_raw(RilCoreRuntime *rt, double a) { (void)rt; return tan(a); }
static inline double ril_math_atan2_raw(RilCoreRuntime *rt, double y, double x) { (void)rt; return atan2(y, x); }
static inline float ril_f32_rem_raw(RilCoreRuntime *rt, float a, float b) { (void)rt; return fmodf(a, b); }
static inline float ril_to_f32_raw(RilCoreRuntime *rt, uint64_t a) { (void)rt; return (float)ril_untag_int(a); }
static inline uint64_t ril_to_f32(RilCoreRuntime *rt, uint64_t a) { (void)rt; return ril_tag_f32((float)ril_untag_int(a)); }
static inline float ril_math_round_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return roundf(a); }
static inline float ril_math_pow_f32_raw(RilCoreRuntime *rt, float a, float b) { (void)rt; return powf(a, b); }
static inline float ril_math_exp_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return expf(a); }
static inline float ril_math_ln_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return logf(a); }
static inline float ril_math_sin_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return sinf(a); }
static inline float ril_math_cos_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return cosf(a); }
static inline float ril_math_tan_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return tanf(a); }
static inline float ril_math_atan2_f32_raw(RilCoreRuntime *rt, float y, float x) { (void)rt; return atan2f(y, x); }
#else
static inline double ril_f64_rem_raw(RilCoreRuntime *rt, double a, double b) {
    (void)rt;
    if (b == 0.0 || a != a || b != b) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    return a - ril_f64_trunc(a / b) * b;
}

static inline float ril_f32_rem_raw(RilCoreRuntime *rt, float a, float b) {
    return (float)ril_f64_rem_raw(rt, (double)a, (double)b);
}

static inline float ril_to_f32_raw(RilCoreRuntime *rt, uint64_t a) {
    (void)rt;
    return (float)ril_untag_int(a);
}

static inline uint64_t ril_to_f32(RilCoreRuntime *rt, uint64_t a) {
    (void)rt;
    return ril_tag_f32((float)ril_untag_int(a));
}

static inline double ril_math_round_raw(RilCoreRuntime *rt, double a) {
    (void)rt;
    return (a >= 0.0) ? ril_f64_floor(a + 0.5) : ril_f64_ceil(a - 0.5);
}

static inline float ril_math_round_f32_raw(RilCoreRuntime *rt, float a) {
    return (float)ril_math_round_raw(rt, (double)a);
}
#endif

/* @ril-end-section */

/* @ril-section: ATOMICS */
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
/* @ril-end-section */

/* @ril-section: PAR_SYNC */
/* --- Fork-join Par::join, Mutex, and Channel --- */
typedef uint64_t (*RilParThunkFn)(RilCoreRuntime *, uint64_t, uint64_t);
typedef uint64_t (*RilParZeroFn)(RilCoreRuntime *, uint64_t);

static inline RilParThunkFn ril_u64_to_par_thunk(uint64_t addr) {
    union { uintptr_t u; RilParThunkFn f; } cvt;
    cvt.u = (uintptr_t)addr;
    return cvt.f;
}

static inline RilParZeroFn ril_u64_to_par_zero(uint64_t addr) {
    union { uintptr_t u; RilParZeroFn f; } cvt;
    cvt.u = (uintptr_t)addr;
    return cvt.f;
}

static inline void ril_run_par_branch(
    RilCoreRuntime *rt,
    uint64_t fn_addr,
    uint64_t env,
    uint64_t out_buf,
    bool sret_flag,
    bool is_thunk
) {
    uint64_t sret_ptr = sret_flag ? (out_buf + 8u) : 0u;
    uint64_t val = is_thunk
        ? ril_u64_to_par_thunk(fn_addr)(rt, env, sret_ptr)
        : ril_u64_to_par_zero(fn_addr)(rt, env);
    if (out_buf != 0u) {
        *(uint64_t *)(uintptr_t)out_buf = val;
    }
}

#ifdef RIL_FREESTANDING
static inline uint64_t ril_par_join(
    RilCoreRuntime *rt,
    uint64_t l_fn, uint64_t l_env, uint64_t l_buf,
    uint64_t r_fn, uint64_t r_env, uint64_t r_buf,
    uint64_t flags
) {
    ril_run_par_branch(rt, l_fn, l_env, l_buf, (flags & 1u) != 0u, (flags & 4u) != 0u);
    RilCoreRuntime right_rt;
    ril_core_rt_init(&right_rt);
    ril_run_par_branch(&right_rt, r_fn, r_env, r_buf, (flags & 2u) != 0u, (flags & 8u) != 0u);
    if (rt->unwinding == 0u && right_rt.unwinding != 0u) {
        rt->unwinding = right_rt.unwinding;
    }
    ril_core_rt_destroy(&right_rt);
    return RIL_TAG_UNIT;
}
#else
static inline uint64_t ril_par_available(RilCoreRuntime *rt) {
    (void)rt;
#if defined(_WIN32)
    SYSTEM_INFO si;
    GetSystemInfo(&si);
    int64_t n = (int64_t)si.dwNumberOfProcessors;
    return ril_tag_int(n > 0 ? n : 1);
#else
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    return ril_tag_int(n > 0 ? (int64_t)n : 1);
#endif
}

#if !defined(_WIN32)
#define RIL_PAR_POOL_CAP 256u

typedef struct RilParTask {
    uint64_t fn_addr;
    uint64_t env;
    uint64_t out_buf;
    bool sret_flag;
    bool is_thunk;
    bool done;
    uint8_t unwinding;
    pthread_mutex_t done_mu;
    pthread_cond_t done_cv;
} RilParTask;

typedef struct RilParPool {
    pthread_mutex_t mu;
    pthread_cond_t cv;
    RilParTask *ring[RIL_PAR_POOL_CAP];
    size_t head;
    size_t tail;
    size_t len;
    int initialized;
    int workers;
} RilParPool;

static RilParPool ril_par_pool = {
    PTHREAD_MUTEX_INITIALIZER,
    PTHREAD_COND_INITIALIZER,
    { NULL },
    0u, 0u, 0u, 0, 0
};

static inline void *ril_par_worker_loop(void *arg) {
    (void)arg;
    for (;;) {
        pthread_mutex_lock(&ril_par_pool.mu);
        while (ril_par_pool.len == 0u) {
            pthread_cond_wait(&ril_par_pool.cv, &ril_par_pool.mu);
        }
        RilParTask *task = ril_par_pool.ring[ril_par_pool.head];
        ril_par_pool.ring[ril_par_pool.head] = NULL;
        ril_par_pool.head = (ril_par_pool.head + 1u) % RIL_PAR_POOL_CAP;
        ril_par_pool.len--;
        pthread_mutex_unlock(&ril_par_pool.mu);
        if (task == NULL) continue;
        RilCoreRuntime wrt;
        ril_core_rt_init(&wrt);
        ril_run_par_branch(&wrt, task->fn_addr, task->env, task->out_buf, task->sret_flag, task->is_thunk);
        task->unwinding = wrt.unwinding;
        ril_core_rt_destroy(&wrt);
        pthread_mutex_lock(&task->done_mu);
        task->done = true;
        pthread_cond_signal(&task->done_cv);
        pthread_mutex_unlock(&task->done_mu);
    }
    return NULL;
}

static inline int ril_par_ensure_pool(void) {
    pthread_mutex_lock(&ril_par_pool.mu);
    if (!ril_par_pool.initialized) {
        ril_par_pool.initialized = 1;
        long cpus = sysconf(_SC_NPROCESSORS_ONLN);
        int target = (cpus > 1) ? (int)(cpus - 1) : 1;
        if (target > 15) target = 15;
        int spawned = 0;
        for (int i = 0; i < target; ++i) {
            pthread_t tid;
            if (pthread_create(&tid, NULL, ril_par_worker_loop, NULL) == 0) {
                pthread_detach(tid);
                spawned++;
            }
        }
        ril_par_pool.workers = spawned;
    }
    int w = ril_par_pool.workers;
    pthread_mutex_unlock(&ril_par_pool.mu);
    return w;
}

static inline uint64_t ril_par_join(
    RilCoreRuntime *rt,
    uint64_t l_fn, uint64_t l_env, uint64_t l_buf,
    uint64_t r_fn, uint64_t r_env, uint64_t r_buf,
    uint64_t flags
) {
    bool l_sret = (flags & 1u) != 0u;
    bool r_sret = (flags & 2u) != 0u;
    bool l_thunk = (flags & 4u) != 0u;
    bool r_thunk = (flags & 8u) != 0u;

    if (ril_par_ensure_pool() > 0) {
        RilParTask task;
        task.fn_addr = r_fn;
        task.env = r_env;
        task.out_buf = r_buf;
        task.sret_flag = r_sret;
        task.is_thunk = r_thunk;
        task.done = false;
        task.unwinding = 0u;
        pthread_mutex_init(&task.done_mu, NULL);
        pthread_cond_init(&task.done_cv, NULL);

        pthread_mutex_lock(&ril_par_pool.mu);
        bool queued = false;
        if (ril_par_pool.len < RIL_PAR_POOL_CAP) {
            ril_par_pool.ring[ril_par_pool.tail] = &task;
            ril_par_pool.tail = (ril_par_pool.tail + 1u) % RIL_PAR_POOL_CAP;
            ril_par_pool.len++;
            pthread_cond_signal(&ril_par_pool.cv);
            queued = true;
        }
        pthread_mutex_unlock(&ril_par_pool.mu);

        if (queued) {
            ril_run_par_branch(rt, l_fn, l_env, l_buf, l_sret, l_thunk);
            pthread_mutex_lock(&ril_par_pool.mu);
            bool stolen = false;
            for (size_t i = 0u; i < ril_par_pool.len; ++i) {
                size_t idx = (ril_par_pool.head + i) % RIL_PAR_POOL_CAP;
                if (ril_par_pool.ring[idx] == &task) {
                    ril_par_pool.ring[idx] = NULL;
                    stolen = true;
                    break;
                }
            }
            pthread_mutex_unlock(&ril_par_pool.mu);
            if (stolen) {
                RilCoreRuntime rrt;
                ril_core_rt_init(&rrt);
                ril_run_par_branch(&rrt, r_fn, r_env, r_buf, r_sret, r_thunk);
                if (rt->unwinding == 0u && rrt.unwinding != 0u) {
                    rt->unwinding = rrt.unwinding;
                }
                ril_core_rt_destroy(&rrt);
            } else {
                pthread_mutex_lock(&task.done_mu);
                while (!task.done) {
                    pthread_cond_wait(&task.done_cv, &task.done_mu);
                }
                pthread_mutex_unlock(&task.done_mu);
                if (rt->unwinding == 0u && task.unwinding != 0u) {
                    rt->unwinding = task.unwinding;
                }
            }
            pthread_cond_destroy(&task.done_cv);
            pthread_mutex_destroy(&task.done_mu);
            return RIL_TAG_UNIT;
        }
        pthread_cond_destroy(&task.done_cv);
        pthread_mutex_destroy(&task.done_mu);
    }

    ril_run_par_branch(rt, l_fn, l_env, l_buf, l_sret, l_thunk);
    RilCoreRuntime rrt;
    ril_core_rt_init(&rrt);
    ril_run_par_branch(&rrt, r_fn, r_env, r_buf, r_sret, r_thunk);
    if (rt->unwinding == 0u && rrt.unwinding != 0u) {
        rt->unwinding = rrt.unwinding;
    }
    ril_core_rt_destroy(&rrt);
    return RIL_TAG_UNIT;
}

typedef struct RilMutexBox {
    pthread_mutex_t mu;
    size_t payload_bytes;
    uint64_t value;
    uint8_t *storage;
} RilMutexBox;

static inline uint64_t ril_mutex_new(RilCoreRuntime *rt, uint64_t init_val, uint64_t payload_bytes) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_alloc_mem(sizeof(RilMutexBox));
    if (mb == NULL) return ril_tag_int(0);
    mb->payload_bytes = (size_t)payload_bytes;
    mb->storage = NULL;
    if (mb->payload_bytes > 0u) {
        mb->storage = (uint8_t *)ril_alloc_mem(mb->payload_bytes);
        if (mb->storage == NULL) {
            ril_free_mem(mb);
            return ril_tag_int(0);
        }
        mb->value = ril_sret_copy(rt, (uint64_t)(uintptr_t)mb->storage, init_val);
    } else {
        mb->value = init_val;
    }
    pthread_mutex_init(&mb->mu, NULL);
    return ril_encode_ptr(mb);
}

static inline uint64_t ril_mutex_lock(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(handle);
    if (mb == NULL) return RIL_TAG_UNIT;
    pthread_mutex_lock(&mb->mu);
    return mb->value;
}

static inline uint64_t ril_mutex_try_lock(RilCoreRuntime *rt, uint64_t handle, uint64_t out_val) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(handle);
    if (mb == NULL) return RIL_TAG_FALSE;
    if (pthread_mutex_trylock(&mb->mu) == 0) {
        if (out_val != 0u) *(uint64_t *)(uintptr_t)out_val = mb->value;
        return RIL_TAG_TRUE;
    }
    return RIL_TAG_FALSE;
}

static inline void ril_mutex_unlock(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(handle);
    if (mb != NULL) pthread_mutex_unlock(&mb->mu);
}

static inline void ril_mutex_set(RilCoreRuntime *rt, uint64_t handle, uint64_t val) {
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(handle);
    if (mb == NULL) return;
    pthread_mutex_lock(&mb->mu);
    if (mb->payload_bytes > 0u) {
        mb->value = ril_sret_copy(rt, (uint64_t)(uintptr_t)mb->storage, val);
    } else {
        mb->value = val;
    }
    pthread_mutex_unlock(&mb->mu);
}

static inline void ril_mutex_free(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(handle);
    if (mb == NULL) return;
    pthread_mutex_destroy(&mb->mu);
    if (mb->storage != NULL) ril_free_mem(mb->storage);
    ril_free_mem(mb);
}

typedef struct RilChanRing {
    pthread_mutex_t mu;
    pthread_cond_t not_full;
    pthread_cond_t not_empty;
    uint64_t *slots;
    uint8_t *storage;
    size_t cap;
    size_t elem_bytes;
    size_t head;
    size_t tail;
    size_t len;
    bool tx_closed;
    bool rx_closed;
} RilChanRing;

static inline void ril_chan_destroy(RilChanRing *ch) {
    pthread_cond_destroy(&ch->not_full);
    pthread_cond_destroy(&ch->not_empty);
    pthread_mutex_destroy(&ch->mu);
    if (ch->slots != NULL) ril_free_mem(ch->slots);
    if (ch->storage != NULL) ril_free_mem(ch->storage);
    ril_free_mem(ch);
}

static inline uint64_t ril_chan_new(RilCoreRuntime *rt, uint64_t cap_val, uint64_t elem_bytes) {
    (void)rt;
    int64_t cap_i = ril_untag_int(cap_val);
    if (cap_i <= 0) return ril_tag_int(0);
    size_t cap = (size_t)cap_i;
    size_t eb = (size_t)elem_bytes;
    RilChanRing *ch = (RilChanRing *)ril_alloc_mem(sizeof(RilChanRing));
    if (ch == NULL) return ril_tag_int(0);
    ch->slots = (uint64_t *)ril_alloc_mem(cap * sizeof(uint64_t));
    if (ch->slots == NULL) {
        ril_free_mem(ch);
        return ril_tag_int(0);
    }
    ch->storage = NULL;
    if (eb > 0u) {
        ch->storage = (uint8_t *)ril_alloc_mem(cap * eb);
        if (ch->storage == NULL) {
            ril_free_mem(ch->slots);
            ril_free_mem(ch);
            return ril_tag_int(0);
        }
    }
    ch->cap = cap;
    ch->elem_bytes = eb;
    ch->head = 0u;
    ch->tail = 0u;
    ch->len = 0u;
    ch->tx_closed = false;
    ch->rx_closed = false;
    pthread_mutex_init(&ch->mu, NULL);
    pthread_cond_init(&ch->not_full, NULL);
    pthread_cond_init(&ch->not_empty, NULL);
    return ril_encode_ptr(ch);
}

static inline uint64_t ril_chan_send(RilCoreRuntime *rt, uint64_t handle, uint64_t val, uint64_t mode_flags) {
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(handle);
    if (ch == NULL) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    pthread_mutex_lock(&ch->mu);
    for (;;) {
        if (ch->rx_closed || ch->tx_closed) {
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(2);
        }
        if (ch->len < ch->cap) {
            size_t tail = ch->tail;
            uint64_t stored = (ch->elem_bytes > 0u)
                ? ril_sret_copy(rt, (uint64_t)(uintptr_t)(ch->storage + tail * ch->elem_bytes), val)
                : val;
            ch->slots[tail] = stored;
            ch->tail = (tail + 1u) % ch->cap;
            ch->len++;
            pthread_cond_signal(&ch->not_empty);
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(0);
        }
        if (is_try) {
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(1);
        }
        pthread_cond_wait(&ch->not_full, &ch->mu);
    }
}

static inline uint64_t ril_chan_recv(RilCoreRuntime *rt, uint64_t handle, uint64_t out_buf, uint64_t mode_flags) {
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(handle);
    if (ch == NULL) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    pthread_mutex_lock(&ch->mu);
    for (;;) {
        if (ch->len > 0u) {
            size_t head = ch->head;
            uint64_t raw = ch->slots[head];
            uint64_t out = (ch->elem_bytes > 0u && out_buf != 0u)
                ? ril_sret_copy(rt, out_buf + 8u, raw)
                : raw;
            if (out_buf != 0u) *(uint64_t *)(uintptr_t)out_buf = out;
            ch->head = (head + 1u) % ch->cap;
            ch->len--;
            pthread_cond_signal(&ch->not_full);
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(0);
        }
        if (ch->tx_closed) {
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(2);
        }
        if (is_try) {
            pthread_mutex_unlock(&ch->mu);
            return ril_tag_int(1);
        }
        pthread_cond_wait(&ch->not_empty, &ch->mu);
    }
}

static inline void ril_chan_close_tx(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(handle);
    if (ch == NULL) return;
    pthread_mutex_lock(&ch->mu);
    ch->tx_closed = true;
    pthread_cond_broadcast(&ch->not_empty);
    bool free_now = ch->rx_closed;
    pthread_mutex_unlock(&ch->mu);
    if (free_now) ril_chan_destroy(ch);
}

static inline void ril_chan_close_rx(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(handle);
    if (ch == NULL) return;
    pthread_mutex_lock(&ch->mu);
    ch->rx_closed = true;
    ch->len = 0u;
    ch->head = 0u;
    ch->tail = 0u;
    pthread_cond_broadcast(&ch->not_full);
    bool free_now = ch->tx_closed;
    pthread_mutex_unlock(&ch->mu);
    if (free_now) ril_chan_destroy(ch);
}
#else
/* Windows hosted fallback (SRWLOCK + CONDITION_VARIABLE). */
static inline uint64_t ril_par_join(
    RilCoreRuntime *rt,
    uint64_t l_fn, uint64_t l_env, uint64_t l_buf,
    uint64_t r_fn, uint64_t r_env, uint64_t r_buf,
    uint64_t flags
) {
    ril_run_par_branch(rt, l_fn, l_env, l_buf, (flags & 1u) != 0u, (flags & 4u) != 0u);
    RilCoreRuntime rrt;
    ril_core_rt_init(&rrt);
    ril_run_par_branch(&rrt, r_fn, r_env, r_buf, (flags & 2u) != 0u, (flags & 8u) != 0u);
    if (rt->unwinding == 0u && rrt.unwinding != 0u) rt->unwinding = rrt.unwinding;
    ril_core_rt_destroy(&rrt);
    return RIL_TAG_UNIT;
}

typedef struct RilMutexBox {
    SRWLOCK mu;
    size_t payload_bytes;
    uint64_t value;
    uint8_t *storage;
} RilMutexBox;

static inline uint64_t ril_mutex_new(RilCoreRuntime *rt, uint64_t init_val, uint64_t payload_bytes) {
    RilMutexBox *mb = (RilMutexBox *)ril_alloc_mem(sizeof(RilMutexBox));
    if (mb == NULL) return ril_tag_int(0);
    InitializeSRWLock(&mb->mu);
    mb->payload_bytes = (size_t)payload_bytes;
    mb->storage = NULL;
    if (mb->payload_bytes > 0u) {
        mb->storage = (uint8_t *)ril_alloc_mem(mb->payload_bytes);
        if (mb->storage == NULL) { ril_free_mem(mb); return ril_tag_int(0); }
        mb->value = ril_sret_copy(rt, (uint64_t)(uintptr_t)mb->storage, init_val);
    } else {
        mb->value = init_val;
    }
    return ril_encode_ptr(mb);
}
static inline uint64_t ril_mutex_lock(RilCoreRuntime *rt, uint64_t h) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(h);
    if (!mb) return RIL_TAG_UNIT;
    AcquireSRWLockExclusive(&mb->mu);
    return mb->value;
}
static inline uint64_t ril_mutex_try_lock(RilCoreRuntime *rt, uint64_t h, uint64_t out_val) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(h);
    if (!mb) return RIL_TAG_FALSE;
    if (TryAcquireSRWLockExclusive(&mb->mu)) {
        if (out_val) *(uint64_t *)(uintptr_t)out_val = mb->value;
        return RIL_TAG_TRUE;
    }
    return RIL_TAG_FALSE;
}
static inline void ril_mutex_unlock(RilCoreRuntime *rt, uint64_t h) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(h);
    if (mb) ReleaseSRWLockExclusive(&mb->mu);
}
static inline void ril_mutex_set(RilCoreRuntime *rt, uint64_t h, uint64_t val) {
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(h);
    if (!mb) return;
    AcquireSRWLockExclusive(&mb->mu);
    mb->value = mb->payload_bytes > 0u ? ril_sret_copy(rt, (uint64_t)(uintptr_t)mb->storage, val) : val;
    ReleaseSRWLockExclusive(&mb->mu);
}
static inline void ril_mutex_free(RilCoreRuntime *rt, uint64_t h) {
    (void)rt;
    RilMutexBox *mb = (RilMutexBox *)ril_decode_ptr(h);
    if (!mb) return;
    if (mb->storage) ril_free_mem(mb->storage);
    ril_free_mem(mb);
}

typedef struct RilChanRing {
    SRWLOCK mu;
    CONDITION_VARIABLE not_full;
    CONDITION_VARIABLE not_empty;
    uint64_t *slots;
    uint8_t *storage;
    size_t cap;
    size_t elem_bytes;
    size_t head;
    size_t tail;
    size_t len;
    bool tx_closed;
    bool rx_closed;
} RilChanRing;

static inline uint64_t ril_chan_new(RilCoreRuntime *rt, uint64_t cap_val, uint64_t elem_bytes) {
    (void)rt;
    int64_t cap_i = ril_untag_int(cap_val);
    if (cap_i <= 0) return ril_tag_int(0);
    size_t cap = (size_t)cap_i, eb = (size_t)elem_bytes;
    RilChanRing *ch = (RilChanRing *)ril_alloc_mem(sizeof(RilChanRing));
    if (!ch) return ril_tag_int(0);
    ch->slots = (uint64_t *)ril_alloc_mem(cap * sizeof(uint64_t));
    if (!ch->slots) { ril_free_mem(ch); return ril_tag_int(0); }
    ch->storage = eb > 0u ? (uint8_t *)ril_alloc_mem(cap * eb) : NULL;
    if (eb > 0u && !ch->storage) { ril_free_mem(ch->slots); ril_free_mem(ch); return ril_tag_int(0); }
    InitializeSRWLock(&ch->mu);
    InitializeConditionVariable(&ch->not_full);
    InitializeConditionVariable(&ch->not_empty);
    ch->cap = cap; ch->elem_bytes = eb; ch->head = 0u; ch->tail = 0u; ch->len = 0u;
    ch->tx_closed = false; ch->rx_closed = false;
    return ril_encode_ptr(ch);
}
static inline uint64_t ril_chan_send(RilCoreRuntime *rt, uint64_t h, uint64_t val, uint64_t mode_flags) {
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(h);
    if (!ch) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    AcquireSRWLockExclusive(&ch->mu);
    for (;;) {
        if (ch->rx_closed || ch->tx_closed) { ReleaseSRWLockExclusive(&ch->mu); return ril_tag_int(2); }
        if (ch->len < ch->cap) {
            size_t tail = ch->tail;
            ch->slots[tail] = ch->elem_bytes > 0u ? ril_sret_copy(rt, (uint64_t)(uintptr_t)(ch->storage + tail * ch->elem_bytes), val) : val;
            ch->tail = (tail + 1u) % ch->cap; ch->len++;
            WakeConditionVariable(&ch->not_empty);
            ReleaseSRWLockExclusive(&ch->mu);
            return ril_tag_int(0);
        }
        if (is_try) { ReleaseSRWLockExclusive(&ch->mu); return ril_tag_int(1); }
        SleepConditionVariableSRW(&ch->not_full, &ch->mu, INFINITE, 0);
    }
}
static inline uint64_t ril_chan_recv(RilCoreRuntime *rt, uint64_t h, uint64_t out_buf, uint64_t mode_flags) {
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(h);
    if (!ch) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    AcquireSRWLockExclusive(&ch->mu);
    for (;;) {
        if (ch->len > 0u) {
            size_t head = ch->head;
            uint64_t raw = ch->slots[head];
            uint64_t out = (ch->elem_bytes > 0u && out_buf != 0u) ? ril_sret_copy(rt, out_buf + 8u, raw) : raw;
            if (out_buf != 0u) *(uint64_t *)(uintptr_t)out_buf = out;
            ch->head = (head + 1u) % ch->cap; ch->len--;
            WakeConditionVariable(&ch->not_full);
            ReleaseSRWLockExclusive(&ch->mu);
            return ril_tag_int(0);
        }
        if (ch->tx_closed) { ReleaseSRWLockExclusive(&ch->mu); return ril_tag_int(2); }
        if (is_try) { ReleaseSRWLockExclusive(&ch->mu); return ril_tag_int(1); }
        SleepConditionVariableSRW(&ch->not_empty, &ch->mu, INFINITE, 0);
    }
}
static inline void ril_chan_close_tx(RilCoreRuntime *rt, uint64_t h) {
    (void)rt;
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(h);
    if (!ch) return;
    AcquireSRWLockExclusive(&ch->mu);
    ch->tx_closed = true; WakeAllConditionVariable(&ch->not_empty);
    bool free_now = ch->rx_closed;
    ReleaseSRWLockExclusive(&ch->mu);
    if (free_now) { ril_free_mem(ch->slots); if (ch->storage) ril_free_mem(ch->storage); ril_free_mem(ch); }
}
static inline void ril_chan_close_rx(RilCoreRuntime *rt, uint64_t h) {
    (void)rt;
    RilChanRing *ch = (RilChanRing *)ril_decode_ptr(h);
    if (!ch) return;
    AcquireSRWLockExclusive(&ch->mu);
    ch->rx_closed = true; ch->len = 0u; ch->head = 0u; ch->tail = 0u; WakeAllConditionVariable(&ch->not_full);
    bool free_now = ch->tx_closed;
    ReleaseSRWLockExclusive(&ch->mu);
    if (free_now) { ril_free_mem(ch->slots); if (ch->storage) ril_free_mem(ch->storage); ril_free_mem(ch); }
}
#endif

#endif /* RIL_FREESTANDING */
/* @ril-end-section */

/* @ril-section: AIO */
#ifndef RIL_FREESTANDING
/* ---- Zero-copy asynchronous I/O (`std/aio`) ---- */
typedef struct {
    uint8_t kind;   /* 0=free, 1=read, 2=write */
    uint8_t done;
    int32_t fd;
    uint32_t gen;
    uint64_t buf_handle;
    int64_t result;
} RilAioOpSlot;

static RilAioOpSlot ril_aio_slots[256];

static inline uint64_t ril_aio_submit_common(uint8_t kind, uint64_t fd_val, uint64_t buf_handle) {
    int32_t fd = (int32_t)ril_untag_int(fd_val);
    for (size_t i = 0u; i < 256u; i++) {
        if (ril_aio_slots[i].kind == 0u) {
            uint32_t g = ril_aio_slots[i].gen ? ril_aio_slots[i].gen : 1u;
            ril_aio_slots[i].kind = kind;
            ril_aio_slots[i].done = (fd < 0) ? 1u : 0u;
            ril_aio_slots[i].fd = fd;
            ril_aio_slots[i].gen = g;
            ril_aio_slots[i].buf_handle = buf_handle;
            ril_aio_slots[i].result = (fd < 0) ? -4 : 0;
            uint64_t raw = (((uint64_t)g) << 16u) | (uint64_t)(i + 1u);
            return ril_tag_int((int64_t)raw);
        }
    }
    (void)ril_sys_buf_free(NULL, buf_handle);
    return ril_tag_int(0);
}

static inline uint64_t ril_aio_submit_read(RilCoreRuntime *rt, uint64_t fd_val, uint64_t buf_handle) {
    (void)rt;
    return ril_aio_submit_common(1u, fd_val, buf_handle);
}

static inline uint64_t ril_aio_submit_write(RilCoreRuntime *rt, uint64_t fd_val, uint64_t buf_handle) {
    (void)rt;
    return ril_aio_submit_common(2u, fd_val, buf_handle);
}

static inline uint64_t ril_aio_wait(RilCoreRuntime *rt, uint64_t op_id) {
    (void)rt;
    uint64_t raw = (uint64_t)ril_untag_int(op_id);
    size_t idx = (size_t)(raw & 0xFFFFu);
    uint32_t gen = (uint32_t)(raw >> 16u);
    if (idx == 0u || idx > 256u) return RIL_TAG_UNIT;
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen || s->done) return RIL_TAG_UNIT;
    RilSysBufHeader *b = (RilSysBufHeader *)ril_decode_ptr(s->buf_handle);
    if (!b) { s->done = 1u; s->result = -5; return RIL_TAG_UNIT; }
    if (b->len == 0u) { s->done = 1u; s->result = 0; return RIL_TAG_UNIT; }
#if defined(_WIN32)
    int rc = (s->kind == 2u) ? _write(s->fd, b->ptr, (unsigned int)b->len)
                             : _read(s->fd, b->ptr, (unsigned int)b->len);
    s->result = (rc >= 0) ? (int64_t)rc : (-100 - (int64_t)(errno ? errno : 1));
#else
    ssize_t rc = (s->kind == 2u) ? write(s->fd, b->ptr, b->len)
                                 : read(s->fd, b->ptr, b->len);
    s->result = (rc >= 0) ? (int64_t)rc : (-100 - (int64_t)(errno ? errno : 1));
#endif
    s->done = 1u;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_aio_finish(RilCoreRuntime *rt, uint64_t op_id, uint64_t out_buf) {
    (void)ril_aio_wait(rt, op_id);
    uint64_t raw = (uint64_t)ril_untag_int(op_id);
    size_t idx = (size_t)(raw & 0xFFFFu);
    uint32_t gen = (uint32_t)(raw >> 16u);
    if (idx == 0u || idx > 256u) {
        if (out_buf) *(uint64_t *)(uintptr_t)out_buf = 0u;
        return ril_tag_int(-2);
    }
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen) {
        if (out_buf) *(uint64_t *)(uintptr_t)out_buf = 0u;
        return ril_tag_int(-2);
    }
    int64_t res = s->result;
    if (out_buf) *(uint64_t *)(uintptr_t)out_buf = s->buf_handle;
    s->kind = 0u;
    s->buf_handle = 0u;
    s->gen = (s->gen + 1u) ? (s->gen + 1u) : 1u;
    return ril_tag_int(res);
}

static inline uint64_t ril_aio_cancel(RilCoreRuntime *rt, uint64_t op_id) {
    uint64_t raw = (uint64_t)ril_untag_int(op_id);
    size_t idx = (size_t)(raw & 0xFFFFu);
    uint32_t gen = (uint32_t)(raw >> 16u);
    if (idx == 0u || idx > 256u) return RIL_TAG_UNIT;
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen) return RIL_TAG_UNIT;
    uint64_t bh = s->buf_handle;
    s->kind = 0u;
    s->buf_handle = 0u;
    s->result = -1;
    s->gen = (s->gen + 1u) ? (s->gen + 1u) : 1u;
    if (bh) (void)ril_sys_buf_free(rt, bh);
    return RIL_TAG_UNIT;
}
#endif /* !RIL_FREESTANDING */
/* @ril-end-section */

/* @ril-section: STATIC_IRQ */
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
/* @ril-end-section */

#ifdef __cplusplus
}
#endif

#endif /* RIL_CORE_RT_H */
