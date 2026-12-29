/*
 * Ril Zero-GC Portable C11 Runtime — Float Math (Hosted libm & Freestanding Fallback)
 */

#ifndef RIL_RT_MATH_FMT_H
#define RIL_RT_MATH_FMT_H

#include "ril_rt_core.h"

#if !defined(RIL_FREESTANDING) || defined(RIL_FREESTANDING_LIBM)
#include <math.h>
#endif

#ifdef __cplusplus
extern "C" {
#endif

#if !defined(RIL_FREESTANDING) || defined(RIL_FREESTANDING_LIBM)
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

#if !defined(RIL_FREESTANDING) || defined(RIL_FREESTANDING_LIBM)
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
static inline double ril_math_asin_raw(RilCoreRuntime *rt, double a) { (void)rt; return asin(a); }
static inline double ril_math_acos_raw(RilCoreRuntime *rt, double a) { (void)rt; return acos(a); }
static inline double ril_math_atan_raw(RilCoreRuntime *rt, double a) { (void)rt; return atan(a); }
static inline double ril_math_log2_raw(RilCoreRuntime *rt, double a) { (void)rt; return log2(a); }
static inline double ril_math_log10_raw(RilCoreRuntime *rt, double a) { (void)rt; return log10(a); }
static inline double ril_math_hypot_raw(RilCoreRuntime *rt, double a, double b) { (void)rt; return hypot(a, b); }
static inline double ril_math_sinh_raw(RilCoreRuntime *rt, double a) { (void)rt; return sinh(a); }
static inline double ril_math_cosh_raw(RilCoreRuntime *rt, double a) { (void)rt; return cosh(a); }
static inline double ril_math_tanh_raw(RilCoreRuntime *rt, double a) { (void)rt; return tanh(a); }
static inline double ril_math_fma_raw(RilCoreRuntime *rt, double a, double b, double c) { (void)rt; return fma(a, b, c); }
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
static inline float ril_math_asin_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return asinf(a); }
static inline float ril_math_acos_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return acosf(a); }
static inline float ril_math_atan_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return atanf(a); }
static inline float ril_math_log2_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return log2f(a); }
static inline float ril_math_log10_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return log10f(a); }
static inline float ril_math_hypot_f32_raw(RilCoreRuntime *rt, float a, float b) { (void)rt; return hypotf(a, b); }
static inline float ril_math_sinh_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return sinhf(a); }
static inline float ril_math_cosh_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return coshf(a); }
static inline float ril_math_tanh_f32_raw(RilCoreRuntime *rt, float a) { (void)rt; return tanhf(a); }
static inline float ril_math_fma_f32_raw(RilCoreRuntime *rt, float a, float b, float c) { (void)rt; return fmaf(a, b, c); }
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

#ifndef RIL_FREESTANDING
static inline bool ril_is_strict_float_ascii(const uint8_t *p, size_t n) {
    if (p == NULL || n == 0u || n >= 128u) {
        return false;
    }
    size_t i = 0u;
    if (p[i] == '+' || p[i] == '-') {
        i++;
    }
    size_t int_digits = 0u;
    while (i < n && p[i] >= '0' && p[i] <= '9') {
        int_digits++;
        i++;
    }
    size_t frac_digits = 0u;
    if (i < n && p[i] == '.') {
        i++;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            frac_digits++;
            i++;
        }
    }
    if (int_digits == 0u && frac_digits == 0u) {
        return false;
    }
    if (i < n && (p[i] == 'e' || p[i] == 'E')) {
        i++;
        if (i < n && (p[i] == '+' || p[i] == '-')) {
            i++;
        }
        size_t exp_digits = 0u;
        while (i < n && p[i] >= '0' && p[i] <= '9') {
            exp_digits++;
            i++;
        }
        if (exp_digits == 0u) {
            return false;
        }
    }
    return i == n;
}

static inline double ril_parse_f64_raw(RilCoreRuntime *rt, uint64_t obj) {
    (void)rt;
    if (obj == 0u || (obj & 7u) != 0u) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    const RilHeader *h = (const RilHeader *)(uintptr_t)obj;
    if (h->kind != RIL_KIND_STATIC_STR && h->kind != RIL_KIND_STATIC_BYTES) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    const RilStaticBytes *sb = (const RilStaticBytes *)(uintptr_t)obj;
    if (!ril_is_strict_float_ascii(sb->ptr, sb->len)) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    char buf[128];
    ril_memcpy(buf, sb->ptr, sb->len);
    buf[sb->len] = '\0';
    char *end = NULL;
    double val = strtod(buf, &end);
    if (end != buf + sb->len || (val - val) != 0.0) {
        return ril_u64_to_f64(UINT64_C(0x7FF8000000000000));
    }
    return val;
}

static inline float ril_parse_f32_raw(RilCoreRuntime *rt, uint64_t obj) {
    double d = ril_parse_f64_raw(rt, obj);
    if ((d - d) != 0.0) {
        return ril_u32_to_f32(UINT32_C(0x7FC00000));
    }
    float f = (float)d;
    if ((f - f) != 0.0f) {
        return ril_u32_to_f32(UINT32_C(0x7FC00000));
    }
    return f;
}

static inline uint64_t ril_sys_format_f64(RilCoreRuntime *rt, uint64_t dst_v, double x) {
    (void)rt;
    if (x != x) {
        static const uint8_t nan_s[3] = {'N', 'a', 'N'};
        return ril_sys_copy_bytes_to_dst(dst_v, nan_s, 3u);
    }
    if ((x - x) != 0.0) {
        if (x < 0.0) {
            static const uint8_t ninf_s[4] = {'-', 'i', 'n', 'f'};
            return ril_sys_copy_bytes_to_dst(dst_v, ninf_s, 4u);
        }
        static const uint8_t inf_s[3] = {'i', 'n', 'f'};
        return ril_sys_copy_bytes_to_dst(dst_v, inf_s, 3u);
    }
    char buf[64];
    int n = 0;
    const char *fmts[3] = {"%.15g", "%.16g", "%.17g"};
    for (int i = 0; i < 3; i++) {
        n = snprintf(buf, sizeof(buf), fmts[i], x);
        if (n <= 0 || (size_t)n >= sizeof(buf)) {
            return ril_tag_int(-1);
        }
        if (i == 2 || strtod(buf, NULL) == x) {
            break;
        }
    }
    return ril_sys_copy_bytes_to_dst(dst_v, (const uint8_t *)buf, (size_t)n);
}

static inline uint64_t ril_sys_format_f32(RilCoreRuntime *rt, uint64_t dst_v, float x) {
    (void)rt;
    if (x != x) {
        static const uint8_t nan_s[3] = {'N', 'a', 'N'};
        return ril_sys_copy_bytes_to_dst(dst_v, nan_s, 3u);
    }
    if ((x - x) != 0.0f) {
        if (x < 0.0f) {
            static const uint8_t ninf_s[4] = {'-', 'i', 'n', 'f'};
            return ril_sys_copy_bytes_to_dst(dst_v, ninf_s, 4u);
        }
        static const uint8_t inf_s[3] = {'i', 'n', 'f'};
        return ril_sys_copy_bytes_to_dst(dst_v, inf_s, 3u);
    }
    char buf[64];
    int n = 0;
    const char *fmts[3] = {"%.7g", "%.8g", "%.9g"};
    for (int i = 0; i < 3; i++) {
        n = snprintf(buf, sizeof(buf), fmts[i], (double)x);
        if (n <= 0 || (size_t)n >= sizeof(buf)) {
            return ril_tag_int(-1);
        }
        if (i == 2 || strtof(buf, NULL) == x) {
            break;
        }
    }
    return ril_sys_copy_bytes_to_dst(dst_v, (const uint8_t *)buf, (size_t)n);
}
#endif

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_MATH_FMT_H */
