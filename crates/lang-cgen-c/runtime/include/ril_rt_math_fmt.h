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

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_MATH_FMT_H */
