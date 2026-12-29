/*
 * Ril Zero-GC Portable C11 Runtime — Monotonic Clocks & Sleep
 */

#ifndef RIL_RT_TIME_H
#define RIL_RT_TIME_H

#include "ril_rt_core.h"

#ifndef RIL_FREESTANDING
#if defined(_WIN32)
#include <windows.h>
#else
#include <time.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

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

static inline uint64_t ril_time_unix_ns(RilCoreRuntime *rt) {
    (void)rt;
    uint64_t ns = 0u;
#if defined(_WIN32)
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_ticks = UINT64_C(116444736000000000);
    if (ticks > epoch_ticks) {
        uint64_t diff = ticks - epoch_ticks;
        ns = (diff > UINT64_C(46116860184273879)) ? UINT64_C(4611686018427387903) : (diff * UINT64_C(100));
    }
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0 && ts.tv_sec >= 0) {
        uint64_t sec = (uint64_t)ts.tv_sec;
        uint64_t nsec = ts.tv_nsec > 0 ? (uint64_t)ts.tv_nsec : 0u;
        if (sec > UINT64_C(4611686018)) {
            ns = UINT64_C(4611686018427387903);
        } else {
            ns = sec * UINT64_C(1000000000) + nsec;
            if (ns > UINT64_C(4611686018427387903)) {
                ns = UINT64_C(4611686018427387903);
            }
        }
    }
#endif
    return ril_tag_int((int64_t)ns);
}

static inline uint64_t ril_time_unix_ms(RilCoreRuntime *rt) {
    (void)rt;
    uint64_t ms = 0u;
#if defined(_WIN32)
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_ticks = UINT64_C(116444736000000000);
    if (ticks > epoch_ticks) {
        ms = (ticks - epoch_ticks) / UINT64_C(10000);
    }
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0 && ts.tv_sec >= 0) {
        ms = (uint64_t)ts.tv_sec * UINT64_C(1000)
            + (uint64_t)(ts.tv_nsec > 0 ? (ts.tv_nsec / 1000000) : 0);
    }
#endif
    if (ms > UINT64_C(4611686018427387903)) {
        ms = UINT64_C(4611686018427387903);
    }
    return ril_tag_int((int64_t)ms);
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

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_TIME_H */
