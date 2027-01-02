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

static inline int64_t ril_clamp_small_int(int64_t v) {
    if (v > INT64_C(4611686018427387903)) {
        return INT64_C(4611686018427387903);
    }
    if (v < INT64_C(-4611686018427387904)) {
        return INT64_C(-4611686018427387904);
    }
    return v;
}

static inline uint64_t ril_time_unix_ns(RilCoreRuntime *rt) {
    (void)rt;
    int64_t ns = 0;
#if defined(_WIN32)
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_ticks = UINT64_C(116444736000000000);
    if (ticks >= epoch_ticks) {
        uint64_t diff = ticks - epoch_ticks;
        ns = (diff > UINT64_C(46116860184273879))
            ? INT64_C(4611686018427387903)
            : (int64_t)(diff * UINT64_C(100));
    } else {
        uint64_t diff = epoch_ticks - ticks;
        ns = (diff > UINT64_C(46116860184273879))
            ? INT64_C(-4611686018427387904)
            : -(int64_t)(diff * UINT64_C(100));
    }
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0) {
        int64_t sec = (int64_t)ts.tv_sec;
        int64_t nsec = (int64_t)ts.tv_nsec;
        if (sec > INT64_C(4611686018)) {
            ns = INT64_C(4611686018427387903);
        } else if (sec < INT64_C(-4611686018)) {
            ns = INT64_C(-4611686018427387904);
        } else {
            ns = ril_clamp_small_int(sec * INT64_C(1000000000) + nsec);
        }
    }
#endif
    return ril_tag_int(ns);
}

static inline uint64_t ril_time_unix_ms(RilCoreRuntime *rt) {
    (void)rt;
    int64_t ms = 0;
#if defined(_WIN32)
    FILETIME ft;
    GetSystemTimeAsFileTime(&ft);
    uint64_t ticks = (((uint64_t)ft.dwHighDateTime) << 32) | (uint64_t)ft.dwLowDateTime;
    const uint64_t epoch_ticks = UINT64_C(116444736000000000);
    if (ticks >= epoch_ticks) {
        ms = (int64_t)((ticks - epoch_ticks) / UINT64_C(10000));
    } else {
        uint64_t diff = epoch_ticks - ticks;
        ms = -(int64_t)((diff + UINT64_C(9999)) / UINT64_C(10000));
    }
#else
    struct timespec ts;
    if (clock_gettime(CLOCK_REALTIME, &ts) == 0) {
        int64_t sec = (int64_t)ts.tv_sec;
        int64_t sub_ms = (int64_t)(ts.tv_nsec >= 0 ? (ts.tv_nsec / 1000000) : 0);
        ms = ril_clamp_small_int(sec * INT64_C(1000) + sub_ms);
    }
#endif
    return ril_tag_int(ril_clamp_small_int(ms));
}

static inline int64_t ril_tm_to_utc_sec(const struct tm *t) {
    int64_t y = (int64_t)t->tm_year + 1900;
    int64_t m = (int64_t)t->tm_mon + 1;
    int64_t d = (int64_t)t->tm_mday;
    y -= (m <= 2) ? 1 : 0;
    int64_t era = (y >= 0 ? y : y - 399) / 400;
    int64_t yoe = y - era * 400;
    int64_t mp = m > 2 ? (m - 3) : (m + 9);
    int64_t doy = (153 * mp + 2) / 5 + d - 1;
    int64_t doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    int64_t days = era * 146097 + doe - 719468;
    return days * 86400 + (int64_t)t->tm_hour * 3600 + (int64_t)t->tm_min * 60 + (int64_t)t->tm_sec;
}

static inline uint64_t ril_time_local_offset_sec(RilCoreRuntime *rt, int64_t unix_seconds) {
    (void)rt;
    time_t t = (time_t)unix_seconds;
    if ((int64_t)t != unix_seconds) {
        return ril_tag_int(INT64_C(-2147483648));
    }
    struct tm loc;
    struct tm gmt;
#if defined(_WIN32)
    if (_localtime64_s(&loc, &unix_seconds) != 0 || _gmtime64_s(&gmt, &unix_seconds) != 0) {
        return ril_tag_int(INT64_C(-2147483648));
    }
#else
    if (localtime_r(&t, &loc) == NULL || gmtime_r(&t, &gmt) == NULL) {
        return ril_tag_int(INT64_C(-2147483648));
    }
#endif
    int64_t diff = ril_tm_to_utc_sec(&loc) - ril_tm_to_utc_sec(&gmt);
    if (diff < -86400 || diff > 86400) {
        return ril_tag_int(INT64_C(-2147483648));
    }
    return ril_tag_int(diff);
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
