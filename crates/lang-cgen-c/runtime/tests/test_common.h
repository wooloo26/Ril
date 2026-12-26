/*
 * Minimal zero-dependency C11 unit test harness for `crates/lang-cgen-c/runtime/tests/`.
 *
 * Always `#include "ril_rt_*.h"` BEFORE `"test_common.h"` so `_POSIX_C_SOURCE` is locked first.
 */
#ifndef RIL_TEST_COMMON_H
#define RIL_TEST_COMMON_H

#if !defined(_WIN32) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

static int ril_tests_run = 0;
static int ril_tests_failed = 0;

#define ASSERT_TRUE(cond)                                                                      \
    do {                                                                                       \
        if (!(cond)) {                                                                         \
            fprintf(stderr, "FAIL %s:%d: expected true: %s\n", __FILE__, __LINE__, #cond);     \
            ril_tests_failed++;                                                                \
            return;                                                                            \
        }                                                                                      \
    } while (0)

#define ASSERT_EQ_U64(actual, expected)                                                        \
    do {                                                                                       \
        uint64_t _a = (uint64_t)(actual);                                                      \
        uint64_t _e = (uint64_t)(expected);                                                    \
        if (_a != _e) {                                                                        \
            fprintf(                                                                           \
                stderr,                                                                        \
                "FAIL %s:%d: %s == %" PRIu64 ", expected %" PRIu64 "\n",                       \
                __FILE__,                                                                      \
                __LINE__,                                                                      \
                #actual,                                                                       \
                _a,                                                                            \
                _e                                                                             \
            );                                                                                 \
            ril_tests_failed++;                                                                \
            return;                                                                            \
        }                                                                                      \
    } while (0)

#define ASSERT_EQ_I64(actual, expected)                                                        \
    do {                                                                                       \
        int64_t _a = (int64_t)(actual);                                                        \
        int64_t _e = (int64_t)(expected);                                                      \
        if (_a != _e) {                                                                        \
            fprintf(                                                                           \
                stderr,                                                                        \
                "FAIL %s:%d: %s == %" PRId64 ", expected %" PRId64 "\n",                       \
                __FILE__,                                                                      \
                __LINE__,                                                                      \
                #actual,                                                                       \
                _a,                                                                            \
                _e                                                                             \
            );                                                                                 \
            ril_tests_failed++;                                                                \
            return;                                                                            \
        }                                                                                      \
    } while (0)

#define RUN_TEST(fn)                                                                           \
    do {                                                                                       \
        int _before = ril_tests_failed;                                                        \
        ril_tests_run++;                                                                       \
        fn();                                                                                  \
        if (ril_tests_failed != _before) {                                                     \
            fprintf(stderr, "  in test: %s\n", #fn);                                           \
        }                                                                                      \
    } while (0)

#define FINISH_TESTS(suite_name)                                                               \
    do {                                                                                       \
        if (ril_tests_failed > 0) {                                                            \
            fprintf(                                                                           \
                stderr,                                                                        \
                "[FAIL] %s: %d/%d tests failed\n",                                             \
                (suite_name),                                                                  \
                ril_tests_failed,                                                              \
                ril_tests_run                                                                  \
            );                                                                                 \
            return 1;                                                                          \
        }                                                                                      \
        printf("[PASS] %s: %d tests\n", (suite_name), ril_tests_run);                          \
        return 0;                                                                              \
    } while (0)

#endif /* RIL_TEST_COMMON_H */
