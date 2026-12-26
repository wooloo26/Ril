/*
 * Ril Zero-GC Portable C11 Runtime — Fork-Join Par::join, Mutex & Channel
 */

#ifndef RIL_RT_PAR_SYNC_H
#define RIL_RT_PAR_SYNC_H

#include "ril_rt_core.h"

#ifndef RIL_FREESTANDING
#if defined(_WIN32)
#include <windows.h>
#else
#include <pthread.h>
#include <unistd.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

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

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_PAR_SYNC_H */
