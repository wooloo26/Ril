/*
 * Ril Zero-GC Portable C11 Runtime — Fork-Join Parallel::join, Mutex & Channel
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

/* --- Fork-join Parallel::join, Mutex, and Channel --- */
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
#endif

/* Unified hosted Sync::Channel (POSIX pthread + Windows SRWLOCK) with generational slot table. */
#if !defined(_WIN32)
typedef pthread_mutex_t RilOsLock;
typedef pthread_cond_t RilOsCond;
#define RIL_OS_LOCK_INIT PTHREAD_MUTEX_INITIALIZER
static inline void ril_os_lock_init(RilOsLock *l) { (void)pthread_mutex_init(l, NULL); }
static inline void ril_os_lock_destroy(RilOsLock *l) { (void)pthread_mutex_destroy(l); }
static inline void ril_os_lock_acquire(RilOsLock *l) { (void)pthread_mutex_lock(l); }
static inline void ril_os_lock_release(RilOsLock *l) { (void)pthread_mutex_unlock(l); }
static inline void ril_os_cond_init(RilOsCond *c) { (void)pthread_cond_init(c, NULL); }
static inline void ril_os_cond_destroy(RilOsCond *c) { (void)pthread_cond_destroy(c); }
static inline void ril_os_cond_wait(RilOsCond *c, RilOsLock *l) { (void)pthread_cond_wait(c, l); }
static inline void ril_os_cond_signal(RilOsCond *c) { (void)pthread_cond_signal(c); }
static inline void ril_os_cond_broadcast(RilOsCond *c) { (void)pthread_cond_broadcast(c); }
#else
typedef SRWLOCK RilOsLock;
typedef CONDITION_VARIABLE RilOsCond;
#define RIL_OS_LOCK_INIT SRWLOCK_INIT
static inline void ril_os_lock_init(RilOsLock *l) { InitializeSRWLock(l); }
static inline void ril_os_lock_destroy(RilOsLock *l) { (void)l; }
static inline void ril_os_lock_acquire(RilOsLock *l) { AcquireSRWLockExclusive(l); }
static inline void ril_os_lock_release(RilOsLock *l) { ReleaseSRWLockExclusive(l); }
static inline void ril_os_cond_init(RilOsCond *c) { InitializeConditionVariable(c); }
static inline void ril_os_cond_destroy(RilOsCond *c) { (void)c; }
static inline void ril_os_cond_wait(RilOsCond *c, RilOsLock *l) {
    (void)SleepConditionVariableSRW(c, l, INFINITE, 0);
}
static inline void ril_os_cond_signal(RilOsCond *c) { WakeConditionVariable(c); }
static inline void ril_os_cond_broadcast(RilOsCond *c) { WakeAllConditionVariable(c); }
#endif

#define RIL_CHAN_SLOT_BITS 20u
#define RIL_CHAN_MAX_SLOTS ((size_t)1u << RIL_CHAN_SLOT_BITS)
#define RIL_CHAN_SLOT_MASK ((UINT64_C(1) << RIL_CHAN_SLOT_BITS) - UINT64_C(1))
#define RIL_CHAN_GEN_MASK ((UINT64_C(1) << 42u) - UINT64_C(1))

#define RIL_CHAN_SLOT_FREE ((uint8_t)0)
#define RIL_CHAN_SLOT_LIVE ((uint8_t)1)
#define RIL_CHAN_SLOT_CLOSING ((uint8_t)2)

typedef struct RilChanRing {
    RilOsLock mu;
    RilOsCond not_full;
    RilOsCond not_empty;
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

typedef struct RilChanSlot {
    uint64_t gen;
    RilChanRing *ptr;
    size_t in_flight;
    size_t next_free;
    uint8_t state;
} RilChanSlot;

typedef struct RilChanTable {
    RilOsLock mu;
    RilChanSlot *slots;
    size_t cap;
    size_t len;
    size_t free_head;
} RilChanTable;

static RilChanTable ril_chan_table = {
    RIL_OS_LOCK_INIT,
    NULL,
    0u,
    0u,
    SIZE_MAX
};

static inline uint64_t ril_chan_encode_handle(size_t slot_idx, uint64_t gen) {
    uint64_t raw = ((gen & RIL_CHAN_GEN_MASK) << RIL_CHAN_SLOT_BITS) |
        (((uint64_t)slot_idx) & RIL_CHAN_SLOT_MASK);
    return ril_tag_int((int64_t)raw);
}

static inline bool ril_chan_decode_handle(uint64_t handle, size_t *out_idx, uint64_t *out_gen) {
    int64_t raw_i = ril_untag_int(handle);
    if (raw_i <= 0) return false;
    uint64_t raw = (uint64_t)raw_i;
    uint64_t gen = (raw >> RIL_CHAN_SLOT_BITS) & RIL_CHAN_GEN_MASK;
    if (gen == UINT64_C(0)) return false;
    *out_idx = (size_t)(raw & RIL_CHAN_SLOT_MASK);
    *out_gen = gen;
    return true;
}

static inline uint64_t ril_chan_bump_gen(uint64_t gen) {
    uint64_t next = (gen + UINT64_C(1)) & RIL_CHAN_GEN_MASK;
    return (next == UINT64_C(0)) ? UINT64_C(1) : next;
}

static inline void ril_chan_destroy(RilChanRing *ch) {
    ril_os_cond_destroy(&ch->not_full);
    ril_os_cond_destroy(&ch->not_empty);
    ril_os_lock_destroy(&ch->mu);
    if (ch->slots != NULL) ril_free_mem(ch->slots);
    if (ch->storage != NULL) ril_free_mem(ch->storage);
    ril_free_mem(ch);
}

static inline RilChanRing *ril_chan_acquire(uint64_t handle, size_t *out_idx) {
    size_t idx = 0u;
    uint64_t gen = 0u;
    if (!ril_chan_decode_handle(handle, &idx, &gen)) return NULL;
    RilChanRing *ch = NULL;
    ril_os_lock_acquire(&ril_chan_table.mu);
    if (ril_chan_table.slots != NULL && idx < ril_chan_table.len) {
        RilChanSlot *slot = &ril_chan_table.slots[idx];
        if (slot->state == RIL_CHAN_SLOT_LIVE && slot->gen == gen && slot->ptr != NULL) {
            slot->in_flight++;
            ch = slot->ptr;
            *out_idx = idx;
        }
    }
    ril_os_lock_release(&ril_chan_table.mu);
    return ch;
}

static inline void ril_chan_release(size_t idx) {
    RilChanRing *to_destroy = NULL;
    ril_os_lock_acquire(&ril_chan_table.mu);
    if (ril_chan_table.slots != NULL && idx < ril_chan_table.len) {
        RilChanSlot *slot = &ril_chan_table.slots[idx];
        if (slot->in_flight > 0u) slot->in_flight--;
        if (slot->state == RIL_CHAN_SLOT_CLOSING && slot->in_flight == 0u) {
            to_destroy = slot->ptr;
            slot->ptr = NULL;
            slot->state = RIL_CHAN_SLOT_FREE;
            slot->gen = ril_chan_bump_gen(slot->gen);
            slot->next_free = ril_chan_table.free_head;
            ril_chan_table.free_head = idx;
        }
    }
    ril_os_lock_release(&ril_chan_table.mu);
    if (to_destroy != NULL) ril_chan_destroy(to_destroy);
}

static inline uint64_t ril_chan_new(RilCoreRuntime *rt, uint64_t cap_val, uint64_t elem_bytes) {
    (void)rt;
    int64_t cap_i = ril_untag_int(cap_val);
    if (cap_i <= 0) return ril_tag_int(0);
    size_t cap = (size_t)cap_i;
    size_t eb = (size_t)elem_bytes;
    if (cap > SIZE_MAX / sizeof(uint64_t)) return ril_tag_int(0);
    if (eb > 0u && cap > SIZE_MAX / eb) return ril_tag_int(0);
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
    ril_os_lock_init(&ch->mu);
    ril_os_cond_init(&ch->not_full);
    ril_os_cond_init(&ch->not_empty);

    size_t slot_idx = SIZE_MAX;
    uint64_t slot_gen = 0u;
    ril_os_lock_acquire(&ril_chan_table.mu);
    if (ril_chan_table.free_head != SIZE_MAX) {
        slot_idx = ril_chan_table.free_head;
        RilChanSlot *slot = &ril_chan_table.slots[slot_idx];
        ril_chan_table.free_head = slot->next_free;
        slot->ptr = ch;
        slot->in_flight = 0u;
        slot->next_free = SIZE_MAX;
        slot->state = RIL_CHAN_SLOT_LIVE;
        slot_gen = slot->gen;
    } else if (ril_chan_table.len < RIL_CHAN_MAX_SLOTS) {
        bool ok = true;
        if (ril_chan_table.len == ril_chan_table.cap) {
            size_t new_cap = (ril_chan_table.cap == 0u) ? 16u : (ril_chan_table.cap * 2u);
            if (new_cap > RIL_CHAN_MAX_SLOTS) new_cap = RIL_CHAN_MAX_SLOTS;
            if (new_cap <= ril_chan_table.cap || new_cap > SIZE_MAX / sizeof(RilChanSlot)) {
                ok = false;
            } else {
                void *grown = (ril_chan_table.slots == NULL)
                    ? ril_alloc_mem(new_cap * sizeof(RilChanSlot))
                    : ril_realloc_mem(ril_chan_table.slots, new_cap * sizeof(RilChanSlot));
                if (grown == NULL) {
                    ok = false;
                } else {
                    ril_chan_table.slots = (RilChanSlot *)grown;
                    ril_chan_table.cap = new_cap;
                }
            }
        }
        if (ok) {
            slot_idx = ril_chan_table.len++;
            RilChanSlot *slot = &ril_chan_table.slots[slot_idx];
            slot->gen = UINT64_C(1);
            slot->ptr = ch;
            slot->in_flight = 0u;
            slot->next_free = SIZE_MAX;
            slot->state = RIL_CHAN_SLOT_LIVE;
            slot_gen = UINT64_C(1);
        }
    }
    ril_os_lock_release(&ril_chan_table.mu);

    if (slot_idx == SIZE_MAX) {
        ril_chan_destroy(ch);
        return ril_tag_int(0);
    }
    return ril_chan_encode_handle(slot_idx, slot_gen);
}

static inline uint64_t ril_chan_send(
    RilCoreRuntime *rt,
    uint64_t handle,
    uint64_t val,
    uint64_t mode_flags
) {
    size_t idx = 0u;
    RilChanRing *ch = ril_chan_acquire(handle, &idx);
    if (ch == NULL) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    uint64_t status = ril_tag_int(2);
    ril_os_lock_acquire(&ch->mu);
    for (;;) {
        if (ch->rx_closed || ch->tx_closed) {
            status = ril_tag_int(2);
            break;
        }
        if (ch->len < ch->cap) {
            size_t tail = ch->tail;
            uint64_t stored = (ch->elem_bytes > 0u)
                ? ril_sret_copy(rt, (uint64_t)(uintptr_t)(ch->storage + tail * ch->elem_bytes), val)
                : val;
            ch->slots[tail] = stored;
            ch->tail = (tail + 1u) % ch->cap;
            ch->len++;
            ril_os_cond_signal(&ch->not_empty);
            status = ril_tag_int(0);
            break;
        }
        if (is_try) {
            status = ril_tag_int(1);
            break;
        }
        ril_os_cond_wait(&ch->not_full, &ch->mu);
    }
    ril_os_lock_release(&ch->mu);
    ril_chan_release(idx);
    return status;
}

static inline uint64_t ril_chan_recv(
    RilCoreRuntime *rt,
    uint64_t handle,
    uint64_t out_buf,
    uint64_t mode_flags
) {
    size_t idx = 0u;
    RilChanRing *ch = ril_chan_acquire(handle, &idx);
    if (ch == NULL) return ril_tag_int(2);
    bool is_try = (mode_flags & 1u) != 0u;
    uint64_t status = ril_tag_int(2);
    ril_os_lock_acquire(&ch->mu);
    for (;;) {
        if (ch->rx_closed) {
            status = ril_tag_int(2);
            break;
        }
        if (ch->len > 0u) {
            size_t head = ch->head;
            uint64_t raw = ch->slots[head];
            uint64_t out = (ch->elem_bytes > 0u && out_buf != 0u)
                ? ril_sret_copy(rt, out_buf + 8u, raw)
                : raw;
            if (out_buf != 0u) *(uint64_t *)(uintptr_t)out_buf = out;
            ch->head = (head + 1u) % ch->cap;
            ch->len--;
            ril_os_cond_signal(&ch->not_full);
            status = ril_tag_int(0);
            break;
        }
        if (ch->tx_closed) {
            status = ril_tag_int(2);
            break;
        }
        if (is_try) {
            status = ril_tag_int(1);
            break;
        }
        ril_os_cond_wait(&ch->not_empty, &ch->mu);
    }
    ril_os_lock_release(&ch->mu);
    ril_chan_release(idx);
    return status;
}

static inline void ril_chan_close_tx(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    size_t idx = 0u;
    RilChanRing *ch = ril_chan_acquire(handle, &idx);
    if (ch == NULL) return;
    ril_os_lock_acquire(&ch->mu);
    ch->tx_closed = true;
    ril_os_cond_broadcast(&ch->not_empty);
    ril_os_cond_broadcast(&ch->not_full);
    ril_os_lock_release(&ch->mu);
    ril_chan_release(idx);
}

static inline void ril_chan_close_rx(RilCoreRuntime *rt, uint64_t handle) {
    (void)rt;
    size_t idx = 0u;
    uint64_t gen = 0u;
    if (!ril_chan_decode_handle(handle, &idx, &gen)) return;
    RilChanRing *ch = NULL;
    ril_os_lock_acquire(&ril_chan_table.mu);
    if (ril_chan_table.slots != NULL && idx < ril_chan_table.len) {
        RilChanSlot *slot = &ril_chan_table.slots[idx];
        if (slot->state == RIL_CHAN_SLOT_LIVE && slot->gen == gen && slot->ptr != NULL) {
            slot->state = RIL_CHAN_SLOT_CLOSING;
            slot->in_flight++;
            ch = slot->ptr;
        }
    }
    ril_os_lock_release(&ril_chan_table.mu);
    if (ch == NULL) return;
    ril_os_lock_acquire(&ch->mu);
    ch->rx_closed = true;
    ch->len = 0u;
    ch->head = 0u;
    ch->tail = 0u;
    ril_os_cond_broadcast(&ch->not_full);
    ril_os_cond_broadcast(&ch->not_empty);
    ril_os_lock_release(&ch->mu);
    ril_chan_release(idx);
}

#endif /* RIL_FREESTANDING */

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_PAR_SYNC_H */
