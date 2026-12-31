/*
 * Ril Zero-GC Portable C11 Runtime — Zero-Copy Asynchronous I/O (std/async_io)
 */

#ifndef RIL_RT_AIO_H
#define RIL_RT_AIO_H

#include "ril_rt_core.h"
#include "ril_rt_sys_buf.h"

#ifndef RIL_FREESTANDING
#include <errno.h>
#if defined(_WIN32)
#include <io.h>
#else
#include <unistd.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

#ifndef RIL_FREESTANDING
/* ---- Zero-copy asynchronous I/O (`std/async_io`) ---- */
typedef struct {
    uint8_t kind;   /* 0=free, 1=read, 2=write */
    uint8_t done;
    int32_t fd;
    uint32_t gen;
    uint64_t buf_handle;
    int64_t result;
} RilAioOpSlot;

enum { RIL_AIO_CAPACITY = 256 };
static RilAioOpSlot ril_aio_slots[RIL_AIO_CAPACITY];

static inline int64_t ril_aio_norm_errno(int err) {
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
#ifdef ECANCELED
        case ECANCELED: return -10;
#endif
        default: return -100 - (int64_t)(err > 0 ? err : 1);
    }
}

static inline uint64_t ril_aio_submit_common(uint8_t kind, uint64_t fd_val, uint64_t buf_handle) {
    int32_t fd = (int32_t)ril_untag_int(fd_val);
    for (size_t i = 0u; i < RIL_AIO_CAPACITY; i++) {
        if (ril_aio_slots[i].kind == 0u) {
            uint32_t g = ril_aio_slots[i].gen ? ril_aio_slots[i].gen : 1u;
            ril_aio_slots[i].kind = kind;
            ril_aio_slots[i].done = (uint8_t)((fd < 0) ? 1u : 0u);
            ril_aio_slots[i].fd = fd;
            ril_aio_slots[i].gen = g;
            ril_aio_slots[i].buf_handle = buf_handle;
            ril_aio_slots[i].result = (fd < 0) ? -7 : 0;
            uint64_t raw = (((uint64_t)g) << 16u) | (uint64_t)(i + 1u);
            return ril_tag_int((int64_t)raw);
        }
    }
    /* No free slot. The caller retains the buffer. */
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
    if (idx == 0u || idx > RIL_AIO_CAPACITY) return RIL_TAG_UNIT;
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen || s->done) return RIL_TAG_UNIT;
    RilSysBufHeader *b = (RilSysBufHeader *)ril_decode_ptr(s->buf_handle);
    if (!b) { s->done = 1u; s->result = -8; return RIL_TAG_UNIT; }
    if (b->len == 0u) { s->done = 1u; s->result = 0; return RIL_TAG_UNIT; }
#if defined(_WIN32)
    int rc = (s->kind == 2u) ? _write(s->fd, b->ptr, (unsigned int)b->len)
                             : _read(s->fd, b->ptr, (unsigned int)b->len);
    s->result = (rc >= 0) ? (int64_t)rc : ril_aio_norm_errno(errno);
#else
    ssize_t rc = (s->kind == 2u) ? write(s->fd, b->ptr, b->len)
                                 : read(s->fd, b->ptr, b->len);
    s->result = (rc >= 0) ? (int64_t)rc : ril_aio_norm_errno(errno);
#endif
    s->done = 1u;
    return RIL_TAG_UNIT;
}

static inline uint64_t ril_aio_finish(RilCoreRuntime *rt, uint64_t op_id, uint64_t out_buf) {
    (void)ril_aio_wait(rt, op_id);
    uint64_t raw = (uint64_t)ril_untag_int(op_id);
    size_t idx = (size_t)(raw & 0xFFFFu);
    uint32_t gen = (uint32_t)(raw >> 16u);
    if (idx == 0u || idx > RIL_AIO_CAPACITY) {
        if (out_buf) *(uint64_t *)(uintptr_t)out_buf = 0u;
        return ril_tag_int(-11);
    }
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen) {
        if (out_buf) *(uint64_t *)(uintptr_t)out_buf = 0u;
        return ril_tag_int(-11);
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
    if (idx == 0u || idx > RIL_AIO_CAPACITY) return RIL_TAG_UNIT;
    RilAioOpSlot *s = &ril_aio_slots[idx - 1u];
    if (s->kind == 0u || s->gen != gen) return RIL_TAG_UNIT;
    uint64_t bh = s->buf_handle;
    s->kind = 0u;
    s->buf_handle = 0u;
    s->result = -10;
    s->gen = (s->gen + 1u) ? (s->gen + 1u) : 1u;
    if (bh) (void)ril_sys_buf_free(rt, bh);
    return RIL_TAG_UNIT;
}
#endif /* !RIL_FREESTANDING */

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_AIO_H */
