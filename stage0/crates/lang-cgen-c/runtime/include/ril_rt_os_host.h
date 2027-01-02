/*
 * Ril Zero-GC Portable C11 Runtime — Host OS Fd, ioctl, mmap, CSPRNG & Exit
 */

#ifndef RIL_RT_OS_HOST_H
#define RIL_RT_OS_HOST_H

#include "ril_rt_core.h"

#ifndef RIL_FREESTANDING
#include <errno.h>
#if defined(_WIN32)
#include <io.h>
#else
#include <fcntl.h>
#include <poll.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <unistd.h>
#endif
#endif

#ifdef __cplusplus
extern "C" {
#endif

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
#ifdef ECANCELED
        case ECANCELED: return -10;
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
    if ((flags & 128) != 0) os_flags |= O_EXCL;
    if ((flags & 256) != 0) os_flags |= O_NOCTTY;
    if ((flags & 512) != 0) os_flags |= O_TRUNC;
    if ((flags & 1024) != 0) os_flags |= O_APPEND;
    if ((flags & 2048) != 0) os_flags |= O_NONBLOCK;
#ifdef O_CLOEXEC
    if ((flags & 524288) != 0) os_flags |= O_CLOEXEC;
#endif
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

static inline uint64_t ril_sys_fd_seek(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t off_raw,
    uint64_t whence_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t whence = ril_untag_int(whence_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
    if (whence < 0 || whence > 2) {
        return ril_tag_int(-8);
    }
#if defined(_WIN32)
    (void)off_raw;
    return ril_tag_int(-9);
#else
    int w = (whence == 0) ? SEEK_SET : ((whence == 1) ? SEEK_CUR : SEEK_END);
    off_t pos = lseek(fd, (off_t)(int64_t)off_raw, w);
    if (pos < 0) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    if ((int64_t)pos > INT64_C(4611686018427387903)) {
        return ril_tag_int(-8);
    }
    return ril_tag_int((int64_t)pos);
#endif
}

static inline int64_t ril_sys_pread_raw_bytes(int fd, uint8_t *dst, size_t n, int64_t file_off) {
    if (file_off < 0) {
        return -8;
    }
    if (n == 0u) {
        return 0;
    }
#if defined(_WIN32)
    (void)fd;
    (void)dst;
    return -9;
#else
    ssize_t rc = pread(fd, dst, n, (off_t)file_off);
    return rc < 0 ? ril_sys_norm_errno(errno) : (int64_t)rc;
#endif
}

static inline int64_t ril_sys_pwrite_raw_bytes(int fd, const uint8_t *src, size_t n, int64_t file_off) {
    if (file_off < 0) {
        return -8;
    }
    if (n == 0u) {
        return 0;
    }
#if defined(_WIN32)
    (void)fd;
    (void)src;
    return -9;
#else
    size_t done = 0u;
    while (done < n) {
        ssize_t rc = pwrite(fd, src + done, n - done, (off_t)(file_off + (int64_t)done));
        if (rc < 0) {
            int64_t norm = ril_sys_norm_errno(errno);
            if (norm == -5) {
                continue;
            }
            return done > 0u ? (int64_t)done : norm;
        }
        if (rc == 0) {
            break;
        }
        done += (size_t)rc;
    }
    return (int64_t)done;
#endif
}

static inline uint64_t ril_sys_fd_read_at(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t seq_val,
    uint64_t off_v,
    uint64_t count_v,
    uint64_t file_off_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    int64_t file_off = ril_untag_int(file_off_v);
    if (off < 0 || count < 0 || file_off < 0) {
        return ril_tag_int(-8);
    }
    if (fd < 0) {
        return ril_tag_int(-7);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (ril_is_small_int(seq_val)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(seq_val);
        if (hdr == NULL || hdr->elem_size != 1u || (uint64_t)off > (uint64_t)hdr->len ||
            (uint64_t)count > (uint64_t)hdr->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_tag_int(ril_sys_pread_raw_bytes(fd, hdr->ptr + uoff, ucnt, file_off));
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
        return ril_tag_int(ril_sys_pread_raw_bytes(fd, ((uint8_t *)(void *)v->ptr) + uoff, ucnt, file_off));
    }
    if (h->kind == RIL_KIND_ARRAY) {
        RilRawVec *v = (RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        uint8_t chunk[4096];
        size_t take = ucnt < sizeof(chunk) ? ucnt : sizeof(chunk);
        int64_t nr = ril_sys_pread_raw_bytes(fd, chunk, take, file_off);
        if (nr > 0) {
            for (size_t i = 0; i < (size_t)nr; i++) {
                v->ptr[uoff + i] = ril_tag_int((int64_t)chunk[i]);
            }
        }
        return ril_tag_int(nr);
    }
    return ril_tag_int(-8);
}

static inline uint64_t ril_sys_fd_write_at(
    RilCoreRuntime *rt,
    uint64_t fd_v,
    uint64_t seq_val,
    uint64_t off_v,
    uint64_t count_v,
    uint64_t file_off_v
) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t off = ril_untag_int(off_v);
    int64_t count = ril_untag_int(count_v);
    int64_t file_off = ril_untag_int(file_off_v);
    if (off < 0 || count < 0 || file_off < 0) {
        return ril_tag_int(-8);
    }
    if (fd < 0) {
        return ril_tag_int(-7);
    }
    size_t uoff = (size_t)off;
    size_t ucnt = (size_t)count;
    if (ril_is_small_int(seq_val)) {
        RilSysBufHeader *hdr = (RilSysBufHeader *)ril_decode_ptr(seq_val);
        if (hdr == NULL || hdr->elem_size != 1u || (uint64_t)off > (uint64_t)hdr->len ||
            (uint64_t)count > (uint64_t)hdr->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_tag_int(ril_sys_pwrite_raw_bytes(fd, hdr->ptr + uoff, ucnt, file_off));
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
        return ril_tag_int(ril_sys_pwrite_raw_bytes(fd, sb->ptr + uoff, ucnt, file_off));
    }
    if (h->kind == RIL_KIND_PACKED_ARRAY && h->aux == RIL_PACKED_U8) {
        const RilRawVec *v = (const RilRawVec *)(uintptr_t)seq_val;
        if ((uint64_t)off > (uint64_t)v->len || (uint64_t)count > (uint64_t)v->len - (uint64_t)off) {
            return ril_tag_int(-8);
        }
        return ril_tag_int(ril_sys_pwrite_raw_bytes(fd, ((const uint8_t *)(const void *)v->ptr) + uoff, ucnt, file_off));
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
            int64_t w = ril_sys_pwrite_raw_bytes(fd, chunk, n, file_off + (int64_t)done);
            if (w < 0) {
                return ril_tag_int(done > 0u ? (int64_t)done : w);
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

static inline uint64_t ril_sys_fd_truncate(RilCoreRuntime *rt, uint64_t fd_v, uint64_t size_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    int64_t size = ril_untag_int(size_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
    if (size < 0) {
        return ril_tag_int(-8);
    }
#if defined(_WIN32)
    return ril_tag_int(-9);
#else
    int rc = ftruncate(fd, (off_t)size);
    return ril_tag_int(rc < 0 ? ril_sys_norm_errno(errno) : 0);
#endif
}

static inline uint64_t ril_sys_fd_size(RilCoreRuntime *rt, uint64_t fd_v) {
    (void)rt;
    int fd = (int)ril_untag_int(fd_v);
    if (fd < 0) {
        return ril_tag_int(-7);
    }
#if defined(_WIN32)
    return ril_tag_int(-9);
#else
    struct stat st;
    if (fstat(fd, &st) < 0) {
        return ril_tag_int(ril_sys_norm_errno(errno));
    }
    if (st.st_size < 0 || (int64_t)st.st_size > INT64_C(4611686018427387903)) {
        return ril_tag_int(-8);
    }
    return ril_tag_int((int64_t)st.st_size);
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

#ifdef __cplusplus
}
#endif

#endif /* RIL_RT_OS_HOST_H */
