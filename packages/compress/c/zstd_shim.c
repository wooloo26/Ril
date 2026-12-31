/* Streaming Zstandard (Zstd) bridge for Ril's `compress/zstd` module.
 * Loads libzstd dynamically via dlopen so zero -dev headers are required. */

#include "zstd.decl.h"

#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define RIL_ZSTD_C_COMPRESSION_LEVEL 100
#define RIL_ZSTD_E_CONTINUE 0
#define RIL_ZSTD_E_END 2

typedef struct ZSTD_CCtx_s ZSTD_CCtx;
typedef struct ZSTD_DCtx_s ZSTD_DCtx;

typedef struct RilZstdInBuffer {
    const void *src;
    size_t size;
    size_t pos;
} RilZstdInBuffer;

typedef struct RilZstdOutBuffer {
    void *dst;
    size_t size;
    size_t pos;
} RilZstdOutBuffer;

typedef struct RilZstdApi {
    bool initialized;
    bool loaded;
    ZSTD_CCtx *(*ZSTD_createCCtx)(void);
    size_t (*ZSTD_freeCCtx)(ZSTD_CCtx *);
    size_t (*ZSTD_CCtx_setParameter)(ZSTD_CCtx *, int, int);
    size_t (*ZSTD_compressStream2)(ZSTD_CCtx *, RilZstdOutBuffer *, RilZstdInBuffer *, int);
    ZSTD_DCtx *(*ZSTD_createDCtx)(void);
    size_t (*ZSTD_freeDCtx)(ZSTD_DCtx *);
    size_t (*ZSTD_decompressStream)(ZSTD_DCtx *, RilZstdOutBuffer *, RilZstdInBuffer *);
    unsigned (*ZSTD_isError)(size_t);
    const char *(*ZSTD_getErrorName)(size_t);
} RilZstdApi;

typedef struct RilZstdHandle {
    uint64_t id;
    bool is_encoder;
    bool finished;
    bool seen_frame_end;
    ZSTD_CCtx *cctx;
    ZSTD_DCtx *dctx;
    uint8_t *out_buf;
    size_t out_len;
    size_t out_cap;
    size_t out_pos;
} RilZstdHandle;

static pthread_mutex_t g_zstd_mu = PTHREAD_MUTEX_INITIALIZER;
static RilZstdApi g_zstd;
static RilZstdHandle **g_handles = NULL;
static size_t g_handle_count = 0u;
static size_t g_handle_cap = 0u;
static uint64_t g_next_id = 1u;

static _Thread_local char g_zstd_err[256];

static void zstd_set_err(const char *msg) {
    if (msg == NULL) {
        g_zstd_err[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    if (n >= sizeof(g_zstd_err)) {
        n = sizeof(g_zstd_err) - 1u;
    }
    memcpy(g_zstd_err, msg, n);
    g_zstd_err[n] = '\0';
}

static bool zstd_load_sym(void *lib, const char *name, void *dst, size_t sz) {
    void *p = dlsym(lib, name);
    if (p == NULL) {
        return false;
    }
    memcpy(dst, &p, sz);
    return true;
}

static bool ensure_zstd_loaded_locked(void) {
    if (g_zstd.initialized) {
        return g_zstd.loaded;
    }
    g_zstd.initialized = true;
    g_zstd.loaded = false;

    const char *names[] = {
        "libzstd.so.1",
        "libzstd.so",
        "libzstd.1.dylib",
        "libzstd.dylib",
        NULL
    };
    void *lib = NULL;
    for (size_t i = 0u; names[i] != NULL; i++) {
        lib = dlopen(names[i], RTLD_NOW | RTLD_LOCAL);
        if (lib != NULL) {
            break;
        }
    }
    if (lib == NULL) {
        zstd_set_err("could not dlopen libzstd.so.1");
        return false;
    }
    bool ok = zstd_load_sym(lib, "ZSTD_createCCtx", &g_zstd.ZSTD_createCCtx, sizeof(g_zstd.ZSTD_createCCtx))
        && zstd_load_sym(lib, "ZSTD_freeCCtx", &g_zstd.ZSTD_freeCCtx, sizeof(g_zstd.ZSTD_freeCCtx))
        && zstd_load_sym(lib, "ZSTD_CCtx_setParameter", &g_zstd.ZSTD_CCtx_setParameter, sizeof(g_zstd.ZSTD_CCtx_setParameter))
        && zstd_load_sym(lib, "ZSTD_compressStream2", &g_zstd.ZSTD_compressStream2, sizeof(g_zstd.ZSTD_compressStream2))
        && zstd_load_sym(lib, "ZSTD_createDCtx", &g_zstd.ZSTD_createDCtx, sizeof(g_zstd.ZSTD_createDCtx))
        && zstd_load_sym(lib, "ZSTD_freeDCtx", &g_zstd.ZSTD_freeDCtx, sizeof(g_zstd.ZSTD_freeDCtx))
        && zstd_load_sym(lib, "ZSTD_decompressStream", &g_zstd.ZSTD_decompressStream, sizeof(g_zstd.ZSTD_decompressStream))
        && zstd_load_sym(lib, "ZSTD_isError", &g_zstd.ZSTD_isError, sizeof(g_zstd.ZSTD_isError))
        && zstd_load_sym(lib, "ZSTD_getErrorName", &g_zstd.ZSTD_getErrorName, sizeof(g_zstd.ZSTD_getErrorName));
    if (!ok) {
        zstd_set_err("missing required symbol in libzstd");
        return false;
    }
    g_zstd.loaded = true;
    return true;
}

static RilZstdHandle *find_handle_locked(uint64_t id) {
    for (size_t i = 0u; i < g_handle_count; i++) {
        if (g_handles[i] != NULL && g_handles[i]->id == id) {
            return g_handles[i];
        }
    }
    return NULL;
}

static bool register_handle_locked(RilZstdHandle *h) {
    if (g_handle_count == g_handle_cap) {
        size_t next_cap = g_handle_cap == 0u ? 16u : g_handle_cap * 2u;
        RilZstdHandle **next =
            (RilZstdHandle **)realloc(g_handles, next_cap * sizeof(RilZstdHandle *));
        if (next == NULL) {
            return false;
        }
        g_handles = next;
        g_handle_cap = next_cap;
    }
    g_handles[g_handle_count++] = h;
    return true;
}

static bool zstd_out_append(RilZstdHandle *h, const uint8_t *src, size_t n) {
    if (n == 0u) {
        return true;
    }
    if (h->out_pos == h->out_len) {
        h->out_pos = 0u;
        h->out_len = 0u;
    }
    if (h->out_len + n > h->out_cap) {
        size_t next_cap = h->out_cap == 0u ? 4096u : h->out_cap;
        while (next_cap < h->out_len + n) {
            if (next_cap > (SIZE_MAX / 2u)) {
                return false;
            }
            next_cap *= 2u;
        }
        uint8_t *next = (uint8_t *)realloc(h->out_buf, next_cap);
        if (next == NULL) {
            return false;
        }
        h->out_buf = next;
        h->out_cap = next_cap;
    }
    memcpy(h->out_buf + h->out_len, src, n);
    h->out_len += n;
    return true;
}

uint64_t ril_zstd_create_encoder(int32_t level) {
    pthread_mutex_lock(&g_zstd_mu);
    if (!ensure_zstd_loaded_locked()) {
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    if (level < -7 || level > 22) {
        zstd_set_err("zstd compression level must be in -7..=22");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    RilZstdHandle *h = (RilZstdHandle *)calloc(1u, sizeof(RilZstdHandle));
    if (h == NULL) {
        zstd_set_err("out of memory");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    h->cctx = g_zstd.ZSTD_createCCtx();
    if (h->cctx == NULL) {
        free(h);
        zstd_set_err("ZSTD_createCCtx failed");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    size_t set_rc = g_zstd.ZSTD_CCtx_setParameter(h->cctx, RIL_ZSTD_C_COMPRESSION_LEVEL, (int)level);
    if (g_zstd.ZSTD_isError(set_rc)) {
        zstd_set_err(g_zstd.ZSTD_getErrorName(set_rc));
        g_zstd.ZSTD_freeCCtx(h->cctx);
        free(h);
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    h->id = g_next_id++;
    h->is_encoder = true;
    if (!register_handle_locked(h)) {
        g_zstd.ZSTD_freeCCtx(h->cctx);
        free(h);
        zstd_set_err("out of memory");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    uint64_t id = h->id;
    pthread_mutex_unlock(&g_zstd_mu);
    return id;
}

uint64_t ril_zstd_create_decoder(void) {
    pthread_mutex_lock(&g_zstd_mu);
    if (!ensure_zstd_loaded_locked()) {
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    RilZstdHandle *h = (RilZstdHandle *)calloc(1u, sizeof(RilZstdHandle));
    if (h == NULL) {
        zstd_set_err("out of memory");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    h->dctx = g_zstd.ZSTD_createDCtx();
    if (h->dctx == NULL) {
        free(h);
        zstd_set_err("ZSTD_createDCtx failed");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    h->id = g_next_id++;
    h->is_encoder = false;
    if (!register_handle_locked(h)) {
        g_zstd.ZSTD_freeDCtx(h->dctx);
        free(h);
        zstd_set_err("out of memory");
        pthread_mutex_unlock(&g_zstd_mu);
        return 0u;
    }
    uint64_t id = h->id;
    pthread_mutex_unlock(&g_zstd_mu);
    return id;
}

int32_t ril_zstd_write(uint64_t handle, RilSlice_u8 data) {
    pthread_mutex_lock(&g_zstd_mu);
    RilZstdHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        zstd_set_err("invalid zstd handle");
        pthread_mutex_unlock(&g_zstd_mu);
        return -1;
    }
    if (h->finished) {
        zstd_set_err("zstd stream already finished");
        pthread_mutex_unlock(&g_zstd_mu);
        return -2;
    }
    RilZstdInBuffer in_buf = { data.ptr, (size_t)data.len, 0u };
    uint8_t chunk[16384];
    if (h->is_encoder) {
        while (in_buf.pos < in_buf.size) {
            RilZstdOutBuffer out = { chunk, sizeof(chunk), 0u };
            size_t rc = g_zstd.ZSTD_compressStream2(h->cctx, &out, &in_buf, RIL_ZSTD_E_CONTINUE);
            if (g_zstd.ZSTD_isError(rc)) {
                zstd_set_err(g_zstd.ZSTD_getErrorName(rc));
                pthread_mutex_unlock(&g_zstd_mu);
                return -3;
            }
            if (!zstd_out_append(h, chunk, out.pos)) {
                zstd_set_err("out of memory");
                pthread_mutex_unlock(&g_zstd_mu);
                return -4;
            }
        }
    } else {
        while (in_buf.pos < in_buf.size) {
            RilZstdOutBuffer out = { chunk, sizeof(chunk), 0u };
            size_t rc = g_zstd.ZSTD_decompressStream(h->dctx, &out, &in_buf);
            if (g_zstd.ZSTD_isError(rc)) {
                zstd_set_err(g_zstd.ZSTD_getErrorName(rc));
                pthread_mutex_unlock(&g_zstd_mu);
                return -3;
            }
            if (!zstd_out_append(h, chunk, out.pos)) {
                zstd_set_err("out of memory");
                pthread_mutex_unlock(&g_zstd_mu);
                return -4;
            }
            if (rc == 0u) {
                h->seen_frame_end = true;
            } else {
                h->seen_frame_end = false;
            }
        }
    }
    pthread_mutex_unlock(&g_zstd_mu);
    return 0;
}

int32_t ril_zstd_finish(uint64_t handle) {
    pthread_mutex_lock(&g_zstd_mu);
    RilZstdHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        zstd_set_err("invalid zstd handle");
        pthread_mutex_unlock(&g_zstd_mu);
        return -1;
    }
    if (h->is_encoder) {
        if (h->finished) {
            zstd_set_err("zstd encoder already finished");
            pthread_mutex_unlock(&g_zstd_mu);
            return -2;
        }
        RilZstdInBuffer empty_in = { NULL, 0u, 0u };
        uint8_t chunk[16384];
        for (;;) {
            RilZstdOutBuffer out = { chunk, sizeof(chunk), 0u };
            size_t rc = g_zstd.ZSTD_compressStream2(h->cctx, &out, &empty_in, RIL_ZSTD_E_END);
            if (g_zstd.ZSTD_isError(rc)) {
                zstd_set_err(g_zstd.ZSTD_getErrorName(rc));
                pthread_mutex_unlock(&g_zstd_mu);
                return -3;
            }
            if (!zstd_out_append(h, chunk, out.pos)) {
                zstd_set_err("out of memory");
                pthread_mutex_unlock(&g_zstd_mu);
                return -4;
            }
            if (rc == 0u) {
                h->finished = true;
                break;
            }
        }
    } else {
        h->finished = true;
        if (!h->seen_frame_end) {
            zstd_set_err("truncated zstd frame");
            pthread_mutex_unlock(&g_zstd_mu);
            return -3;
        }
    }
    pthread_mutex_unlock(&g_zstd_mu);
    return 0;
}

int32_t ril_zstd_drain(uint64_t handle, RilMutSlice_u8 out_buf) {
    pthread_mutex_lock(&g_zstd_mu);
    RilZstdHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        zstd_set_err("invalid zstd handle");
        pthread_mutex_unlock(&g_zstd_mu);
        return -1;
    }
    size_t avail = h->out_len - h->out_pos;
    if (avail == 0u || out_buf.ptr == NULL || out_buf.len == 0u) {
        pthread_mutex_unlock(&g_zstd_mu);
        return 0;
    }
    size_t take = avail < (size_t)out_buf.len ? avail : (size_t)out_buf.len;
    if (take > 0x7FFFFFFFu) {
        take = 0x7FFFFFFFu;
    }
    memcpy(out_buf.ptr, h->out_buf + h->out_pos, take);
    h->out_pos += take;
    if (h->out_pos == h->out_len) {
        h->out_pos = 0u;
        h->out_len = 0u;
    }
    pthread_mutex_unlock(&g_zstd_mu);
    return (int32_t)take;
}

int32_t ril_zstd_last_error(RilMutSlice_u8 out_buf) {
    if (out_buf.ptr == NULL || out_buf.len == 0u) {
        return 0;
    }
    size_t n = strlen(g_zstd_err);
    if (n > (size_t)out_buf.len) {
        n = (size_t)out_buf.len;
    }
    if (n > 0u) {
        memcpy(out_buf.ptr, g_zstd_err, n);
    }
    return (int32_t)n;
}

int32_t ril_zstd_destroy(uint64_t handle) {
    pthread_mutex_lock(&g_zstd_mu);
    for (size_t i = 0u; i < g_handle_count; i++) {
        RilZstdHandle *h = g_handles[i];
        if (h != NULL && h->id == handle) {
            if (h->cctx != NULL) {
                g_zstd.ZSTD_freeCCtx(h->cctx);
            }
            if (h->dctx != NULL) {
                g_zstd.ZSTD_freeDCtx(h->dctx);
            }
            free(h->out_buf);
            free(h);
            g_handles[i] = g_handles[g_handle_count - 1u];
            g_handles[g_handle_count - 1u] = NULL;
            g_handle_count--;
            pthread_mutex_unlock(&g_zstd_mu);
            return 0;
        }
    }
    pthread_mutex_unlock(&g_zstd_mu);
    return -1;
}
