/* Streaming Raw Deflate / Zlib / Gzip bridge for Ril's `compress/deflate` module.
 * Loads libz dynamically via dlopen so zero -dev headers are required. */

#include "deflate.decl.h"

#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define RIL_Z_NO_FLUSH 0
#define RIL_Z_SYNC_FLUSH 2
#define RIL_Z_FINISH 4

#define RIL_Z_OK 0
#define RIL_Z_STREAM_END 1
#define RIL_Z_BUF_ERROR (-5)

#define RIL_Z_DEFLATED 8
#define RIL_Z_DEFAULT_STRATEGY 0

#define RIL_FMT_RAW 0u
#define RIL_FMT_ZLIB 1u
#define RIL_FMT_GZIP 2u

typedef struct ril_z_stream_s {
    const unsigned char *next_in;
    unsigned int avail_in;
    unsigned long total_in;

    unsigned char *next_out;
    unsigned int avail_out;
    unsigned long total_out;

    const char *msg;
    void *state;

    void *(*zalloc)(void *, unsigned int, unsigned int);
    void (*zfree)(void *, void *);
    void *opaque;

    int data_type;
    unsigned long adler;
    unsigned long reserved;
} ril_z_stream;

typedef struct RilZlibApi {
    bool initialized;
    bool loaded;
    const char *(*zlibVersion)(void);
    int (*deflateInit2_)(ril_z_stream *, int, int, int, int, int, const char *, int);
    int (*deflate)(ril_z_stream *, int);
    int (*deflateEnd)(ril_z_stream *);
    int (*inflateInit2_)(ril_z_stream *, int, const char *, int);
    int (*inflate)(ril_z_stream *, int);
    int (*inflateEnd)(ril_z_stream *);
} RilZlibApi;

typedef struct RilZStreamHandle {
    uint64_t id;
    bool is_encoder;
    bool finished;
    ril_z_stream strm;
    uint8_t *out_buf;
    size_t out_len;
    size_t out_cap;
    size_t out_pos;
} RilZStreamHandle;

static pthread_mutex_t g_z_mu = PTHREAD_MUTEX_INITIALIZER;
static RilZlibApi g_z;
static RilZStreamHandle **g_handles = NULL;
static size_t g_handle_count = 0u;
static size_t g_handle_cap = 0u;
static uint64_t g_next_id = 1u;

static _Thread_local char g_z_err[256];

static void z_set_err(const char *msg) {
    if (msg == NULL) {
        g_z_err[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    if (n >= sizeof(g_z_err)) {
        n = sizeof(g_z_err) - 1u;
    }
    memcpy(g_z_err, msg, n);
    g_z_err[n] = '\0';
}

static bool z_load_sym(void *lib, const char *name, void *dst, size_t sz) {
    void *p = dlsym(lib, name);
    if (p == NULL) {
        return false;
    }
    memcpy(dst, &p, sz);
    return true;
}

static bool ensure_zlib_loaded_locked(void) {
    if (g_z.initialized) {
        return g_z.loaded;
    }
    g_z.initialized = true;
    g_z.loaded = false;

    const char *names[] = {
        "libz.so.1",
        "libz.so",
        "libz.1.dylib",
        "libz.dylib",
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
        z_set_err("could not dlopen libz.so.1");
        return false;
    }
    bool ok = z_load_sym(lib, "zlibVersion", &g_z.zlibVersion, sizeof(g_z.zlibVersion))
        && z_load_sym(lib, "deflateInit2_", &g_z.deflateInit2_, sizeof(g_z.deflateInit2_))
        && z_load_sym(lib, "deflate", &g_z.deflate, sizeof(g_z.deflate))
        && z_load_sym(lib, "deflateEnd", &g_z.deflateEnd, sizeof(g_z.deflateEnd))
        && z_load_sym(lib, "inflateInit2_", &g_z.inflateInit2_, sizeof(g_z.inflateInit2_))
        && z_load_sym(lib, "inflate", &g_z.inflate, sizeof(g_z.inflate))
        && z_load_sym(lib, "inflateEnd", &g_z.inflateEnd, sizeof(g_z.inflateEnd));
    if (!ok) {
        z_set_err("missing required zlib symbol in libz");
        return false;
    }
    g_z.loaded = true;
    return true;
}

static int window_bits_for_format(uint32_t fmt) {
    switch (fmt) {
        case RIL_FMT_RAW: return -15;
        case RIL_FMT_ZLIB: return 15;
        case RIL_FMT_GZIP: return 31;
        default: return 0;
    }
}

static RilZStreamHandle *find_handle_locked(uint64_t id) {
    for (size_t i = 0u; i < g_handle_count; i++) {
        if (g_handles[i] != NULL && g_handles[i]->id == id) {
            return g_handles[i];
        }
    }
    return NULL;
}

static bool register_handle_locked(RilZStreamHandle *h) {
    if (g_handle_count == g_handle_cap) {
        size_t next_cap = g_handle_cap == 0u ? 16u : g_handle_cap * 2u;
        RilZStreamHandle **next =
            (RilZStreamHandle **)realloc(g_handles, next_cap * sizeof(RilZStreamHandle *));
        if (next == NULL) {
            return false;
        }
        g_handles = next;
        g_handle_cap = next_cap;
    }
    g_handles[g_handle_count++] = h;
    return true;
}

static bool out_append(RilZStreamHandle *h, const uint8_t *src, size_t n) {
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

uint64_t ril_deflate_create_encoder(uint32_t format, int32_t level) {
    pthread_mutex_lock(&g_z_mu);
    if (!ensure_zlib_loaded_locked()) {
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    int wbits = window_bits_for_format(format);
    if (wbits == 0) {
        z_set_err("invalid deflate format");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    if (level < -1 || level > 9) {
        z_set_err("deflate compression level must be in -1..=9");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    RilZStreamHandle *h = (RilZStreamHandle *)calloc(1u, sizeof(RilZStreamHandle));
    if (h == NULL) {
        z_set_err("out of memory");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    int rc = g_z.deflateInit2_(
        &h->strm,
        (int)level,
        RIL_Z_DEFLATED,
        wbits,
        8,
        RIL_Z_DEFAULT_STRATEGY,
        g_z.zlibVersion(),
        (int)sizeof(ril_z_stream)
    );
    if (rc != RIL_Z_OK) {
        z_set_err(h->strm.msg != NULL ? h->strm.msg : "deflateInit2 failed");
        free(h);
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    h->id = g_next_id++;
    h->is_encoder = true;
    h->finished = false;
    if (!register_handle_locked(h)) {
        g_z.deflateEnd(&h->strm);
        free(h);
        z_set_err("out of memory");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    uint64_t id = h->id;
    pthread_mutex_unlock(&g_z_mu);
    return id;
}

uint64_t ril_deflate_create_decoder(uint32_t format) {
    pthread_mutex_lock(&g_z_mu);
    if (!ensure_zlib_loaded_locked()) {
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    int wbits = window_bits_for_format(format);
    if (wbits == 0) {
        z_set_err("invalid deflate format");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    RilZStreamHandle *h = (RilZStreamHandle *)calloc(1u, sizeof(RilZStreamHandle));
    if (h == NULL) {
        z_set_err("out of memory");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    int rc = g_z.inflateInit2_(
        &h->strm,
        wbits,
        g_z.zlibVersion(),
        (int)sizeof(ril_z_stream)
    );
    if (rc != RIL_Z_OK) {
        z_set_err(h->strm.msg != NULL ? h->strm.msg : "inflateInit2 failed");
        free(h);
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    h->id = g_next_id++;
    h->is_encoder = false;
    h->finished = false;
    if (!register_handle_locked(h)) {
        g_z.inflateEnd(&h->strm);
        free(h);
        z_set_err("out of memory");
        pthread_mutex_unlock(&g_z_mu);
        return 0u;
    }
    uint64_t id = h->id;
    pthread_mutex_unlock(&g_z_mu);
    return id;
}

static int32_t pump_encoder_locked(RilZStreamHandle *h, const uint8_t *in, size_t in_len, int flush) {
    if (h->finished) {
        z_set_err("encoder already finished");
        return -2;
    }
    size_t pos = 0u;
    uint8_t chunk[16384];
    for (;;) {
        size_t rem = in_len - pos;
        unsigned int step = rem > 0x40000000u ? 0x40000000u : (unsigned int)rem;
        h->strm.next_in = (in != NULL && step > 0u) ? (in + pos) : NULL;
        h->strm.avail_in = step;
        int cur_flush = (pos + step == in_len) ? flush : RIL_Z_NO_FLUSH;

        for (;;) {
            h->strm.next_out = chunk;
            h->strm.avail_out = (unsigned int)sizeof(chunk);
            int rc = g_z.deflate(&h->strm, cur_flush);
            if (rc != RIL_Z_OK && rc != RIL_Z_STREAM_END && rc != RIL_Z_BUF_ERROR) {
                z_set_err(h->strm.msg != NULL ? h->strm.msg : "zlib deflate error");
                return -3;
            }
            size_t produced = sizeof(chunk) - (size_t)h->strm.avail_out;
            if (!out_append(h, chunk, produced)) {
                z_set_err("out of memory");
                return -4;
            }
            if (rc == RIL_Z_STREAM_END) {
                h->finished = true;
                return 0;
            }
            if (h->strm.avail_out > 0u) {
                break;
            }
        }
        pos += step;
        if (pos >= in_len) {
            break;
        }
    }
    return 0;
}

static int32_t pump_decoder_locked(RilZStreamHandle *h, const uint8_t *in, size_t in_len) {
    if (h->finished) {
        return 1;
    }
    size_t pos = 0u;
    uint8_t chunk[16384];
    do {
        size_t rem = in_len - pos;
        unsigned int step = rem > 0x40000000u ? 0x40000000u : (unsigned int)rem;
        h->strm.next_in = (in != NULL && step > 0u) ? (in + pos) : NULL;
        h->strm.avail_in = step;

        for (;;) {
            h->strm.next_out = chunk;
            h->strm.avail_out = (unsigned int)sizeof(chunk);
            int rc = g_z.inflate(&h->strm, RIL_Z_NO_FLUSH);
            if (rc != RIL_Z_OK && rc != RIL_Z_STREAM_END && rc != RIL_Z_BUF_ERROR) {
                z_set_err(h->strm.msg != NULL ? h->strm.msg : "zlib inflate corrupt data");
                return -3;
            }
            size_t produced = sizeof(chunk) - (size_t)h->strm.avail_out;
            if (!out_append(h, chunk, produced)) {
                z_set_err("out of memory");
                return -4;
            }
            if (rc == RIL_Z_STREAM_END) {
                h->finished = true;
                return 1;
            }
            if (h->strm.avail_out > 0u || rc == RIL_Z_BUF_ERROR) {
                break;
            }
        }
        pos += step;
    } while (pos < in_len);
    return 0;
}

int32_t ril_deflate_write(uint64_t handle, RilSlice_u8 data) {
    pthread_mutex_lock(&g_z_mu);
    RilZStreamHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        z_set_err("invalid deflate handle");
        pthread_mutex_unlock(&g_z_mu);
        return -1;
    }
    int32_t rc = h->is_encoder
        ? pump_encoder_locked(h, data.ptr, (size_t)data.len, RIL_Z_NO_FLUSH)
        : pump_decoder_locked(h, data.ptr, (size_t)data.len);
    /* The input and scratch output views are valid only during this call. */
    h->strm.next_in = NULL;
    h->strm.avail_in = 0;
    h->strm.next_out = NULL;
    h->strm.avail_out = 0;
    pthread_mutex_unlock(&g_z_mu);
    return rc;
}

int32_t ril_deflate_finish(uint64_t handle) {
    pthread_mutex_lock(&g_z_mu);
    RilZStreamHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        z_set_err("invalid deflate handle");
        pthread_mutex_unlock(&g_z_mu);
        return -1;
    }
    int32_t rc = 0;
    if (h->is_encoder) {
        rc = pump_encoder_locked(h, NULL, 0u, RIL_Z_FINISH);
    } else {
        if (!h->finished) {
            rc = pump_decoder_locked(h, NULL, 0u);
            if (rc >= 0 && !h->finished) {
                z_set_err("truncated compressed stream");
                rc = -3;
            }
        }
    }
    pthread_mutex_unlock(&g_z_mu);
    return rc;
}

int32_t ril_deflate_drain(uint64_t handle, RilMutSlice_u8 out_buf) {
    pthread_mutex_lock(&g_z_mu);
    RilZStreamHandle *h = find_handle_locked(handle);
    if (h == NULL) {
        z_set_err("invalid deflate handle");
        pthread_mutex_unlock(&g_z_mu);
        return -1;
    }
    size_t avail = h->out_len - h->out_pos;
    if (avail == 0u || out_buf.ptr == NULL || out_buf.len == 0u) {
        pthread_mutex_unlock(&g_z_mu);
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
    pthread_mutex_unlock(&g_z_mu);
    return (int32_t)take;
}

int32_t ril_deflate_last_error(RilMutSlice_u8 out_buf) {
    if (out_buf.ptr == NULL || out_buf.len == 0u) {
        return 0;
    }
    size_t n = strlen(g_z_err);
    if (n > (size_t)out_buf.len) {
        n = (size_t)out_buf.len;
    }
    if (n > 0u) {
        memcpy(out_buf.ptr, g_z_err, n);
    }
    return (int32_t)n;
}

int32_t ril_deflate_destroy(uint64_t handle) {
    pthread_mutex_lock(&g_z_mu);
    for (size_t i = 0u; i < g_handle_count; i++) {
        RilZStreamHandle *h = g_handles[i];
        if (h != NULL && h->id == handle) {
            if (h->is_encoder) {
                g_z.deflateEnd(&h->strm);
            } else {
                g_z.inflateEnd(&h->strm);
            }
            free(h->out_buf);
            free(h);
            g_handles[i] = g_handles[g_handle_count - 1u];
            g_handles[g_handle_count - 1u] = NULL;
            g_handle_count--;
            pthread_mutex_unlock(&g_z_mu);
            return 0;
        }
    }
    pthread_mutex_unlock(&g_z_mu);
    return -1;
}
