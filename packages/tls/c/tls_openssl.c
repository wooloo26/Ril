/* Pure-memory Sans-I/O OpenSSL 3 bridge for Ril's official `tls` package.
 * Uses memory BIOs exclusively (zero OS socket fds handed to C) and loads
 * libssl/libcrypto dynamically via dlopen so zero -dev headers are required. */

#include "tls.decl.h"

#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct ssl_method_st SSL_METHOD;
typedef struct ssl_ctx_st SSL_CTX;
typedef struct ssl_st SSL;
typedef struct bio_method_st BIO_METHOD;
typedef struct bio_st BIO;
typedef struct x509_st X509;
typedef struct x509_store_st X509_STORE;
typedef struct evp_pkey_st EVP_PKEY;

#define RIL_SSL_VERIFY_NONE 0
#define RIL_SSL_VERIFY_PEER 1
#define RIL_SSL_ERROR_NONE 0
#define RIL_SSL_ERROR_SSL 1
#define RIL_SSL_ERROR_WANT_READ 2
#define RIL_SSL_ERROR_WANT_WRITE 3
#define RIL_SSL_ERROR_ZERO_RETURN 6
#define RIL_SSL_CTRL_SET_TLSEXT_HOSTNAME 55
#define RIL_TLSEXT_NAMETYPE_HOST_NAME 0
#define RIL_SSL_TLSEXT_ERR_OK 0
#define RIL_SSL_TLSEXT_ERR_NOACK 3
#define RIL_OPENSSL_NPN_NEGOTIATED 1

typedef int (*ril_alpn_select_cb_t)(
    SSL *ssl,
    const unsigned char **out,
    unsigned char *outlen,
    const unsigned char *in,
    unsigned int inlen,
    void *arg
);

typedef struct RilOpenSslApi {
    bool initialized;
    bool loaded;
    const SSL_METHOD *(*TLS_client_method)(void);
    const SSL_METHOD *(*TLS_server_method)(void);
    SSL_CTX *(*SSL_CTX_new)(const SSL_METHOD *);
    void (*SSL_CTX_free)(SSL_CTX *);
    void (*SSL_CTX_set_verify)(SSL_CTX *, int, void *);
    int (*SSL_CTX_set_default_verify_paths)(SSL_CTX *);
    X509_STORE *(*SSL_CTX_get_cert_store)(const SSL_CTX *);
    int (*SSL_CTX_use_certificate)(SSL_CTX *, X509 *);
    int (*SSL_CTX_use_PrivateKey)(SSL_CTX *, EVP_PKEY *);
    void (*SSL_CTX_set_alpn_select_cb)(SSL_CTX *, ril_alpn_select_cb_t, void *);
    int (*SSL_select_next_proto)(
        unsigned char **,
        unsigned char *,
        const unsigned char *,
        unsigned int,
        const unsigned char *,
        unsigned int
    );
    SSL *(*SSL_new)(SSL_CTX *);
    void (*SSL_free)(SSL *);
    void (*SSL_set_bio)(SSL *, BIO *, BIO *);
    void (*SSL_set_connect_state)(SSL *);
    void (*SSL_set_accept_state)(SSL *);
    int (*SSL_do_handshake)(SSL *);
    int (*SSL_is_init_finished)(const SSL *);
    int (*SSL_read)(SSL *, void *, int);
    int (*SSL_write)(SSL *, const void *, int);
    int (*SSL_shutdown)(SSL *);
    int (*SSL_get_error)(const SSL *, int);
    long (*SSL_ctrl)(SSL *, int, long, void *);
    int (*SSL_set1_host)(SSL *, const char *);
    int (*SSL_set_alpn_protos)(SSL *, const unsigned char *, unsigned int);
    void (*SSL_get0_alpn_selected)(const SSL *, const unsigned char **, unsigned int *);

    const BIO_METHOD *(*BIO_s_mem)(void);
    BIO *(*BIO_new)(const BIO_METHOD *);
    BIO *(*BIO_new_mem_buf)(const void *, int);
    int (*BIO_free)(BIO *);
    int (*BIO_read)(BIO *, void *, int);
    int (*BIO_write)(BIO *, const void *, int);
    size_t (*BIO_ctrl_pending)(BIO *);
    X509 *(*PEM_read_bio_X509)(BIO *, X509 **, void *, void *);
    EVP_PKEY *(*PEM_read_bio_PrivateKey)(BIO *, EVP_PKEY **, void *, void *);
    int (*X509_STORE_add_cert)(X509_STORE *, X509 *);
    void (*X509_free)(X509 *);
    void (*EVP_PKEY_free)(EVP_PKEY *);
    unsigned long (*ERR_get_error)(void);
    void (*ERR_error_string_n)(unsigned long, char *, size_t);
} RilOpenSslApi;

static pthread_mutex_t g_tls_mu = PTHREAD_MUTEX_INITIALIZER;
static RilOpenSslApi g_ssl;

static _Thread_local char g_last_err[256];

static void set_last_err_str(const char *msg) {
    if (msg == NULL) {
        g_last_err[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    if (n >= sizeof(g_last_err)) {
        n = sizeof(g_last_err) - 1u;
    }
    memcpy(g_last_err, msg, n);
    g_last_err[n] = '\0';
}

static void capture_openssl_err(const char *fallback) {
    if (g_ssl.loaded && g_ssl.ERR_get_error != NULL && g_ssl.ERR_error_string_n != NULL) {
        unsigned long e = g_ssl.ERR_get_error();
        if (e != 0ul) {
            g_ssl.ERR_error_string_n(e, g_last_err, sizeof(g_last_err));
            return;
        }
    }
    set_last_err_str(fallback);
}

static bool load_sym_ptr(void *lib, const char *name, void *dst_fn_ptr, size_t fn_size) {
    void *p = dlsym(lib, name);
    if (p == NULL) {
        return false;
    }
    memcpy(dst_fn_ptr, &p, fn_size);
    return true;
}

#define LOAD_SSL(fn) load_sym_ptr(libssl, #fn, &g_ssl.fn, sizeof(g_ssl.fn))
#define LOAD_CRYPTO(fn) load_sym_ptr(libcrypto, #fn, &g_ssl.fn, sizeof(g_ssl.fn))

static bool ensure_openssl_loaded_locked(void) {
    if (g_ssl.initialized) {
        return g_ssl.loaded;
    }
    g_ssl.initialized = true;
    g_ssl.loaded = false;

    const char *crypto_names[] = {
        "libcrypto.so.3",
        "libcrypto.so.1.1",
        "libcrypto.3.dylib",
        "libcrypto.dylib",
        NULL
    };
    const char *ssl_names[] = {
        "libssl.so.3",
        "libssl.so.1.1",
        "libssl.3.dylib",
        "libssl.dylib",
        NULL
    };

    void *libcrypto = NULL;
    for (size_t i = 0; crypto_names[i] != NULL && libcrypto == NULL; i++) {
        libcrypto = dlopen(crypto_names[i], RTLD_LAZY | RTLD_LOCAL);
    }
    void *libssl = NULL;
    for (size_t i = 0; ssl_names[i] != NULL && libssl == NULL; i++) {
        libssl = dlopen(ssl_names[i], RTLD_LAZY | RTLD_LOCAL);
    }
    if (libcrypto == NULL || libssl == NULL) {
        set_last_err_str("failed to load system libssl/libcrypto shared library");
        return false;
    }

    bool ok = true;
    ok = ok && LOAD_SSL(TLS_client_method);
    ok = ok && LOAD_SSL(TLS_server_method);
    ok = ok && LOAD_SSL(SSL_CTX_new);
    ok = ok && LOAD_SSL(SSL_CTX_free);
    ok = ok && LOAD_SSL(SSL_CTX_set_verify);
    ok = ok && LOAD_SSL(SSL_CTX_set_default_verify_paths);
    ok = ok && LOAD_SSL(SSL_CTX_get_cert_store);
    ok = ok && LOAD_SSL(SSL_CTX_use_certificate);
    ok = ok && LOAD_SSL(SSL_CTX_use_PrivateKey);
    ok = ok && LOAD_SSL(SSL_CTX_set_alpn_select_cb);
    ok = ok && LOAD_SSL(SSL_select_next_proto);
    ok = ok && LOAD_SSL(SSL_new);
    ok = ok && LOAD_SSL(SSL_free);
    ok = ok && LOAD_SSL(SSL_set_bio);
    ok = ok && LOAD_SSL(SSL_set_connect_state);
    ok = ok && LOAD_SSL(SSL_set_accept_state);
    ok = ok && LOAD_SSL(SSL_do_handshake);
    ok = ok && LOAD_SSL(SSL_is_init_finished);
    ok = ok && LOAD_SSL(SSL_read);
    ok = ok && LOAD_SSL(SSL_write);
    ok = ok && LOAD_SSL(SSL_shutdown);
    ok = ok && LOAD_SSL(SSL_get_error);
    ok = ok && LOAD_SSL(SSL_ctrl);
    ok = ok && LOAD_SSL(SSL_set1_host);
    ok = ok && LOAD_SSL(SSL_set_alpn_protos);
    ok = ok && LOAD_SSL(SSL_get0_alpn_selected);

    ok = ok && LOAD_CRYPTO(BIO_s_mem);
    ok = ok && LOAD_CRYPTO(BIO_new);
    ok = ok && LOAD_CRYPTO(BIO_new_mem_buf);
    ok = ok && LOAD_CRYPTO(BIO_free);
    ok = ok && LOAD_CRYPTO(BIO_read);
    ok = ok && LOAD_CRYPTO(BIO_write);
    ok = ok && LOAD_CRYPTO(BIO_ctrl_pending);
    ok = ok && LOAD_CRYPTO(PEM_read_bio_X509);
    ok = ok && LOAD_CRYPTO(PEM_read_bio_PrivateKey);
    ok = ok && LOAD_CRYPTO(X509_STORE_add_cert);
    ok = ok && LOAD_CRYPTO(X509_free);
    ok = ok && LOAD_CRYPTO(EVP_PKEY_free);
    ok = ok && LOAD_CRYPTO(ERR_get_error);
    ok = ok && LOAD_CRYPTO(ERR_error_string_n);

    if (!ok) {
        set_last_err_str("missing required OpenSSL 3 symbols");
        return false;
    }
    g_ssl.loaded = true;
    return true;
}

typedef struct RilTlsSession {
    bool active;
    uint64_t id;
    SSL_CTX *ctx;
    SSL *ssl;
    BIO *rbio;
    BIO *wbio;
    unsigned char *server_alpn;
    unsigned int server_alpn_len;
} RilTlsSession;

#define RIL_TLS_MAX_SESSIONS 256u
static RilTlsSession g_sessions[RIL_TLS_MAX_SESSIONS];
static uint64_t g_next_session_id = 1u;

static RilTlsSession *find_session_locked(uint64_t handle) {
    if (handle == 0u) {
        return NULL;
    }
    for (size_t i = 0; i < RIL_TLS_MAX_SESSIONS; i++) {
        if (g_sessions[i].active && g_sessions[i].id == handle) {
            return &g_sessions[i];
        }
    }
    return NULL;
}

static RilTlsSession *alloc_session_locked(void) {
    for (size_t i = 0; i < RIL_TLS_MAX_SESSIONS; i++) {
        if (!g_sessions[i].active) {
            memset(&g_sessions[i], 0, sizeof(RilTlsSession));
            g_sessions[i].active = true;
            g_sessions[i].id = g_next_session_id++;
            return &g_sessions[i];
        }
    }
    return NULL;
}

static int server_alpn_cb(
    SSL *ssl,
    const unsigned char **out,
    unsigned char *outlen,
    const unsigned char *in,
    unsigned int inlen,
    void *arg
) {
    (void)ssl;
    RilTlsSession *s = (RilTlsSession *)arg;
    if (s == NULL || s->server_alpn == NULL || s->server_alpn_len == 0u) {
        return RIL_SSL_TLSEXT_ERR_NOACK;
    }
    unsigned char *selected = NULL;
    unsigned char selected_len = 0u;
    int rc = g_ssl.SSL_select_next_proto(
        &selected,
        &selected_len,
        s->server_alpn,
        s->server_alpn_len,
        in,
        inlen
    );
    if (rc == RIL_OPENSSL_NPN_NEGOTIATED && selected != NULL) {
        *out = selected;
        *outlen = selected_len;
        return RIL_SSL_TLSEXT_ERR_OK;
    }
    return RIL_SSL_TLSEXT_ERR_NOACK;
}

static bool load_ca_pem_into_ctx(SSL_CTX *ctx, RilSlice_u8 ca_pem) {
    if (ca_pem.len == 0u || ca_pem.ptr == NULL) {
        return g_ssl.SSL_CTX_set_default_verify_paths(ctx) == 1;
    }
    BIO *bio = g_ssl.BIO_new_mem_buf(ca_pem.ptr, (int)ca_pem.len);
    if (bio == NULL) {
        return false;
    }
    X509_STORE *store = g_ssl.SSL_CTX_get_cert_store(ctx);
    int loaded = 0;
    for (;;) {
        X509 *cert = g_ssl.PEM_read_bio_X509(bio, NULL, NULL, NULL);
        if (cert == NULL) {
            break;
        }
        g_ssl.X509_STORE_add_cert(store, cert);
        g_ssl.X509_free(cert);
        loaded++;
    }
    g_ssl.BIO_free(bio);
    return loaded > 0;
}

uint64_t ril_tls_create_client(
    RilSlice_u8 sni,
    RilSlice_u8 alpn_wire,
    RilSlice_u8 ca_pem,
    uint32_t verify_peer
) {
    bool verify = verify_peer != 0u;
    pthread_mutex_lock(&g_tls_mu);
    if (!ensure_openssl_loaded_locked()) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }
    RilTlsSession *slot = alloc_session_locked();
    if (slot == NULL) {
        set_last_err_str("maximum concurrent TLS sessions exceeded");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    SSL_CTX *ctx = g_ssl.SSL_CTX_new(g_ssl.TLS_client_method());
    if (ctx == NULL) {
        slot->active = false;
        capture_openssl_err("SSL_CTX_new failed");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }
    if (verify) {
        if (!load_ca_pem_into_ctx(ctx, ca_pem)) {
            g_ssl.SSL_CTX_free(ctx);
            slot->active = false;
            capture_openssl_err("failed to load CA certificates");
            pthread_mutex_unlock(&g_tls_mu);
            return 0u;
        }
        g_ssl.SSL_CTX_set_verify(ctx, RIL_SSL_VERIFY_PEER, NULL);
    } else {
        g_ssl.SSL_CTX_set_verify(ctx, RIL_SSL_VERIFY_NONE, NULL);
    }

    SSL *ssl = g_ssl.SSL_new(ctx);
    BIO *rbio = g_ssl.BIO_new(g_ssl.BIO_s_mem());
    BIO *wbio = g_ssl.BIO_new(g_ssl.BIO_s_mem());
    if (ssl == NULL || rbio == NULL || wbio == NULL) {
        if (ssl != NULL) g_ssl.SSL_free(ssl);
        if (rbio != NULL) g_ssl.BIO_free(rbio);
        if (wbio != NULL) g_ssl.BIO_free(wbio);
        g_ssl.SSL_CTX_free(ctx);
        slot->active = false;
        capture_openssl_err("failed to allocate SSL/BIO");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    g_ssl.SSL_set_bio(ssl, rbio, wbio);
    g_ssl.SSL_set_connect_state(ssl);

    if (sni.len > 0u && sni.ptr != NULL) {
        char *host = (char *)malloc(sni.len + 1u);
        if (host != NULL) {
            memcpy(host, sni.ptr, sni.len);
            host[sni.len] = '\0';
            g_ssl.SSL_ctrl(ssl, RIL_SSL_CTRL_SET_TLSEXT_HOSTNAME, RIL_TLSEXT_NAMETYPE_HOST_NAME, host);
            if (verify) {
                g_ssl.SSL_set1_host(ssl, host);
            }
            free(host);
        }
    }
    if (alpn_wire.len > 0u && alpn_wire.ptr != NULL) {
        g_ssl.SSL_set_alpn_protos(ssl, alpn_wire.ptr, (unsigned int)alpn_wire.len);
    }

    slot->ctx = ctx;
    slot->ssl = ssl;
    slot->rbio = rbio;
    slot->wbio = wbio;
    uint64_t id = slot->id;
    pthread_mutex_unlock(&g_tls_mu);
    return id;
}

uint64_t ril_tls_create_server(
    RilSlice_u8 cert_pem,
    RilSlice_u8 key_pem,
    RilSlice_u8 alpn_wire
) {
    pthread_mutex_lock(&g_tls_mu);
    if (!ensure_openssl_loaded_locked()) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }
    RilTlsSession *slot = alloc_session_locked();
    if (slot == NULL) {
        set_last_err_str("maximum concurrent TLS sessions exceeded");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    SSL_CTX *ctx = g_ssl.SSL_CTX_new(g_ssl.TLS_server_method());
    if (ctx == NULL) {
        slot->active = false;
        capture_openssl_err("SSL_CTX_new server failed");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    BIO *cbio = g_ssl.BIO_new_mem_buf(cert_pem.ptr, (int)cert_pem.len);
    X509 *cert = cbio != NULL ? g_ssl.PEM_read_bio_X509(cbio, NULL, NULL, NULL) : NULL;
    if (cbio != NULL) g_ssl.BIO_free(cbio);

    BIO *kbio = g_ssl.BIO_new_mem_buf(key_pem.ptr, (int)key_pem.len);
    EVP_PKEY *pkey = kbio != NULL ? g_ssl.PEM_read_bio_PrivateKey(kbio, NULL, NULL, NULL) : NULL;
    if (kbio != NULL) g_ssl.BIO_free(kbio);

    bool creds_ok = cert != NULL && pkey != NULL
        && g_ssl.SSL_CTX_use_certificate(ctx, cert) == 1
        && g_ssl.SSL_CTX_use_PrivateKey(ctx, pkey) == 1;
    if (cert != NULL) g_ssl.X509_free(cert);
    if (pkey != NULL) g_ssl.EVP_PKEY_free(pkey);

    if (!creds_ok) {
        g_ssl.SSL_CTX_free(ctx);
        slot->active = false;
        capture_openssl_err("invalid server certificate or private key PEM");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    if (alpn_wire.len > 0u && alpn_wire.ptr != NULL) {
        slot->server_alpn = (unsigned char *)malloc(alpn_wire.len);
        if (slot->server_alpn != NULL) {
            memcpy(slot->server_alpn, alpn_wire.ptr, alpn_wire.len);
            slot->server_alpn_len = (unsigned int)alpn_wire.len;
            g_ssl.SSL_CTX_set_alpn_select_cb(ctx, server_alpn_cb, slot);
        }
    }

    SSL *ssl = g_ssl.SSL_new(ctx);
    BIO *rbio = g_ssl.BIO_new(g_ssl.BIO_s_mem());
    BIO *wbio = g_ssl.BIO_new(g_ssl.BIO_s_mem());
    if (ssl == NULL || rbio == NULL || wbio == NULL) {
        if (ssl != NULL) g_ssl.SSL_free(ssl);
        if (rbio != NULL) g_ssl.BIO_free(rbio);
        if (wbio != NULL) g_ssl.BIO_free(wbio);
        free(slot->server_alpn);
        g_ssl.SSL_CTX_free(ctx);
        slot->active = false;
        capture_openssl_err("failed to allocate server SSL/BIO");
        pthread_mutex_unlock(&g_tls_mu);
        return 0u;
    }

    g_ssl.SSL_set_bio(ssl, rbio, wbio);
    g_ssl.SSL_set_accept_state(ssl);

    slot->ctx = ctx;
    slot->ssl = ssl;
    slot->rbio = rbio;
    slot->wbio = wbio;
    uint64_t id = slot->id;
    pthread_mutex_unlock(&g_tls_mu);
    return id;
}

int32_t ril_tls_feed_ciphertext(uint64_t handle, RilSlice_u8 data) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    int32_t written = 0;
    if (data.len > 0u && data.ptr != NULL) {
        int rc = g_ssl.BIO_write(s->rbio, data.ptr, (int)data.len);
        if (rc < 0) {
            capture_openssl_err("BIO_write failed");
            pthread_mutex_unlock(&g_tls_mu);
            return -2;
        }
        written = (int32_t)rc;
    }
    pthread_mutex_unlock(&g_tls_mu);
    return written;
}

int32_t ril_tls_handshake_step(uint64_t handle) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    if (g_ssl.SSL_is_init_finished(s->ssl) != 0) {
        pthread_mutex_unlock(&g_tls_mu);
        return 1;
    }
    int rc = g_ssl.SSL_do_handshake(s->ssl);
    if (rc == 1) {
        pthread_mutex_unlock(&g_tls_mu);
        return 1;
    }
    int err = g_ssl.SSL_get_error(s->ssl, rc);
    if (err == RIL_SSL_ERROR_WANT_READ || err == RIL_SSL_ERROR_WANT_WRITE) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    capture_openssl_err("TLS handshake failed");
    pthread_mutex_unlock(&g_tls_mu);
    return -3;
}

int32_t ril_tls_read_plaintext(uint64_t handle, RilMutSlice_u8 out_buf) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    if (out_buf.len == 0u || out_buf.ptr == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    int rc = g_ssl.SSL_read(s->ssl, out_buf.ptr, (int)out_buf.len);
    if (rc > 0) {
        pthread_mutex_unlock(&g_tls_mu);
        return (int32_t)rc;
    }
    int err = g_ssl.SSL_get_error(s->ssl, rc);
    if (err == RIL_SSL_ERROR_WANT_READ || err == RIL_SSL_ERROR_WANT_WRITE) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    if (err == RIL_SSL_ERROR_ZERO_RETURN) {
        pthread_mutex_unlock(&g_tls_mu);
        return -2;
    }
    capture_openssl_err("TLS read failed");
    pthread_mutex_unlock(&g_tls_mu);
    return -3;
}

int32_t ril_tls_write_plaintext(uint64_t handle, RilSlice_u8 data) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    if (data.len == 0u || data.ptr == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    int rc = g_ssl.SSL_write(s->ssl, data.ptr, (int)data.len);
    if (rc > 0) {
        pthread_mutex_unlock(&g_tls_mu);
        return (int32_t)rc;
    }
    int err = g_ssl.SSL_get_error(s->ssl, rc);
    if (err == RIL_SSL_ERROR_WANT_READ || err == RIL_SSL_ERROR_WANT_WRITE) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    capture_openssl_err("TLS write failed");
    pthread_mutex_unlock(&g_tls_mu);
    return -3;
}

int32_t ril_tls_drain_ciphertext(uint64_t handle, RilMutSlice_u8 out_buf) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        set_last_err_str("invalid TLS session");
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    size_t pending = g_ssl.BIO_ctrl_pending(s->wbio);
    if (pending == 0u || out_buf.len == 0u || out_buf.ptr == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return 0;
    }
    size_t want = pending < out_buf.len ? pending : out_buf.len;
    int rc = g_ssl.BIO_read(s->wbio, out_buf.ptr, (int)want);
    if (rc <= 0) {
        capture_openssl_err("TLS ciphertext drain failed");
        pthread_mutex_unlock(&g_tls_mu);
        return -3;
    }
    pthread_mutex_unlock(&g_tls_mu);
    return (int32_t)rc;
}

int32_t ril_tls_shutdown_notify(uint64_t handle) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        set_last_err_str("invalid TLS session");
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    int rc = g_ssl.SSL_shutdown(s->ssl);
    if (rc < 0) {
        int err = g_ssl.SSL_get_error(s->ssl, rc);
        if (err != RIL_SSL_ERROR_WANT_READ && err != RIL_SSL_ERROR_WANT_WRITE) {
            capture_openssl_err("TLS shutdown failed");
            pthread_mutex_unlock(&g_tls_mu);
            return -3;
        }
    }
    pthread_mutex_unlock(&g_tls_mu);
    return 0;
}

int32_t ril_tls_get_alpn(uint64_t handle, RilMutSlice_u8 out_buf) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s == NULL) {
        pthread_mutex_unlock(&g_tls_mu);
        return -1;
    }
    const unsigned char *proto = NULL;
    unsigned int proto_len = 0u;
    g_ssl.SSL_get0_alpn_selected(s->ssl, &proto, &proto_len);
    int32_t written = 0;
    if (proto != NULL && proto_len > 0u && out_buf.ptr != NULL) {
        size_t copy = (size_t)proto_len < out_buf.len ? (size_t)proto_len : out_buf.len;
        memcpy(out_buf.ptr, proto, copy);
        written = (int32_t)copy;
    }
    pthread_mutex_unlock(&g_tls_mu);
    return written;
}

int32_t ril_tls_last_error(RilMutSlice_u8 out_buf) {
    size_t n = strlen(g_last_err);
    if (n == 0u || out_buf.ptr == NULL || out_buf.len == 0u) {
        return 0;
    }
    size_t copy = n < out_buf.len ? n : out_buf.len;
    memcpy(out_buf.ptr, g_last_err, copy);
    return (int32_t)copy;
}

int32_t ril_tls_is_handshake_complete(uint64_t handle) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    int32_t done = (s != NULL && g_ssl.SSL_is_init_finished(s->ssl) != 0) ? 1 : 0;
    pthread_mutex_unlock(&g_tls_mu);
    return done;
}

int32_t ril_tls_destroy(uint64_t handle) {
    pthread_mutex_lock(&g_tls_mu);
    RilTlsSession *s = find_session_locked(handle);
    if (s != NULL) {
        if (s->ssl != NULL) g_ssl.SSL_free(s->ssl);
        if (s->ctx != NULL) g_ssl.SSL_CTX_free(s->ctx);
        free(s->server_alpn);
        memset(s, 0, sizeof(RilTlsSession));
    }
    pthread_mutex_unlock(&g_tls_mu);
    return 0;
}
