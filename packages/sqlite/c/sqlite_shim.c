/* Dynamic SQLite 3 bridge for Ril's official `sqlite` package.
 * Loads libsqlite3 via dlopen (zero -dev headers, zero multi-MB vendoring).
 * Opens connections with SQLITE_OPEN_FULLMUTEX for safe Task::blocking offloading. */

#include "sqlite.decl.h"

#include <dlfcn.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#define RIL_SQLITE_OK 0
#define RIL_SQLITE_NOMEM 7
#define RIL_SQLITE_OPEN_FULLMUTEX 0x00010000
#define RIL_SQLITE_TRANSIENT ((void (*)(void *))(-1))

typedef struct sqlite3 sqlite3;
typedef struct sqlite3_stmt sqlite3_stmt;

typedef struct RilSqliteApi {
    bool initialized;
    bool loaded;
    int (*sqlite3_open_v2)(const char *, sqlite3 **, int, const char *);
    int (*sqlite3_close_v2)(sqlite3 *);
    int (*sqlite3_busy_timeout)(sqlite3 *, int);
    int (*sqlite3_exec)(sqlite3 *, const char *, int (*)(void *, int, char **, char **), void *, char **);
    int (*sqlite3_prepare_v2)(sqlite3 *, const char *, int, sqlite3_stmt **, const char **);
    int (*sqlite3_finalize)(sqlite3_stmt *);
    int (*sqlite3_reset)(sqlite3_stmt *);
    int (*sqlite3_clear_bindings)(sqlite3_stmt *);
    int (*sqlite3_bind_null)(sqlite3_stmt *, int);
    int (*sqlite3_bind_int64)(sqlite3_stmt *, int, int64_t);
    int (*sqlite3_bind_double)(sqlite3_stmt *, int, double);
    int (*sqlite3_bind_text)(sqlite3_stmt *, int, const char *, int, void (*)(void *));
    int (*sqlite3_bind_blob)(sqlite3_stmt *, int, const void *, int, void (*)(void *));
    int (*sqlite3_step)(sqlite3_stmt *);
    int (*sqlite3_column_count)(sqlite3_stmt *);
    const char *(*sqlite3_column_name)(sqlite3_stmt *, int);
    int (*sqlite3_column_type)(sqlite3_stmt *, int);
    int64_t (*sqlite3_column_int64)(sqlite3_stmt *, int);
    double (*sqlite3_column_double)(sqlite3_stmt *, int);
    const unsigned char *(*sqlite3_column_text)(sqlite3_stmt *, int);
    const void *(*sqlite3_column_blob)(sqlite3_stmt *, int);
    int (*sqlite3_column_bytes)(sqlite3_stmt *, int);
    int (*sqlite3_changes)(sqlite3 *);
    int64_t (*sqlite3_last_insert_rowid)(sqlite3 *);
    const char *(*sqlite3_errmsg)(sqlite3 *);
    void (*sqlite3_free)(void *);
} RilSqliteApi;

typedef struct RilDbSlot {
    uint64_t id;
    sqlite3 *db;
} RilDbSlot;

typedef struct RilStmtSlot {
    uint64_t id;
    sqlite3 *db;
    sqlite3_stmt *stmt;
} RilStmtSlot;

static pthread_mutex_t g_sql_mu = PTHREAD_MUTEX_INITIALIZER;
static RilSqliteApi g_api;
static RilDbSlot *g_dbs = NULL;
static size_t g_db_count = 0u;
static size_t g_db_cap = 0u;
static RilStmtSlot *g_stmts = NULL;
static size_t g_stmt_count = 0u;
static size_t g_stmt_cap = 0u;
static uint64_t g_next_id = 1u;

static _Thread_local char g_sql_err[512];

static void sql_set_err(const char *msg) {
    if (msg == NULL) {
        g_sql_err[0] = '\0';
        return;
    }
    size_t n = strlen(msg);
    if (n >= sizeof(g_sql_err)) {
        n = sizeof(g_sql_err) - 1u;
    }
    memcpy(g_sql_err, msg, n);
    g_sql_err[n] = '\0';
}

static bool sql_load_sym(void *lib, const char *name, void *dst, size_t sz) {
    void *p = dlsym(lib, name);
    if (p == NULL) {
        return false;
    }
    memcpy(dst, &p, sz);
    return true;
}

#define LOAD_SQL(fn) sql_load_sym(lib, #fn, &g_api.fn, sizeof(g_api.fn))

static bool ensure_sqlite_loaded_locked(void) {
    if (g_api.initialized) {
        return g_api.loaded;
    }
    g_api.initialized = true;
    g_api.loaded = false;

    const char *names[] = {
        "libsqlite3.so.0",
        "libsqlite3.so",
        "libsqlite3.dylib",
        "/usr/lib/libsqlite3.dylib",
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
        sql_set_err("could not dlopen libsqlite3.so.0");
        return false;
    }
    bool ok = LOAD_SQL(sqlite3_open_v2)
        && LOAD_SQL(sqlite3_close_v2)
        && LOAD_SQL(sqlite3_busy_timeout)
        && LOAD_SQL(sqlite3_exec)
        && LOAD_SQL(sqlite3_prepare_v2)
        && LOAD_SQL(sqlite3_finalize)
        && LOAD_SQL(sqlite3_reset)
        && LOAD_SQL(sqlite3_clear_bindings)
        && LOAD_SQL(sqlite3_bind_null)
        && LOAD_SQL(sqlite3_bind_int64)
        && LOAD_SQL(sqlite3_bind_double)
        && LOAD_SQL(sqlite3_bind_text)
        && LOAD_SQL(sqlite3_bind_blob)
        && LOAD_SQL(sqlite3_step)
        && LOAD_SQL(sqlite3_column_count)
        && LOAD_SQL(sqlite3_column_name)
        && LOAD_SQL(sqlite3_column_type)
        && LOAD_SQL(sqlite3_column_int64)
        && LOAD_SQL(sqlite3_column_double)
        && LOAD_SQL(sqlite3_column_text)
        && LOAD_SQL(sqlite3_column_blob)
        && LOAD_SQL(sqlite3_column_bytes)
        && LOAD_SQL(sqlite3_changes)
        && LOAD_SQL(sqlite3_last_insert_rowid)
        && LOAD_SQL(sqlite3_errmsg)
        && LOAD_SQL(sqlite3_free);
    if (!ok) {
        sql_set_err("missing required symbol in libsqlite3");
        return false;
    }
    g_api.loaded = true;
    return true;
}

static char *slice_to_cstr(RilSlice_u8 s) {
    char *out = (char *)malloc((size_t)s.len + 1u);
    if (out == NULL) {
        return NULL;
    }
    if (s.len > 0u && s.ptr != NULL) {
        memcpy(out, s.ptr, (size_t)s.len);
    }
    out[s.len] = '\0';
    return out;
}

static sqlite3 *find_db_locked(uint64_t id) {
    for (size_t i = 0u; i < g_db_count; i++) {
        if (g_dbs[i].id == id) {
            return g_dbs[i].db;
        }
    }
    return NULL;
}

static RilStmtSlot *find_stmt_locked(uint64_t id) {
    for (size_t i = 0u; i < g_stmt_count; i++) {
        if (g_stmts[i].id == id) {
            return &g_stmts[i];
        }
    }
    return NULL;
}

uint64_t ril_sqlite_open(RilSlice_u8 path, uint32_t flags, int32_t busy_timeout_ms) {
    pthread_mutex_lock(&g_sql_mu);
    if (!ensure_sqlite_loaded_locked()) {
        pthread_mutex_unlock(&g_sql_mu);
        return 0u;
    }
    char *cpath = slice_to_cstr(path);
    if (cpath == NULL) {
        sql_set_err("out of memory");
        pthread_mutex_unlock(&g_sql_mu);
        return 0u;
    }
    sqlite3 *db = NULL;
    int rc = g_api.sqlite3_open_v2(cpath, &db, (int)(flags | RIL_SQLITE_OPEN_FULLMUTEX), NULL);
    free(cpath);
    if (rc != RIL_SQLITE_OK || db == NULL) {
        if (db != NULL) {
            sql_set_err(g_api.sqlite3_errmsg(db));
            g_api.sqlite3_close_v2(db);
        } else {
            sql_set_err("sqlite3_open_v2 failed");
        }
        pthread_mutex_unlock(&g_sql_mu);
        return 0u;
    }
    if (busy_timeout_ms > 0) {
        g_api.sqlite3_busy_timeout(db, (int)busy_timeout_ms);
    }
    if (g_db_count == g_db_cap) {
        size_t next_cap = g_db_cap == 0u ? 16u : g_db_cap * 2u;
        RilDbSlot *next = (RilDbSlot *)realloc(g_dbs, next_cap * sizeof(RilDbSlot));
        if (next == NULL) {
            g_api.sqlite3_close_v2(db);
            sql_set_err("out of memory");
            pthread_mutex_unlock(&g_sql_mu);
            return 0u;
        }
        g_dbs = next;
        g_db_cap = next_cap;
    }
    uint64_t id = g_next_id++;
    g_dbs[g_db_count].id = id;
    g_dbs[g_db_count].db = db;
    g_db_count++;
    pthread_mutex_unlock(&g_sql_mu);
    return id;
}

int32_t ril_sqlite_close(uint64_t db_handle) {
    pthread_mutex_lock(&g_sql_mu);
    for (size_t i = 0u; i < g_db_count; i++) {
        if (g_dbs[i].id == db_handle) {
            sqlite3 *db = g_dbs[i].db;
            g_dbs[i] = g_dbs[g_db_count - 1u];
            g_db_count--;
            pthread_mutex_unlock(&g_sql_mu);
            return (int32_t)g_api.sqlite3_close_v2(db);
        }
    }
    pthread_mutex_unlock(&g_sql_mu);
    return -1;
}

int32_t ril_sqlite_exec(uint64_t db_handle, RilSlice_u8 sql) {
    pthread_mutex_lock(&g_sql_mu);
    sqlite3 *db = find_db_locked(db_handle);
    pthread_mutex_unlock(&g_sql_mu);
    if (db == NULL) {
        sql_set_err("invalid sqlite db handle");
        return -1;
    }
    char *csql = slice_to_cstr(sql);
    if (csql == NULL) {
        sql_set_err("out of memory");
        return -2;
    }
    char *errmsg = NULL;
    int rc = g_api.sqlite3_exec(db, csql, NULL, NULL, &errmsg);
    free(csql);
    if (rc != RIL_SQLITE_OK) {
        if (errmsg != NULL) {
            sql_set_err(errmsg);
            g_api.sqlite3_free(errmsg);
        } else {
            sql_set_err(g_api.sqlite3_errmsg(db));
        }
    }
    return (int32_t)rc;
}

int64_t ril_sqlite_changes(uint64_t db_handle) {
    pthread_mutex_lock(&g_sql_mu);
    sqlite3 *db = find_db_locked(db_handle);
    pthread_mutex_unlock(&g_sql_mu);
    if (db == NULL) {
        return 0;
    }
    return (int64_t)g_api.sqlite3_changes(db);
}

int64_t ril_sqlite_last_insert_rowid(uint64_t db_handle) {
    pthread_mutex_lock(&g_sql_mu);
    sqlite3 *db = find_db_locked(db_handle);
    pthread_mutex_unlock(&g_sql_mu);
    if (db == NULL) {
        return 0;
    }
    return g_api.sqlite3_last_insert_rowid(db);
}

uint64_t ril_sqlite_prepare(uint64_t db_handle, RilSlice_u8 sql) {
    pthread_mutex_lock(&g_sql_mu);
    sqlite3 *db = find_db_locked(db_handle);
    if (db == NULL) {
        sql_set_err("invalid sqlite db handle");
        pthread_mutex_unlock(&g_sql_mu);
        return 0u;
    }
    pthread_mutex_unlock(&g_sql_mu);

    sqlite3_stmt *stmt = NULL;
    int rc = g_api.sqlite3_prepare_v2(
        db,
        (const char *)sql.ptr,
        (int)sql.len,
        &stmt,
        NULL
    );
    if (rc != RIL_SQLITE_OK || stmt == NULL) {
        sql_set_err(g_api.sqlite3_errmsg(db));
        return 0u;
    }

    pthread_mutex_lock(&g_sql_mu);
    if (g_stmt_count == g_stmt_cap) {
        size_t next_cap = g_stmt_cap == 0u ? 32u : g_stmt_cap * 2u;
        RilStmtSlot *next = (RilStmtSlot *)realloc(g_stmts, next_cap * sizeof(RilStmtSlot));
        if (next == NULL) {
            pthread_mutex_unlock(&g_sql_mu);
            g_api.sqlite3_finalize(stmt);
            sql_set_err("out of memory");
            return 0u;
        }
        g_stmts = next;
        g_stmt_cap = next_cap;
    }
    uint64_t id = g_next_id++;
    g_stmts[g_stmt_count].id = id;
    g_stmts[g_stmt_count].db = db;
    g_stmts[g_stmt_count].stmt = stmt;
    g_stmt_count++;
    pthread_mutex_unlock(&g_sql_mu);
    return id;
}

int32_t ril_sqlite_finalize(uint64_t stmt_handle) {
    pthread_mutex_lock(&g_sql_mu);
    for (size_t i = 0u; i < g_stmt_count; i++) {
        if (g_stmts[i].id == stmt_handle) {
            sqlite3_stmt *st = g_stmts[i].stmt;
            g_stmts[i] = g_stmts[g_stmt_count - 1u];
            g_stmt_count--;
            pthread_mutex_unlock(&g_sql_mu);
            return (int32_t)g_api.sqlite3_finalize(st);
        }
    }
    pthread_mutex_unlock(&g_sql_mu);
    return -1;
}

static bool lookup_stmt(uint64_t stmt_handle, sqlite3 **out_db, sqlite3_stmt **out_st) {
    pthread_mutex_lock(&g_sql_mu);
    RilStmtSlot *slot = find_stmt_locked(stmt_handle);
    if (slot == NULL) {
        pthread_mutex_unlock(&g_sql_mu);
        sql_set_err("invalid sqlite stmt handle");
        return false;
    }
    *out_db = slot->db;
    *out_st = slot->stmt;
    pthread_mutex_unlock(&g_sql_mu);
    return true;
}

int32_t ril_sqlite_reset(uint64_t stmt_handle) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    int rc = g_api.sqlite3_reset(st);
    g_api.sqlite3_clear_bindings(st);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_bind_null(uint64_t stmt_handle, int32_t idx) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    int rc = g_api.sqlite3_bind_null(st, (int)idx);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_bind_int64(uint64_t stmt_handle, int32_t idx, int64_t val) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    int rc = g_api.sqlite3_bind_int64(st, (int)idx, val);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_bind_double(uint64_t stmt_handle, int32_t idx, double val) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    int rc = g_api.sqlite3_bind_double(st, (int)idx, val);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_bind_text(uint64_t stmt_handle, int32_t idx, RilSlice_u8 data) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    const char *ptr = data.ptr != NULL ? (const char *)data.ptr : "";
    int rc = g_api.sqlite3_bind_text(st, (int)idx, ptr, (int)data.len, RIL_SQLITE_TRANSIENT);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_bind_blob(uint64_t stmt_handle, int32_t idx, RilSlice_u8 data) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    const void *ptr = data.ptr != NULL ? (const void *)data.ptr : (const void *)"";
    int rc = g_api.sqlite3_bind_blob(st, (int)idx, ptr, (int)data.len, RIL_SQLITE_TRANSIENT);
    if (rc != RIL_SQLITE_OK) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_step(uint64_t stmt_handle) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    int rc = g_api.sqlite3_step(st);
    if (rc != 100 && rc != 101) {
        sql_set_err(g_api.sqlite3_errmsg(db));
    }
    return (int32_t)rc;
}

int32_t ril_sqlite_column_count(uint64_t stmt_handle) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    return (int32_t)g_api.sqlite3_column_count(st);
}

int32_t ril_sqlite_column_type(uint64_t stmt_handle, int32_t col) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    return (int32_t)g_api.sqlite3_column_type(st, (int)col);
}

/* Report the full length. Leave a short buffer untouched for a resize and retry. */
static int32_t copy_column(RilMutSlice_u8 out, const void *src, size_t n) {
    if (n > INT32_MAX) {
        sql_set_err("column exceeds the ABI size limit");
        return -1;
    }
    if (n > 0u && src == NULL) {
        return -RIL_SQLITE_NOMEM;
    }
    if (n > 0u && n <= out.len) {
        if (out.ptr == NULL) {
            sql_set_err("missing column buffer");
            return -1;
        }
        memcpy(out.ptr, src, n);
    }
    return (int32_t)n;
}

int32_t ril_sqlite_column_name(uint64_t stmt_handle, int32_t col, RilMutSlice_u8 out) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    const char *name = g_api.sqlite3_column_name(st, (int)col);
    if (name == NULL) {
        return -RIL_SQLITE_NOMEM;
    }
    return copy_column(out, name, strlen(name));
}

int64_t ril_sqlite_column_int64(uint64_t stmt_handle, int32_t col) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return 0;
    }
    return g_api.sqlite3_column_int64(st, (int)col);
}

double ril_sqlite_column_double(uint64_t stmt_handle, int32_t col) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return 0.0;
    }
    return g_api.sqlite3_column_double(st, (int)col);
}

int32_t ril_sqlite_column_copy_bytes(uint64_t stmt_handle, int32_t col, bool text, RilMutSlice_u8 out) {
    sqlite3 *db = NULL;
    sqlite3_stmt *st = NULL;
    if (!lookup_stmt(stmt_handle, &db, &st)) {
        return -1;
    }
    /* Request UTF-8 before measuring text, even on a UTF-16 database.
     * SQLite may return NULL for a zero-length blob. */
    const void *src = text ? g_api.sqlite3_column_text(st, (int)col)
                           : g_api.sqlite3_column_blob(st, (int)col);
    if (text && src == NULL) {
        return -RIL_SQLITE_NOMEM;
    }
    int n = g_api.sqlite3_column_bytes(st, (int)col);
    return copy_column(out, src, (size_t)n);
}

int32_t ril_sqlite_last_error(RilMutSlice_u8 out) {
    if (out.ptr == NULL || out.len == 0u) {
        return 0;
    }
    size_t n = strlen(g_sql_err);
    if (n > (size_t)out.len) {
        n = (size_t)out.len;
    }
    if (n > 0u) {
        memcpy(out.ptr, g_sql_err, n);
    }
    return (int32_t)n;
}
