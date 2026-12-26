use std::fmt::Write as _;

use lang_mir::Program;
use lang_source::diag::Diagnostic;

use super::{emit_decl_headers, wrappers::emit_all_wrappers};

#[derive(Clone, Copy)]
pub(super) enum WrapperTarget {
    CTarget,
    NativeThunk { use_core_rt: bool },
}

pub(super) fn find_tag_id(program: &Program, name: &str) -> u32 {
    program
        .tag_names
        .iter()
        .position(|t| t == name)
        .and_then(|i| u32::try_from(i).ok())
        .unwrap_or(0)
}

pub(super) fn find_handle_shape_id(program: &Program) -> u32 {
    program
        .record_shapes
        .iter()
        .position(|fields| {
            fields.len() == 2
                && fields.first().is_some_and(|(n, _)| n == "gen")
                && fields.get(1).is_some_and(|(n, _)| n == "slot")
        })
        .and_then(|i| u32::try_from(i).ok())
        .unwrap_or(0)
}

/// Emits `#include "<stem>.decl.h"` lines, handle-table glue, and `ril_ffi_call_<fid>` wrappers
/// into a `--target c` translation unit.
pub(crate) fn emit_c_target_wrappers(
    program: &Program,
    decl_headers: &[(String, String)],
    out: &mut String,
) -> Result<(), Diagnostic> {
    if decl_headers.is_empty() {
        return Ok(());
    }
    for (fname, _) in decl_headers {
        let _ = writeln!(out, "#include \"{fname}\"");
    }
    out.push('\n');
    out.push_str("#if !defined(__STDC_NO_THREADS__) && !defined(RIL_FREESTANDING)\n");
    out.push_str("static _Thread_local RilCoreRuntime *ril_active_ffi_rt = NULL;\n");
    out.push_str("#else\n");
    out.push_str("static RilCoreRuntime *ril_active_ffi_rt = NULL;\n");
    out.push_str("#endif\n\n");
    out.push_str("RilFfiHandle ril_ffi_handle_alloc(void *ptr, uint32_t type_tag) {\n");
    out.push_str("    RilFfiHandle inv = {0u, 0u};\n");
    out.push_str("    if (ril_active_ffi_rt == NULL) return inv;\n");
    out.push_str("    return ril_handle_alloc(ril_active_ffi_rt, ptr, type_tag);\n");
    out.push_str("}\n\n");
    out.push_str("void *ril_ffi_handle_get(RilFfiHandle h, uint32_t expected_tag) {\n");
    out.push_str("    if (ril_active_ffi_rt == NULL) return NULL;\n");
    out.push_str("    return ril_handle_get(ril_active_ffi_rt, h, expected_tag);\n");
    out.push_str("}\n\n");
    out.push_str("void *ril_ffi_handle_take(RilFfiHandle h, uint32_t expected_tag) {\n");
    out.push_str("    if (ril_active_ffi_rt == NULL) return NULL;\n");
    out.push_str("    return ril_handle_take(ril_active_ffi_rt, h, expected_tag);\n");
    out.push_str("}\n\n");

    emit_all_wrappers(program, WrapperTarget::CTarget, out)
}

/// Generates `*.decl.h` headers and standalone `__ril_decl_thunk.c` source for Cranelift
/// `--target native` linking against `liblrt_core.a` (`use_core_rt = true`) or `liblrt.a`.
pub fn emit_native_decl_c_artifacts(
    program: &Program,
    use_core_rt: bool,
) -> Result<(Vec<(String, String)>, String), Diagnostic> {
    let decl_headers = emit_decl_headers(program)?;
    let mut c = String::new();
    let _ = writeln!(
        c,
        "/* Auto-generated native decl c FFI thunk translation unit. */"
    );
    let _ = writeln!(c, "#include <math.h>");
    let _ = writeln!(c, "#include <stdbool.h>");
    let _ = writeln!(c, "#include <stddef.h>");
    let _ = writeln!(c, "#include <stdint.h>");
    let _ = writeln!(c, "#include <stdio.h>");
    let _ = writeln!(c, "#include <stdlib.h>");
    let _ = writeln!(c, "#include <string.h>\n");

    for (fname, _) in &decl_headers {
        let _ = writeln!(c, "#include \"{fname}\"");
    }
    c.push('\n');

    // Minimal ABI constants and extern declarations matching `lang-abi` / `lang-rt-core` / `lang-rt`.
    c.push_str(
        r#"#define RIL_TAG_UNIT UINT64_C(0)
#define RIL_TAG_FALSE UINT64_C(2)
#define RIL_TAG_TRUE UINT64_C(6)
#define RIL_TAG_F32 UINT64_C(10)
#define RIL_SMALL_INT_TAG UINT64_C(1)
#define RIL_UNIT_TAG_BITS UINT64_C(4)
#define RIL_KIND_FLOAT_ARRAY 6u
#define RIL_KIND_PACKED_ARRAY 12u
#define RIL_PACKED_U64 1u
#define RIL_PACKED_I64 2u
#define RIL_PACKED_U8 3u
#define RIL_PACKED_I8 4u
#define RIL_PACKED_U16 5u
#define RIL_PACKED_I16 6u
#define RIL_PACKED_U32 7u
#define RIL_PACKED_I32 8u
#define RIL_PACKED_F32 9u

static inline uint64_t ril_tag_f32(float f) {
    uint32_t u = 0;
    memcpy(&u, &f, sizeof(u));
    return (((uint64_t)u) << 32) | RIL_TAG_F32;
}

static inline float ril_untag_f32(uint64_t v) {
    uint32_t u = (uint32_t)(v >> 32);
    float f = 0.0f;
    memcpy(&f, &u, sizeof(f));
    return f;
}

typedef struct RilThunkSysBufHeader {
    uint8_t *ptr;
    size_t len;
    uint32_t elem_size;
    uint16_t elem_kind;
    uint16_t flags;
} RilThunkSysBufHeader;

typedef struct RilThunkHeader {
    uint8_t *next;
    uint8_t kind;
    uint8_t flags;
    uint16_t age;
    uint32_t aux;
} RilThunkHeader;

typedef struct RilThunkRawVec {
    RilThunkHeader header;
    uint64_t *ptr;
    size_t len;
    size_t cap;
} RilThunkRawVec;

typedef struct RilThunkF64Vec {
    RilThunkHeader header;
    double *ptr;
    size_t len;
    size_t cap;
} RilThunkF64Vec;

typedef struct RilThunkSeqHeader {
    RilThunkHeader header;
    size_t len;
} RilThunkSeqHeader;

static inline uint64_t ril_tag_int(int64_t n) {
    return ((uint64_t)n << 1) | RIL_SMALL_INT_TAG;
}

static inline int64_t ril_untag_int(uint64_t v) {
    return (int64_t)v >> 1;
}

static inline void *ril_decode_ptr(uint64_t handle) {
    if ((handle & RIL_SMALL_INT_TAG) == 0) return NULL;
    int64_t shifted = ril_untag_int(handle);
    if (shifted <= 0) return NULL;
    return (void *)(((uintptr_t)(uint64_t)shifted) << 3);
}

static inline uint64_t ril_encode_ptr(const void *ptr) {
    return ril_tag_int((int64_t)(((uintptr_t)ptr) >> 3));
}

static inline uint64_t ril_f64_to_u64(double d) {
    uint64_t bits = 0;
    memcpy(&bits, &d, sizeof(bits));
    return bits;
}

static inline double ril_u64_to_f64(uint64_t bits) {
    double d = 0.0;
    memcpy(&d, &bits, sizeof(d));
    return d;
}

static inline double ril_unbox_f64(uint64_t val) {
    double d = 0.0;
    if (val != 0 && (val & 7u) == 0) {
        memcpy(&d, (const uint8_t *)(uintptr_t)val + 16u, sizeof(double));
    }
    return d;
}

extern uint64_t lrt_handle_alloc(void *rt, void *ptr, uint32_t type_tag);
extern void *lrt_handle_get(const void *rt, uint64_t packed, uint32_t expected_tag);
extern void *lrt_handle_take(void *rt, uint64_t packed, uint32_t expected_tag);
extern uint64_t lrt_arena_tag_new(void *rt, uint64_t tag_id, uint64_t len);
extern uint64_t lrt_arena_record_new(void *rt, uint64_t shape_id, uint64_t len);
extern uint64_t lrt_arena_box_f64(void *rt, double val);
extern uint64_t lrt_store(void *rt, uint64_t obj, uint64_t idx, uint64_t val);
extern uint64_t lrt_record_get(void *rt, uint64_t obj, uint64_t idx);
extern uint64_t lrt_record_set(void *rt, uint64_t obj, uint64_t idx, uint64_t val);

RilFfiHandle ril_ffi_handle_alloc(void *ptr, uint32_t type_tag) {
    uint64_t packed = lrt_handle_alloc(NULL, ptr, type_tag);
    RilFfiHandle h;
    h.slot = (uint32_t)(packed & UINT64_C(0xFFFFFFFF));
    h.gen = (uint32_t)(packed >> 32);
    return h;
}

void *ril_ffi_handle_get(RilFfiHandle h, uint32_t expected_tag) {
    uint64_t packed = (((uint64_t)h.gen) << 32) | (uint64_t)h.slot;
    return lrt_handle_get(NULL, packed, expected_tag);
}

void *ril_ffi_handle_take(RilFfiHandle h, uint32_t expected_tag) {
    uint64_t packed = (((uint64_t)h.gen) << 32) | (uint64_t)h.slot;
    return lrt_handle_take(NULL, packed, expected_tag);
}
"#,
    );

    if !use_core_rt {
        c.push_str(
            r#"
extern uint64_t lrt_tag1(void *rt, uint64_t tag_id, uint64_t payload);
extern uint64_t lrt_record_new(void *rt, uint64_t shape_id, uint64_t len);
extern uint64_t lrt_f64_literal(void *rt, uint64_t bits);
extern uint64_t lrt_array(void *rt);
extern uint64_t lrt_f64_array(void *rt);
extern uint64_t lrt_append(void *rt, uint64_t arr, uint64_t val);
extern uint64_t lrt_f64_array_push(void *rt, uint64_t arr, double val);
extern uint64_t lrt_closure_address(void *rt, uint64_t clo, uint64_t arity);
extern uint64_t lrt_closure_environment(void *rt, uint64_t clo);
extern const uint8_t *lrt_ffi_str_ptr(void *rt, uint64_t val, size_t *out_len);
extern uint64_t lrt_ffi_str_new(void *rt, const uint8_t *ptr, size_t len);
extern const uint8_t *lrt_ffi_bytes_ptr(void *rt, uint64_t val, size_t *out_len);
extern uint64_t lrt_ffi_bytes_new(void *rt, const uint8_t *ptr, size_t len);
extern uint32_t lrt_ffi_tag_id(void *rt, uint64_t val);
extern uint64_t lrt_ffi_tag_payload(void *rt, uint64_t val, size_t idx);
extern uint64_t lrt_ffi_tag_make(void *rt, uint32_t tag_id, const uint64_t *payloads, size_t count);

static inline uintptr_t ril_thunk_active_arena(void *rt) {
    uintptr_t arena = 0;
    memcpy(&arena, (const uint8_t *)rt + 24u, sizeof(arena));
    return arena;
}
"#,
        );
    }

    c.push('\n');
    emit_all_wrappers(program, WrapperTarget::NativeThunk { use_core_rt }, &mut c)?;
    Ok((decl_headers, c))
}

pub(super) fn emit_alloc_helpers(target: WrapperTarget, out: &mut String) {
    match target {
        WrapperTarget::CTarget => {
            out.push_str(
                r#"static inline uint64_t ril_ffi_alloc_tag1(RilCoreRuntime *rt, uint32_t tag_id, uint64_t payload) {
    uint64_t obj = ril_arena_tag_new(rt, (uint64_t)tag_id, 1u);
    ril_store(rt, obj, ril_tag_int(0), payload);
    return obj;
}

static inline uint64_t ril_ffi_alloc_record(RilCoreRuntime *rt, uint32_t shape_id, size_t len) {
    return ril_arena_record_new(rt, (uint64_t)shape_id, (uint64_t)len);
}

static inline uint64_t ril_ffi_box_f64(RilCoreRuntime *rt, double v) {
    return ril_arena_box_f64(rt, v);
}

static inline uint64_t ril_ffi_load_field(RilCoreRuntime *rt, uint64_t obj, size_t idx) {
    return ril_load(rt, obj, ril_tag_int((int64_t)idx));
}

static inline void ril_ffi_store_field(RilCoreRuntime *rt, uint64_t obj, size_t idx, uint64_t val) {
    (void)ril_store(rt, obj, ril_tag_int((int64_t)idx), val);
}

static inline uint32_t ril_ffi_tag_id(RilCoreRuntime *rt, uint64_t val) {
    (void)rt;
    if ((val & 7u) == RIL_UNIT_TAG_BITS) return (uint32_t)(val >> 3);
    if (val != 0 && (val & 7u) == 0) {
        const RilHeader *h = (const RilHeader *)(uintptr_t)val;
        return h->aux;
    }
    return UINT32_MAX;
}

static inline uint64_t ril_ffi_tag_payload(RilCoreRuntime *rt, uint64_t val, size_t idx) {
    return ril_load(rt, val, ril_tag_int((int64_t)idx));
}

static inline uint64_t ril_ffi_tag_make(RilCoreRuntime *rt, uint32_t tag_id, const uint64_t *payloads, size_t count) {
    if (count == 0u) return (((uint64_t)tag_id) << 3) | RIL_UNIT_TAG_BITS;
    uint64_t obj = ril_arena_tag_new(rt, (uint64_t)tag_id, (uint64_t)count);
    for (size_t i = 0; i < count; i++) {
        (void)ril_store(rt, obj, ril_tag_int((int64_t)i), payloads[i]);
    }
    return obj;
}
"#,
            );
        }
        WrapperTarget::NativeThunk { use_core_rt } => {
            if use_core_rt {
                out.push_str(
                    r#"static inline uint64_t ril_ffi_alloc_tag1(void *rt, uint32_t tag_id, uint64_t payload) {
    uint64_t obj = lrt_arena_tag_new(rt, (uint64_t)tag_id, 1u);
    (void)lrt_store(rt, obj, ril_tag_int(0), payload);
    return obj;
}

static inline uint64_t ril_ffi_alloc_record(void *rt, uint32_t shape_id, size_t len) {
    return lrt_arena_record_new(rt, (uint64_t)shape_id, (uint64_t)len);
}

static inline uint64_t ril_ffi_box_f64(void *rt, double v) {
    return lrt_arena_box_f64(rt, v);
}

static inline uint32_t ril_ffi_tag_id(void *rt, uint64_t val) {
    (void)rt;
    if ((val & 7u) == RIL_UNIT_TAG_BITS) return (uint32_t)(val >> 3);
    if (val != 0 && (val & 7u) == 0) {
        const RilThunkHeader *h = (const RilThunkHeader *)(uintptr_t)val;
        return h->aux;
    }
    return UINT32_MAX;
}

static inline uint64_t ril_ffi_tag_payload(void *rt, uint64_t val, size_t idx) {
    return lrt_record_get(rt, val, (uint64_t)idx);
}

static inline uint64_t ril_ffi_tag_make(void *rt, uint32_t tag_id, const uint64_t *payloads, size_t count) {
    if (count == 0u) return (((uint64_t)tag_id) << 3) | RIL_UNIT_TAG_BITS;
    uint64_t obj = lrt_arena_tag_new(rt, (uint64_t)tag_id, (uint64_t)count);
    for (size_t i = 0; i < count; i++) {
        (void)lrt_store(rt, obj, ril_tag_int((int64_t)i), payloads[i]);
    }
    return obj;
}
"#,
                );
            } else {
                out.push_str(
                    r#"static inline uint64_t ril_ffi_alloc_tag1(void *rt, uint32_t tag_id, uint64_t payload) {
    if (ril_thunk_active_arena(rt) != 0) {
        uint64_t obj = lrt_arena_tag_new(rt, (uint64_t)tag_id, 1u);
        (void)lrt_store(rt, obj, ril_tag_int(0), payload);
        return obj;
    }
    return lrt_tag1(rt, (uint64_t)tag_id, payload);
}

static inline uint64_t ril_ffi_alloc_record(void *rt, uint32_t shape_id, size_t len) {
    if (ril_thunk_active_arena(rt) != 0) {
        return lrt_arena_record_new(rt, (uint64_t)shape_id, (uint64_t)len);
    }
    return lrt_record_new(rt, (uint64_t)shape_id, (uint64_t)len);
}

static inline uint64_t ril_ffi_box_f64(void *rt, double v) {
    if (ril_thunk_active_arena(rt) != 0) {
        return lrt_arena_box_f64(rt, v);
    }
    return lrt_f64_literal(rt, ril_f64_to_u64(v));
}

static inline uint32_t ril_ffi_tag_id(void *rt, uint64_t val) {
    return lrt_ffi_tag_id(rt, val);
}

static inline uint64_t ril_ffi_tag_payload(void *rt, uint64_t val, size_t idx) {
    return lrt_ffi_tag_payload(rt, val, idx);
}

static inline uint64_t ril_ffi_tag_make(void *rt, uint32_t tag_id, const uint64_t *payloads, size_t count) {
    return lrt_ffi_tag_make(rt, tag_id, payloads, count);
}
"#,
                );
            }
            out.push_str(
                r#"static inline uint64_t ril_ffi_load_field(void *rt, uint64_t obj, size_t idx) {
    return lrt_record_get(rt, obj, (uint64_t)idx);
}

static inline void ril_ffi_store_field(void *rt, uint64_t obj, size_t idx, uint64_t val) {
    (void)lrt_record_set(rt, obj, (uint64_t)idx, val);
}

static inline uint64_t ril_ffi_arr_get(const RilThunkRawVec *v, size_t idx) {
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        switch (v->header.aux) {
            case RIL_PACKED_U8:  return ril_tag_int((int64_t)((const uint8_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I8:  return ril_tag_int((int64_t)((const int8_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_U16: return ril_tag_int((int64_t)((const uint16_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I16: return ril_tag_int((int64_t)((const int16_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_U32: return ril_tag_int((int64_t)((const uint32_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I32: return ril_tag_int((int64_t)((const int32_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_F32: return (((uint64_t)((const uint32_t *)(const void *)v->ptr)[idx]) << 32) | RIL_TAG_F32;
            default: return v->ptr[idx];
        }
    }
    return v->ptr[idx];
}

static inline void ril_ffi_arr_set(RilThunkRawVec *v, size_t idx, uint64_t val) {
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        switch (v->header.aux) {
            case RIL_PACKED_U8:  ((uint8_t *)(void *)v->ptr)[idx] = (uint8_t)ril_untag_int(val); return;
            case RIL_PACKED_I8:  ((int8_t *)(void *)v->ptr)[idx] = (int8_t)ril_untag_int(val); return;
            case RIL_PACKED_U16: ((uint16_t *)(void *)v->ptr)[idx] = (uint16_t)ril_untag_int(val); return;
            case RIL_PACKED_I16: ((int16_t *)(void *)v->ptr)[idx] = (int16_t)ril_untag_int(val); return;
            case RIL_PACKED_U32: ((uint32_t *)(void *)v->ptr)[idx] = (uint32_t)ril_untag_int(val); return;
            case RIL_PACKED_I32: ((int32_t *)(void *)v->ptr)[idx] = (int32_t)ril_untag_int(val); return;
            case RIL_PACKED_F32: ((uint32_t *)(void *)v->ptr)[idx] = (uint32_t)(val >> 32); return;
            default: v->ptr[idx] = val; return;
        }
    }
    v->ptr[idx] = val;
}
"#,
            );
        }
    }
    if matches!(target, WrapperTarget::CTarget) {
        out.push_str(
            r#"static inline uint64_t ril_ffi_arr_get(const RilRawVec *v, size_t idx) {
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        switch (v->header.aux) {
            case RIL_PACKED_U8:  return ril_tag_int((int64_t)((const uint8_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I8:  return ril_tag_int((int64_t)((const int8_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_U16: return ril_tag_int((int64_t)((const uint16_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I16: return ril_tag_int((int64_t)((const int16_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_U32: return ril_tag_int((int64_t)((const uint32_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_I32: return ril_tag_int((int64_t)((const int32_t *)(const void *)v->ptr)[idx]);
            case RIL_PACKED_F32: return (((uint64_t)((const uint32_t *)(const void *)v->ptr)[idx]) << 32) | RIL_TAG_F32;
            default: return v->ptr[idx];
        }
    }
    return v->ptr[idx];
}

static inline void ril_ffi_arr_set(RilRawVec *v, size_t idx, uint64_t val) {
    if (v->header.kind == RIL_KIND_PACKED_ARRAY) {
        switch (v->header.aux) {
            case RIL_PACKED_U8:  ((uint8_t *)(void *)v->ptr)[idx] = (uint8_t)ril_untag_int(val); return;
            case RIL_PACKED_I8:  ((int8_t *)(void *)v->ptr)[idx] = (int8_t)ril_untag_int(val); return;
            case RIL_PACKED_U16: ((uint16_t *)(void *)v->ptr)[idx] = (uint16_t)ril_untag_int(val); return;
            case RIL_PACKED_I16: ((int16_t *)(void *)v->ptr)[idx] = (int16_t)ril_untag_int(val); return;
            case RIL_PACKED_U32: ((uint32_t *)(void *)v->ptr)[idx] = (uint32_t)ril_untag_int(val); return;
            case RIL_PACKED_I32: ((int32_t *)(void *)v->ptr)[idx] = (int32_t)ril_untag_int(val); return;
            case RIL_PACKED_F32: ((uint32_t *)(void *)v->ptr)[idx] = (uint32_t)(val >> 32); return;
            default: v->ptr[idx] = val; return;
        }
    }
    v->ptr[idx] = val;
}
"#,
        );
    }
    out.push_str(
        r#"static inline bool ril_ffi_valid_utf8(const uint8_t *p, size_t len) {
    if (len == 0u) return true;
    if (p == NULL) return false;
    size_t i = 0;
    while (i < len) {
        uint8_t b0 = p[i];
        if (b0 < 0x80u) {
            i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u >= len || (p[i + 1u] & 0xC0u) != 0x80u) return false;
            i += 2u;
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2u >= len) return false;
            uint8_t b1 = p[i + 1u], b2 = p[i + 2u];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u) return false;
            if (b0 == 0xE0u && b1 < 0xA0u) return false;
            if (b0 == 0xEDu && b1 >= 0xA0u) return false;
            i += 3u;
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3u >= len) return false;
            uint8_t b1 = p[i + 1u], b2 = p[i + 2u], b3 = p[i + 3u];
            if ((b1 & 0xC0u) != 0x80u || (b2 & 0xC0u) != 0x80u || (b3 & 0xC0u) != 0x80u) return false;
            if (b0 == 0xF0u && b1 < 0x90u) return false;
            if (b0 == 0xF4u && b1 >= 0x90u) return false;
            i += 4u;
        } else {
            return false;
        }
    }
    return true;
}
"#,
    );
    out.push('\n');
}

pub(super) fn emit_fault_builder(program: &Program, target: WrapperTarget, out: &mut String) {
    let rt_ty = match target {
        WrapperTarget::CTarget => "RilCoreRuntime *",
        WrapperTarget::NativeThunk { .. } => "void *",
    };
    let ok_id = find_tag_id(program, "Ok");
    let err_id = find_tag_id(program, "Err");
    let t_oor = find_tag_id(program, "OutOfRange");
    let t_nf = find_tag_id(program, "NonFinite");
    let t_itag = find_tag_id(program, "InvalidTag");
    let t_ihnd = find_tag_id(program, "InvalidHandle");
    let t_len = find_tag_id(program, "LengthMismatch");
    let t_oom = find_tag_id(program, "OutOfMemory");
    let t_host = find_tag_id(program, "HostError");

    let _ = writeln!(
        out,
        "static inline uint64_t ril_ffi_make_ok({rt_ty}rt, uint64_t val) {{"
    );
    let _ = writeln!(out, "    return ril_ffi_alloc_tag1(rt, {ok_id}u, val);");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "static inline uint64_t ril_ffi_make_fault_err({rt_ty}rt, RilFfiFault fault) {{"
    );
    let _ = writeln!(out, "    uint64_t inner = 0;");
    let _ = writeln!(out, "    switch (fault.tag) {{");
    let _ = writeln!(
        out,
        "        case RIL_FAULT_OUT_OF_RANGE: inner = (((uint64_t){t_oor}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_NON_FINITE: inner = (((uint64_t){t_nf}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_INVALID_TAG: inner = (((uint64_t){t_itag}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_INVALID_HANDLE: inner = (((uint64_t){t_ihnd}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_LENGTH_MISMATCH: inner = (((uint64_t){t_len}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_OUT_OF_MEMORY: inner = (((uint64_t){t_oom}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_HOST_ERROR: inner = ril_ffi_alloc_tag1(rt, {t_host}u, ril_tag_int((int64_t)fault.host_code)); break;"
    );
    let _ = writeln!(
        out,
        "        default: inner = (((uint64_t){t_itag}u) << 3) | RIL_UNIT_TAG_BITS; break;"
    );
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "    return ril_ffi_alloc_tag1(rt, {err_id}u, inner);");
    let _ = writeln!(out, "}}\n");

    let _ = writeln!(
        out,
        "static inline const char *ril_ffi_fault_name(RilFfiFaultTag tag) {{"
    );
    let _ = writeln!(out, "    switch (tag) {{");
    let _ = writeln!(
        out,
        "        case RIL_FAULT_OUT_OF_RANGE: return \"OutOfRange\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_NON_FINITE: return \"NonFinite\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_INVALID_TAG: return \"InvalidTag\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_INVALID_HANDLE: return \"InvalidHandle\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_LENGTH_MISMATCH: return \"LengthMismatch\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_OUT_OF_MEMORY: return \"OutOfMemory\";"
    );
    let _ = writeln!(
        out,
        "        case RIL_FAULT_HOST_ERROR: return \"HostError\";"
    );
    let _ = writeln!(out, "        default: return \"InvalidTag\";");
    let _ = writeln!(out, "    }}");
    let _ = writeln!(out, "}}\n");
}
