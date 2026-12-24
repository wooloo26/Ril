//! Safe zero-shortcut `decl c` FFI contract header (`*.decl.h`) generator and boundary guard emitter.
//!
//! Powers BOTH:
//! - `--target c` (`emit_decl_headers` + `emit_c_target_wrappers`), and
//! - Cranelift `--target native` (`emit_native_decl_c_artifacts` generating `*.decl.h` +
//!   `__ril_decl_thunk.c` linked alongside companion `*.ffi.c` translation units).

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write as _,
    path::Path,
};

use lang_mir::{FfiMode, FfiSchema, ForeignFn, Program};
use lang_source::diag::Diagnostic;

const SMALL_INT_MIN: i64 = -(1i64 << 62);
const SMALL_INT_MAX: i64 = (1i64 << 62) - 1;

/// Returns the companion C11 contract header filename for a `decl c` function (e.g. `crypto.decl.h`).
pub fn decl_header_file_name(ffn: &ForeignFn) -> String {
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    format!("{stem}.decl.h")
}

/// Returns `true` if `program` contains any `decl c` foreign functions.
pub fn has_c_foreign_fns(program: &Program) -> bool {
    program.foreign_fns.iter().any(|f| f.decl_target == "c")
}

/// Returns the C wrapper function symbol called by `--target c` emitted functions.
pub(crate) fn c_wrapper_symbol(ffn: &ForeignFn) -> String {
    format!("ril_ffi_call_{}", ffn.id.0)
}

/// Returns `true` if `ffn` returns an unboxed `double` directly in the `--target c` ABI.
pub(crate) fn c_wrapper_returns_f64(ffn: &ForeignFn) -> bool {
    matches!(ffn.result, FfiSchema::F64 { .. })
}

pub(crate) fn sanitize_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || out.starts_with(|c: char| c.is_ascii_digit()) {
        out.insert(0, '_');
    }
    out
}

pub(crate) fn int_c_type(min: Option<i64>, max: Option<i64>) -> (&'static str, &'static str) {
    match (min, max) {
        (Some(0), Some(255)) => ("uint8_t", "u8"),
        (Some(-128), Some(127)) => ("int8_t", "i8"),
        (Some(0), Some(65_535)) => ("uint16_t", "u16"),
        (Some(-32_768), Some(32_767)) => ("int16_t", "i16"),
        (Some(0), Some(4_294_967_295)) => ("uint32_t", "u32"),
        (Some(-2_147_483_648), Some(2_147_483_647)) => ("int32_t", "i32"),
        _ => ("int64_t", "i64"),
    }
}

/// Returns `true` if a `Sys::Buffer<T>` element type is stored as raw C values (untagged) in memory.
pub(crate) fn buffer_elem_is_raw_c(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::F64 { .. } => true,
        FfiSchema::Int { min, max, .. } => {
            matches!(
                (min, max),
                (Some(0), Some(255))
                    | (Some(-128), Some(127))
                    | (Some(0), Some(65_535))
                    | (Some(-32_768), Some(32_767))
                    | (Some(0), Some(4_294_967_295))
                    | (Some(-2_147_483_648), Some(2_147_483_647))
            )
        }
        _ => false,
    }
}

fn format_i64_c(n: i64) -> String {
    if n == i64::MIN {
        "(-INT64_C(9223372036854775807) - 1)".to_owned()
    } else if n < 0 {
        format!("(-INT64_C({}))", n.unsigned_abs())
    } else {
        format!("INT64_C({n})")
    }
}

fn format_f64_c(v: f64) -> String {
    let s = format!("{v:.17e}");
    s
}

fn stable_record_tag(name: Option<&str>, fields: &[lang_mir::FfiField]) -> String {
    if let Some(n) = name {
        return sanitize_ident(n);
    }
    // Deterministic FNV-1a 64-bit hash over canonical field names and schemas (independent of whole-program shape_id).
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for f in fields {
        for b in f.name.as_bytes() {
            h ^= u64::from(*b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
        let desc = format!("{:?}", f.schema);
        for b in desc.as_bytes() {
            h ^= u64::from(*b);
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    }
    format!("anon_{h:016x}")
}

/// Returns `true` when post-call C validation can reject a value of `schema`.
fn schema_needs_validation(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::Unit | FfiSchema::Bool | FfiSchema::Handle { .. } => false,
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(lo), Some(hi)) => !matches!(
                (lo, hi),
                (0, 255)
                    | (-128, 127)
                    | (0, 65535)
                    | (-32768, 32767)
                    | (0, 4_294_967_295)
                    | (-2_147_483_648, 2_147_483_647)
            ),
            _ => true,
        },
        FfiSchema::F64 {
            finite,
            non_nan,
            min,
            max,
        } => *finite || *non_nan || min.is_some() || max.is_some(),
        FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => schema_needs_validation(elem),
        FfiSchema::Record { fields, .. } => {
            fields.iter().any(|f| schema_needs_validation(&f.schema))
        }
        FfiSchema::Option { inner, .. } => schema_needs_validation(inner),
        FfiSchema::Sum { .. } | FfiSchema::Result { .. } => true,
        _ => true,
    }
}

/// Tracks ordered C typedef definitions required by one or more C ABI signatures.
#[derive(Default)]
pub(crate) struct CTypeRegistry {
    defined: BTreeSet<String>,
    pub(crate) defs: Vec<(String, String)>,
}

impl CTypeRegistry {
    pub(crate) fn register_def(&mut self, name: String, def: String) {
        if self.defined.insert(name.clone()) {
            let guard = format!("RIL_TYPEDEF_{}", name.to_ascii_uppercase());
            let guarded = format!("#ifndef {guard}\n#define {guard}\n{def}\n#endif");
            self.defs.push((name, guarded));
        }
    }

    pub(crate) fn type_suffix(&mut self, schema: &FfiSchema) -> Result<String, Diagnostic> {
        Ok(match schema {
            FfiSchema::Unit => "unit".to_owned(),
            FfiSchema::Bool => "bool".to_owned(),
            FfiSchema::Int { min, max, .. } => int_c_type(*min, *max).1.to_owned(),
            FfiSchema::F64 { .. } => "f64".to_owned(),
            FfiSchema::Handle { .. } => "handle".to_owned(),
            FfiSchema::Record {
                name,
                fields,
                sealed,
                ..
            } => {
                if *sealed {
                    format!("opaque_{}", stable_record_tag(name.as_deref(), fields))
                } else {
                    format!("rec_{}", stable_record_tag(name.as_deref(), fields))
                }
            }
            FfiSchema::Sum { name, .. } => format!("tag_{}", sanitize_ident(name)),
            FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => {
                format!("slice_{}", self.type_suffix(elem)?)
            }
            FfiSchema::Option { inner, .. } => format!("opt_{}", self.type_suffix(inner)?),
            FfiSchema::Result {
                ok,
                is_ffi_fault: true,
                ..
            } => format!("res_{}", self.type_suffix(ok)?),
            other => {
                return Err(Diagnostic::unsupported(format!(
                    "unsupported FFI schema `{other:?}` in C11 ABI"
                )));
            }
        })
    }

    /// Ensures C typedefs exist for `schema` and returns its C value type name.
    pub(crate) fn value_c_type(&mut self, schema: &FfiSchema) -> Result<String, Diagnostic> {
        match schema {
            FfiSchema::Unit => Ok("uint8_t".to_owned()),
            FfiSchema::Bool => Ok("bool".to_owned()),
            FfiSchema::Int { min, max, .. } => Ok(int_c_type(*min, *max).0.to_owned()),
            FfiSchema::F64 { .. } => Ok("double".to_owned()),
            FfiSchema::Handle { .. } => Ok("RilFfiHandle".to_owned()),
            FfiSchema::Buffer { elem }
            | FfiSchema::Array {
                elem,
                fixed_len: Some(_),
                ..
            } => {
                let elem_ty = self.value_c_type(elem)?;
                let suf = self.type_suffix(elem)?;
                let name = format!("RilSlice_{suf}");
                let def = format!(
                    "typedef struct {name} {{\n    const {elem_ty} *ptr;\n    size_t len;\n}} {name};"
                );
                self.register_def(name.clone(), def);
                Ok(name)
            }
            FfiSchema::Record {
                name,
                fields,
                sealed,
                ..
            } => {
                if *sealed {
                    let op_name =
                        format!("RilOpaque_{}", stable_record_tag(name.as_deref(), fields));
                    let byte_size = fields.len().max(1) * 8;
                    let def = format!(
                        "typedef struct {op_name} {{\n    _Alignas(8) uint8_t _opaque[{byte_size}];\n}} {op_name};"
                    );
                    self.register_def(op_name.clone(), def);
                    return Ok(op_name);
                }
                let rec_name = format!("RilRec_{}", stable_record_tag(name.as_deref(), fields));
                if !self.defined.contains(&rec_name) {
                    let mut body = format!("typedef struct {rec_name} {{\n");
                    if fields.is_empty() {
                        let _ = writeln!(body, "    uint8_t _empty;");
                    } else {
                        for f in fields {
                            let fty = self.value_c_type(&f.schema)?;
                            let fname = sanitize_ident(&f.name);
                            let _ = writeln!(body, "    {fty} {fname};");
                        }
                    }
                    let _ = write!(body, "}} {rec_name};");
                    self.register_def(rec_name.clone(), body);
                }
                Ok(rec_name)
            }
            FfiSchema::Sum { name, variants, .. } => {
                if variants.iter().any(|v| !v.payloads.is_empty()) {
                    return Err(Diagnostic::unsupported(format!(
                        "payload-bearing sum `{name}` is not yet supported directly across `decl c` (use `Ffi::Fault`, `Option`, or flat records)"
                    )));
                }
                let enum_name = format!("RilTag_{}", sanitize_ident(name));
                if !self.defined.contains(&enum_name) {
                    let mut body = format!("typedef enum {enum_name} {{\n");
                    for (i, v) in variants.iter().enumerate() {
                        let vname =
                            format!("RIL_{}_{}", sanitize_ident(name), sanitize_ident(&v.tag));
                        let comma = if i + 1 < variants.len() { "," } else { "" };
                        let _ = writeln!(body, "    {vname} = {i}{comma}");
                    }
                    let _ = write!(body, "}} {enum_name};");
                    self.register_def(enum_name.clone(), body);
                }
                Ok(enum_name)
            }
            FfiSchema::Option { inner, .. } => {
                let inner_ty = self.value_c_type(inner)?;
                let suf = self.type_suffix(inner)?;
                let name = format!("RilOpt_{suf}");
                let def = format!(
                    "typedef struct {name} {{\n    bool has_value;\n    {inner_ty} value;\n}} {name};"
                );
                self.register_def(name.clone(), def);
                Ok(name)
            }
            FfiSchema::Result {
                ok,
                is_ffi_fault: true,
                ..
            } => {
                let ok_ty = self.value_c_type(ok)?;
                let suf = self.type_suffix(ok)?;
                let name = format!("RilResult_{suf}");
                let def = format!(
                    "typedef struct {name} {{\n    bool ok;\n    {ok_ty} value;\n    RilFfiFault fault;\n}} {name};"
                );
                self.register_def(name.clone(), def);
                Ok(name)
            }
            other => Err(Diagnostic::unsupported(format!(
                "type `{other:?}` is not supported across zero-GC `decl c` FFI"
            ))),
        }
    }

    pub(crate) fn mut_slice_c_type(&mut self, elem: &FfiSchema) -> Result<String, Diagnostic> {
        let elem_ty = self.value_c_type(elem)?;
        let suf = self.type_suffix(elem)?;
        let name = format!("RilMutSlice_{suf}");
        let def =
            format!("typedef struct {name} {{\n    {elem_ty} *ptr;\n    size_t len;\n}} {name};");
        self.register_def(name.clone(), def);
        Ok(name)
    }

    pub(crate) fn param_c_type(
        &mut self,
        mode: FfiMode,
        schema: &FfiSchema,
    ) -> Result<String, Diagnostic> {
        match schema {
            FfiSchema::Buffer { elem }
            | FfiSchema::Array {
                elem,
                fixed_len: Some(_),
                ..
            } => {
                if mode == FfiMode::Mut {
                    self.mut_slice_c_type(elem)
                } else {
                    self.value_c_type(schema)
                }
            }
            FfiSchema::Record { .. } => {
                let rec = self.value_c_type(schema)?;
                Ok(match mode {
                    FfiMode::Mut => format!("{rec} *"),
                    FfiMode::Ref => format!("const {rec} *"),
                    FfiMode::Plain | FfiMode::Shared => rec,
                })
            }
            _ => self.value_c_type(schema),
        }
    }

    pub(crate) fn return_c_type(&mut self, schema: &FfiSchema) -> Result<String, Diagnostic> {
        match schema {
            FfiSchema::Unit => Ok("void".to_owned()),
            _ => self.value_c_type(schema),
        }
    }
}

pub(crate) const COMMON_DECL_PRELUDE: &str = r#"#ifndef RIL_DECL_COMMON_H
#define RIL_DECL_COMMON_H

#include <stdalign.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef enum RilFfiFaultTag {
    RIL_FAULT_OUT_OF_RANGE = 0,
    RIL_FAULT_NON_FINITE = 1,
    RIL_FAULT_INVALID_TAG = 2,
    RIL_FAULT_INVALID_HANDLE = 3,
    RIL_FAULT_LENGTH_MISMATCH = 4,
    RIL_FAULT_OUT_OF_MEMORY = 5,
    RIL_FAULT_HOST_ERROR = 6
} RilFfiFaultTag;

typedef struct RilFfiFault {
    RilFfiFaultTag tag;
    int32_t host_code;
} RilFfiFault;

#ifndef RIL_FFI_HANDLE_DEFINED
#define RIL_FFI_HANDLE_DEFINED
typedef struct RilFfiHandle {
    uint32_t slot;
    uint32_t gen;
} RilFfiHandle;
#endif

/* Generation-checked opaque host handle table API provided by Ril's FFI runtime. */
RilFfiHandle ril_ffi_handle_alloc(void *ptr, uint32_t type_tag);
void *ril_ffi_handle_get(RilFfiHandle h, uint32_t expected_tag);
void *ril_ffi_handle_take(RilFfiHandle h, uint32_t expected_tag);

#ifdef __cplusplus
}
#endif

#endif /* RIL_DECL_COMMON_H */
"#;

/// Generates `*.decl.h` C11 contract headers grouped by companion source module.
pub fn emit_decl_headers(program: &Program) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut grouped: BTreeMap<String, Vec<&ForeignFn>> = BTreeMap::new();
    for ffn in &program.foreign_fns {
        if ffn.decl_target == "c" {
            grouped
                .entry(decl_header_file_name(ffn))
                .or_default()
                .push(ffn);
        }
    }

    let mut out = Vec::with_capacity(grouped.len());
    for (file_name, fns) in grouped {
        let mut reg = CTypeRegistry::default();
        let mut protos = Vec::with_capacity(fns.len());
        for ffn in &fns {
            let ret_ty = reg.return_c_type(&ffn.result)?;
            let mut params = Vec::with_capacity(ffn.params.len());
            for (idx, p) in ffn.params.iter().enumerate() {
                let pty = reg.param_c_type(p.mode, &p.schema)?;
                let pname = if p.name.is_empty() {
                    format!("arg_{idx}")
                } else {
                    sanitize_ident(&p.name)
                };
                if pty.ends_with('*') {
                    params.push(format!("{pty}{pname}"));
                } else {
                    params.push(format!("{pty} {pname}"));
                }
            }
            let plist = if params.is_empty() {
                "void".to_owned()
            } else {
                params.join(", ")
            };
            protos.push(format!(
                "{ret_ty} {}({plist});",
                sanitize_ident(&ffn.symbol)
            ));
        }

        let guard = format!(
            "RIL_DECL_{}",
            sanitize_ident(&file_name).to_ascii_uppercase()
        );
        let mut h = String::new();
        let _ = writeln!(
            h,
            "/* Auto-generated by Ril compiler. Do not edit by hand. */"
        );
        let _ = writeln!(
            h,
            "/* Include this header in your companion *.ffi.c implementation. */"
        );
        let _ = writeln!(h, "#ifndef {guard}");
        let _ = writeln!(h, "#define {guard}\n");
        h.push_str(COMMON_DECL_PRELUDE);
        h.push('\n');
        let _ = writeln!(h, "#ifdef __cplusplus\nextern \"C\" {{\n#endif\n");
        for (tname, def) in &reg.defs {
            let tguard = format!(
                "RIL_TYPEDEF_{}_DEFINED",
                sanitize_ident(tname).to_ascii_uppercase()
            );
            let _ = writeln!(h, "#ifndef {tguard}");
            let _ = writeln!(h, "#define {tguard}");
            let _ = writeln!(h, "{def}");
            let _ = writeln!(h, "#endif\n");
        }
        for proto in &protos {
            let _ = writeln!(h, "{proto}");
        }
        let _ = writeln!(h, "\n#ifdef __cplusplus\n}}\n#endif");
        let _ = writeln!(h, "\n#endif /* {guard} */");
        out.push((file_name, h));
    }
    Ok(out)
}

#[derive(Clone, Copy)]
enum WrapperTarget {
    CTarget,
    NativeThunk { use_nogc: bool },
}

fn find_tag_id(program: &Program, name: &str) -> u32 {
    program
        .tag_names
        .iter()
        .position(|t| t == name)
        .and_then(|i| u32::try_from(i).ok())
        .unwrap_or(0)
}

fn find_handle_shape_id(program: &Program) -> u32 {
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
    out.push_str("static _Thread_local RilNogcRuntime *ril_active_ffi_rt = NULL;\n");
    out.push_str("#else\n");
    out.push_str("static RilNogcRuntime *ril_active_ffi_rt = NULL;\n");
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
/// `--target native` linking against `liblrt_nogc.a` (`use_nogc = true`) or `liblrt.a`.
pub fn emit_native_decl_c_artifacts(
    program: &Program,
    use_nogc: bool,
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

    // Minimal ABI constants and extern declarations matching `lang-abi` / `lang-rt-nogc` / `lang-rt`.
    c.push_str(
        r#"#define RIL_TAG_UNIT UINT64_C(0)
#define RIL_TAG_FALSE UINT64_C(2)
#define RIL_TAG_TRUE UINT64_C(6)
#define RIL_SMALL_INT_TAG UINT64_C(1)
#define RIL_UNIT_TAG_BITS UINT64_C(4)
#define RIL_KIND_FLOAT_ARRAY 6u

typedef struct RilThunkSysBufHeader {
    uint8_t *ptr;
    size_t len;
    uint32_t elem_size;
    uint32_t elem_signed;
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

    if !use_nogc {
        c.push_str(
            r#"
extern uint64_t lrt_tag1(void *rt, uint64_t tag_id, uint64_t payload);
extern uint64_t lrt_record_new(void *rt, uint64_t shape_id, uint64_t len);
extern uint64_t lrt_f64_literal(void *rt, uint64_t bits);

static inline uintptr_t ril_thunk_active_arena(void *rt) {
    uintptr_t arena = 0;
    memcpy(&arena, (const uint8_t *)rt + 24u, sizeof(arena));
    return arena;
}
"#,
        );
    }

    c.push('\n');
    emit_all_wrappers(program, WrapperTarget::NativeThunk { use_nogc }, &mut c)?;
    Ok((decl_headers, c))
}

fn emit_alloc_helpers(target: WrapperTarget, out: &mut String) {
    match target {
        WrapperTarget::CTarget => {
            out.push_str(
                r#"static inline uint64_t ril_ffi_alloc_tag1(RilNogcRuntime *rt, uint32_t tag_id, uint64_t payload) {
    uint64_t obj = ril_arena_tag_new(rt, (uint64_t)tag_id, 1u);
    ril_store(rt, obj, ril_tag_int(0), payload);
    return obj;
}

static inline uint64_t ril_ffi_alloc_record(RilNogcRuntime *rt, uint32_t shape_id, size_t len) {
    return ril_arena_record_new(rt, (uint64_t)shape_id, (uint64_t)len);
}

static inline uint64_t ril_ffi_box_f64(RilNogcRuntime *rt, double v) {
    return ril_arena_box_f64(rt, v);
}

static inline uint64_t ril_ffi_load_field(RilNogcRuntime *rt, uint64_t obj, size_t idx) {
    return ril_load(rt, obj, ril_tag_int((int64_t)idx));
}

static inline void ril_ffi_store_field(RilNogcRuntime *rt, uint64_t obj, size_t idx, uint64_t val) {
    (void)ril_store(rt, obj, ril_tag_int((int64_t)idx), val);
}
"#,
            );
        }
        WrapperTarget::NativeThunk { use_nogc } => {
            if use_nogc {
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
"#,
            );
        }
    }
    out.push('\n');
}

fn emit_fault_builder(program: &Program, target: WrapperTarget, out: &mut String) {
    let rt_ty = match target {
        WrapperTarget::CTarget => "RilNogcRuntime *",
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

fn emit_all_wrappers(
    program: &Program,
    target: WrapperTarget,
    out: &mut String,
) -> Result<(), Diagnostic> {
    emit_alloc_helpers(target, out);
    emit_fault_builder(program, target, out);
    let mut reg = CTypeRegistry::default();
    let handle_shape = find_handle_shape_id(program);
    for ffn in &program.foreign_fns {
        if ffn.decl_target == "c" {
            emit_one_wrapper(program, ffn, &mut reg, target, handle_shape, out)?;
            out.push('\n');
        }
    }
    Ok(())
}

/// Emits C statements checking `expr` against `schema`. On failure sets `fault` and jumps to `fail_label`.
fn emit_validate_c_value(
    schema: &FfiSchema,
    expr: &str,
    fail_label: &str,
    indent: &str,
    depth: usize,
    out: &mut String,
) {
    match schema {
        FfiSchema::Unit | FfiSchema::Bool => {}
        FfiSchema::Int { min, max, .. } => {
            let (cty, _) = int_c_type(*min, *max);
            let is_narrow = cty != "int64_t";
            // Always verify SmallInt range when C type is int64_t, and explicit min/max bounds.
            let lo = min.unwrap_or(SMALL_INT_MIN).max(SMALL_INT_MIN);
            let hi = max.unwrap_or(SMALL_INT_MAX).min(SMALL_INT_MAX);
            // Skip tautological bounds for exact narrow C integer types.
            let exact_narrow = matches!(
                (cty, min, max),
                ("uint8_t", Some(0), Some(255))
                    | ("int8_t", Some(-128), Some(127))
                    | ("uint16_t", Some(0), Some(65_535))
                    | ("int16_t", Some(-32_768), Some(32_767))
                    | ("uint32_t", Some(0), Some(4_294_967_295))
                    | ("int32_t", Some(-2_147_483_648), Some(2_147_483_647))
            );
            if !exact_narrow {
                let _ = writeln!(out, "{indent}{{");
                let _ = writeln!(out, "{indent}    int64_t _chk_{depth} = (int64_t)({expr});");
                if !is_narrow || min.is_some() {
                    let _ = writeln!(
                        out,
                        "{indent}    if (_chk_{depth} < {} || _chk_{depth} > {}) {{",
                        format_i64_c(lo),
                        format_i64_c(hi)
                    );
                    let _ = writeln!(
                        out,
                        "{indent}        fault.tag = RIL_FAULT_OUT_OF_RANGE; fault.host_code = 0; goto {fail_label};"
                    );
                    let _ = writeln!(out, "{indent}    }}");
                }
                let _ = writeln!(out, "{indent}}}");
            }
        }
        FfiSchema::F64 {
            finite,
            non_nan,
            min,
            max,
        } => {
            if *finite || *non_nan || min.is_some() || max.is_some() {
                let _ = writeln!(out, "{indent}{{");
                let _ = writeln!(out, "{indent}    double _fchk_{depth} = ({expr});");
                if *finite {
                    let _ = writeln!(
                        out,
                        "{indent}    if (!isfinite(_fchk_{depth})) {{ fault.tag = RIL_FAULT_NON_FINITE; fault.host_code = 0; goto {fail_label}; }}"
                    );
                } else if *non_nan {
                    let _ = writeln!(
                        out,
                        "{indent}    if (isnan(_fchk_{depth})) {{ fault.tag = RIL_FAULT_NON_FINITE; fault.host_code = 0; goto {fail_label}; }}"
                    );
                }
                if let Some(lo) = min {
                    let _ = writeln!(
                        out,
                        "{indent}    if (_fchk_{depth} < {}) {{ fault.tag = RIL_FAULT_OUT_OF_RANGE; fault.host_code = 0; goto {fail_label}; }}",
                        format_f64_c(*lo)
                    );
                }
                if let Some(hi) = max {
                    let _ = writeln!(
                        out,
                        "{indent}    if (_fchk_{depth} > {}) {{ fault.tag = RIL_FAULT_OUT_OF_RANGE; fault.host_code = 0; goto {fail_label}; }}",
                        format_f64_c(*hi)
                    );
                }
                let _ = writeln!(out, "{indent}}}");
            }
        }
        FfiSchema::Handle { .. } => {
            let _ = writeln!(
                out,
                "{indent}if (ril_ffi_handle_get(({expr}), 0u) == NULL) {{ fault.tag = RIL_FAULT_INVALID_HANDLE; fault.host_code = 0; goto {fail_label}; }}"
            );
        }
        FfiSchema::Record { fields, .. } => {
            for f in fields {
                let fexpr = format!("({expr}).{}", sanitize_ident(&f.name));
                emit_validate_c_value(&f.schema, &fexpr, fail_label, indent, depth + 1, out);
            }
        }
        FfiSchema::Sum { variants, .. } => {
            let n = variants.len();
            let _ = writeln!(
                out,
                "{indent}if ((uint32_t)({expr}) >= {n}u) {{ fault.tag = RIL_FAULT_INVALID_TAG; fault.host_code = 0; goto {fail_label}; }}"
            );
        }
        FfiSchema::Option { inner, .. } => {
            let _ = writeln!(out, "{indent}if (({expr}).has_value) {{");
            let inner_expr = format!("({expr}).value");
            let next_indent = format!("{indent}    ");
            emit_validate_c_value(inner, &inner_expr, fail_label, &next_indent, depth + 1, out);
            let _ = writeln!(out, "{indent}}}");
        }
        _ => {}
    }
}

/// Emits C statements converting a validated C value `src_expr` into a Ril ABI word stored in `dst_var`.
#[allow(clippy::too_many_arguments)]
fn emit_c_to_ril(
    program: &Program,
    schema: &FfiSchema,
    src_expr: &str,
    dst_var: &str,
    handle_shape: u32,
    indent: &str,
    depth: usize,
    out: &mut String,
) -> Result<(), Diagnostic> {
    match schema {
        FfiSchema::Unit => {
            let _ = writeln!(out, "{indent}{dst_var} = RIL_TAG_UNIT;");
        }
        FfiSchema::Bool => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = ({src_expr}) ? RIL_TAG_TRUE : RIL_TAG_FALSE;"
            );
        }
        FfiSchema::Int { .. } => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = ril_tag_int((int64_t)({src_expr}));"
            );
        }
        FfiSchema::F64 { .. } => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = ril_ffi_box_f64(rt, ({src_expr}));"
            );
        }
        FfiSchema::Handle { .. } => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(
                out,
                "{indent}    uint64_t _hrec_{depth} = ril_ffi_alloc_record(rt, {handle_shape}u, 2u);"
            );
            // Alphabetical field order for `Handle(sub .{ slot |> U32, gen |> U32 })`: gen=0, slot=1.
            let _ = writeln!(
                out,
                "{indent}    ril_ffi_store_field(rt, _hrec_{depth}, 0u, ril_tag_int((int64_t)({src_expr}).gen));"
            );
            let _ = writeln!(
                out,
                "{indent}    ril_ffi_store_field(rt, _hrec_{depth}, 1u, ril_tag_int((int64_t)({src_expr}).slot));"
            );
            let _ = writeln!(out, "{indent}    {dst_var} = _hrec_{depth};");
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Record {
            shape_id, fields, ..
        } => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(
                out,
                "{indent}    uint64_t _rec_{depth} = ril_ffi_alloc_record(rt, {shape_id}u, {}u);",
                fields.len()
            );
            let next_indent = format!("{indent}    ");
            for (fi, f) in fields.iter().enumerate() {
                let fv = format!("_fv_{depth}_{fi}");
                let _ = writeln!(out, "{indent}    uint64_t {fv} = RIL_TAG_UNIT;");
                let fexpr = format!("({src_expr}).{}", sanitize_ident(&f.name));
                if matches!(f.schema, FfiSchema::F64 { .. }) {
                    let _ = writeln!(out, "{indent}    {fv} = ril_f64_to_u64({fexpr});");
                } else {
                    emit_c_to_ril(
                        program,
                        &f.schema,
                        &fexpr,
                        &fv,
                        handle_shape,
                        &next_indent,
                        depth + 1,
                        out,
                    )?;
                }
                let _ = writeln!(
                    out,
                    "{indent}    ril_ffi_store_field(rt, _rec_{depth}, {fi}u, {fv});"
                );
            }
            let _ = writeln!(out, "{indent}    {dst_var} = _rec_{depth};");
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Sum { variants, .. } => {
            let _ = writeln!(out, "{indent}switch ((uint32_t)({src_expr})) {{");
            for (i, v) in variants.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "{indent}    case {i}u: {dst_var} = (((uint64_t){}u) << 3) | RIL_UNIT_TAG_BITS; break;",
                    v.tag_id
                );
            }
            let _ = writeln!(out, "{indent}    default: {dst_var} = RIL_TAG_UNIT; break;");
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Option { inner, .. } => {
            let none_id = find_tag_id(program, "None");
            let some_id = find_tag_id(program, "Some");
            let _ = writeln!(out, "{indent}if (({src_expr}).has_value) {{");
            let iv = format!("_optv_{depth}");
            let _ = writeln!(out, "{indent}    uint64_t {iv} = RIL_TAG_UNIT;");
            let iexpr = format!("({src_expr}).value");
            let next_indent = format!("{indent}    ");
            emit_c_to_ril(
                program,
                inner,
                &iexpr,
                &iv,
                handle_shape,
                &next_indent,
                depth + 1,
                out,
            )?;
            let _ = writeln!(
                out,
                "{indent}    {dst_var} = ril_ffi_alloc_tag1(rt, {some_id}u, {iv});"
            );
            let _ = writeln!(out, "{indent}}} else {{");
            let _ = writeln!(
                out,
                "{indent}    {dst_var} = (((uint64_t){none_id}u) << 3) | RIL_UNIT_TAG_BITS;"
            );
            let _ = writeln!(out, "{indent}}}");
        }
        other => {
            return Err(Diagnostic::unsupported(format!(
                "cannot marshal C return type `{other:?}` back to Ril"
            )));
        }
    }
    Ok(())
}

/// Emits C statements converting a Ril ABI word `src_expr` into a C value stored in `dst_var`.
fn emit_ril_to_c(
    schema: &FfiSchema,
    src_expr: &str,
    dst_var: &str,
    is_raw_f64: bool,
    indent: &str,
    depth: usize,
    out: &mut String,
) -> Result<(), Diagnostic> {
    match schema {
        FfiSchema::Unit => {
            let _ = writeln!(out, "{indent}{dst_var} = 0u;");
        }
        FfiSchema::Bool => {
            let _ = writeln!(out, "{indent}{dst_var} = (({src_expr}) == RIL_TAG_TRUE);");
        }
        FfiSchema::Int { min, max, .. } => {
            let (cty, _) = int_c_type(*min, *max);
            let _ = writeln!(out, "{indent}{dst_var} = ({cty})ril_untag_int({src_expr});");
        }
        FfiSchema::F64 { .. } => {
            if is_raw_f64 {
                let _ = writeln!(out, "{indent}{dst_var} = ({src_expr});");
            } else {
                let _ = writeln!(out, "{indent}{dst_var} = ril_unbox_f64({src_expr});");
            }
        }
        FfiSchema::Handle { .. } => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(
                out,
                "{indent}    uint64_t _hgen_{depth} = ril_ffi_load_field(rt, {src_expr}, 0u);"
            );
            let _ = writeln!(
                out,
                "{indent}    uint64_t _hslot_{depth} = ril_ffi_load_field(rt, {src_expr}, 1u);"
            );
            let _ = writeln!(
                out,
                "{indent}    {dst_var}.gen = (uint32_t)ril_untag_int(_hgen_{depth});"
            );
            let _ = writeln!(
                out,
                "{indent}    {dst_var}.slot = (uint32_t)ril_untag_int(_hslot_{depth});"
            );
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Record { fields, .. } => {
            for (fi, f) in fields.iter().enumerate() {
                let _ = writeln!(out, "{indent}{{");
                let _ = writeln!(
                    out,
                    "{indent}    uint64_t _rf_{depth}_{fi} = ril_ffi_load_field(rt, {src_expr}, {fi}u);"
                );
                let fdst = format!("{dst_var}.{}", sanitize_ident(&f.name));
                let next_indent = format!("{indent}    ");
                if matches!(f.schema, FfiSchema::F64 { .. }) {
                    let _ = writeln!(
                        out,
                        "{indent}    {fdst} = ril_u64_to_f64(_rf_{depth}_{fi});"
                    );
                } else {
                    emit_ril_to_c(
                        &f.schema,
                        &format!("_rf_{depth}_{fi}"),
                        &fdst,
                        false,
                        &next_indent,
                        depth + 1,
                        out,
                    )?;
                }
                let _ = writeln!(out, "{indent}}}");
            }
        }
        FfiSchema::Sum { variants, .. } => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(
                out,
                "{indent}    uint32_t _tid_{depth} = (uint32_t)(({src_expr}) >> 3);"
            );
            let _ = writeln!(out, "{indent}    switch (_tid_{depth}) {{");
            for (i, v) in variants.iter().enumerate() {
                let _ = writeln!(
                    out,
                    "{indent}        case {}u: {dst_var} = {i}; break;",
                    v.tag_id
                );
            }
            let _ = writeln!(out, "{indent}        default: {dst_var} = 0; break;");
            let _ = writeln!(out, "{indent}    }}");
            let _ = writeln!(out, "{indent}}}");
        }
        other => {
            return Err(Diagnostic::unsupported(format!(
                "cannot marshal Ril argument type `{other:?}` into `decl c`"
            )));
        }
    }
    Ok(())
}

struct TransactionalCleanup {
    /// C statements to validate this `mut` shadow buffer/record after C returns.
    validate_code: String,
    /// C statements to commit this `mut` shadow buffer/record back into the original Ril object.
    commit_code: String,
    /// C statements to free any heap shadow allocation (runs on both commit and rollback).
    free_code: String,
}

fn emit_one_wrapper(
    program: &Program,
    ffn: &ForeignFn,
    reg: &mut CTypeRegistry,
    target: WrapperTarget,
    handle_shape: u32,
    out: &mut String,
) -> Result<(), Diagnostic> {
    let sys_buf_ty = match target {
        WrapperTarget::CTarget => "RilSysBufHeader",
        WrapperTarget::NativeThunk { .. } => "RilThunkSysBufHeader",
    };
    let raw_vec_ty = match target {
        WrapperTarget::CTarget => "RilRawVec",
        WrapperTarget::NativeThunk { .. } => "RilThunkRawVec",
    };
    let f64_vec_ty = match target {
        WrapperTarget::CTarget => "RilF64Vec",
        WrapperTarget::NativeThunk { .. } => "RilThunkF64Vec",
    };

    let ret_is_f64 = c_wrapper_returns_f64(ffn);
    match target {
        WrapperTarget::CTarget => {
            let ret_c = if ret_is_f64 { "double" } else { "uint64_t" };
            let _ = write!(
                out,
                "static {ret_c} {}(RilNogcRuntime *rt",
                c_wrapper_symbol(ffn)
            );
            for (i, p) in ffn.params.iter().enumerate() {
                let pty = if matches!(p.schema, FfiSchema::F64 { .. }) {
                    "double"
                } else {
                    "uint64_t"
                };
                let _ = write!(out, ", {pty} arg_{i}");
            }
            let _ = writeln!(out, ") {{");
        }
        WrapperTarget::NativeThunk { .. } => {
            let _ = writeln!(
                out,
                "uint64_t __ril_decl_thunk_{}(void *rt, const uint64_t *args) {{",
                ffn.id.0
            );
            if ffn.params.is_empty() {
                let _ = writeln!(out, "    (void)args;");
            }
        }
    }

    let _ = writeln!(out, "    (void)rt;");
    let _ = writeln!(
        out,
        "    RilFfiFault fault = {{ RIL_FAULT_OUT_OF_RANGE, 0 }};"
    );
    let _ = writeln!(out, "    (void)fault;");
    if matches!(target, WrapperTarget::CTarget) {
        let _ = writeln!(out, "    RilNogcRuntime *_prev_ffi_rt = ril_active_ffi_rt;");
    }
    // Whether the entire call is statically infallible post-call (no fault channel, no post-call
    // validation on return or any `mut` param), allowing zero-copy direct `mut Sys::Buffer<T>` views.
    let call_infallible = !ffn.returns_ffi_fault
        && !schema_needs_validation(&ffn.result)
        && ffn
            .params
            .iter()
            .filter(|p| p.mode == FfiMode::Mut)
            .all(|p| !schema_needs_validation(&p.schema));
    // Pre-declare all heap shadow/temp pointers initialized to NULL before any `goto _ffi_fail`.
    for (i, p) in ffn.params.iter().enumerate() {
        if let FfiSchema::Buffer { elem } = &p.schema {
            let elem_c = reg.value_c_type(elem)?;
            let is_raw = buffer_elem_is_raw_c(elem);
            if p.mode == FfiMode::Mut && !(call_infallible && is_raw) {
                let _ = writeln!(out, "    {elem_c} *_buf_shadow_{i} = NULL;");
            } else if p.mode != FfiMode::Mut && !is_raw {
                let _ = writeln!(out, "    {elem_c} *_buf_tmp_{i} = NULL;");
            }
        }
    }
    let mut call_args = Vec::with_capacity(ffn.params.len());
    let mut cleanups: Vec<TransactionalCleanup> = Vec::new();
    let mut uses_fail_label = false;

    // 1. Marshal each parameter (creating transactional shadow copies for `mut` params).
    for (i, p) in ffn.params.iter().enumerate() {
        let arg_expr = match target {
            WrapperTarget::CTarget => format!("arg_{i}"),
            WrapperTarget::NativeThunk { .. } => {
                if matches!(p.schema, FfiSchema::F64 { .. }) {
                    format!("ril_u64_to_f64(args[{i}])")
                } else {
                    format!("args[{i}]")
                }
            }
        };

        match &p.schema {
            FfiSchema::Buffer { elem } => {
                let elem_c = reg.value_c_type(elem)?;
                let is_raw = buffer_elem_is_raw_c(elem);
                let hdr_var = format!("_buf_hdr_{i}");
                let _ = writeln!(
                    out,
                    "    {sys_buf_ty} *{hdr_var} = ({sys_buf_ty} *)ril_decode_ptr({arg_expr});"
                );
                let _ = writeln!(
                    out,
                    "    size_t _buf_len_{i} = ({hdr_var} != NULL) ? {hdr_var}->len : 0u;"
                );

                if p.mode == FfiMode::Mut && call_infallible && is_raw {
                    let slice_ty = reg.mut_slice_c_type(elem)?;
                    let _ = writeln!(
                        out,
                        "    {slice_ty} _c_arg_{i} = {{ ({hdr_var} != NULL) ? ({elem_c} *)(void *){hdr_var}->ptr : NULL, _buf_len_{i} }};"
                    );
                    call_args.push(format!("_c_arg_{i}"));
                } else if p.mode == FfiMode::Mut {
                    let slice_ty = reg.mut_slice_c_type(elem)?;
                    let sh_var = format!("_buf_shadow_{i}");
                    uses_fail_label = true;
                    let _ = writeln!(out, "    if (_buf_len_{i} > 0u) {{");
                    let _ = writeln!(
                        out,
                        "        {sh_var} = ({elem_c} *)malloc(_buf_len_{i} * sizeof({elem_c}));"
                    );
                    let _ = writeln!(
                        out,
                        "        if ({sh_var} == NULL) {{ fault.tag = RIL_FAULT_OUT_OF_MEMORY; fault.host_code = 0; goto _ffi_fail; }}"
                    );
                    if is_raw {
                        let _ = writeln!(
                            out,
                            "        memcpy({sh_var}, {hdr_var}->ptr, _buf_len_{i} * sizeof({elem_c}));"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "        const uint64_t *_raw_in_{i} = (const uint64_t *)(const void *){hdr_var}->ptr;"
                        );
                        let _ = writeln!(
                            out,
                            "        for (size_t _bi = 0; _bi < _buf_len_{i}; _bi++) {{"
                        );
                        emit_ril_to_c(
                            elem,
                            &format!("_raw_in_{i}[_bi]"),
                            &format!("{sh_var}[_bi]"),
                            false,
                            "            ",
                            i * 10 + 1,
                            out,
                        )?;
                        let _ = writeln!(out, "        }}");
                    }
                    let _ = writeln!(out, "    }}");
                    let _ = writeln!(
                        out,
                        "    {slice_ty} _c_arg_{i} = {{ {sh_var}, _buf_len_{i} }};"
                    );
                    call_args.push(format!("_c_arg_{i}"));

                    // Post-call validation of every mutated element.
                    let mut val_code = String::new();
                    let mut elem_check = String::new();
                    emit_validate_c_value(
                        elem,
                        &format!("{sh_var}[_vi]"),
                        "_ffi_fail",
                        "        ",
                        i * 10 + 2,
                        &mut elem_check,
                    );
                    if !elem_check.is_empty() {
                        let _ = writeln!(
                            val_code,
                            "    for (size_t _vi = 0; _vi < _buf_len_{i}; _vi++) {{"
                        );
                        val_code.push_str(&elem_check);
                        let _ = writeln!(val_code, "    }}");
                    }

                    // Atomic commit back to original Sys::Buffer on full success.
                    let mut commit_code = String::new();
                    let _ = writeln!(
                        commit_code,
                        "    if ({sh_var} != NULL && {hdr_var} != NULL) {{"
                    );
                    if is_raw {
                        let _ = writeln!(
                            commit_code,
                            "        memcpy({hdr_var}->ptr, {sh_var}, _buf_len_{i} * sizeof({elem_c}));"
                        );
                    } else {
                        let _ = writeln!(
                            commit_code,
                            "        uint64_t *_raw_out_{i} = (uint64_t *)(void *){hdr_var}->ptr;"
                        );
                        let _ = writeln!(
                            commit_code,
                            "        for (size_t _ci = 0; _ci < _buf_len_{i}; _ci++) {{"
                        );
                        emit_c_to_ril(
                            program,
                            elem,
                            &format!("{sh_var}[_ci]"),
                            &format!("_raw_out_{i}[_ci]"),
                            handle_shape,
                            "            ",
                            i * 10 + 3,
                            &mut commit_code,
                        )?;
                        let _ = writeln!(commit_code, "        }}");
                    }
                    let _ = writeln!(commit_code, "    }}");

                    let free_code = format!("    free({sh_var});\n");
                    cleanups.push(TransactionalCleanup {
                        validate_code: val_code,
                        commit_code,
                        free_code,
                    });
                } else {
                    let slice_ty = reg.value_c_type(&p.schema)?;
                    if is_raw {
                        let _ = writeln!(
                            out,
                            "    {slice_ty} _c_arg_{i} = {{ ({hdr_var} != NULL) ? (const {elem_c} *)(const void *){hdr_var}->ptr : NULL, _buf_len_{i} }};"
                        );
                    } else {
                        let tmp_var = format!("_buf_tmp_{i}");
                        uses_fail_label = true;
                        let _ = writeln!(out, "    if (_buf_len_{i} > 0u) {{");
                        let _ = writeln!(
                            out,
                            "        {tmp_var} = ({elem_c} *)malloc(_buf_len_{i} * sizeof({elem_c}));"
                        );
                        let _ = writeln!(
                            out,
                            "        if ({tmp_var} == NULL) {{ fault.tag = RIL_FAULT_OUT_OF_MEMORY; fault.host_code = 0; goto _ffi_fail; }}"
                        );
                        let _ = writeln!(
                            out,
                            "        const uint64_t *_raw_in_{i} = (const uint64_t *)(const void *){hdr_var}->ptr;"
                        );
                        let _ = writeln!(
                            out,
                            "        for (size_t _bi = 0; _bi < _buf_len_{i}; _bi++) {{"
                        );
                        emit_ril_to_c(
                            elem,
                            &format!("_raw_in_{i}[_bi]"),
                            &format!("{tmp_var}[_bi]"),
                            false,
                            "            ",
                            i * 10 + 1,
                            out,
                        )?;
                        let _ = writeln!(out, "        }}");
                        let _ = writeln!(out, "    }}");
                        let _ = writeln!(
                            out,
                            "    {slice_ty} _c_arg_{i} = {{ {tmp_var}, _buf_len_{i} }};"
                        );
                        cleanups.push(TransactionalCleanup {
                            validate_code: String::new(),
                            commit_code: String::new(),
                            free_code: format!("    free({tmp_var});\n"),
                        });
                    }
                    call_args.push(format!("_c_arg_{i}"));
                }
            }
            FfiSchema::Array {
                elem,
                fixed_len: Some(n),
                ..
            } => {
                let elem_c = reg.value_c_type(elem)?;
                let sh_var = format!("_arr_shadow_{i}");
                let _ = writeln!(out, "    {elem_c} {sh_var}[{}];", (*n).max(1));
                let _ = writeln!(out, "    memset({sh_var}, 0, sizeof({sh_var}));");
                let _ = writeln!(
                    out,
                    "    if (({arg_expr}) != 0 && (({arg_expr}) & 7u) == 0) {{"
                );
                if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                    let _ = writeln!(
                        out,
                        "        const {f64_vec_ty} *_av_{i} = (const {f64_vec_ty} *)(uintptr_t)({arg_expr});"
                    );
                    let _ = writeln!(
                        out,
                        "        size_t _an_{i} = _av_{i}->len < {n}u ? _av_{i}->len : {n}u;"
                    );
                    let _ = writeln!(
                        out,
                        "        if (_an_{i} > 0u) memcpy({sh_var}, _av_{i}->ptr, _an_{i} * sizeof(double));"
                    );
                } else {
                    let _ = writeln!(
                        out,
                        "        const {raw_vec_ty} *_av_{i} = (const {raw_vec_ty} *)(uintptr_t)({arg_expr});"
                    );
                    let _ = writeln!(
                        out,
                        "        size_t _an_{i} = _av_{i}->len < {n}u ? _av_{i}->len : {n}u;"
                    );
                    let _ = writeln!(out, "        for (size_t _ai = 0; _ai < _an_{i}; _ai++) {{");
                    emit_ril_to_c(
                        elem,
                        &format!("_av_{i}->ptr[_ai]"),
                        &format!("{sh_var}[_ai]"),
                        false,
                        "            ",
                        i * 10 + 1,
                        out,
                    )?;
                    let _ = writeln!(out, "        }}");
                }
                let _ = writeln!(out, "    }}");
                if p.mode == FfiMode::Mut {
                    let slice_ty = reg.mut_slice_c_type(elem)?;
                    let _ = writeln!(out, "    {slice_ty} _c_arg_{i} = {{ {sh_var}, {n}u }};");
                    call_args.push(format!("_c_arg_{i}"));
                    let mut val_code = String::new();
                    let mut elem_check = String::new();
                    emit_validate_c_value(
                        elem,
                        &format!("{sh_var}[_vi]"),
                        "_ffi_fail",
                        "        ",
                        i * 10 + 2,
                        &mut elem_check,
                    );
                    if !elem_check.is_empty() {
                        uses_fail_label = true;
                        let _ =
                            writeln!(val_code, "    for (size_t _vi = 0; _vi < {n}u; _vi++) {{");
                        val_code.push_str(&elem_check);
                        let _ = writeln!(val_code, "    }}");
                    }
                    let mut commit_code = String::new();
                    let _ = writeln!(
                        commit_code,
                        "    if (({arg_expr}) != 0 && (({arg_expr}) & 7u) == 0) {{"
                    );
                    if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                        let _ = writeln!(
                            commit_code,
                            "        {f64_vec_ty} *_avc_{i} = ({f64_vec_ty} *)(uintptr_t)({arg_expr});"
                        );
                        let _ = writeln!(
                            commit_code,
                            "        size_t _anc_{i} = _avc_{i}->len < {n}u ? _avc_{i}->len : {n}u;"
                        );
                        let _ = writeln!(
                            commit_code,
                            "        if (_anc_{i} > 0u) memcpy(_avc_{i}->ptr, {sh_var}, _anc_{i} * sizeof(double));"
                        );
                    } else {
                        let _ = writeln!(
                            commit_code,
                            "        {raw_vec_ty} *_avc_{i} = ({raw_vec_ty} *)(uintptr_t)({arg_expr});"
                        );
                        let _ = writeln!(
                            commit_code,
                            "        size_t _anc_{i} = _avc_{i}->len < {n}u ? _avc_{i}->len : {n}u;"
                        );
                        let _ = writeln!(
                            commit_code,
                            "        for (size_t _ci = 0; _ci < _anc_{i}; _ci++) {{"
                        );
                        emit_c_to_ril(
                            program,
                            elem,
                            &format!("{sh_var}[_ci]"),
                            &format!("_avc_{i}->ptr[_ci]"),
                            handle_shape,
                            "            ",
                            i * 10 + 3,
                            &mut commit_code,
                        )?;
                        let _ = writeln!(commit_code, "        }}");
                    }
                    let _ = writeln!(commit_code, "    }}");
                    cleanups.push(TransactionalCleanup {
                        validate_code: val_code,
                        commit_code,
                        free_code: String::new(),
                    });
                } else {
                    let slice_ty = reg.value_c_type(&p.schema)?;
                    let _ = writeln!(out, "    {slice_ty} _c_arg_{i} = {{ {sh_var}, {n}u }};");
                    call_args.push(format!("_c_arg_{i}"));
                }
            }
            FfiSchema::Record { fields, .. } => {
                let rec_ty = reg.value_c_type(&p.schema)?;
                let _ = writeln!(out, "    {rec_ty} _c_arg_{i};");
                let _ = writeln!(out, "    memset(&_c_arg_{i}, 0, sizeof(_c_arg_{i}));");
                emit_ril_to_c(
                    &p.schema,
                    &arg_expr,
                    &format!("_c_arg_{i}"),
                    false,
                    "    ",
                    i * 10 + 1,
                    out,
                )?;
                match p.mode {
                    FfiMode::Mut => {
                        call_args.push(format!("&_c_arg_{i}"));
                        let mut val_code = String::new();
                        emit_validate_c_value(
                            &p.schema,
                            &format!("_c_arg_{i}"),
                            "_ffi_fail",
                            "    ",
                            i * 10 + 2,
                            &mut val_code,
                        );
                        if !val_code.is_empty() {
                            uses_fail_label = true;
                        }
                        let mut commit_code = String::new();
                        for (fi, f) in fields.iter().enumerate() {
                            let fv = format!("_rc_{i}_{fi}");
                            let _ = writeln!(commit_code, "    uint64_t {fv} = RIL_TAG_UNIT;");
                            let fexpr = format!("_c_arg_{i}.{}", sanitize_ident(&f.name));
                            if matches!(f.schema, FfiSchema::F64 { .. }) {
                                let _ =
                                    writeln!(commit_code, "    {fv} = ril_f64_to_u64({fexpr});");
                            } else {
                                emit_c_to_ril(
                                    program,
                                    &f.schema,
                                    &fexpr,
                                    &fv,
                                    handle_shape,
                                    "    ",
                                    i * 10 + 3,
                                    &mut commit_code,
                                )?;
                            }
                            let _ = writeln!(
                                commit_code,
                                "    ril_ffi_store_field(rt, {arg_expr}, {fi}u, {fv});"
                            );
                        }
                        cleanups.push(TransactionalCleanup {
                            validate_code: val_code,
                            commit_code,
                            free_code: String::new(),
                        });
                    }
                    FfiMode::Ref => {
                        call_args.push(format!("&_c_arg_{i}"));
                    }
                    FfiMode::Plain | FfiMode::Shared => {
                        call_args.push(format!("_c_arg_{i}"));
                    }
                }
            }
            _ => {
                let pty = reg.value_c_type(&p.schema)?;
                let _ = writeln!(out, "    {pty} _c_arg_{i};");
                emit_ril_to_c(
                    &p.schema,
                    &arg_expr,
                    &format!("_c_arg_{i}"),
                    matches!(p.schema, FfiSchema::F64 { .. }),
                    "    ",
                    i * 10 + 1,
                    out,
                )?;
                call_args.push(format!("_c_arg_{i}"));
            }
        }
    }

    // 2. Call the foreign C function (setting active rt for handle-table helpers on `--target c`).
    let c_sym = sanitize_ident(&ffn.symbol);
    if matches!(target, WrapperTarget::CTarget) {
        let _ = writeln!(out, "    ril_active_ffi_rt = rt;");
    }
    let ret_c_ty = reg.return_c_type(&ffn.result)?;
    if ret_c_ty == "void" {
        let _ = writeln!(out, "    {c_sym}({});", call_args.join(", "));
    } else {
        let _ = writeln!(
            out,
            "    {ret_c_ty} _c_ret = {c_sym}({});",
            call_args.join(", ")
        );
    }

    // 3. Validate return value and all transactional `mut` shadows.
    let mut post_val = String::new();
    match &ffn.result {
        FfiSchema::Result {
            ok,
            is_ffi_fault: true,
            ..
        } => {
            uses_fail_label = true;
            let _ = writeln!(
                post_val,
                "    if (!_c_ret.ok) {{ fault = _c_ret.fault; goto _ffi_fail; }}"
            );
            emit_validate_c_value(ok, "_c_ret.value", "_ffi_fail", "    ", 100, &mut post_val);
        }
        FfiSchema::Unit => {}
        other => {
            emit_validate_c_value(other, "_c_ret", "_ffi_fail", "    ", 100, &mut post_val);
            if post_val.contains("goto _ffi_fail") {
                uses_fail_label = true;
            }
        }
    }
    out.push_str(&post_val);
    for c in &cleanups {
        if c.validate_code.contains("goto _ffi_fail") {
            uses_fail_label = true;
        }
        out.push_str(&c.validate_code);
    }

    // 4. All validations passed -> atomically commit `mut` shadows, free temps, marshal return!
    for c in &cleanups {
        out.push_str(&c.commit_code);
        out.push_str(&c.free_code);
    }
    if matches!(target, WrapperTarget::CTarget) {
        let _ = writeln!(out, "    ril_active_ffi_rt = _prev_ffi_rt;");
    }

    match &ffn.result {
        FfiSchema::Result {
            ok,
            is_ffi_fault: true,
            ..
        } => {
            let _ = writeln!(out, "    uint64_t _ok_val = RIL_TAG_UNIT;");
            emit_c_to_ril(
                program,
                ok,
                "_c_ret.value",
                "_ok_val",
                handle_shape,
                "    ",
                200,
                out,
            )?;
            let _ = writeln!(out, "    return ril_ffi_make_ok(rt, _ok_val);");
        }
        FfiSchema::F64 { .. } => match target {
            WrapperTarget::CTarget => {
                let _ = writeln!(out, "    return _c_ret;");
            }
            WrapperTarget::NativeThunk { .. } => {
                let _ = writeln!(out, "    return ril_f64_to_u64(_c_ret);");
            }
        },
        FfiSchema::Unit => {
            let _ = writeln!(out, "    return RIL_TAG_UNIT;");
        }
        other => {
            let _ = writeln!(out, "    uint64_t _ret_val = RIL_TAG_UNIT;");
            emit_c_to_ril(
                program,
                other,
                "_c_ret",
                "_ret_val",
                handle_shape,
                "    ",
                200,
                out,
            )?;
            let _ = writeln!(out, "    return _ret_val;");
        }
    }

    // 5. Rollback path on host error, OOM, or boundary validation violation.
    if uses_fail_label {
        let _ = writeln!(out, "_ffi_fail:");
        for c in &cleanups {
            out.push_str(&c.free_code);
        }
        if matches!(target, WrapperTarget::CTarget) {
            let _ = writeln!(out, "    ril_active_ffi_rt = _prev_ffi_rt;");
        }
        if ffn.returns_ffi_fault {
            let _ = writeln!(out, "    return ril_ffi_make_fault_err(rt, fault);");
        } else {
            let _ = writeln!(
                out,
                "    fprintf(stderr, \"FFI boundary violation in `{}`: %s (code %d)\\n\", ril_ffi_fault_name(fault.tag), (int)fault.host_code);",
                ffn.symbol
            );
            let _ = writeln!(out, "    exit(1);");
            if ret_is_f64 && matches!(target, WrapperTarget::CTarget) {
                let _ = writeln!(out, "    return 0.0;");
            } else {
                let _ = writeln!(out, "    return RIL_TAG_UNIT;");
            }
        }
    }

    let _ = writeln!(out, "}}");
    Ok(())
}
