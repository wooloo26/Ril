use std::{collections::BTreeSet, fmt::Write as _};

use lang_mir::{FfiMode, FfiSchema};
use lang_source::diag::Diagnostic;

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

pub(crate) fn int_c_type(min: Option<i128>, max: Option<i128>) -> (&'static str, &'static str) {
    match (min, max) {
        (Some(0), Some(255)) => ("uint8_t", "u8"),
        (Some(-128), Some(127)) => ("int8_t", "i8"),
        (Some(0), Some(65_535)) => ("uint16_t", "u16"),
        (Some(-32_768), Some(32_767)) => ("int16_t", "i16"),
        (Some(0), Some(4_294_967_295)) => ("uint32_t", "u32"),
        (Some(-2_147_483_648), Some(2_147_483_647)) => ("int32_t", "i32"),
        (Some(lo), Some(hi))
            if lo >= 0 && hi > i128::from(i64::MAX) && hi <= i128::from(u64::MAX) =>
        {
            ("uint64_t", "u64")
        }
        _ => ("int64_t", "i64"),
    }
}

/// Returns `true` if a `Sys::Buffer<T>` element type is stored as raw C values (untagged) in memory.
pub(crate) fn buffer_elem_is_raw_c(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::F32 { .. } | FfiSchema::F64 { .. } => true,
        FfiSchema::Int { min, max, .. } => {
            matches!(
                (min, max),
                (Some(0), Some(255))
                    | (Some(-128), Some(127))
                    | (Some(0), Some(65_535))
                    | (Some(-32_768), Some(32_767))
                    | (Some(0), Some(4_294_967_295))
                    | (Some(-2_147_483_648), Some(2_147_483_647))
                    | (Some(0), Some(18_446_744_073_709_551_615))
                    | (
                        Some(-9_223_372_036_854_775_808),
                        Some(9_223_372_036_854_775_807)
                    )
            )
        }
        _ => false,
    }
}

pub(super) fn format_i64_c(n: i64) -> String {
    if n == i64::MIN {
        "(-INT64_C(9223372036854775807) - 1)".to_owned()
    } else if n < 0 {
        format!("(-INT64_C({}))", n.unsigned_abs())
    } else {
        format!("INT64_C({n})")
    }
}

pub(super) fn format_f64_c(v: f64) -> String {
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

pub(super) fn sum_has_payloads(variants: &[lang_mir::FfiVariant]) -> bool {
    variants.iter().any(|v| !v.payloads.is_empty())
}

pub(super) fn buffer_elem_header_spec(schema: &FfiSchema) -> (u32, u16) {
    match schema {
        FfiSchema::F32 { .. } => (4, 6),
        FfiSchema::F64 { .. } => (8, 2),
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(0), Some(255)) => (1, 0),
            (Some(-128), Some(127)) => (1, 1),
            (Some(0), Some(65_535)) => (2, 0),
            (Some(-32_768), Some(32_767)) => (2, 1),
            (Some(0), Some(4_294_967_295)) => (4, 0),
            (Some(-2_147_483_648), Some(2_147_483_647)) => (4, 1),
            (Some(0), Some(18_446_744_073_709_551_615)) => (8, 4),
            (Some(-9_223_372_036_854_775_808), Some(9_223_372_036_854_775_807)) => (8, 5),
            _ => (8, 1),
        },
        FfiSchema::Record { fields, .. } => ((fields.len().max(1) * 8) as u32, 3),
        _ => (8, 0),
    }
}

/// Returns `true` when post-call C validation can reject a value of `schema`.
pub(super) fn schema_needs_validation(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::Unit | FfiSchema::Handle { .. } => false,
        FfiSchema::Bool | FfiSchema::OwnedHandle { .. } | FfiSchema::Str | FfiSchema::Bytes => true,
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(lo), Some(hi)) => !matches!(
                (lo, hi),
                (0, 255)
                    | (-128, 127)
                    | (0, 65535)
                    | (-32768, 32767)
                    | (0, 4_294_967_295)
                    | (-2_147_483_648, 2_147_483_647)
                    | (0, 18_446_744_073_709_551_615)
                    | (-9_223_372_036_854_775_808, 9_223_372_036_854_775_807)
            ),
            _ => true,
        },
        FfiSchema::F32 {
            finite,
            non_nan,
            min,
            max,
        }
        | FfiSchema::F64 {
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

    fn callback_tag(
        &mut self,
        params: &[(FfiMode, FfiSchema)],
        result: &FfiSchema,
    ) -> Result<String, Diagnostic> {
        let mut parts = vec![self.type_suffix(result)?];
        for (m, s) in params {
            let msuf = self.type_suffix(s)?;
            match m {
                FfiMode::Ref => parts.push(format!("ref_{msuf}")),
                FfiMode::Mut => parts.push(format!("mut_{msuf}")),
                FfiMode::Plain | FfiMode::Shared => parts.push(msuf),
            }
        }
        Ok(parts.join("_"))
    }

    pub(crate) fn type_suffix(&mut self, schema: &FfiSchema) -> Result<String, Diagnostic> {
        Ok(match schema {
            FfiSchema::Unit => "unit".to_owned(),
            FfiSchema::Bool => "bool".to_owned(),
            FfiSchema::Int { min, max, .. } => int_c_type(*min, *max).1.to_owned(),
            FfiSchema::F32 { .. } => "f32".to_owned(),
            FfiSchema::F64 { .. } => "f64".to_owned(),
            FfiSchema::Str => "str".to_owned(),
            FfiSchema::Bytes => "bytes".to_owned(),
            FfiSchema::Handle { .. } => "handle".to_owned(),
            FfiSchema::OwnedHandle { .. } => "owned_handle".to_owned(),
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
            FfiSchema::Sum { name, variants, .. } => {
                if sum_has_payloads(variants) {
                    format!("sum_{}", sanitize_ident(name))
                } else {
                    format!("tag_{}", sanitize_ident(name))
                }
            }
            FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => {
                format!("slice_{}", self.type_suffix(elem)?)
            }
            FfiSchema::Option { inner, .. } => format!("opt_{}", self.type_suffix(inner)?),
            FfiSchema::Result {
                ok,
                is_ffi_fault: true,
                ..
            } => format!("res_{}", self.type_suffix(ok)?),
            FfiSchema::Callable {
                params,
                result,
                zero_capture,
                ..
            } => {
                if *zero_capture {
                    format!("cfn_{}", self.callback_tag(params, result)?)
                } else {
                    format!("cb_{}", self.callback_tag(params, result)?)
                }
            }
            other => {
                let mut diag =
                    Diagnostic::unsupported(format!("unsupported FFI type `{other}` in C11 ABI"));
                if matches!(other, FfiSchema::Tuple(_)) {
                    diag.push_help("C11 FFI and library exports do not support tuple types; use a named record type instead");
                }
                return Err(diag);
            }
        })
    }

    /// Ensures C typedefs exist for `schema` and returns its C value type name.
    pub(crate) fn value_c_type(&mut self, schema: &FfiSchema) -> Result<String, Diagnostic> {
        match schema {
            FfiSchema::Unit => Ok("uint8_t".to_owned()),
            FfiSchema::Bool => Ok("bool".to_owned()),
            FfiSchema::Int { min, max, .. } => Ok(int_c_type(*min, *max).0.to_owned()),
            FfiSchema::F32 { .. } => Ok("float".to_owned()),
            FfiSchema::F64 { .. } => Ok("double".to_owned()),
            FfiSchema::Str => Ok("RilStrView".to_owned()),
            FfiSchema::Bytes => {
                let name = "RilSlice_u8".to_owned();
                let def = format!(
                    "typedef struct {name} {{\n    const uint8_t *ptr;\n    size_t len;\n}} {name};"
                );
                self.register_def(name.clone(), def);
                Ok(name)
            }
            FfiSchema::Handle { .. } => Ok("RilFfiHandle".to_owned()),
            FfiSchema::OwnedHandle { .. } => Ok("RilOwnedHandle".to_owned()),
            FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => {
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
                min_align,
                packed,
                ..
            } => {
                if *sealed {
                    let op_name =
                        format!("RilOpaque_{}", stable_record_tag(name.as_deref(), fields));
                    let byte_size = fields.len().max(1) * 8;
                    let align = min_align.unwrap_or(8).max(8);
                    let def = format!(
                        "typedef struct {op_name} {{\n    _Alignas({align}) uint8_t _opaque[{byte_size}];\n}} {op_name};"
                    );
                    self.register_def(op_name.clone(), def);
                    return Ok(op_name);
                }
                let rec_name = format!("RilRec_{}", stable_record_tag(name.as_deref(), fields));
                if !self.defined.contains(&rec_name) {
                    let mut body = String::new();
                    if *packed {
                        let _ = writeln!(body, "#pragma pack(push, 1)");
                    }
                    let _ = writeln!(body, "typedef struct {rec_name} {{");
                    if fields.is_empty() {
                        if let Some(a) = min_align {
                            let _ = writeln!(body, "    _Alignas({a}) uint8_t _empty;");
                        } else {
                            let _ = writeln!(body, "    uint8_t _empty;");
                        }
                    } else {
                        for (idx, f) in fields.iter().enumerate() {
                            let (fty, array_suffix) = match &f.schema {
                                FfiSchema::Array {
                                    elem,
                                    fixed_len: Some(n),
                                    ..
                                } => (self.value_c_type(elem)?, format!("[{}]", (*n).max(1))),
                                _ => (self.value_c_type(&f.schema)?, String::new()),
                            };
                            let fname = sanitize_ident(&f.name);
                            if idx == 0
                                && let Some(a) = min_align
                            {
                                let _ = writeln!(
                                    body,
                                    "    _Alignas({a}) {fty} {fname}{array_suffix};"
                                );
                            } else {
                                let _ = writeln!(body, "    {fty} {fname}{array_suffix};");
                            }
                        }
                    }
                    let _ = write!(body, "}} {rec_name};");
                    if *packed {
                        let _ = write!(body, "\n#pragma pack(pop)");
                    }
                    self.register_def(rec_name.clone(), body);
                }
                Ok(rec_name)
            }
            FfiSchema::Sum { name, variants, .. } => {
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
                if !sum_has_payloads(variants) {
                    return Ok(enum_name);
                }
                let sum_name = format!("RilSum_{}", sanitize_ident(name));
                if !self.defined.contains(&sum_name) {
                    let mut body = format!("typedef struct {sum_name} {{\n");
                    let _ = writeln!(body, "    {enum_name} tag;");
                    let _ = writeln!(body, "    union {{");
                    for v in variants {
                        if v.payloads.is_empty() {
                            continue;
                        }
                        let vfield = sanitize_ident(&v.tag);
                        let _ = writeln!(body, "        struct {{");
                        for (pi, p) in v.payloads.iter().enumerate() {
                            let pty = self.value_c_type(p)?;
                            let _ = writeln!(body, "            {pty} _{pi};");
                        }
                        let _ = writeln!(body, "        }} {vfield};");
                    }
                    let _ = writeln!(body, "    }} data;");
                    let _ = write!(body, "}} {sum_name};");
                    self.register_def(sum_name.clone(), body);
                }
                Ok(sum_name)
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
            FfiSchema::Callable {
                params,
                result,
                zero_capture,
                ..
            } => {
                let tag = self.callback_tag(params, result)?;
                if *zero_capture {
                    let cfn_name = format!("RilCFn_{tag}");
                    if !self.defined.contains(&cfn_name) {
                        let ret_ty = self.return_c_type(result)?;
                        let mut c_params = Vec::with_capacity(params.len());
                        for (m, s) in params {
                            c_params.push(self.param_c_type(*m, s)?);
                        }
                        let param_list = if c_params.is_empty() {
                            "void".to_owned()
                        } else {
                            c_params.join(", ")
                        };
                        let def = format!("typedef {ret_ty} (*{cfn_name})({param_list});");
                        self.register_def(cfn_name.clone(), def);
                    }
                    Ok(cfn_name)
                } else {
                    let cb_name = format!("RilCb_{tag}");
                    if !self.defined.contains(&cb_name) {
                        let ret_ty = self.return_c_type(result)?;
                        let mut c_params = vec!["void *ctx".to_owned()];
                        for (m, s) in params {
                            c_params.push(self.param_c_type(*m, s)?);
                        }
                        let def = format!(
                            "typedef struct {cb_name} {{\n    {ret_ty} (*fn)({});\n    void *ctx;\n}} {cb_name};",
                            c_params.join(", ")
                        );
                        self.register_def(cb_name.clone(), def);
                    }
                    Ok(cb_name)
                }
            }
            other => {
                let mut diag = Diagnostic::unsupported(format!(
                    "type `{other}` is not supported across `ffi(c)` FFI"
                ));
                if matches!(other, FfiSchema::Tuple(_)) {
                    diag.push_help("C11 FFI and library exports do not support tuple types; use a named record type instead");
                }
                Err(diag)
            }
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
            FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => {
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
