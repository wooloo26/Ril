//! FFI schema JS serialization, companion host module resolution, and `*.decl.d.ts` emission.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use lang_mir::{FfiLiteral, FfiMode, FfiSchema, ForeignFn};

pub(crate) fn mode_str(mode: FfiMode) -> &'static str {
    match mode {
        FfiMode::Plain => "plain",
        FfiMode::Ref => "ref",
        FfiMode::Mut => "mut",
        FfiMode::Shared => "shared",
    }
}

/// Resolves the companion JS ESM import specifier for a `ForeignFn`.
///
/// If a module specifier string (`use js "..." as Name`) is specified, that specifier is used verbatim.
/// Otherwise `foo/bar.ril` resolves to `./bar.ffi.js` (or relative to `ffi_module_base`).
pub(crate) fn resolve_ffi_specifier(ffn: &ForeignFn, ffi_module_base: Option<&str>) -> String {
    if let Some(override_spec) = &ffn.module_override {
        return override_spec.clone();
    }
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    if let Some(base) = ffi_module_base {
        let base_path = Path::new(base);
        if let Ok(rel) = src.strip_prefix(base_path)
            && let Some(parent) = rel.parent()
            && !parent.as_os_str().is_empty()
        {
            let p = parent.to_string_lossy().replace('\\', "/");
            return format!("./{p}/{stem}.ffi.js");
        }
    }
    format!("./{stem}.ffi.js")
}

/// Returns the companion TypeScript contract filename (e.g. `window.decl.d.ts`).
pub(crate) fn contract_file_name(ffn: &ForeignFn) -> String {
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    format!("{stem}.decl.d.ts")
}

pub(crate) fn classify_buffer_scalar(elem: &FfiSchema) -> Option<&'static str> {
    match elem {
        FfiSchema::F32 { .. } => Some("f32"),
        FfiSchema::F64 { .. } => Some("f64"),
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(0), Some(255)) => Some("u8"),
            (Some(-128), Some(127)) => Some("i8"),
            (Some(0), Some(65_535)) => Some("u16"),
            (Some(-32_768), Some(32_767)) => Some("i16"),
            (Some(0), Some(4_294_967_295)) => Some("u32"),
            (Some(-2_147_483_648), Some(2_147_483_647)) => Some("i32"),
            (Some(0), Some(18_446_744_073_709_551_615)) => Some("u64"),
            (Some(-9_223_372_036_854_775_808), Some(9_223_372_036_854_775_807)) => Some("i64"),
            _ => None,
        },
        _ => None,
    }
}

fn ts_typed_array_name(scalar: &str) -> &'static str {
    match scalar {
        "u8" => "Uint8Array",
        "i8" => "Int8Array",
        "u16" => "Uint16Array",
        "i16" => "Int16Array",
        "u32" => "Uint32Array",
        "i32" => "Int32Array",
        "u64" => "BigUint64Array",
        "i64" => "BigInt64Array",
        "f32" => "Float32Array",
        "f64" => "Float64Array",
        _ => "Uint8Array",
    }
}

/// Serializes an `FfiSchema` into a JS literal expression consumed by `@ril/runtime/ffi`.
pub(crate) fn emit_schema_js(schema: &FfiSchema, out: &mut String) {
    match schema {
        FfiSchema::Unit => out.push_str("{ kind: \"unit\" }"),
        FfiSchema::Bool => out.push_str("{ kind: \"bool\" }"),
        FfiSchema::Int {
            min,
            max,
            safe_js_number,
        } => {
            out.push_str("{ kind: \"int\", min: ");
            match min {
                Some(n) => {
                    let _ = write!(out, "{n}n");
                }
                None => out.push_str("null"),
            }
            out.push_str(", max: ");
            match max {
                Some(n) => {
                    let _ = write!(out, "{n}n");
                }
                None => out.push_str("null"),
            }
            let _ = write!(out, ", safeJsNumber: {safe_js_number} }}");
        }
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
        } => {
            let _ = write!(
                out,
                "{{ kind: \"f64\", finite: {finite}, nonNan: {non_nan}, min: "
            );
            match min {
                Some(v) => emit_js_f64(*v, out),
                None => out.push_str("null"),
            }
            out.push_str(", max: ");
            match max {
                Some(v) => emit_js_f64(*v, out),
                None => out.push_str("null"),
            }
            out.push_str(" }");
        }
        FfiSchema::Str => out.push_str("{ kind: \"str\" }"),
        FfiSchema::Bytes => out.push_str("{ kind: \"bytes\" }"),
        FfiSchema::Handle { name } => {
            let _ = write!(
                out,
                "{{ kind: \"handle\", name: {} }}",
                serde_json::to_string(name).unwrap_or_else(|_| "\"Handle\"".to_owned())
            );
        }
        FfiSchema::OwnedHandle { tag } => {
            let _ = write!(
                out,
                "{{ kind: \"opaque\", name: {} }}",
                serde_json::to_string(tag).unwrap_or_else(|_| "\"OwnedHandle\"".to_owned())
            );
        }
        FfiSchema::Opaque { name } => {
            let _ = write!(
                out,
                "{{ kind: \"opaque\", name: {} }}",
                serde_json::to_string(name).unwrap_or_else(|_| "\"Opaque\"".to_owned())
            );
        }
        FfiSchema::Option {
            inner,
            flatten_null,
        } => {
            let _ = write!(
                out,
                "{{ kind: \"option\", flattenNull: {flatten_null}, inner: "
            );
            emit_schema_js(inner, out);
            out.push_str(" }");
        }
        FfiSchema::Buffer { elem } => {
            if let Some(scalar) = classify_buffer_scalar(elem) {
                let _ = write!(out, "{{ kind: \"buffer\", elemKind: \"{scalar}\" }}");
            } else {
                out.push_str("{ kind: \"opaque\", name: \"Sys::Buffer\" }");
            }
        }
        FfiSchema::Result {
            ok,
            err,
            is_ffi_error,
            ..
        } => {
            let _ = write!(out, "{{ kind: \"result\", isFfiError: {is_ffi_error}, ok: ");
            emit_schema_js(ok, out);
            out.push_str(", err: ");
            emit_schema_js(err, out);
            out.push_str(" }");
        }
        FfiSchema::Array {
            elem,
            elem_mode,
            fixed_len,
        } => {
            out.push_str("{ kind: \"array\", elemMode: ");
            let _ = write!(out, "\"{}\", fixedLen: ", mode_str(*elem_mode));
            match fixed_len {
                Some(n) => {
                    let _ = write!(out, "{n}");
                }
                None => out.push_str("null"),
            }
            out.push_str(", elem: ");
            emit_schema_js(elem, out);
            out.push_str(" }");
        }
        FfiSchema::Tuple(elems) => {
            out.push_str("{ kind: \"tuple\", elems: [");
            for (i, el) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                emit_schema_js(el, out);
            }
            out.push_str("] }");
        }
        FfiSchema::Map { key, val, val_mode } => {
            let _ = write!(
                out,
                "{{ kind: \"map\", valMode: \"{}\", key: ",
                mode_str(*val_mode)
            );
            emit_schema_js(key, out);
            out.push_str(", val: ");
            emit_schema_js(val, out);
            out.push_str(" }");
        }
        FfiSchema::Record {
            shape_id,
            name,
            fields,
            acyclic,
            ..
        } => {
            let name_json = match name {
                Some(n) => serde_json::to_string(n).unwrap_or_else(|_| "null".to_owned()),
                None => "null".to_owned(),
            };
            let _ = write!(
                out,
                "{{ kind: \"record\", shapeId: {shape_id}, name: {name_json}, acyclic: {acyclic}, fields: ["
            );
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let fname = serde_json::to_string(&f.name).unwrap_or_else(|_| "\"\"".to_owned());
                let _ = write!(
                    out,
                    "{{ name: {fname}, slotVar: {}, mode: \"{}\", schema: ",
                    f.slot_var,
                    mode_str(f.mode)
                );
                emit_schema_js(&f.schema, out);
                out.push_str(" }");
            }
            out.push_str("] }");
        }
        FfiSchema::Sum {
            name,
            variants,
            acyclic,
        } => {
            let name_json = serde_json::to_string(name).unwrap_or_else(|_| "\"Sum\"".to_owned());
            let _ = write!(
                out,
                "{{ kind: \"sum\", name: {name_json}, acyclic: {acyclic}, variants: ["
            );
            for (i, v) in variants.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let tname = serde_json::to_string(&v.tag).unwrap_or_else(|_| "\"\"".to_owned());
                let _ = write!(out, "{{ tag: {tname}, tagId: {}, payloads: [", v.tag_id);
                for (j, p) in v.payloads.iter().enumerate() {
                    if j > 0 {
                        out.push_str(", ");
                    }
                    emit_schema_js(p, out);
                }
                out.push_str("] }");
            }
            out.push_str("] }");
        }
        FfiSchema::LiteralUnion(lits) => {
            out.push_str("{ kind: \"litUnion\", lits: [");
            for (i, lit) in lits.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                match lit {
                    FfiLiteral::Bool(b) => {
                        let _ = write!(out, "{{ t: \"bool\", v: {b} }}");
                    }
                    FfiLiteral::Int(n) => {
                        let _ = write!(out, "{{ t: \"int\", v: {n} }}");
                    }
                    FfiLiteral::Str(s) => {
                        let sj = serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned());
                        let _ = write!(out, "{{ t: \"str\", v: {sj} }}");
                    }
                }
            }
            out.push_str("] }");
        }
        FfiSchema::Callable {
            params,
            result,
            is_async,
            shared,
            ..
        } => {
            let _ = write!(
                out,
                "{{ kind: \"callable\", isAsync: {is_async}, shared: {shared}, params: ["
            );
            for (i, (pmode, pschema)) in params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "[\"{}\", ", mode_str(*pmode));
                emit_schema_js(pschema, out);
                out.push(']');
            }
            out.push_str("], result: ");
            emit_schema_js(result, out);
            out.push_str(" }");
        }
        FfiSchema::Any => out.push_str("{ kind: \"any\" }"),
    }
}

pub(crate) fn emit_js_f64(v: f64, out: &mut String) {
    if v.is_nan() {
        out.push_str("NaN");
    } else if v.is_infinite() {
        if v.is_sign_negative() {
            out.push_str("-Infinity");
        } else {
            out.push_str("Infinity");
        }
    } else if v == 0.0 && v.is_sign_negative() {
        out.push_str("-0");
    } else {
        let _ = write!(out, "{v:?}");
    }
}

/// Renders a TypeScript type expression for an `FfiSchema` + access mode.
pub(crate) fn schema_to_ts(schema: &FfiSchema, mode: FfiMode, for_return: bool) -> String {
    match schema {
        FfiSchema::Unit => "void".to_owned(),
        FfiSchema::Bool => "boolean".to_owned(),
        FfiSchema::Int { safe_js_number, .. } => {
            if *safe_js_number {
                "number".to_owned()
            } else {
                "bigint".to_owned()
            }
        }
        FfiSchema::F32 { .. } | FfiSchema::F64 { .. } => "number".to_owned(),
        FfiSchema::Str => "string".to_owned(),
        FfiSchema::Bytes => {
            if for_return {
                "Uint8Array | TransferredBytes".to_owned()
            } else {
                "Uint8Array".to_owned()
            }
        }
        FfiSchema::Handle { name } => {
            let escaped = serde_json::to_string(name).unwrap_or_else(|_| "\"Handle\"".to_owned());
            format!("RilHandle<{escaped}>")
        }
        FfiSchema::OwnedHandle { tag } => {
            let escaped =
                serde_json::to_string(tag).unwrap_or_else(|_| "\"OwnedHandle\"".to_owned());
            format!("RilOpaque<{escaped}>")
        }
        FfiSchema::Opaque { name } => {
            let escaped = serde_json::to_string(name).unwrap_or_else(|_| "\"Opaque\"".to_owned());
            format!("RilOpaque<{escaped}>")
        }
        FfiSchema::LiteralUnion(lits) => lits
            .iter()
            .map(|l| match l {
                FfiLiteral::Bool(b) => b.to_string(),
                FfiLiteral::Int(n) => n.to_string(),
                FfiLiteral::Str(s) => {
                    serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned())
                }
            })
            .collect::<Vec<_>>()
            .join(" | "),
        FfiSchema::Option {
            inner,
            flatten_null,
        } => {
            let inner_ts = schema_to_ts(inner, mode, for_return);
            if *flatten_null {
                format!("({inner_ts}) | null")
            } else {
                format!(
                    "{{ readonly tag: \"None\" }} | {{ readonly tag: \"Some\"; readonly value: {inner_ts} }}"
                )
            }
        }
        FfiSchema::Buffer { elem } => {
            if let Some(scalar) = classify_buffer_scalar(elem) {
                ts_typed_array_name(scalar).to_owned()
            } else {
                "RilOpaque<\"Sys::Buffer\">".to_owned()
            }
        }
        FfiSchema::Result {
            ok,
            err,
            is_ffi_error,
            ..
        } => {
            let ok_ts = schema_to_ts(ok, FfiMode::Plain, for_return);
            if *is_ffi_error && for_return {
                // Host functions returning Result<T, Ffi::Error> simply return T or throw!
                ok_ts
            } else {
                let err_ts = schema_to_ts(err, FfiMode::Plain, for_return);
                format!(
                    "{{ readonly ok: true; readonly value: {ok_ts} }} | {{ readonly ok: false; readonly error: {err_ts} }}"
                )
            }
        }
        FfiSchema::Array {
            elem, elem_mode, ..
        } => {
            let writable = matches!(mode, FfiMode::Mut | FfiMode::Shared);
            let inner = schema_to_ts(elem, if writable { *elem_mode } else { mode }, for_return);
            if writable {
                format!("Array<{inner}>")
            } else {
                format!("ReadonlyArray<{inner}>")
            }
        }
        FfiSchema::Tuple(elems) => {
            let parts: Vec<String> = elems
                .iter()
                .map(|e| schema_to_ts(e, mode, for_return))
                .collect();
            format!("readonly [{}]", parts.join(", "))
        }
        FfiSchema::Map { key, val, val_mode } => {
            let writable = matches!(mode, FfiMode::Mut | FfiMode::Shared);
            let k = schema_to_ts(key, FfiMode::Plain, for_return);
            let v = schema_to_ts(val, if writable { *val_mode } else { mode }, for_return);
            if writable {
                format!("Map<{k}, {v}>")
            } else {
                format!("ReadonlyMap<{k}, {v}>")
            }
        }
        FfiSchema::Record { fields, .. } => {
            let writable = matches!(mode, FfiMode::Mut | FfiMode::Shared);
            let parts: Vec<String> = fields
                .iter()
                .map(|f| {
                    let ro = if writable && f.slot_var {
                        ""
                    } else {
                        "readonly "
                    };
                    let ft =
                        schema_to_ts(&f.schema, if writable { f.mode } else { mode }, for_return);
                    format!("{ro}{}: {ft}", f.name)
                })
                .collect();
            format!("{{ {} }}", parts.join("; "))
        }
        FfiSchema::Sum { variants, .. } => variants
            .iter()
            .map(|v| {
                let tag = serde_json::to_string(&v.tag).unwrap_or_else(|_| "\"\"".to_owned());
                if v.payloads.is_empty() {
                    format!("{{ readonly tag: {tag} }}")
                } else if v.payloads.len() == 1 {
                    let pt = v.payloads.first().map_or_else(
                        || "unknown".to_owned(),
                        |p| schema_to_ts(p, mode, for_return),
                    );
                    format!("{{ readonly tag: {tag}; readonly value: {pt} }}")
                } else {
                    let pts: Vec<String> = v
                        .payloads
                        .iter()
                        .map(|p| schema_to_ts(p, mode, for_return))
                        .collect();
                    format!(
                        "{{ readonly tag: {tag}; readonly value: readonly [{}] }}",
                        pts.join(", ")
                    )
                }
            })
            .collect::<Vec<_>>()
            .join(" | "),
        FfiSchema::Callable {
            params,
            result,
            is_async,
            ..
        } => {
            let ps: Vec<String> = params
                .iter()
                .enumerate()
                .map(|(i, (m, s))| format!("arg{i}: {}", schema_to_ts(s, *m, false)))
                .collect();
            let ret = schema_to_ts(result, FfiMode::Plain, true);
            let full_ret = if *is_async {
                format!("Promise<{ret}>")
            } else {
                ret
            };
            format!("({}) => {full_ret}", ps.join(", "))
        }
        FfiSchema::Any => "unknown".to_owned(),
    }
}

/// Generates `*.decl.d.ts` files grouped by companion source module.
pub(crate) fn emit_ffi_contracts(foreign_fns: &[ForeignFn]) -> Vec<(String, String)> {
    let mut grouped: BTreeMap<String, Vec<&ForeignFn>> = BTreeMap::new();
    for ffn in foreign_fns {
        grouped
            .entry(contract_file_name(ffn))
            .or_default()
            .push(ffn);
    }

    let mut out = Vec::with_capacity(grouped.len());
    for (file_name, fns) in grouped {
        let mut ts = String::new();
        ts.push_str("// Auto-generated by Ril compiler. Do not edit by hand.\n");
        ts.push_str("// Verify your companion *.ffi.ts satisfies this contract via `implements` or `satisfies`.\n\n");
        ts.push_str("export type RilHandle<Name extends string = string> = object & { readonly __rilHandle?: Name };\n");
        ts.push_str("export type RilOpaque<Name extends string = string> = { readonly __rilOpaque: Name };\n");
        ts.push_str("export type TransferredBytes = { readonly __rilTransferredBytes: true };\n\n");
        let mut by_ns: BTreeMap<String, Vec<&ForeignFn>> = BTreeMap::new();
        for ffn in fns {
            let iface_name = if ffn.decl_namespace.is_empty() {
                "FfiContract".to_owned()
            } else {
                format!("{}Contract", ffn.decl_namespace)
            };
            by_ns.entry(iface_name).or_default().push(ffn);
        }
        for (iface_idx, (iface_name, ns_fns)) in by_ns.into_iter().enumerate() {
            if iface_idx > 0 {
                ts.push('\n');
            }
            let _ = writeln!(ts, "export interface {iface_name} {{");
            for ffn in ns_fns {
                let params: Vec<String> = ffn
                    .params
                    .iter()
                    .map(|p| {
                        let mode_comment = match p.mode {
                            FfiMode::Plain => "",
                            FfiMode::Ref => "/* ref */ ",
                            FfiMode::Mut => "/* mut */ ",
                            FfiMode::Shared => "/* ^mut */ ",
                        };
                        format!(
                            "{}: {mode_comment}{}",
                            p.name,
                            schema_to_ts(&p.schema, p.mode, false)
                        )
                    })
                    .collect();
                let ret_inner = schema_to_ts(&ffn.result, FfiMode::Plain, true);
                let ret = if ffn.is_async {
                    format!("Promise<{ret_inner}>")
                } else {
                    ret_inner
                };
                let _ = writeln!(ts, "  {}({}): {ret};", ffn.symbol, params.join(", "));
            }
            ts.push_str("}\n");
        }
        out.push((file_name, ts));
    }
    out
}
