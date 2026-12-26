//! FFI schema Python serialization, companion host module resolution, `*.decl.pyi` Protocol
//! contracts, and library `.pyi` typing stub generation.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::Path;

use lang_mir::{ExportedFn, FfiLiteral, FfiMode, FfiSchema, ForeignFn};

const PY_KEYWORDS: &[&str] = &[
    "False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue",
    "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import",
    "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while",
    "with", "yield",
];

pub(crate) fn escape_py_ident(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len() + 1);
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
    if PY_KEYWORDS.contains(&out.as_str()) {
        out.push('_');
    }
    out
}

pub(crate) fn mode_str(mode: FfiMode) -> &'static str {
    match mode {
        FfiMode::Plain => "plain",
        FfiMode::Ref => "ref",
        FfiMode::Mut => "mut",
        FfiMode::Shared => "shared",
    }
}

/// Resolves companion Python host module import target:
/// - `use py "pkg.mod" as Name` -> `("import", "pkg.mod")`
/// - default for `foo/bar.ril` -> `("file", "bar.ffi.py")`
pub(crate) fn resolve_ffi_specifier(ffn: &ForeignFn) -> (String, String) {
    if let Some(override_spec) = &ffn.module_override {
        return ("import".to_owned(), override_spec.clone());
    }
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    ("file".to_owned(), format!("{stem}.ffi.py"))
}

/// Returns the companion Python typing contract filename (e.g. `audio.decl.pyi`).
pub(crate) fn contract_file_name(ffn: &ForeignFn) -> String {
    let src = Path::new(&ffn.source_file);
    let stem = src.file_stem().and_then(|s| s.to_str()).unwrap_or("module");
    format!("{stem}.decl.pyi")
}

pub(crate) fn py_str_lit(s: &str) -> String {
    serde_json::to_string(s).unwrap_or_else(|_| "\"\"".to_owned())
}

pub(crate) fn emit_py_f64(v: f64, out: &mut String) {
    if v.is_nan() {
        out.push_str("float('nan')");
    } else if v.is_infinite() {
        if v.is_sign_positive() {
            out.push_str("float('inf')");
        } else {
            out.push_str("float('-inf')");
        }
    } else if v == 0.0 && v.is_sign_negative() {
        out.push_str("-0.0");
    } else {
        let s = format!("{v:?}");
        out.push_str(&s);
    }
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

/// Serializes an `FfiSchema` into a Python dict literal consumed by `_ffi_call` / `_wrap_export`.
pub(crate) fn emit_schema_py(schema: &FfiSchema, out: &mut String) {
    match schema {
        FfiSchema::Unit => out.push_str("{'kind': 'unit'}"),
        FfiSchema::Bool => out.push_str("{'kind': 'bool'}"),
        FfiSchema::Int { min, max, .. } => {
            out.push_str("{'kind': 'int', 'min': ");
            match min {
                Some(n) => {
                    let _ = write!(out, "{n}");
                }
                None => out.push_str("None"),
            }
            out.push_str(", 'max': ");
            match max {
                Some(n) => {
                    let _ = write!(out, "{n}");
                }
                None => out.push_str("None"),
            }
            out.push('}');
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
                "{{'kind': 'f64', 'finite': {}, 'non_nan': {}, 'min': ",
                if *finite { "True" } else { "False" },
                if *non_nan { "True" } else { "False" },
            );
            match min {
                Some(v) => emit_py_f64(*v, out),
                None => out.push_str("None"),
            }
            out.push_str(", 'max': ");
            match max {
                Some(v) => emit_py_f64(*v, out),
                None => out.push_str("None"),
            }
            out.push('}');
        }
        FfiSchema::Str => out.push_str("{'kind': 'str'}"),
        FfiSchema::Bytes => out.push_str("{'kind': 'bytes'}"),
        FfiSchema::Handle { name } => {
            let _ = write!(out, "{{'kind': 'handle', 'name': {}}}", py_str_lit(name));
        }
        FfiSchema::OwnedHandle { tag } => {
            let _ = write!(out, "{{'kind': 'opaque', 'name': {}}}", py_str_lit(tag));
        }
        FfiSchema::Opaque { name } => {
            let _ = write!(out, "{{'kind': 'opaque', 'name': {}}}", py_str_lit(name));
        }
        FfiSchema::Buffer { elem } => {
            if let Some(scalar) = classify_buffer_scalar(elem) {
                let _ = write!(out, "{{'kind': 'buffer', 'elem_kind': '{scalar}'}}");
            } else {
                out.push_str("{'kind': 'opaque', 'name': 'Sys::Buffer'}");
            }
        }
        FfiSchema::Option {
            inner,
            flatten_null,
        } => {
            let _ = write!(
                out,
                "{{'kind': 'option', 'flatten_null': {}, 'inner': ",
                if *flatten_null { "True" } else { "False" }
            );
            emit_schema_py(inner, out);
            out.push('}');
        }
        FfiSchema::Result {
            ok,
            err,
            is_ffi_error,
            ..
        } => {
            let _ = write!(
                out,
                "{{'kind': 'result', 'is_ffi_error': {}, 'ok': ",
                if *is_ffi_error { "True" } else { "False" }
            );
            emit_schema_py(ok, out);
            out.push_str(", 'err': ");
            emit_schema_py(err, out);
            out.push('}');
        }
        FfiSchema::Array {
            elem,
            elem_mode,
            fixed_len,
        } => {
            let _ = write!(
                out,
                "{{'kind': 'array', 'elem_mode': '{}', 'fixed_len': ",
                mode_str(*elem_mode)
            );
            match fixed_len {
                Some(n) => {
                    let _ = write!(out, "{n}");
                }
                None => out.push_str("None"),
            }
            out.push_str(", 'elem': ");
            emit_schema_py(elem, out);
            out.push('}');
        }
        FfiSchema::Tuple(elems) => {
            out.push_str("{'kind': 'tuple', 'elems': [");
            for (i, el) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                emit_schema_py(el, out);
            }
            out.push_str("]}");
        }
        FfiSchema::Map { key, val, val_mode } => {
            let _ = write!(
                out,
                "{{'kind': 'map', 'val_mode': '{}', 'key': ",
                mode_str(*val_mode)
            );
            emit_schema_py(key, out);
            out.push_str(", 'val': ");
            emit_schema_py(val, out);
            out.push('}');
        }
        FfiSchema::Record {
            shape_id,
            name,
            fields,
            acyclic,
            ..
        } => {
            let name_py = match name {
                Some(n) => py_str_lit(n),
                None => "None".to_owned(),
            };
            let _ = write!(
                out,
                "{{'kind': 'record', 'shape_id': {shape_id}, 'name': {name_py}, 'acyclic': {}, 'fields': [",
                if *acyclic { "True" } else { "False" }
            );
            for (i, f) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(
                    out,
                    "{{'name': {}, 'slot_var': {}, 'mode': '{}', 'schema': ",
                    py_str_lit(&f.name),
                    if f.slot_var { "True" } else { "False" },
                    mode_str(f.mode)
                );
                emit_schema_py(&f.schema, out);
                out.push('}');
            }
            out.push_str("]}");
        }
        FfiSchema::Sum {
            name,
            variants,
            acyclic,
        } => {
            let _ = write!(
                out,
                "{{'kind': 'sum', 'name': {}, 'acyclic': {}, 'variants': [",
                py_str_lit(name),
                if *acyclic { "True" } else { "False" }
            );
            for (i, v) in variants.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(
                    out,
                    "{{'tag': {}, 'tag_id': {}, 'payloads': [",
                    py_str_lit(&v.tag),
                    v.tag_id
                );
                for (j, p) in v.payloads.iter().enumerate() {
                    if j > 0 {
                        out.push_str(", ");
                    }
                    emit_schema_py(p, out);
                }
                out.push_str("]}");
            }
            out.push_str("]}");
        }
        FfiSchema::LiteralUnion(lits) => {
            out.push_str("{'kind': 'lit_union', 'lits': [");
            for (i, lit) in lits.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                match lit {
                    FfiLiteral::Bool(b) => {
                        let _ = write!(out, "('bool', {})", if *b { "True" } else { "False" });
                    }
                    FfiLiteral::Int(n) => {
                        let _ = write!(out, "('int', {n})");
                    }
                    FfiLiteral::Str(s) => {
                        let _ = write!(out, "('str', {})", py_str_lit(s));
                    }
                }
            }
            out.push_str("]}");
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
                "{{'kind': 'callable', 'is_async': {}, 'shared': {}, 'params': [",
                if *is_async { "True" } else { "False" },
                if *shared { "True" } else { "False" }
            );
            for (i, (m, s)) in params.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, "{{'mode': '{}', 'schema': ", mode_str(*m));
                emit_schema_py(s, out);
                out.push('}');
            }
            out.push_str("], 'result': ");
            emit_schema_py(result, out);
            out.push('}');
        }
        FfiSchema::Any => out.push_str("{'kind': 'any'}"),
    }
}

pub(crate) fn schema_to_py_type(schema: &FfiSchema, mode: FfiMode, for_return: bool) -> String {
    match schema {
        FfiSchema::Unit => "None".to_owned(),
        FfiSchema::Bool => "bool".to_owned(),
        FfiSchema::Int { .. } => "int".to_owned(),
        FfiSchema::F32 { .. } | FfiSchema::F64 { .. } => "float".to_owned(),
        FfiSchema::Str => "str".to_owned(),
        FfiSchema::Bytes => {
            if for_return {
                "bytes | memoryview".to_owned()
            } else {
                "bytes".to_owned()
            }
        }
        FfiSchema::Handle { .. } | FfiSchema::OwnedHandle { .. } | FfiSchema::Opaque { .. } => {
            "object".to_owned()
        }
        FfiSchema::Buffer { elem } => {
            if classify_buffer_scalar(elem).is_some() {
                "memoryview".to_owned()
            } else {
                "object".to_owned()
            }
        }
        FfiSchema::Option {
            inner,
            flatten_null,
        } => {
            let it = schema_to_py_type(inner, mode, for_return);
            if *flatten_null {
                format!("{it} | None")
            } else {
                "dict[str, Any]".to_owned()
            }
        }
        FfiSchema::Result {
            ok, is_ffi_error, ..
        } => {
            if *is_ffi_error {
                schema_to_py_type(ok, mode, for_return)
            } else {
                "dict[str, Any]".to_owned()
            }
        }
        FfiSchema::Array { elem, .. } => {
            let et = schema_to_py_type(elem, FfiMode::Plain, for_return);
            if mode == FfiMode::Mut {
                format!("list[{et}]")
            } else {
                format!("Sequence[{et}]")
            }
        }
        FfiSchema::Tuple(elems) => {
            if elems.is_empty() {
                "tuple[()]".to_owned()
            } else {
                let parts: Vec<String> = elems
                    .iter()
                    .map(|e| schema_to_py_type(e, FfiMode::Plain, for_return))
                    .collect();
                format!("tuple[{}]", parts.join(", "))
            }
        }
        FfiSchema::Map { key, val, .. } => {
            let kt = schema_to_py_type(key, FfiMode::Plain, for_return);
            let vt = schema_to_py_type(val, FfiMode::Plain, for_return);
            if mode == FfiMode::Mut {
                format!("dict[{kt}, {vt}]")
            } else {
                format!("Mapping[{kt}, {vt}]")
            }
        }
        FfiSchema::Record { .. } => {
            if mode == FfiMode::Mut {
                "dict[str, Any]".to_owned()
            } else {
                "Mapping[str, Any]".to_owned()
            }
        }
        FfiSchema::Sum { .. } => "dict[str, Any] | str".to_owned(),
        FfiSchema::LiteralUnion(lits) => {
            let parts: Vec<String> = lits
                .iter()
                .map(|lit| match lit {
                    FfiLiteral::Bool(b) => if *b { "True" } else { "False" }.to_owned(),
                    FfiLiteral::Int(n) => n.to_string(),
                    FfiLiteral::Str(s) => py_str_lit(s),
                })
                .collect();
            format!("Literal[{}]", parts.join(", "))
        }
        FfiSchema::Callable {
            params,
            result,
            is_async,
            ..
        } => {
            let ps: Vec<String> = params
                .iter()
                .map(|(m, s)| schema_to_py_type(s, *m, false))
                .collect();
            let ret = schema_to_py_type(result, FfiMode::Plain, true);
            let full_ret = if *is_async {
                format!("Awaitable[{ret}]")
            } else {
                ret
            };
            format!("Callable[[{}], {full_ret}]", ps.join(", "))
        }
        FfiSchema::Any => "Any".to_owned(),
    }
}

/// Generates companion `*.decl.pyi` typing contracts using `@staticmethod` `Protocol` per namespace.
pub(crate) fn emit_ffi_contracts(foreign_fns: &[ForeignFn]) -> Vec<(String, String)> {
    let mut grouped: BTreeMap<String, Vec<&ForeignFn>> = BTreeMap::new();
    for ffn in foreign_fns {
        if ffn.decl_target == "py" {
            grouped
                .entry(contract_file_name(ffn))
                .or_default()
                .push(ffn);
        }
    }

    let mut out = Vec::with_capacity(grouped.len());
    for (file_name, fns) in grouped {
        let mut pyi = String::new();
        pyi.push_str("# Auto-generated by Ril compiler. Do not edit by hand.\n");
        pyi.push_str("# Companion *.ffi.py module must implement these Protocol contracts.\n\n");
        pyi.push_str("from collections.abc import Awaitable, Callable, Mapping, Sequence\n");
        pyi.push_str("from typing import Any, Literal, Protocol\n\n");

        let mut by_ns: BTreeMap<String, Vec<&ForeignFn>> = BTreeMap::new();
        for ffn in fns {
            let proto = if ffn.decl_namespace.is_empty() {
                "FfiContract".to_owned()
            } else {
                format!("{}Contract", ffn.decl_namespace)
            };
            by_ns.entry(proto).or_default().push(ffn);
        }

        for (idx, (proto_name, ns_fns)) in by_ns.into_iter().enumerate() {
            if idx > 0 {
                pyi.push('\n');
            }
            let _ = writeln!(pyi, "class {proto_name}(Protocol):");
            for ffn in ns_fns {
                let params: Vec<String> = ffn
                    .params
                    .iter()
                    .map(|p| {
                        let pname = escape_py_ident(&p.name);
                        let pty = schema_to_py_type(&p.schema, p.mode, false);
                        format!("{pname}: {pty}")
                    })
                    .collect();
                let ret_ty = schema_to_py_type(&ffn.result, FfiMode::Plain, true);
                let _ = writeln!(pyi, "    @staticmethod");
                let async_kw = if ffn.is_async { "async " } else { "" };
                let _ = writeln!(
                    pyi,
                    "    {async_kw}def {}({}) -> {ret_ty}: ...",
                    escape_py_ident(&ffn.symbol),
                    params.join(", ")
                );
            }
        }
        out.push((file_name, pyi));
    }
    out
}

/// Generates public `.pyi` typing stub for `--unit lib` exports.
pub(crate) fn emit_lib_pyi(exports: &[ExportedFn]) -> String {
    let mut pyi = String::new();
    pyi.push_str("# Auto-generated by Ril compiler. Do not edit by hand.\n\n");
    pyi.push_str("from collections.abc import Awaitable, Callable, Mapping, Sequence\n");
    pyi.push_str("from typing import Any, Literal\n\n");
    for exp in exports {
        let params: Vec<String> = exp
            .params
            .iter()
            .map(|p| {
                let pname = escape_py_ident(&p.name);
                let pty = schema_to_py_type(&p.schema, p.mode, false);
                format!("{pname}: {pty}")
            })
            .collect();
        let ret_ty = schema_to_py_type(&exp.result, FfiMode::Plain, true);
        let async_kw = if exp.is_async { "async " } else { "" };
        let export_name = exp.symbol.as_deref().unwrap_or(&exp.name);
        let _ = writeln!(
            pyi,
            "{async_kw}def {}({}) -> {ret_ty}: ...",
            escape_py_ident(export_name),
            params.join(", ")
        );
    }
    pyi
}
