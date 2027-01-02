//! Public C11 library header (`.h`) and export wrapper emitter for `--target c --unit lib`.
//!
//! Supports scalars, pure-tag sums (`RilTag_*`), transparent flat records (`RilRec_*`,
//! by value / `const *` / `*`), `sub`-sealed state structs (`RilOpaque_*`, `_Alignas(8)`
//! opaque byte-bags), zero-copy `Sys::Buffer<T>` slices (`RilSlice_*` / `RilMutSlice_*`
//! backed by `RIL_BUF_FLAG_EXTERNAL`), fixed arrays `[N]T`, `Option<T>` (`RilOpt_*`),
//! and `Result<T, Ffi::Fault>` (`RilResult_*`) — all zero-`malloc` and freestanding-safe.

use std::fmt::Write as _;

use lang_mir::{ExportedFn, FfiMode, FfiSchema, Program, ScalarAbi};
use lang_source::diag::Diagnostic;

use crate::{
    CEmitOptions,
    ffi::{COMMON_DECL_PRELUDE, CTypeRegistry, buffer_elem_is_raw_c, int_c_type, sanitize_ident},
};

fn sanitize_prefix(raw: &str) -> String {
    let s = sanitize_ident(raw);
    if s == "_" { "ril_mod".to_owned() } else { s }
}

fn find_tag_id(program: &Program, tag: &str) -> u32 {
    program
        .tag_names
        .iter()
        .position(|t| t == tag)
        .and_then(|i| u32::try_from(i).ok())
        .unwrap_or(0)
}

fn schema_needs_common_prelude(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::Handle { .. }
        | FfiSchema::OwnedHandle { .. }
        | FfiSchema::Result {
            is_ffi_fault: true, ..
        } => true,
        FfiSchema::Buffer { elem } | FfiSchema::Array { elem, .. } => {
            schema_needs_common_prelude(elem)
        }
        FfiSchema::Option { inner, .. } => schema_needs_common_prelude(inner),
        FfiSchema::Record { fields, .. } => fields
            .iter()
            .any(|f| schema_needs_common_prelude(&f.schema)),
        _ => false,
    }
}

fn packed_array_kind(elem: &FfiSchema) -> Option<(&'static str, &'static str)> {
    match elem {
        FfiSchema::F32 { .. } => Some(("RIL_PACKED_F32", "float")),
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(0), Some(255)) => Some(("RIL_PACKED_U8", "uint8_t")),
            (Some(-128), Some(127)) => Some(("RIL_PACKED_I8", "int8_t")),
            (Some(0), Some(65_535)) => Some(("RIL_PACKED_U16", "uint16_t")),
            (Some(-32_768), Some(32_767)) => Some(("RIL_PACKED_I16", "int16_t")),
            (Some(0), Some(4_294_967_295)) => Some(("RIL_PACKED_U32", "uint32_t")),
            (Some(-2_147_483_648), Some(2_147_483_647)) => Some(("RIL_PACKED_I32", "int32_t")),
            (Some(0), Some(18_446_744_073_709_551_615)) => Some(("RIL_PACKED_U64", "uint64_t")),
            (Some(-9_223_372_036_854_775_808), Some(9_223_372_036_854_775_807)) => {
                Some(("RIL_PACKED_I64", "int64_t"))
            }
            _ => None,
        },
        _ => None,
    }
}

fn buffer_elem_layout(elem: &FfiSchema) -> Result<(u32, u16), Diagnostic> {
    match elem {
        FfiSchema::F32 { .. } => Ok((4, 6)),
        FfiSchema::F64 { .. } => Ok((8, 2)),
        FfiSchema::Int { min, max, .. } => match (*min, *max) {
            (Some(0), Some(255)) => Ok((1, 0)),
            (Some(-128), Some(127)) => Ok((1, 1)),
            (Some(0), Some(65_535)) => Ok((2, 0)),
            (Some(-32_768), Some(32_767)) => Ok((2, 1)),
            (Some(0), Some(4_294_967_295)) => Ok((4, 0)),
            (Some(-2_147_483_648), Some(2_147_483_647)) => Ok((4, 1)),
            (Some(0), Some(18_446_744_073_709_551_615)) => Ok((8, 4)),
            (Some(-9_223_372_036_854_775_808), Some(9_223_372_036_854_775_807)) => Ok((8, 5)),
            _ => Err(Diagnostic::unsupported(
                "C11 library slice export requires fixed-width integer or f64 buffer elements",
            )),
        },
        _ => Err(Diagnostic::unsupported(format!(
            "C11 library slice export requires raw C scalar buffer elements (u8..i64, f64); found `{elem}`"
        ))),
    }
}

struct MarshalCtx<'a> {
    program: &'a Program,
    out: &'a mut String,
}

/// Emits C code converting a C value `c_expr` of `schema` into a Ril ABI word assigned to `dst_var`.
fn emit_c_val_to_ril_word(
    ctx: &mut MarshalCtx<'_>,
    schema: &FfiSchema,
    c_expr: &str,
    dst_var: &str,
    as_record_field: bool,
    indent: &str,
    id: &str,
) -> Result<(), Diagnostic> {
    match schema {
        FfiSchema::Unit => {
            let _ = writeln!(ctx.out, "{indent}{dst_var} = RIL_TAG_UNIT;");
        }
        FfiSchema::Bool => {
            let _ = writeln!(
                ctx.out,
                "{indent}{dst_var} = ({c_expr}) ? RIL_TAG_TRUE : RIL_TAG_FALSE;"
            );
        }
        FfiSchema::Int { .. } => {
            let _ = writeln!(
                ctx.out,
                "{indent}{dst_var} = ril_tag_int((int64_t)({c_expr}));"
            );
        }
        FfiSchema::F32 { .. } => {
            let _ = writeln!(ctx.out, "{indent}{dst_var} = ril_tag_f32({c_expr});");
        }
        FfiSchema::OwnedHandle { .. } => {
            let _ = writeln!(
                ctx.out,
                "{indent}{dst_var} = ril_tag_int((int64_t)(uint64_t)({c_expr}).raw);"
            );
        }
        FfiSchema::F64 { .. } => {
            if as_record_field {
                let _ = writeln!(ctx.out, "{indent}{dst_var} = ril_f64_to_u64({c_expr});");
            } else {
                let fv = format!("_f64_{id}");
                let _ = writeln!(ctx.out, "{indent}_Alignas(8) RilF64Box {fv};");
                let _ = writeln!(ctx.out, "{indent}ril_memset(&{fv}, 0, sizeof({fv}));");
                let _ = writeln!(ctx.out, "{indent}{fv}.header.kind = RIL_KIND_F64;");
                let _ = writeln!(ctx.out, "{indent}{fv}.header.flags = RIL_FLAG_UNMANAGED;");
                let _ = writeln!(ctx.out, "{indent}{fv}.value = ({c_expr});");
                let _ = writeln!(ctx.out, "{indent}{dst_var} = (uint64_t)(uintptr_t)&{fv};");
            }
        }
        FfiSchema::Sum { name, variants, .. } => {
            let _ = writeln!(ctx.out, "{indent}switch ({c_expr}) {{");
            for v in variants {
                let cname = format!("RIL_{}_{}", sanitize_ident(name), sanitize_ident(&v.tag));
                let _ = writeln!(
                    ctx.out,
                    "{indent}    case {cname}: {dst_var} = (((uint64_t){}u) << 3) | RIL_UNIT_TAG_BITS; break;",
                    v.tag_id
                );
            }
            let _ = writeln!(
                ctx.out,
                "{indent}    default: {dst_var} = RIL_TAG_UNIT; break;"
            );
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        FfiSchema::Record {
            shape_id,
            fields,
            sealed,
            ..
        } => {
            let k = fields.len().max(1);
            let rec_var = format!("_rec_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}struct {{ _Alignas(8) RilSeqHeader hdr; uint64_t fields[{k}]; }} {rec_var};"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}ril_memset(&{rec_var}, 0, sizeof({rec_var}));"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}{rec_var}.hdr.header.kind = RIL_KIND_RECORD;"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}{rec_var}.hdr.header.flags = RIL_FLAG_UNMANAGED;"
            );
            let _ = writeln!(ctx.out, "{indent}{rec_var}.hdr.header.aux = {shape_id}u;");
            let _ = writeln!(ctx.out, "{indent}{rec_var}.hdr.len = {}u;", fields.len());
            if *sealed {
                let _ = writeln!(
                    ctx.out,
                    "{indent}ril_memcpy({rec_var}.fields, ({c_expr})._opaque, {}u);",
                    k * 8
                );
            } else {
                for (fi, f) in fields.iter().enumerate() {
                    let fname = sanitize_ident(&f.name);
                    let f_expr = format!("({c_expr}).{fname}");
                    let f_dst = format!("{rec_var}.fields[{}]", f.ril_slot);
                    emit_c_val_to_ril_word(
                        ctx,
                        &f.schema,
                        &f_expr,
                        &f_dst,
                        true,
                        indent,
                        &format!("{id}_f{fi}"),
                    )?;
                }
            }
            let _ = writeln!(
                ctx.out,
                "{indent}{dst_var} = (uint64_t)(uintptr_t)&{rec_var};"
            );
        }
        FfiSchema::Array {
            elem,
            fixed_len: Some(n),
            ..
        } => {
            let count = (*n).max(1);
            let arr_var = format!("_arr_{id}");
            let data_var = format!("_adata_{id}");
            let j_var = format!("_j_{id}");
            if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                let _ = writeln!(ctx.out, "{indent}double {data_var}[{count}];");
                let _ = writeln!(
                    ctx.out,
                    "{indent}ril_memset({data_var}, 0, sizeof({data_var}));"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}for (size_t {j_var} = 0; {j_var} < {n}u; {j_var}++) {data_var}[{j_var}] = ({c_expr})[{j_var}];"
                );
                let _ = writeln!(ctx.out, "{indent}RilF64Vec {arr_var};");
                let _ = writeln!(
                    ctx.out,
                    "{indent}ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}{arr_var}.header.kind = RIL_KIND_FLOAT_ARRAY;"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}{arr_var}.header.flags = RIL_FLAG_UNMANAGED;"
                );
                let _ = writeln!(ctx.out, "{indent}{arr_var}.ptr = {data_var};");
                let _ = writeln!(ctx.out, "{indent}{arr_var}.len = {n}u;");
                let _ = writeln!(ctx.out, "{indent}{arr_var}.cap = {n}u;");
            } else {
                let _ = writeln!(ctx.out, "{indent}uint64_t {data_var}[{count}];");
                let _ = writeln!(
                    ctx.out,
                    "{indent}ril_memset({data_var}, 0, sizeof({data_var}));"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}for (size_t {j_var} = 0; {j_var} < {n}u; {j_var}++) {{"
                );
                emit_c_val_to_ril_word(
                    ctx,
                    elem,
                    &format!("({c_expr})[{j_var}]"),
                    &format!("{data_var}[{j_var}]"),
                    false,
                    &format!("{indent}    "),
                    &format!("{id}_e"),
                )?;
                let _ = writeln!(ctx.out, "{indent}}}");
                let _ = writeln!(ctx.out, "{indent}RilRawVec {arr_var};");
                let _ = writeln!(
                    ctx.out,
                    "{indent}ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                );
                let _ = writeln!(ctx.out, "{indent}{arr_var}.header.kind = RIL_KIND_ARRAY;");
                let _ = writeln!(
                    ctx.out,
                    "{indent}{arr_var}.header.flags = RIL_FLAG_UNMANAGED;"
                );
                let _ = writeln!(ctx.out, "{indent}{arr_var}.ptr = {data_var};");
                let _ = writeln!(ctx.out, "{indent}{arr_var}.len = {n}u;");
                let _ = writeln!(ctx.out, "{indent}{arr_var}.cap = {n}u;");
            }
            let _ = writeln!(
                ctx.out,
                "{indent}{dst_var} = (uint64_t)(uintptr_t)&{arr_var};"
            );
        }
        FfiSchema::Option { inner, .. } => {
            let some_id = find_tag_id(ctx.program, "Some");
            let none_id = find_tag_id(ctx.program, "None");
            let tag_var = format!("_opt_{id}");
            let _ = writeln!(ctx.out, "{indent}_Alignas(8) RilTag1 {tag_var};");
            let _ = writeln!(ctx.out, "{indent}if (({c_expr}).has_value) {{");
            let _ = writeln!(
                ctx.out,
                "{indent}    ril_memset(&{tag_var}, 0, sizeof({tag_var}));"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}    {tag_var}.header.kind = RIL_KIND_TAG1;"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}    {tag_var}.header.flags = RIL_FLAG_UNMANAGED;"
            );
            let _ = writeln!(ctx.out, "{indent}    {tag_var}.header.aux = {some_id}u;");
            emit_c_val_to_ril_word(
                ctx,
                inner,
                &format!("({c_expr}).value"),
                &format!("{tag_var}.payload"),
                false,
                &format!("{indent}    "),
                &format!("{id}_some"),
            )?;
            let _ = writeln!(
                ctx.out,
                "{indent}    {dst_var} = (uint64_t)(uintptr_t)&{tag_var};"
            );
            let _ = writeln!(ctx.out, "{indent}}} else {{");
            let _ = writeln!(
                ctx.out,
                "{indent}    {dst_var} = (((uint64_t){none_id}u) << 3) | RIL_UNIT_TAG_BITS;"
            );
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        other => {
            return Err(Diagnostic::unsupported(format!(
                "C11 library export parameter type `{other}` is not supported"
            )));
        }
    }
    Ok(())
}

/// Emits C code decoding a Ril ABI word `ril_expr` of `schema` into a C variable/lvalue `c_dst`.
fn emit_ril_word_to_c_val(
    ctx: &mut MarshalCtx<'_>,
    schema: &FfiSchema,
    ril_expr: &str,
    c_dst: &str,
    from_record_field: bool,
    indent: &str,
    id: &str,
) -> Result<(), Diagnostic> {
    match schema {
        FfiSchema::Unit => {
            let _ = writeln!(ctx.out, "{indent}{c_dst} = 0u;");
        }
        FfiSchema::Bool => {
            let _ = writeln!(ctx.out, "{indent}{c_dst} = (({ril_expr}) == RIL_TAG_TRUE);");
        }
        FfiSchema::Int { min, max, .. } => {
            let (cty, _) = int_c_type(*min, *max);
            let _ = writeln!(
                ctx.out,
                "{indent}{c_dst} = ({cty})ril_untag_int({ril_expr});"
            );
        }
        FfiSchema::F32 { .. } => {
            let _ = writeln!(ctx.out, "{indent}{c_dst} = ril_untag_f32({ril_expr});");
        }
        FfiSchema::OwnedHandle { .. } => {
            let _ = writeln!(
                ctx.out,
                "{indent}({c_dst}).raw = (uintptr_t)(uint64_t)ril_untag_int({ril_expr});"
            );
        }
        FfiSchema::F64 { .. } => {
            if from_record_field {
                let _ = writeln!(ctx.out, "{indent}{c_dst} = ril_u64_to_f64({ril_expr});");
            } else {
                let _ = writeln!(ctx.out, "{indent}{c_dst} = ril_unbox_f64({ril_expr});");
            }
        }
        FfiSchema::Sum { name, variants, .. } => {
            let tv = format!("_tag_{id}");
            let _ = writeln!(ctx.out, "{indent}uint64_t {tv} = ({ril_expr}) >> 3;");
            let _ = writeln!(ctx.out, "{indent}switch ({tv}) {{");
            for v in variants {
                let cname = format!("RIL_{}_{}", sanitize_ident(name), sanitize_ident(&v.tag));
                let _ = writeln!(
                    ctx.out,
                    "{indent}    case {}u: {c_dst} = {cname}; break;",
                    v.tag_id
                );
            }
            if let Some(first) = variants.first() {
                let cname = format!(
                    "RIL_{}_{}",
                    sanitize_ident(name),
                    sanitize_ident(&first.tag)
                );
                let _ = writeln!(ctx.out, "{indent}    default: {c_dst} = {cname}; break;");
            }
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        FfiSchema::Record { fields, sealed, .. } => {
            let k = fields.len().max(1);
            let rf = format!("_rf_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}if (({ril_expr}) != 0 && (({ril_expr}) & 7u) == 0) {{"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}    const uint64_t *{rf} = (const uint64_t *)(const void *)((const uint8_t *)(uintptr_t)({ril_expr}) + sizeof(RilSeqHeader));"
            );
            if *sealed {
                let _ = writeln!(
                    ctx.out,
                    "{indent}    ril_memcpy(({c_dst})._opaque, {rf}, {}u);",
                    k * 8
                );
            } else {
                for (fi, f) in fields.iter().enumerate() {
                    let fname = sanitize_ident(&f.name);
                    emit_ril_word_to_c_val(
                        ctx,
                        &f.schema,
                        &format!("{rf}[{}]", f.ril_slot),
                        &format!("({c_dst}).{fname}"),
                        true,
                        &format!("{indent}    "),
                        &format!("{id}_f{fi}"),
                    )?;
                }
            }
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        FfiSchema::Array {
            elem,
            fixed_len: Some(n),
            ..
        } => {
            let j_var = format!("_j_{id}");
            let h_var = format!("_ah_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}if (({ril_expr}) != 0 && (({ril_expr}) & 7u) == 0) {{"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}    const RilHeader *{h_var} = (const RilHeader *)(uintptr_t)({ril_expr});"
            );
            if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                let fv = format!("_afv_{id}");
                let _ = writeln!(
                    ctx.out,
                    "{indent}    if ({h_var}->kind == RIL_KIND_FLOAT_ARRAY) {{"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}        const RilF64Vec *{fv} = (const RilF64Vec *)(uintptr_t)({ril_expr});"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}        for (size_t {j_var} = 0; {j_var} < {n}u && {j_var} < {fv}->len; {j_var}++) ({c_dst})[{j_var}] = {fv}->ptr[{j_var}];"
                );
                let _ = writeln!(ctx.out, "{indent}    }}");
            } else {
                let rv = format!("_arv_{id}");
                let wv = format!("_aw_{id}");
                let _ = writeln!(
                    ctx.out,
                    "{indent}    if ({h_var}->kind == RIL_KIND_ARRAY || {h_var}->kind == RIL_KIND_PACKED_ARRAY) {{"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}        const RilRawVec *{rv} = (const RilRawVec *)(uintptr_t)({ril_expr});"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}        for (size_t {j_var} = 0; {j_var} < {n}u && {j_var} < {rv}->len; {j_var}++) {{"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}            uint64_t {wv} = ({h_var}->kind == RIL_KIND_PACKED_ARRAY) ? ril_packed_read_tagged({rv}, {j_var}) : {rv}->ptr[{j_var}];"
                );
                emit_ril_word_to_c_val(
                    ctx,
                    elem,
                    &wv,
                    &format!("({c_dst})[{j_var}]"),
                    false,
                    &format!("{indent}            "),
                    &format!("{id}_e"),
                )?;
                let _ = writeln!(ctx.out, "{indent}        }}");
                let _ = writeln!(ctx.out, "{indent}    }}");
            }
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        FfiSchema::Option { inner, .. } => {
            let some_id = find_tag_id(ctx.program, "Some");
            let _ = writeln!(
                ctx.out,
                "{indent}if (ril_is_tag_id(&rt, {ril_expr}, {some_id}u) == RIL_TAG_TRUE) {{"
            );
            let _ = writeln!(ctx.out, "{indent}    ({c_dst}).has_value = true;");
            let pv = format!("_optp_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}    uint64_t {pv} = ((const RilTag1 *)(uintptr_t)({ril_expr}))->payload;"
            );
            emit_ril_word_to_c_val(
                ctx,
                inner,
                &pv,
                &format!("({c_dst}).value"),
                false,
                &format!("{indent}    "),
                &format!("{id}_some"),
            )?;
            let _ = writeln!(ctx.out, "{indent}}} else {{");
            let _ = writeln!(ctx.out, "{indent}    ({c_dst}).has_value = false;");
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        FfiSchema::Result {
            ok,
            is_ffi_fault: true,
            ..
        } => {
            let ok_id = find_tag_id(ctx.program, "Ok");
            let _ = writeln!(
                ctx.out,
                "{indent}if (ril_is_tag_id(&rt, {ril_expr}, {ok_id}u) == RIL_TAG_TRUE) {{"
            );
            let _ = writeln!(ctx.out, "{indent}    ({c_dst}).ok = true;");
            let pv = format!("_okp_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}    uint64_t {pv} = ((const RilTag1 *)(uintptr_t)({ril_expr}))->payload;"
            );
            emit_ril_word_to_c_val(
                ctx,
                ok,
                &pv,
                &format!("({c_dst}).value"),
                false,
                &format!("{indent}    "),
                &format!("{id}_ok"),
            )?;
            let _ = writeln!(ctx.out, "{indent}}} else {{");
            let _ = writeln!(ctx.out, "{indent}    ({c_dst}).ok = false;");
            let _ = writeln!(
                ctx.out,
                "{indent}    ({c_dst}).fault.tag = RIL_FAULT_HOST_ERROR;"
            );
            let _ = writeln!(ctx.out, "{indent}    ({c_dst}).fault.host_code = 0;");
            let ev = format!("_errp_{id}");
            let _ = writeln!(
                ctx.out,
                "{indent}    if (({ril_expr}) != 0 && (({ril_expr}) & 7u) == 0) {{"
            );
            let _ = writeln!(
                ctx.out,
                "{indent}        uint64_t {ev} = ((const RilTag1 *)(uintptr_t)({ril_expr}))->payload;"
            );
            let fault_variants = [
                ("OutOfRange", "RIL_FAULT_OUT_OF_RANGE"),
                ("NonFinite", "RIL_FAULT_NON_FINITE"),
                ("InvalidTag", "RIL_FAULT_INVALID_TAG"),
                ("InvalidHandle", "RIL_FAULT_INVALID_HANDLE"),
                ("LengthMismatch", "RIL_FAULT_LENGTH_MISMATCH"),
                ("OutOfMemory", "RIL_FAULT_OUT_OF_MEMORY"),
            ];
            for (tag_name, c_enum) in fault_variants {
                if let Some(tid) = ctx
                    .program
                    .tag_names
                    .iter()
                    .position(|t| t == tag_name)
                    .and_then(|i| u32::try_from(i).ok())
                {
                    let _ = writeln!(
                        ctx.out,
                        "{indent}        if (ril_is_tag_id(&rt, {ev}, {tid}u) == RIL_TAG_TRUE) ({c_dst}).fault.tag = {c_enum};"
                    );
                }
            }
            if let Some(host_tid) = ctx
                .program
                .tag_names
                .iter()
                .position(|t| t == "HostError")
                .and_then(|i| u32::try_from(i).ok())
            {
                let _ = writeln!(
                    ctx.out,
                    "{indent}        if (ril_is_tag_id(&rt, {ev}, {host_tid}u) == RIL_TAG_TRUE) {{"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}            ({c_dst}).fault.tag = RIL_FAULT_HOST_ERROR;"
                );
                let _ = writeln!(
                    ctx.out,
                    "{indent}            ({c_dst}).fault.host_code = (int32_t)ril_untag_int(((const RilTag1 *)(uintptr_t){ev})->payload);"
                );
                let _ = writeln!(ctx.out, "{indent}        }}");
            }
            let _ = writeln!(ctx.out, "{indent}    }}");
            let _ = writeln!(ctx.out, "{indent}}}");
        }
        other => {
            return Err(Diagnostic::unsupported(format!(
                "C11 library export return type `{other}` is not supported"
            )));
        }
    }
    Ok(())
}

fn format_export_sig(
    reg: &mut CTypeRegistry,
    prefix: &str,
    exp: &ExportedFn,
) -> Result<(String, String), Diagnostic> {
    let ret_ty = reg
        .return_c_type(&exp.result)
        .map_err(|d| d.with_note(format!("in exported function `{}` return type", exp.name)))?;
    let mut params_str = String::new();
    if exp.params.is_empty() {
        params_str.push_str("void");
    } else {
        for (i, param) in exp.params.iter().enumerate() {
            let pty = reg.param_c_type(param.mode, &param.schema).map_err(|d| {
                d.with_note(format!(
                    "in exported function `{}` parameter `{}`",
                    exp.name, param.name
                ))
            })?;
            if i > 0 {
                params_str.push_str(", ");
            }
            let pname = sanitize_ident(&param.name);
            if pty.ends_with('*') {
                let _ = write!(params_str, "{pty}p_{pname}");
            } else {
                let _ = write!(params_str, "{pty} p_{pname}");
            }
        }
    }
    let fn_name = exp
        .symbol
        .as_deref()
        .map(sanitize_ident)
        .unwrap_or_else(|| format!("{prefix}_{}", sanitize_ident(&exp.name)));
    let sig = format!("{ret_ty} {fn_name}({params_str})");
    Ok((sig, ret_ty))
}

fn emit_slice_entry_guard(
    wrappers: &mut String,
    pname: &str,
    elem_c_ty: &str,
    exp_result: &FfiSchema,
    ret_ty: &str,
    destroy_stmt: &str,
) {
    let _ = writeln!(
        wrappers,
        "    if ({pname}.len > 0u && ({pname}.ptr == NULL || (((uintptr_t){pname}.ptr) % _Alignof({elem_c_ty})) != 0u)) {{"
    );
    let _ = writeln!(wrappers, "        {destroy_stmt}");
    if matches!(
        exp_result,
        FfiSchema::Result {
            is_ffi_fault: true,
            ..
        }
    ) {
        let _ = writeln!(wrappers, "        {ret_ty} _misaligned;");
        let _ = writeln!(
            wrappers,
            "        ril_memset(&_misaligned, 0, sizeof(_misaligned));"
        );
        let _ = writeln!(wrappers, "        _misaligned.ok = false;");
        let _ = writeln!(
            wrappers,
            "        _misaligned.fault.tag = RIL_FAULT_LENGTH_MISMATCH;"
        );
        let _ = writeln!(wrappers, "        return _misaligned;");
    } else {
        let _ = writeln!(
            wrappers,
            "        ril_abort_trap(\"C ABI slice pointer is null or misaligned\", 1);"
        );
        if ret_ty == "void" {
            let _ = writeln!(wrappers, "        return;");
        } else {
            let _ = writeln!(wrappers, "        {ret_ty} _zero;");
            let _ = writeln!(wrappers, "        ril_memset(&_zero, 0, sizeof(_zero));");
            let _ = writeln!(wrappers, "        return _zero;");
        }
    }
    let _ = writeln!(wrappers, "    }}");
}

/// Emits the public C11 `.h` header and corresponding C wrapper definitions appended to `.c`.
pub(crate) fn emit_exports(
    program: &Program,
    options: &CEmitOptions,
) -> Result<(Option<String>, String), Diagnostic> {
    emit_exports_with_mode(program, options, ExportEmitMode::CTarget)
}

/// Emits the public C11 `.h` header and a standalone C11 export shim `.c` translation unit
/// that bridges C ABI callers to Cranelift-compiled `--target native --unit lib/cdylib` symbols.
pub fn emit_native_export_shim(
    program: &Program,
    options: &CEmitOptions,
    use_core_rt: bool,
) -> Result<(Option<String>, String), Diagnostic> {
    emit_exports_with_mode(program, options, ExportEmitMode::NativeShim { use_core_rt })
}

#[derive(Clone, Copy)]
enum ExportEmitMode {
    CTarget,
    NativeShim { use_core_rt: bool },
}

fn emit_exports_with_mode(
    program: &Program,
    options: &CEmitOptions,
    mode: ExportEmitMode,
) -> Result<(Option<String>, String), Diagnostic> {
    if program.exports.is_empty() && program.interrupts.is_empty() {
        return Ok((None, String::new()));
    }
    let prefix = sanitize_prefix(&options.module_stem);
    let guard = format!("{}_H", prefix.to_ascii_uppercase());

    let mut reg = CTypeRegistry::default();
    let mut needs_common = false;
    let mut sigs = Vec::with_capacity(program.exports.len());
    for exp in &program.exports {
        if schema_needs_common_prelude(&exp.result)
            || exp
                .params
                .iter()
                .any(|p| schema_needs_common_prelude(&p.schema))
        {
            needs_common = true;
        }
        sigs.push(format_export_sig(&mut reg, &prefix, exp)?);
    }

    let mut typedefs_block = String::new();
    if needs_common {
        typedefs_block.push_str(COMMON_DECL_PRELUDE);
        typedefs_block.push('\n');
    }
    for (_, def) in &reg.defs {
        typedefs_block.push_str(def);
        typedefs_block.push_str("\n\n");
    }

    let mut hdr = String::new();
    let _ = writeln!(
        hdr,
        "/* Generated by Ril C11 backend (`--target c --unit lib`) */"
    );
    let _ = writeln!(hdr, "#ifndef {guard}");
    let _ = writeln!(hdr, "#define {guard}");
    let _ = writeln!(hdr);
    let _ = writeln!(hdr, "#include <stdalign.h>");
    let _ = writeln!(hdr, "#include <stdbool.h>");
    let _ = writeln!(hdr, "#include <stddef.h>");
    let _ = writeln!(hdr, "#include <stdint.h>");
    let _ = writeln!(hdr);
    if !typedefs_block.is_empty() {
        hdr.push_str(&typedefs_block);
    }
    let _ = writeln!(hdr, "#ifdef __cplusplus");
    let _ = writeln!(hdr, "extern \"C\" {{");
    let _ = writeln!(hdr, "#endif");
    let _ = writeln!(hdr);
    for (sig, _) in &sigs {
        let _ = writeln!(hdr, "{sig};");
    }
    for isr in &program.interrupts {
        let _ = writeln!(hdr, "void {}(void);", isr.symbol);
    }
    let _ = writeln!(hdr);
    let _ = writeln!(hdr, "#ifdef __cplusplus");
    let _ = writeln!(hdr, "}}");
    let _ = writeln!(hdr, "#endif");
    let _ = writeln!(hdr);
    let _ = writeln!(hdr, "#endif /* {guard} */");

    let mut wrappers = String::new();
    match mode {
        ExportEmitMode::CTarget => {
            let _ = writeln!(
                wrappers,
                "\n/* --- Public C11 library export wrappers --- */"
            );
        }
        ExportEmitMode::NativeShim { use_core_rt } => {
            let _ = writeln!(
                wrappers,
                "/* Generated by Ril native library export shim (`--target native --unit lib/cdylib`) */"
            );
            let _ = writeln!(wrappers, "#include \"ril_core_rt.h\"\n");
            if !use_core_rt {
                let _ = writeln!(wrappers, "extern void *lrt_create(void);");
                let _ = writeln!(
                    wrappers,
                    "extern int32_t lrt_finish(void *rt, uint64_t val);"
                );
            }
            for exp in &program.exports {
                if let Some(func) = program.functions.get(exp.function.0) {
                    let c_ret = if func.ret_abi.is_f64() {
                        "double"
                    } else {
                        "uint64_t"
                    };
                    let mut args_sig = vec!["void *rt".to_owned(), "uint64_t env".to_owned()];
                    for idx in 0..func.arity {
                        if func
                            .param_abi
                            .get(idx)
                            .copied()
                            .unwrap_or(ScalarAbi::Value)
                            .is_f64()
                        {
                            args_sig.push(format!("double a{idx}"));
                        } else {
                            args_sig.push(format!("uint64_t a{idx}"));
                        }
                    }
                    let _ = writeln!(
                        wrappers,
                        "extern {c_ret} {}({});",
                        func.symbol,
                        args_sig.join(", ")
                    );
                }
            }
            wrappers.push('\n');
        }
    }
    if !typedefs_block.is_empty() {
        wrappers.push_str(&typedefs_block);
    }

    let (rt_init_lines, rt_arg_expr, rt_destroy_stmt) = match mode {
        ExportEmitMode::CTarget | ExportEmitMode::NativeShim { use_core_rt: true } => (
            "    RilCoreRuntime rt;\n    ril_core_rt_init(&rt);\n",
            "&rt",
            "ril_core_rt_destroy(&rt);",
        ),
        ExportEmitMode::NativeShim { use_core_rt: false } => (
            "    void *rt = lrt_create();\n",
            "rt",
            "(void)lrt_finish(rt, RIL_TAG_UNIT);",
        ),
    };

    for (exp, (sig, ret_ty)) in program.exports.iter().zip(&sigs) {
        let Some(func) = program.functions.get(exp.function.0) else {
            return Err(Diagnostic::unsupported(format!(
                "missing MIR function for export `{}`",
                exp.name
            )));
        };
        let _ = writeln!(wrappers, "{sig} {{");
        wrappers.push_str(rt_init_lines);

        let mut call_args = vec![rt_arg_expr.to_owned(), "RIL_TAG_UNIT".to_owned()];
        let mut post_writebacks: Vec<String> = Vec::new();

        for (i, param) in exp.params.iter().enumerate() {
            let pname = format!("p_{}", sanitize_ident(&param.name));
            let param_abi = func.param_abi.get(i).copied().unwrap_or(ScalarAbi::Value);
            match &param.schema {
                FfiSchema::Unit => call_args.push("RIL_TAG_UNIT".to_owned()),
                FfiSchema::Bool => {
                    call_args.push(format!("({pname} ? RIL_TAG_TRUE : RIL_TAG_FALSE)"));
                }
                FfiSchema::F32 { .. } => {
                    call_args.push(format!("ril_tag_f32({pname})"));
                }
                FfiSchema::OwnedHandle { .. } => {
                    call_args.push(format!("ril_tag_int((int64_t)(uint64_t){pname}.raw)"));
                }
                FfiSchema::F64 { .. } => {
                    if param_abi.is_f64() {
                        call_args.push(pname);
                    } else {
                        call_args.push(format!("ril_f64_to_u64({pname})"));
                    }
                }
                FfiSchema::Int { .. } => match param_abi {
                    ScalarAbi::IntU32 => call_args.push(format!("(uint32_t){pname}")),
                    ScalarAbi::IntI32 => call_args.push(format!("(int32_t){pname}")),
                    ScalarAbi::IntU64 => call_args.push(format!("(uint64_t){pname}")),
                    ScalarAbi::IntI64 => call_args.push(format!("(uint64_t)(int64_t){pname}")),
                    _ => call_args.push(format!("ril_tag_int((int64_t){pname})")),
                },
                FfiSchema::Sum { .. } => {
                    let v = format!("_arg_{i}");
                    let _ = writeln!(wrappers, "    uint64_t {v} = RIL_TAG_UNIT;");
                    let mut mctx = MarshalCtx {
                        program,
                        out: &mut wrappers,
                    };
                    emit_c_val_to_ril_word(
                        &mut mctx,
                        &param.schema,
                        &pname,
                        &v,
                        false,
                        "    ",
                        &format!("p{i}"),
                    )?;
                    call_args.push(v);
                }
                FfiSchema::Record {
                    shape_id,
                    fields,
                    sealed,
                    ..
                } => {
                    let k = fields.len().max(1);
                    let rec_var = format!("_rec_p{i}");
                    let _ = writeln!(
                        wrappers,
                        "    struct {{ _Alignas(8) RilSeqHeader hdr; uint64_t fields[{k}]; }} {rec_var};"
                    );
                    let _ = writeln!(
                        wrappers,
                        "    ril_memset(&{rec_var}, 0, sizeof({rec_var}));"
                    );
                    let _ = writeln!(wrappers, "    {rec_var}.hdr.header.kind = RIL_KIND_RECORD;");
                    let _ = writeln!(
                        wrappers,
                        "    {rec_var}.hdr.header.flags = RIL_FLAG_UNMANAGED;"
                    );
                    let _ = writeln!(wrappers, "    {rec_var}.hdr.header.aux = {shape_id}u;");
                    let _ = writeln!(wrappers, "    {rec_var}.hdr.len = {}u;", fields.len());
                    let is_ptr = matches!(param.mode, FfiMode::Ref | FfiMode::Mut);
                    let deref = if is_ptr {
                        format!("(*{pname})")
                    } else {
                        pname.clone()
                    };
                    if *sealed {
                        let _ = writeln!(
                            wrappers,
                            "    ril_memcpy({rec_var}.fields, {deref}._opaque, {}u);",
                            k * 8
                        );
                    } else {
                        let mut mctx = MarshalCtx {
                            program,
                            out: &mut wrappers,
                        };
                        for (fi, f) in fields.iter().enumerate() {
                            let fname = sanitize_ident(&f.name);
                            emit_c_val_to_ril_word(
                                &mut mctx,
                                &f.schema,
                                &format!("{deref}.{fname}"),
                                &format!("{rec_var}.fields[{}]", f.ril_slot),
                                true,
                                "    ",
                                &format!("p{i}_f{fi}"),
                            )?;
                        }
                    }
                    call_args.push(format!("(uint64_t)(uintptr_t)&{rec_var}"));
                    if param.mode == FfiMode::Mut {
                        let mut wb = String::new();
                        if *sealed {
                            let _ = writeln!(
                                wb,
                                "    ril_memcpy({pname}->_opaque, {rec_var}.fields, {}u);",
                                k * 8
                            );
                        } else {
                            let mut wb_ctx = MarshalCtx {
                                program,
                                out: &mut wb,
                            };
                            for (fi, f) in fields.iter().enumerate() {
                                let fname = sanitize_ident(&f.name);
                                emit_ril_word_to_c_val(
                                    &mut wb_ctx,
                                    &f.schema,
                                    &format!("{rec_var}.fields[{}]", f.ril_slot),
                                    &format!("{pname}->{fname}"),
                                    true,
                                    "    ",
                                    &format!("wb{i}_f{fi}"),
                                )?;
                            }
                        }
                        post_writebacks.push(wb);
                    }
                }
                FfiSchema::Buffer { elem } => {
                    if !buffer_elem_is_raw_c(elem) {
                        return Err(Diagnostic::unsupported(format!(
                            "C11 library Sys::Buffer slice export requires raw C scalar elements (u8..i64, f32, f64); found `{elem}`"
                        )));
                    }
                    let elem_c_ty = reg.value_c_type(elem)?;
                    emit_slice_entry_guard(
                        &mut wrappers,
                        &pname,
                        &elem_c_ty,
                        &exp.result,
                        ret_ty,
                        rt_destroy_stmt,
                    );
                    let (elem_size, elem_kind) = buffer_elem_layout(elem)?;
                    let buf_var = format!("_buf_p{i}");
                    let _ = writeln!(wrappers, "    RilSysBufHeader {buf_var};");
                    let _ = writeln!(
                        wrappers,
                        "    {buf_var}.ptr = (uint8_t *)(uintptr_t)(const void *){pname}.ptr;"
                    );
                    let _ = writeln!(wrappers, "    {buf_var}.len = {pname}.len;");
                    let _ = writeln!(wrappers, "    {buf_var}.elem_size = {elem_size}u;");
                    let _ = writeln!(wrappers, "    {buf_var}.elem_kind = {elem_kind}u;");
                    let _ = writeln!(wrappers, "    {buf_var}.flags = RIL_BUF_FLAG_EXTERNAL;");
                    call_args.push(format!("ril_encode_ptr(&{buf_var})"));
                }
                FfiSchema::Array {
                    elem,
                    fixed_len: None,
                    ..
                } => {
                    let elem_c_ty = reg.value_c_type(elem)?;
                    emit_slice_entry_guard(
                        &mut wrappers,
                        &pname,
                        &elem_c_ty,
                        &exp.result,
                        ret_ty,
                        rt_destroy_stmt,
                    );
                    let arr_var = format!("_arr_p{i}");
                    if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                        let _ = writeln!(wrappers, "    RilF64Vec {arr_var};");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                        );
                        let _ = writeln!(
                            wrappers,
                            "    {arr_var}.header.kind = RIL_KIND_FLOAT_ARRAY;"
                        );
                        let _ =
                            writeln!(wrappers, "    {arr_var}.header.flags = RIL_FLAG_UNMANAGED;");
                        let _ = writeln!(
                            wrappers,
                            "    {arr_var}.ptr = (double *)(uintptr_t)(const void *){pname}.ptr;"
                        );
                        let _ = writeln!(wrappers, "    {arr_var}.len = {pname}.len;");
                        let _ = writeln!(wrappers, "    {arr_var}.cap = {pname}.len;");
                        call_args.push(format!("(uint64_t)(uintptr_t)&{arr_var}"));
                    } else if let Some((packed_kind, _)) = packed_array_kind(elem) {
                        let _ = writeln!(wrappers, "    RilRawVec {arr_var};");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                        );
                        let _ = writeln!(
                            wrappers,
                            "    {arr_var}.header.kind = RIL_KIND_PACKED_ARRAY;"
                        );
                        let _ =
                            writeln!(wrappers, "    {arr_var}.header.flags = RIL_FLAG_UNMANAGED;");
                        let _ = writeln!(wrappers, "    {arr_var}.header.aux = {packed_kind};");
                        let _ = writeln!(
                            wrappers,
                            "    {arr_var}.ptr = (uint64_t *)(uintptr_t)(const void *){pname}.ptr;"
                        );
                        let _ = writeln!(wrappers, "    {arr_var}.len = {pname}.len;");
                        let _ = writeln!(wrappers, "    {arr_var}.cap = {pname}.len;");
                        call_args.push(format!("(uint64_t)(uintptr_t)&{arr_var}"));
                    } else {
                        return Err(Diagnostic::unsupported(format!(
                            "C11 library dynamic slice `[]T` export requires packed scalar elements (u8..i64, f32, f64); found `{elem}`"
                        )));
                    }
                }
                FfiSchema::Array {
                    elem,
                    fixed_len: Some(n),
                    ..
                } => {
                    let elem_c_ty = reg.value_c_type(elem)?;
                    emit_slice_entry_guard(
                        &mut wrappers,
                        &pname,
                        &elem_c_ty,
                        &exp.result,
                        ret_ty,
                        rt_destroy_stmt,
                    );
                    let count = (*n).max(1);
                    let is_f64 = matches!(elem.as_ref(), FfiSchema::F64 { .. });
                    let arr_var = format!("_arr_p{i}");
                    let data_var = format!("_adata_p{i}");
                    if is_f64 {
                        let _ = writeln!(wrappers, "    double {data_var}[{count}];");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset({data_var}, 0, sizeof({data_var}));"
                        );
                        let _ = writeln!(
                            wrappers,
                            "    for (size_t _j = 0; _j < {n}u && _j < {pname}.len; _j++) {data_var}[_j] = {pname}.ptr[_j];"
                        );
                        let _ = writeln!(wrappers, "    RilF64Vec {arr_var};");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                        );
                        let _ = writeln!(
                            wrappers,
                            "    {arr_var}.header.kind = RIL_KIND_FLOAT_ARRAY;"
                        );
                        let _ =
                            writeln!(wrappers, "    {arr_var}.header.flags = RIL_FLAG_UNMANAGED;");
                        let _ = writeln!(wrappers, "    {arr_var}.ptr = {data_var};");
                        let _ = writeln!(wrappers, "    {arr_var}.len = {n}u;");
                        let _ = writeln!(wrappers, "    {arr_var}.cap = {n}u;");
                        if param.mode == FfiMode::Mut {
                            post_writebacks.push(format!(
                                "    for (size_t _j = 0; _j < {n}u && _j < {pname}.len; _j++) {pname}.ptr[_j] = {data_var}[_j];\n"
                            ));
                        }
                    } else {
                        let _ = writeln!(wrappers, "    uint64_t {data_var}[{count}];");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset({data_var}, 0, sizeof({data_var}));"
                        );
                        let _ = writeln!(
                            wrappers,
                            "    for (size_t _j = 0; _j < {n}u && _j < {pname}.len; _j++) {{"
                        );
                        let mut mctx = MarshalCtx {
                            program,
                            out: &mut wrappers,
                        };
                        emit_c_val_to_ril_word(
                            &mut mctx,
                            elem,
                            &format!("{pname}.ptr[_j]"),
                            &format!("{data_var}[_j]"),
                            false,
                            "        ",
                            &format!("ap{i}"),
                        )?;
                        let _ = writeln!(wrappers, "    }}");
                        let _ = writeln!(wrappers, "    RilRawVec {arr_var};");
                        let _ = writeln!(
                            wrappers,
                            "    ril_memset(&{arr_var}, 0, sizeof({arr_var}));"
                        );
                        let _ = writeln!(wrappers, "    {arr_var}.header.kind = RIL_KIND_ARRAY;");
                        let _ =
                            writeln!(wrappers, "    {arr_var}.header.flags = RIL_FLAG_UNMANAGED;");
                        let _ = writeln!(wrappers, "    {arr_var}.ptr = {data_var};");
                        let _ = writeln!(wrappers, "    {arr_var}.len = {n}u;");
                        let _ = writeln!(wrappers, "    {arr_var}.cap = {n}u;");
                        if param.mode == FfiMode::Mut {
                            let mut wb = String::new();
                            let _ = writeln!(
                                wb,
                                "    for (size_t _j = 0; _j < {n}u && _j < {pname}.len; _j++) {{"
                            );
                            let mut wb_ctx = MarshalCtx {
                                program,
                                out: &mut wb,
                            };
                            emit_ril_word_to_c_val(
                                &mut wb_ctx,
                                elem,
                                &format!("{data_var}[_j]"),
                                &format!("{pname}.ptr[_j]"),
                                false,
                                "        ",
                                &format!("awb{i}"),
                            )?;
                            let _ = writeln!(wb, "    }}");
                            post_writebacks.push(wb);
                        }
                    }
                    call_args.push(format!("(uint64_t)(uintptr_t)&{arr_var}"));
                }
                FfiSchema::Option { .. } => {
                    let v = format!("_arg_{i}");
                    let _ = writeln!(wrappers, "    uint64_t {v} = RIL_TAG_UNIT;");
                    let mut mctx = MarshalCtx {
                        program,
                        out: &mut wrappers,
                    };
                    emit_c_val_to_ril_word(
                        &mut mctx,
                        &param.schema,
                        &pname,
                        &v,
                        false,
                        "    ",
                        &format!("p{i}"),
                    )?;
                    call_args.push(v);
                }
                other => {
                    return Err(Diagnostic::unsupported(format!(
                        "C11 library export parameter `{}` has unsupported type `{other}`",
                        param.name
                    )));
                }
            }
        }

        if func.sret_bytes > 0 {
            let words = ((func.sret_bytes as usize).div_ceil(8)).max(1);
            let _ = writeln!(wrappers, "    uint64_t _sret_buf[{words}];");
            call_args.push("(uint64_t)(uintptr_t)_sret_buf".to_owned());
        }
        let call_expr = format!("{}({})", func.symbol, call_args.join(", "));
        if ret_ty == "void" {
            let _ = writeln!(wrappers, "    (void){call_expr};");
            for wb in &post_writebacks {
                wrappers.push_str(wb);
            }
            let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
        } else if func.ret_abi.is_f64() {
            let _ = writeln!(wrappers, "    double out = {call_expr};");
            for wb in &post_writebacks {
                wrappers.push_str(wb);
            }
            let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
            let _ = writeln!(wrappers, "    return out;");
        } else if matches!(func.ret_abi, ScalarAbi::IntU32 | ScalarAbi::IntI32) {
            let abi_c = if func.ret_abi == ScalarAbi::IntU32 {
                "uint32_t"
            } else {
                "int32_t"
            };
            let _ = writeln!(wrappers, "    {abi_c} raw = {call_expr};");
            for wb in &post_writebacks {
                wrappers.push_str(wb);
            }
            let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
            let _ = writeln!(wrappers, "    return ({ret_ty})raw;");
        } else {
            let _ = writeln!(wrappers, "    uint64_t raw = {call_expr};");
            for wb in &post_writebacks {
                wrappers.push_str(wb);
            }
            match &exp.result {
                FfiSchema::Bool => {
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    let _ = writeln!(wrappers, "    return raw == RIL_TAG_TRUE;");
                }
                FfiSchema::F32 { .. } => {
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    let _ = writeln!(wrappers, "    return ril_untag_f32(raw);");
                }
                FfiSchema::F64 { .. } => {
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    let _ = writeln!(wrappers, "    return ril_u64_to_f64(raw);");
                }
                FfiSchema::OwnedHandle { .. } => {
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    let _ = writeln!(
                        wrappers,
                        "    RilOwnedHandle _oh = {{ (uintptr_t)(uint64_t)ril_untag_int(raw) }};"
                    );
                    let _ = writeln!(wrappers, "    return _oh;");
                }
                FfiSchema::Int { .. } => {
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    match func.ret_abi {
                        ScalarAbi::IntU64 => {
                            let _ = writeln!(wrappers, "    return ({ret_ty})raw;");
                        }
                        ScalarAbi::IntI64 => {
                            let _ = writeln!(wrappers, "    return ({ret_ty})(int64_t)raw;");
                        }
                        _ => {
                            let _ = writeln!(wrappers, "    return ({ret_ty})ril_untag_int(raw);");
                        }
                    }
                }
                _ => {
                    let _ = writeln!(wrappers, "    {ret_ty} out;");
                    let _ = writeln!(wrappers, "    ril_memset(&out, 0, sizeof(out));");
                    let mut mctx = MarshalCtx {
                        program,
                        out: &mut wrappers,
                    };
                    emit_ril_word_to_c_val(
                        &mut mctx,
                        &exp.result,
                        "raw",
                        "out",
                        false,
                        "    ",
                        "ret",
                    )?;
                    let _ = writeln!(wrappers, "    {rt_destroy_stmt}");
                    let _ = writeln!(wrappers, "    return out;");
                }
            }
        }
        let _ = writeln!(wrappers, "}}\n");
    }

    let header_out = if options.emit_header { Some(hdr) } else { None };
    Ok((header_out, wrappers))
}
