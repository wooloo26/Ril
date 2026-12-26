use std::fmt::Write as _;

use lang_mir::{FfiSchema, Program};
use lang_source::diag::Diagnostic;

use super::{
    SMALL_INT_MAX, SMALL_INT_MIN,
    native_thunk::find_tag_id,
    types::{format_f64_c, format_i64_c, int_c_type, sanitize_ident, sum_has_payloads},
};

/// Emits C statements checking `expr` against `schema`. On failure sets `fault` and jumps to `fail_label`.
pub(super) fn emit_validate_c_value(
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
            let lo = min
                .unwrap_or(i128::from(SMALL_INT_MIN))
                .clamp(i128::from(SMALL_INT_MIN), i128::from(SMALL_INT_MAX))
                as i64;
            let hi = max
                .unwrap_or(i128::from(SMALL_INT_MAX))
                .clamp(i128::from(SMALL_INT_MIN), i128::from(SMALL_INT_MAX))
                as i64;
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
        FfiSchema::OwnedHandle { .. } => {
            let _ = writeln!(
                out,
                "{indent}if ((uint64_t)(({expr}).raw) == 0u || (uint64_t)(({expr}).raw) > UINT64_C(0x3FFFFFFFFFFFFFFF)) {{ fault.tag = RIL_FAULT_INVALID_HANDLE; fault.host_code = 0; goto {fail_label}; }}"
            );
        }
        FfiSchema::Record { fields, .. } => {
            for f in fields {
                let fexpr = format!("({expr}).{}", sanitize_ident(&f.name));
                emit_validate_c_value(&f.schema, &fexpr, fail_label, indent, depth + 1, out);
            }
        }
        FfiSchema::Str => {
            let _ = writeln!(
                out,
                "{indent}if (!ril_ffi_valid_utf8((const uint8_t *)(({expr}).ptr), ({expr}).len)) {{ fault.tag = RIL_FAULT_INVALID_TAG; fault.host_code = 0; goto {fail_label}; }}"
            );
        }
        FfiSchema::Bytes => {
            let _ = writeln!(
                out,
                "{indent}if (({expr}).len > 0u && ({expr}).ptr == NULL) {{ fault.tag = RIL_FAULT_LENGTH_MISMATCH; fault.host_code = 0; goto {fail_label}; }}"
            );
        }
        FfiSchema::Array { elem, .. } => {
            let _ = writeln!(
                out,
                "{indent}if (({expr}).len > 0u && ({expr}).ptr == NULL) {{ fault.tag = RIL_FAULT_LENGTH_MISMATCH; fault.host_code = 0; goto {fail_label}; }}"
            );
            let mut inner_chk = String::new();
            let next_indent = format!("{indent}    ");
            emit_validate_c_value(
                elem,
                &format!("(({expr}).ptr[_avi_{depth}])"),
                fail_label,
                &next_indent,
                depth + 1,
                &mut inner_chk,
            );
            if !inner_chk.is_empty() {
                let _ = writeln!(
                    out,
                    "{indent}for (size_t _avi_{depth} = 0; _avi_{depth} < ({expr}).len; _avi_{depth}++) {{"
                );
                out.push_str(&inner_chk);
                let _ = writeln!(out, "{indent}}}");
            }
        }
        FfiSchema::Sum { variants, .. } => {
            let n = variants.len();
            if sum_has_payloads(variants) {
                let _ = writeln!(
                    out,
                    "{indent}if ((uint32_t)(({expr}).tag) >= {n}u) {{ fault.tag = RIL_FAULT_INVALID_TAG; fault.host_code = 0; goto {fail_label}; }}"
                );
                let mut cases = String::new();
                for (i, v) in variants.iter().enumerate() {
                    if v.payloads.is_empty() {
                        continue;
                    }
                    let vfield = sanitize_ident(&v.tag);
                    let mut pchk = String::new();
                    let next_indent = format!("{indent}        ");
                    for (pi, p) in v.payloads.iter().enumerate() {
                        emit_validate_c_value(
                            p,
                            &format!("(({expr}).data.{vfield}._{pi})"),
                            fail_label,
                            &next_indent,
                            depth + 1 + pi,
                            &mut pchk,
                        );
                    }
                    if !pchk.is_empty() {
                        let _ = writeln!(cases, "{indent}    case {i}u:");
                        cases.push_str(&pchk);
                        let _ = writeln!(cases, "{indent}        break;");
                    }
                }
                if !cases.is_empty() {
                    let _ = writeln!(out, "{indent}switch ((uint32_t)(({expr}).tag)) {{");
                    out.push_str(&cases);
                    let _ = writeln!(out, "{indent}    default: break;");
                    let _ = writeln!(out, "{indent}}}");
                }
            } else {
                let _ = writeln!(
                    out,
                    "{indent}if ((uint32_t)({expr}) >= {n}u) {{ fault.tag = RIL_FAULT_INVALID_TAG; fault.host_code = 0; goto {fail_label}; }}"
                );
            }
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
pub(super) fn emit_c_to_ril(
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
        FfiSchema::F32 { .. } => {
            let _ = writeln!(out, "{indent}{dst_var} = ril_tag_f32((float)({src_expr}));");
        }
        FfiSchema::F64 { .. } => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = ril_ffi_box_f64(rt, ({src_expr}));"
            );
        }
        FfiSchema::Str => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = lrt_ffi_str_new(rt, (const uint8_t *)(({src_expr}).ptr), ({src_expr}).len);"
            );
        }
        FfiSchema::Bytes => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = lrt_ffi_bytes_new(rt, ({src_expr}).ptr, ({src_expr}).len);"
            );
        }
        FfiSchema::Array { elem, .. } => {
            let _ = writeln!(out, "{indent}{{");
            if matches!(elem.as_ref(), FfiSchema::F64 { .. }) {
                let _ = writeln!(
                    out,
                    "{indent}    uint64_t _arr_{depth} = lrt_f64_array(rt);"
                );
                let _ = writeln!(
                    out,
                    "{indent}    for (size_t _ai_{depth} = 0; _ai_{depth} < ({src_expr}).len; _ai_{depth}++) {{"
                );
                let _ = writeln!(
                    out,
                    "{indent}        (void)lrt_f64_array_push(rt, _arr_{depth}, ({src_expr}).ptr[_ai_{depth}]);"
                );
                let _ = writeln!(out, "{indent}    }}");
                let _ = writeln!(out, "{indent}    {dst_var} = _arr_{depth};");
            } else {
                let _ = writeln!(out, "{indent}    uint64_t _arr_{depth} = lrt_array(rt);");
                let _ = writeln!(
                    out,
                    "{indent}    for (size_t _ai_{depth} = 0; _ai_{depth} < ({src_expr}).len; _ai_{depth}++) {{"
                );
                let ev = format!("_ae_{depth}");
                let _ = writeln!(out, "{indent}        uint64_t {ev} = RIL_TAG_UNIT;");
                let next_indent = format!("{indent}        ");
                emit_c_to_ril(
                    program,
                    elem,
                    &format!("(({src_expr}).ptr[_ai_{depth}])"),
                    &ev,
                    handle_shape,
                    &next_indent,
                    depth + 1,
                    out,
                )?;
                let _ = writeln!(
                    out,
                    "{indent}        (void)lrt_append(rt, _arr_{depth}, {ev});"
                );
                let _ = writeln!(out, "{indent}    }}");
                let _ = writeln!(out, "{indent}    {dst_var} = _arr_{depth};");
            }
            let _ = writeln!(out, "{indent}}}");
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
        FfiSchema::OwnedHandle { .. } => {
            let _ = writeln!(
                out,
                "{indent}{dst_var} = ril_tag_int((int64_t)(uint64_t)({src_expr}).raw);"
            );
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
                    "{indent}    ril_ffi_store_field(rt, _rec_{depth}, {}u, {fv});",
                    f.ril_slot
                );
            }
            let _ = writeln!(out, "{indent}    {dst_var} = _rec_{depth};");
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Sum { variants, .. } => {
            if sum_has_payloads(variants) {
                let _ = writeln!(out, "{indent}switch ((uint32_t)(({src_expr}).tag)) {{");
                for (i, v) in variants.iter().enumerate() {
                    let tid = find_tag_id(program, &v.tag);
                    if v.payloads.is_empty() {
                        let _ = writeln!(
                            out,
                            "{indent}    case {i}u: {dst_var} = (((uint64_t){tid}u) << 3) | RIL_UNIT_TAG_BITS; break;"
                        );
                    } else {
                        let vfield = sanitize_ident(&v.tag);
                        let _ = writeln!(out, "{indent}    case {i}u: {{");
                        let _ = writeln!(
                            out,
                            "{indent}        uint64_t _sp_{depth}[{}];",
                            v.payloads.len()
                        );
                        let next_indent = format!("{indent}        ");
                        for (pi, p) in v.payloads.iter().enumerate() {
                            emit_c_to_ril(
                                program,
                                p,
                                &format!("(({src_expr}).data.{vfield}._{pi})"),
                                &format!("_sp_{depth}[{pi}]"),
                                handle_shape,
                                &next_indent,
                                depth + 1 + pi,
                                out,
                            )?;
                        }
                        let _ = writeln!(
                            out,
                            "{indent}        {dst_var} = ril_ffi_tag_make(rt, {tid}u, _sp_{depth}, {}u);",
                            v.payloads.len()
                        );
                        let _ = writeln!(out, "{indent}        break;");
                        let _ = writeln!(out, "{indent}    }}");
                    }
                }
                let _ = writeln!(out, "{indent}    default: {dst_var} = RIL_TAG_UNIT; break;");
                let _ = writeln!(out, "{indent}}}");
            } else {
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
pub(super) fn emit_ril_to_c(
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
        FfiSchema::F32 { .. } => {
            let _ = writeln!(out, "{indent}{dst_var} = ril_untag_f32({src_expr});");
        }
        FfiSchema::F64 { .. } => {
            if is_raw_f64 {
                let _ = writeln!(out, "{indent}{dst_var} = ({src_expr});");
            } else {
                let _ = writeln!(out, "{indent}{dst_var} = ril_unbox_f64({src_expr});");
            }
        }
        FfiSchema::Str => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(out, "{indent}    size_t _slen_{depth} = 0u;");
            let _ = writeln!(
                out,
                "{indent}    const uint8_t *_sptr_{depth} = lrt_ffi_str_ptr(rt, {src_expr}, &_slen_{depth});"
            );
            let _ = writeln!(
                out,
                "{indent}    {dst_var}.ptr = (const char *)_sptr_{depth};"
            );
            let _ = writeln!(out, "{indent}    {dst_var}.len = _slen_{depth};");
            let _ = writeln!(out, "{indent}}}");
        }
        FfiSchema::Bytes => {
            let _ = writeln!(out, "{indent}{{");
            let _ = writeln!(out, "{indent}    size_t _blen_{depth} = 0u;");
            let _ = writeln!(
                out,
                "{indent}    const uint8_t *_bptr_{depth} = lrt_ffi_bytes_ptr(rt, {src_expr}, &_blen_{depth});"
            );
            let _ = writeln!(out, "{indent}    {dst_var}.ptr = _bptr_{depth};");
            let _ = writeln!(out, "{indent}    {dst_var}.len = _blen_{depth};");
            let _ = writeln!(out, "{indent}}}");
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
        FfiSchema::OwnedHandle { .. } => {
            let _ = writeln!(
                out,
                "{indent}{dst_var}.raw = (uintptr_t)(uint64_t)ril_untag_int({src_expr});"
            );
        }
        FfiSchema::Record { fields, .. } => {
            for (fi, f) in fields.iter().enumerate() {
                let _ = writeln!(out, "{indent}{{");
                let _ = writeln!(
                    out,
                    "{indent}    uint64_t _rf_{depth}_{fi} = ril_ffi_load_field(rt, {src_expr}, {}u);",
                    f.ril_slot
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
            if sum_has_payloads(variants) {
                let _ = writeln!(out, "{indent}{{");
                let _ = writeln!(
                    out,
                    "{indent}    uint32_t _tid_{depth} = ril_ffi_tag_id(rt, {src_expr});"
                );
                let _ = writeln!(out, "{indent}    memset(&{dst_var}, 0, sizeof({dst_var}));");
                let _ = writeln!(out, "{indent}    switch (_tid_{depth}) {{");
                let next_indent = format!("{indent}            ");
                for (i, v) in variants.iter().enumerate() {
                    let vfield = sanitize_ident(&v.tag);
                    let _ = writeln!(out, "{indent}        case {}u: {{", v.tag_id);
                    let _ = writeln!(out, "{indent}            {dst_var}.tag = {i};");
                    for (pi, p) in v.payloads.iter().enumerate() {
                        let pv = format!("_spv_{depth}_{pi}");
                        let _ = writeln!(
                            out,
                            "{indent}            uint64_t {pv} = ril_ffi_tag_payload(rt, {src_expr}, {pi}u);"
                        );
                        emit_ril_to_c(
                            p,
                            &pv,
                            &format!("{dst_var}.data.{vfield}._{pi}"),
                            false,
                            &next_indent,
                            depth + 1 + pi,
                            out,
                        )?;
                    }
                    let _ = writeln!(out, "{indent}            break;");
                    let _ = writeln!(out, "{indent}        }}");
                }
                let _ = writeln!(out, "{indent}        default: {dst_var}.tag = 0; break;");
                let _ = writeln!(out, "{indent}    }}");
                let _ = writeln!(out, "{indent}}}");
            } else {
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
        }
        other => {
            return Err(Diagnostic::unsupported(format!(
                "cannot marshal Ril argument type `{other:?}` into `decl c`"
            )));
        }
    }
    Ok(())
}
