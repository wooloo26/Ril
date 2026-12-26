use std::{collections::BTreeMap, fmt::Write as _};

use lang_mir::{FfiMode, FfiSchema, ForeignFn, Program};
use lang_source::diag::Diagnostic;

use super::{
    c_wrapper_returns_f64, c_wrapper_symbol,
    marshal::{emit_c_to_ril, emit_ril_to_c, emit_validate_c_value},
    native_thunk::{WrapperTarget, emit_alloc_helpers, emit_fault_builder, find_handle_shape_id},
    types::{
        CTypeRegistry, buffer_elem_header_spec, buffer_elem_is_raw_c, sanitize_ident,
        schema_needs_validation,
    },
};

pub(super) fn emit_all_wrappers(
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

struct TransactionalCleanup {
    /// C statements to validate this `mut` shadow buffer/record after C returns.
    validate_code: String,
    /// C statements to commit this `mut` shadow buffer/record back into the original Ril object.
    commit_code: String,
    /// C statements to free any heap shadow allocation (runs on both commit and rollback).
    free_code: String,
}

fn schema_requires_gc_runtime(schema: &FfiSchema) -> bool {
    match schema {
        FfiSchema::Str
        | FfiSchema::Bytes
        | FfiSchema::Array {
            fixed_len: None, ..
        } => true,
        FfiSchema::Callable {
            params,
            result,
            zero_capture,
            ..
        } => {
            if *zero_capture {
                params.iter().any(|(_, s)| schema_requires_gc_runtime(s))
                    || schema_requires_gc_runtime(result)
            } else {
                true
            }
        }
        FfiSchema::Array { elem, .. } | FfiSchema::Buffer { elem } => {
            schema_requires_gc_runtime(elem)
        }
        FfiSchema::Record { fields, .. } => {
            fields.iter().any(|f| schema_requires_gc_runtime(&f.schema))
        }
        FfiSchema::Sum { variants, .. } => variants
            .iter()
            .any(|v| v.payloads.iter().any(schema_requires_gc_runtime)),
        FfiSchema::Option { inner, .. } => schema_requires_gc_runtime(inner),
        FfiSchema::Result { ok, err, .. } => {
            schema_requires_gc_runtime(ok) || schema_requires_gc_runtime(err)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_callback_trampoline(
    program: &Program,
    ffn: &ForeignFn,
    param_idx: usize,
    cb_params: &[(FfiMode, FfiSchema)],
    cb_result: &FfiSchema,
    zero_capture: bool,
    target: WrapperTarget,
    reg: &mut CTypeRegistry,
    handle_shape: u32,
    out: &mut String,
) -> Result<(String, String), Diagnostic> {
    let ret_c = reg.return_c_type(cb_result)?;
    let is_c_target = matches!(target, WrapperTarget::CTarget);
    let rt_ptr_ty = if is_c_target {
        "RilCoreRuntime *"
    } else {
        "void *"
    };
    let sys_buf_ty = if is_c_target {
        "RilSysBufHeader"
    } else {
        "RilThunkSysBufHeader"
    };
    let memset_fn = if is_c_target { "ril_memset" } else { "memset" };

    let (ctx_ty, tramp_fn) = if zero_capture {
        let slot_prefix = format!("ril_cfn_{}_{param_idx}", ffn.id.0);
        let tramp = format!("ril_cfn_tramp_{}_{param_idx}", ffn.id.0);
        let _ = writeln!(out, "#ifdef RIL_FREESTANDING");
        let _ = writeln!(out, "static uint64_t {slot_prefix}_addr = 0u;");
        let _ = writeln!(out, "static {rt_ptr_ty}{slot_prefix}_rt = NULL;");
        let _ = writeln!(out, "#else");
        let _ = writeln!(
            out,
            "static _Thread_local uint64_t {slot_prefix}_addr = 0u;"
        );
        let _ = writeln!(
            out,
            "static _Thread_local {rt_ptr_ty}{slot_prefix}_rt = NULL;"
        );
        let _ = writeln!(out, "#endif");
        let _ = write!(out, "static {ret_c} {tramp}(");
        if cb_params.is_empty() {
            let _ = write!(out, "void");
        } else {
            for (ci, (cm, cs)) in cb_params.iter().enumerate() {
                if ci > 0 {
                    let _ = write!(out, ", ");
                }
                let pty = reg.param_c_type(*cm, cs)?;
                if pty.ends_with('*') {
                    let _ = write!(out, "{pty}_cb_c_{ci}");
                } else {
                    let _ = write!(out, "{pty} _cb_c_{ci}");
                }
            }
        }
        let _ = writeln!(out, ") {{");
        let _ = writeln!(out, "    {rt_ptr_ty}rt = {slot_prefix}_rt;");
        let _ = writeln!(out, "    uint64_t _fn_addr = {slot_prefix}_addr;");
        let _ = writeln!(out, "    uint64_t _fn_env = RIL_TAG_UNIT;");
        (slot_prefix, tramp)
    } else {
        let ctx = format!("RilCbCtx_{}_{param_idx}", ffn.id.0);
        let tramp = format!("ril_cb_tramp_{}_{param_idx}", ffn.id.0);
        let _ = writeln!(
            out,
            "typedef struct {ctx} {{ {rt_ptr_ty}rt; uint64_t clo; }} {ctx};"
        );
        let _ = write!(out, "static {ret_c} {tramp}(void *_raw_ctx");
        for (ci, (cm, cs)) in cb_params.iter().enumerate() {
            let pty = reg.param_c_type(*cm, cs)?;
            if pty.ends_with('*') {
                let _ = write!(out, ", {pty}_cb_c_{ci}");
            } else {
                let _ = write!(out, ", {pty} _cb_c_{ci}");
            }
        }
        let _ = writeln!(out, ") {{");
        let _ = writeln!(out, "    {ctx} *_ctx = ({ctx} *)_raw_ctx;");
        let _ = writeln!(out, "    {rt_ptr_ty}rt = _ctx->rt;");
        let _ = writeln!(
            out,
            "    uint64_t _fn_addr = lrt_closure_address(rt, _ctx->clo, {}u);",
            cb_params.len()
        );
        let _ = writeln!(
            out,
            "    uint64_t _fn_env = lrt_closure_environment(rt, _ctx->clo);"
        );
        (ctx, tramp)
    };

    let mut ril_arg_names = Vec::with_capacity(cb_params.len());
    for (ci, (cm, cs)) in cb_params.iter().enumerate() {
        let rv = format!("_cb_r_{ci}");
        match cs {
            FfiSchema::Buffer { elem } => {
                // Zero-copy external view: stack-allocated 8-byte aligned header with RIL_BUF_FLAG_EXTERNAL (1).
                let (elem_size, elem_kind) = buffer_elem_header_spec(elem);
                let _ = writeln!(
                    out,
                    "    _Alignas(8) {sys_buf_ty} _ext_hdr_{ci} = {{ (uint8_t *)(void *)_cb_c_{ci}.ptr, _cb_c_{ci}.len, {elem_size}u, {elem_kind}u, 1u }};"
                );
                let _ = writeln!(out, "    uint64_t {rv} = ril_encode_ptr(&_ext_hdr_{ci});");
            }
            FfiSchema::Record {
                shape_id, fields, ..
            } if is_c_target && zero_capture => {
                // Stack-allocate record directly on the trampoline frame (zero GC/arena).
                let k = fields.len().max(1);
                let rec_var = format!("_cb_srec_{ci}");
                let src_base = if matches!(cm, FfiMode::Ref | FfiMode::Mut) {
                    format!("(*_cb_c_{ci})")
                } else {
                    format!("_cb_c_{ci}")
                };
                let _ = writeln!(
                    out,
                    "    struct {{ _Alignas(8) RilSeqHeader hdr; uint64_t fields[{k}]; }} {rec_var};"
                );
                let _ = writeln!(out, "    ril_memset(&{rec_var}, 0, sizeof({rec_var}));");
                let _ = writeln!(out, "    {rec_var}.hdr.header.kind = RIL_KIND_RECORD;");
                let _ = writeln!(out, "    {rec_var}.hdr.header.flags = RIL_FLAG_UNMANAGED;");
                let _ = writeln!(out, "    {rec_var}.hdr.header.aux = {shape_id}u;");
                let _ = writeln!(out, "    {rec_var}.hdr.len = {}u;", fields.len());
                for (fi, f) in fields.iter().enumerate() {
                    let fname = sanitize_ident(&f.name);
                    let fexpr = format!("{src_base}.{fname}");
                    if matches!(f.schema, FfiSchema::F64 { .. }) {
                        let _ = writeln!(
                            out,
                            "    {rec_var}.fields[{}] = ril_f64_to_u64({fexpr});",
                            f.ril_slot
                        );
                    } else {
                        emit_c_to_ril(
                            program,
                            &f.schema,
                            &fexpr,
                            &format!("{rec_var}.fields[{}]", f.ril_slot),
                            handle_shape,
                            "    ",
                            ci * 10 + fi + 1,
                            out,
                        )?;
                    }
                }
                let _ = writeln!(out, "    uint64_t {rv} = (uint64_t)(uintptr_t)&{rec_var};");
            }
            FfiSchema::Record { .. } if matches!(cm, FfiMode::Ref | FfiMode::Mut) => {
                let _ = writeln!(out, "    uint64_t {rv} = RIL_TAG_UNIT;");
                emit_c_to_ril(
                    program,
                    cs,
                    &format!("(*_cb_c_{ci})"),
                    &rv,
                    handle_shape,
                    "    ",
                    ci * 10 + 1,
                    out,
                )?;
            }
            _ => {
                let _ = writeln!(out, "    uint64_t {rv} = RIL_TAG_UNIT;");
                emit_c_to_ril(
                    program,
                    cs,
                    &format!("_cb_c_{ci}"),
                    &rv,
                    handle_shape,
                    "    ",
                    ci * 10 + 1,
                    out,
                )?;
            }
        }
        ril_arg_names.push(rv);
    }

    let mut fn_sig_tys = vec![rt_ptr_ty.to_owned(), "uint64_t".to_owned()];
    for _ in 0..cb_params.len() {
        fn_sig_tys.push("uint64_t".to_owned());
    }
    let mut call_list = vec!["rt".to_owned(), "_fn_env".to_owned()];
    call_list.extend(ril_arg_names);
    let _ = writeln!(
        out,
        "    typedef uint64_t (*_RilCbFn)({});",
        fn_sig_tys.join(", ")
    );
    let _ = writeln!(
        out,
        "    uint64_t _cb_out = ((_RilCbFn)(uintptr_t)_fn_addr)({});",
        call_list.join(", ")
    );
    if ret_c == "void" {
        let _ = writeln!(out, "    (void)_cb_out;");
    } else {
        let _ = writeln!(out, "    {ret_c} _cb_ret;");
        let _ = writeln!(out, "    {memset_fn}(&_cb_ret, 0, sizeof(_cb_ret));");
        emit_ril_to_c(cb_result, "_cb_out", "_cb_ret", false, "    ", 300, out)?;
        let _ = writeln!(out, "    return _cb_ret;");
    }
    let _ = writeln!(out, "}}\n");
    Ok((ctx_ty, tramp_fn))
}

fn emit_one_wrapper(
    program: &Program,
    ffn: &ForeignFn,
    reg: &mut CTypeRegistry,
    target: WrapperTarget,
    handle_shape: u32,
    out: &mut String,
) -> Result<(), Diagnostic> {
    let is_nogc_target = matches!(
        target,
        WrapperTarget::CTarget | WrapperTarget::NativeThunk { use_core_rt: true }
    );
    if is_nogc_target {
        let needs_gc = ffn
            .params
            .iter()
            .any(|p| schema_requires_gc_runtime(&p.schema))
            || schema_requires_gc_runtime(&ffn.result);
        if needs_gc {
            return Err(Diagnostic::unsupported(format!(
                "`decl c` function `{}` uses GC types (`str`, `bytes`, `[]T`, or callbacks) which require `--target native` with GC runtime",
                ffn.symbol
            )));
        }
    }

    // Pre-emit static C callback trampolines for any `Callable` parameters.
    let mut cb_tramps: BTreeMap<usize, (String, String)> = BTreeMap::new();
    for (i, p) in ffn.params.iter().enumerate() {
        if let FfiSchema::Callable {
            params,
            result,
            zero_capture,
            ..
        } = &p.schema
        {
            let pair = emit_callback_trampoline(
                program,
                ffn,
                i,
                params,
                result,
                *zero_capture,
                target,
                reg,
                handle_shape,
                out,
            )?;
            cb_tramps.insert(i, pair);
        }
    }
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
                "static {ret_c} {}(RilCoreRuntime *rt",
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
        let _ = writeln!(out, "    RilCoreRuntime *_prev_ffi_rt = ril_active_ffi_rt;");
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
        match &p.schema {
            FfiSchema::Buffer { elem } => {
                let elem_c = reg.value_c_type(elem)?;
                let is_raw = buffer_elem_is_raw_c(elem);
                if p.mode == FfiMode::Mut && !(call_infallible && is_raw) {
                    let _ = writeln!(out, "    {elem_c} *_buf_shadow_{i} = NULL;");
                } else if p.mode != FfiMode::Mut && !is_raw {
                    let _ = writeln!(out, "    {elem_c} *_buf_tmp_{i} = NULL;");
                }
            }
            FfiSchema::Array {
                elem,
                fixed_len: None,
                ..
            } => {
                let elem_c = reg.value_c_type(elem)?;
                let is_f64 = matches!(elem.as_ref(), FfiSchema::F64 { .. });
                if p.mode == FfiMode::Mut || !is_f64 {
                    let _ = writeln!(out, "    {elem_c} *_dyn_arr_{i} = NULL;");
                }
            }
            _ => {}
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
                    let _ = writeln!(
                        out,
                        "            uint64_t _aw_{i} = ril_ffi_arr_get(_av_{i}, _ai);"
                    );
                    emit_ril_to_c(
                        elem,
                        &format!("_aw_{i}"),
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
                        let _ =
                            writeln!(commit_code, "            uint64_t _cw_{i} = RIL_TAG_UNIT;");
                        emit_c_to_ril(
                            program,
                            elem,
                            &format!("{sh_var}[_ci]"),
                            &format!("_cw_{i}"),
                            handle_shape,
                            "            ",
                            i * 10 + 3,
                            &mut commit_code,
                        )?;
                        let _ = writeln!(
                            commit_code,
                            "            ril_ffi_arr_set(_avc_{i}, _ci, _cw_{i});"
                        );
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
            FfiSchema::Array {
                elem,
                fixed_len: None,
                ..
            } => {
                let elem_c = reg.value_c_type(elem)?;
                let is_f64 = matches!(elem.as_ref(), FfiSchema::F64 { .. });
                let _ = writeln!(out, "    size_t _dlen_{i} = 0u;");
                if is_f64 {
                    let _ = writeln!(
                        out,
                        "    const {f64_vec_ty} *_dv_{i} = (({arg_expr}) != 0 && (({arg_expr}) & 7u) == 0) ? (const {f64_vec_ty} *)(uintptr_t)({arg_expr}) : NULL;"
                    );
                    let _ = writeln!(out, "    if (_dv_{i} != NULL) _dlen_{i} = _dv_{i}->len;");
                } else {
                    let _ = writeln!(
                        out,
                        "    const {raw_vec_ty} *_dv_{i} = (({arg_expr}) != 0 && (({arg_expr}) & 7u) == 0) ? (const {raw_vec_ty} *)(uintptr_t)({arg_expr}) : NULL;"
                    );
                    let _ = writeln!(out, "    if (_dv_{i} != NULL) _dlen_{i} = _dv_{i}->len;");
                }
                if p.mode != FfiMode::Mut && is_f64 {
                    let slice_ty = reg.value_c_type(&p.schema)?;
                    let _ = writeln!(
                        out,
                        "    {slice_ty} _c_arg_{i} = {{ (_dv_{i} != NULL) ? _dv_{i}->ptr : NULL, _dlen_{i} }};"
                    );
                    call_args.push(format!("_c_arg_{i}"));
                } else {
                    let sh_var = format!("_dyn_arr_{i}");
                    uses_fail_label = true;
                    let _ = writeln!(out, "    if (_dlen_{i} > 0u) {{");
                    let _ = writeln!(
                        out,
                        "        {sh_var} = ({elem_c} *)malloc(_dlen_{i} * sizeof({elem_c}));"
                    );
                    let _ = writeln!(
                        out,
                        "        if ({sh_var} == NULL) {{ fault.tag = RIL_FAULT_OUT_OF_MEMORY; fault.host_code = 0; goto _ffi_fail; }}"
                    );
                    if is_f64 {
                        let _ = writeln!(
                            out,
                            "        memcpy({sh_var}, _dv_{i}->ptr, _dlen_{i} * sizeof(double));"
                        );
                    } else {
                        let _ = writeln!(
                            out,
                            "        for (size_t _ai = 0; _ai < _dlen_{i}; _ai++) {{"
                        );
                        let _ = writeln!(
                            out,
                            "            uint64_t _daw_{i} = ril_ffi_arr_get(_dv_{i}, _ai);"
                        );
                        emit_ril_to_c(
                            elem,
                            &format!("_daw_{i}"),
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
                        let _ = writeln!(
                            out,
                            "    {slice_ty} _c_arg_{i} = {{ {sh_var}, _dlen_{i} }};"
                        );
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
                            let _ = writeln!(
                                val_code,
                                "    for (size_t _vi = 0; _vi < _dlen_{i}; _vi++) {{"
                            );
                            val_code.push_str(&elem_check);
                            let _ = writeln!(val_code, "    }}");
                        }
                        let mut commit_code = String::new();
                        let _ = writeln!(
                            commit_code,
                            "    if ({sh_var} != NULL && _dv_{i} != NULL) {{"
                        );
                        if is_f64 {
                            let _ = writeln!(
                                commit_code,
                                "        memcpy((double *)_dv_{i}->ptr, {sh_var}, _dlen_{i} * sizeof(double));"
                            );
                        } else {
                            let _ = writeln!(
                                commit_code,
                                "        {raw_vec_ty} *_dvc_{i} = ({raw_vec_ty} *)(uintptr_t)({arg_expr});"
                            );
                            let _ = writeln!(
                                commit_code,
                                "        for (size_t _ci = 0; _ci < _dlen_{i}; _ci++) {{"
                            );
                            let _ = writeln!(
                                commit_code,
                                "            uint64_t _dcw_{i} = RIL_TAG_UNIT;"
                            );
                            emit_c_to_ril(
                                program,
                                elem,
                                &format!("{sh_var}[_ci]"),
                                &format!("_dcw_{i}"),
                                handle_shape,
                                "            ",
                                i * 10 + 3,
                                &mut commit_code,
                            )?;
                            let _ = writeln!(
                                commit_code,
                                "            ril_ffi_arr_set(_dvc_{i}, _ci, _dcw_{i});"
                            );
                            let _ = writeln!(commit_code, "        }}");
                        }
                        let _ = writeln!(commit_code, "    }}");
                        cleanups.push(TransactionalCleanup {
                            validate_code: val_code,
                            commit_code,
                            free_code: format!("    free({sh_var});\n"),
                        });
                    } else {
                        let slice_ty = reg.value_c_type(&p.schema)?;
                        let _ = writeln!(
                            out,
                            "    {slice_ty} _c_arg_{i} = {{ {sh_var}, _dlen_{i} }};"
                        );
                        call_args.push(format!("_c_arg_{i}"));
                        cleanups.push(TransactionalCleanup {
                            validate_code: String::new(),
                            commit_code: String::new(),
                            free_code: format!("    free({sh_var});\n"),
                        });
                    }
                }
            }
            FfiSchema::Callable { zero_capture, .. } => {
                let cb_ty = reg.value_c_type(&p.schema)?;
                let (ctx_or_slot, tramp_fn) = cb_tramps
                    .get(&i)
                    .ok_or_else(|| Diagnostic::unsupported("missing callback trampoline"))?;
                if *zero_capture {
                    let rt_ptr_ty = match target {
                        WrapperTarget::CTarget => "RilCoreRuntime *",
                        WrapperTarget::NativeThunk { .. } => "void *",
                    };
                    let _ = writeln!(out, "    uint64_t _prev_cfn_addr_{i} = {ctx_or_slot}_addr;");
                    let _ = writeln!(out, "    {rt_ptr_ty}_prev_cfn_rt_{i} = {ctx_or_slot}_rt;");
                    let _ = writeln!(out, "    {ctx_or_slot}_addr = {arg_expr};");
                    let _ = writeln!(out, "    {ctx_or_slot}_rt = rt;");
                    let _ = writeln!(out, "    {cb_ty} _c_arg_{i} = {tramp_fn};");
                    call_args.push(format!("_c_arg_{i}"));
                    cleanups.push(TransactionalCleanup {
                        validate_code: String::new(),
                        commit_code: String::new(),
                        free_code: format!(
                            "    {ctx_or_slot}_addr = _prev_cfn_addr_{i};\n    {ctx_or_slot}_rt = _prev_cfn_rt_{i};\n"
                        ),
                    });
                } else {
                    let _ = writeln!(out, "    {ctx_or_slot} _cb_ctx_{i} = {{ rt, {arg_expr} }};");
                    let _ = writeln!(
                        out,
                        "    {cb_ty} _c_arg_{i} = {{ {tramp_fn}, &_cb_ctx_{i} }};"
                    );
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
