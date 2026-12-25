//! Lowers `lang_ty::Ty` + `lang_hir::DeclFnInfo` into serializable MIR `ForeignFn` & `FfiSchema`.

use std::collections::HashSet;

use lang_hir::{DefinitionId, StdType};
use lang_syntax::syntax::{Mode, StmtKind};
use lang_ty::{
    AdtKind, BoundExpr, FloatBound, GenericValue, Ty, TypeRefinement, Value, ValueUnionMember,
};
use num_traits::ToPrimitive as _;

use super::Lowering;
use crate::ffi::{
    ExportedFn, FfiField, FfiLiteral, FfiMode, FfiSchema, FfiVariant, ForeignFn, ForeignFnId,
    ForeignParam,
};

const JS_SAFE_INT_MIN: i128 = -(1i128 << 53) + 1;
const JS_SAFE_INT_MAX: i128 = (1i128 << 53) - 1;

fn apply_int_interval(schema: &mut FfiSchema, lo: i128, hi: i128) {
    if let FfiSchema::Int {
        min,
        max,
        safe_js_number,
    } = schema
        && lo <= hi
    {
        *min = Some(min.map_or(lo, |cur| cur.max(lo)));
        *max = Some(max.map_or(hi, |cur| cur.min(hi)));
        if let (Some(lo_v), Some(hi_v)) = (*min, *max)
            && lo_v >= JS_SAFE_INT_MIN
            && hi_v <= JS_SAFE_INT_MAX
        {
            *safe_js_number = true;
        }
    }
}

fn apply_return_proof_bounds(schema: &mut FfiSchema, proofs: &[lang_ty::proofs::ExportProof]) {
    use lang_ty::dbm::{ProofAtom, ProofPred};
    if !matches!(schema, FfiSchema::Int { .. }) {
        return;
    }
    let is_subject = |a: &ProofAtom| -> bool {
        matches!(a, ProofAtom::Val(p) if p.param_idx == 0 && p.path.is_empty() && !p.is_entry)
    };
    let mut lo = i128::MIN;
    let mut hi = i128::MAX;
    let mut bounded = false;
    fn collect(
        pred: &ProofPred<ProofAtom>,
        is_subject: &dyn Fn(&ProofAtom) -> bool,
        lo: &mut i128,
        hi: &mut i128,
        bounded: &mut bool,
    ) {
        match pred {
            ProofPred::And(items) => {
                for p in items {
                    collect(p, is_subject, lo, hi, bounded);
                }
            }
            ProofPred::DiffLe { lhs, rhs, bound } => {
                if lhs.is_none() && rhs.as_ref().is_some_and(is_subject) {
                    // 0 - x <= bound  =>  x >= -bound
                    *lo = (*lo).max(-*bound);
                    *bounded = true;
                } else if lhs.as_ref().is_some_and(is_subject) && rhs.is_none() {
                    // x - 0 <= bound  =>  x <= bound
                    *hi = (*hi).min(*bound);
                    *bounded = true;
                }
            }
            _ => {}
        }
    }
    for ep in proofs {
        if !ep.is_payload
            && let Some(pred) = &ep.pred
        {
            collect(pred, &is_subject, &mut lo, &mut hi, &mut bounded);
        }
    }
    if bounded && lo <= hi {
        apply_int_interval(schema, lo, hi);
    }
}

pub(super) const fn ffi_mode(mode: Mode) -> FfiMode {
    match mode {
        Mode::Ref => FfiMode::Ref,
        Mode::Mut => FfiMode::Mut,
        Mode::Shared => FfiMode::Shared,
        Mode::Plain | Mode::New | Mode::Via | Mode::Infer => FfiMode::Plain,
    }
}

fn pascal_to_snake(name: &str) -> String {
    let mut out = String::with_capacity(name.len() + 4);
    let chars: Vec<char> = name.chars().collect();
    for (idx, &ch) in chars.iter().enumerate() {
        if ch.is_ascii_uppercase() {
            let prev = idx.checked_sub(1).and_then(|i| chars.get(i));
            let prev_is_lower = prev.is_some_and(char::is_ascii_lowercase);
            let prev_is_digit = prev.is_some_and(char::is_ascii_digit);
            let next_is_lower = chars.get(idx + 1).is_some_and(char::is_ascii_lowercase);
            if idx > 0 && (prev_is_lower || prev_is_digit || next_is_lower) {
                out.push('_');
            }
            out.push(ch.to_ascii_lowercase());
        } else {
            out.push(ch);
        }
    }
    out
}

impl Lowering<'_> {
    pub(super) fn register_foreign_fn(&mut self, def_id: DefinitionId) -> ForeignFnId {
        if let Some(&fid) = self.foreign_index.get(&def_id) {
            return fid;
        }
        let fid = ForeignFnId(self.foreign_fns.len());
        self.foreign_index.insert(def_id, fid);

        let hir = &self.typed.hir;
        let def = hir.definition(def_id);
        let ril_name = hir.export_name(def_id);
        let source_file = hir
            .file(def.name.span.file)
            .path
            .to_string_lossy()
            .into_owned();
        let decl_info = hir.decl_info(def_id);
        let decl_target = decl_info
            .map(|d| d.target.clone())
            .unwrap_or_else(|| hir.target.as_str().to_owned());

        let decl_namespace = decl_info.map(|d| d.namespace.clone()).unwrap_or_default();

        let symbol = self
            .extract_str_attr(def.name.span.file, def.stmt, "Symbol")
            .unwrap_or_else(|| {
                if decl_target == "c" && !decl_namespace.is_empty() {
                    format!("{}_{}", pascal_to_snake(&decl_namespace), def.name.value)
                } else {
                    def.name.value.clone()
                }
            });
        let module_override = decl_info
            .and_then(|d| self.extract_str_attr(def.name.span.file, Some(d.decl_stmt), "Module"));

        let callable = self.typed.callables.get(&def_id);
        let mut params = Vec::new();
        let mut is_async = false;
        let mut retains_shared = false;
        let mut returns_ffi_error = false;
        let mut returns_ffi_fault = false;
        let mut result = FfiSchema::Unit;

        if let Some(call) = callable {
            is_async = call.effects.iter().any(|eff| {
                hir.effect_by_label(eff)
                    .is_some_and(|eid| hir.is_ffi_async_effect(eid))
            });
            retains_shared = def.stmt.is_some_and(|stmt_id| {
                matches!(
                    &hir.file(def.name.span.file).ast.stmt(stmt_id).value.kind,
                    StmtKind::Function(f) if f.signature.obligations.state.iter().any(|c| c.kind == lang_syntax::syntax::StateKind::Share)
                )
            });
            let param_meta: Vec<(String, Option<DefinitionId>)> = def
                .stmt
                .and_then(|stmt_id| {
                    if let StmtKind::Function(fun) =
                        &hir.file(def.name.span.file).ast.stmt(stmt_id).value.kind
                    {
                        Some(
                            fun.signature
                                .params
                                .iter()
                                .filter(|p| !p.is_meta)
                                .enumerate()
                                .map(|(i, p)| {
                                    let name = p
                                        .name
                                        .as_ref()
                                        .map_or_else(|| format!("arg{i}"), |n| n.value.clone());
                                    let pdef = p
                                        .name
                                        .as_ref()
                                        .and_then(|n| hir.resolve(n.span))
                                        .and_then(lang_hir::Resolution::definition);
                                    (name, pdef)
                                })
                                .collect(),
                        )
                    } else {
                        None
                    }
                })
                .unwrap_or_default();

            let retains_capture = def.stmt.is_some_and(|stmt_id| {
                matches!(
                    &hir.file(def.name.span.file).ast.stmt(stmt_id).value.kind,
                    StmtKind::Function(f) if f.signature.obligations.state.iter().any(|c| c.kind == lang_syntax::syntax::StateKind::Capture)
                )
            });
            for (idx, param) in call.parameters.iter().enumerate() {
                if param.is_meta {
                    continue;
                }
                let (name, pdef) = param_meta
                    .get(idx)
                    .cloned()
                    .unwrap_or_else(|| (format!("arg{idx}"), None));
                let mode = ffi_mode(param.mode);
                let mut schema = self.lower_ffi_schema(
                    &param.ty,
                    mode == FfiMode::Shared || retains_capture,
                    &mut HashSet::new(),
                );
                if let Some(pid) = pdef
                    && let Some(&(lo, hi)) = self.typed.proofs.param_int_bounds.get(&pid)
                {
                    apply_int_interval(&mut schema, lo, hi);
                }
                params.push(ForeignParam { name, mode, schema });
            }

            result = self.lower_ffi_schema(&call.result, false, &mut HashSet::new());
            if let Some(proofs) = self.typed.proofs.exported_return_proofs.get(&def_id) {
                apply_return_proof_bounds(&mut result, proofs);
            }
            if let FfiSchema::Result {
                is_ffi_error: err_flag,
                is_ffi_fault: fault_flag,
                ..
            } = &result
            {
                returns_ffi_error = *err_flag;
                returns_ffi_fault = *fault_flag;
            }
            if decl_target == "c" {
                fn intern_schema_tags(this: &mut Lowering<'_>, schema: &FfiSchema) {
                    match schema {
                        FfiSchema::Sum { variants, .. } => {
                            for v in variants {
                                let _ = this.intern_tag(&v.tag);
                                for p in &v.payloads {
                                    intern_schema_tags(this, p);
                                }
                            }
                        }
                        FfiSchema::Option { inner, .. } => {
                            let _ = this.intern_tag("None");
                            let _ = this.intern_tag("Some");
                            intern_schema_tags(this, inner);
                        }
                        FfiSchema::Result { ok, err, .. } => {
                            let _ = this.intern_tag("Ok");
                            let _ = this.intern_tag("Err");
                            intern_schema_tags(this, ok);
                            intern_schema_tags(this, err);
                        }
                        FfiSchema::Record { fields, .. } => {
                            for f in fields {
                                intern_schema_tags(this, &f.schema);
                            }
                        }
                        FfiSchema::Array { elem, .. } | FfiSchema::Buffer { elem } => {
                            intern_schema_tags(this, elem);
                        }
                        FfiSchema::Callable { params, result, .. } => {
                            for (_, s) in params {
                                intern_schema_tags(this, s);
                            }
                            intern_schema_tags(this, result);
                        }
                        _ => {}
                    }
                }
                for p in &params {
                    intern_schema_tags(self, &p.schema);
                }
                intern_schema_tags(self, &result);
                if returns_ffi_fault {
                    for tag in [
                        "Ok",
                        "Err",
                        "OutOfRange",
                        "NonFinite",
                        "InvalidTag",
                        "InvalidHandle",
                        "LengthMismatch",
                        "OutOfMemory",
                        "HostError",
                    ] {
                        let _ = self.intern_tag(tag);
                    }
                }
                let _ = self.intern_record_shape(vec![
                    ("gen".to_owned(), false),
                    ("slot".to_owned(), false),
                ]);
            }
        }

        self.foreign_fns.push(ForeignFn {
            id: fid,
            ril_name,
            decl_namespace,
            symbol,
            module_override,
            source_file,
            decl_target,
            params,
            result,
            is_async,
            returns_ffi_error,
            returns_ffi_fault,
            retains_shared,
        });
        fid
    }

    pub(super) fn build_exported_fn(
        &mut self,
        def_id: DefinitionId,
        fn_id: crate::FunctionId,
    ) -> Option<ExportedFn> {
        let hir = &self.typed.hir;
        let def = hir.definition(def_id);
        let call = self.typed.callables.get(&def_id)?;
        let is_async = call.effects.iter().any(|eff| {
            hir.effect_by_label(eff)
                .is_some_and(|eid| hir.is_ffi_async_effect(eid))
        });
        let param_meta: Vec<(String, Option<DefinitionId>)> = def
            .stmt
            .and_then(|stmt_id| {
                if let StmtKind::Function(fun) =
                    &hir.file(def.name.span.file).ast.stmt(stmt_id).value.kind
                {
                    Some(
                        fun.signature
                            .params
                            .iter()
                            .filter(|p| !p.is_meta)
                            .enumerate()
                            .map(|(i, p)| {
                                let name = p
                                    .name
                                    .as_ref()
                                    .map_or_else(|| format!("arg{i}"), |n| n.value.clone());
                                let pdef = p
                                    .name
                                    .as_ref()
                                    .and_then(|n| hir.resolve(n.span))
                                    .and_then(lang_hir::Resolution::definition);
                                (name, pdef)
                            })
                            .collect(),
                    )
                } else {
                    None
                }
            })
            .unwrap_or_default();
        let mut params = Vec::new();
        for (idx, param) in call.parameters.iter().enumerate() {
            if param.is_meta {
                continue;
            }
            let (name, pdef) = param_meta
                .get(idx)
                .cloned()
                .unwrap_or_else(|| (format!("arg{idx}"), None));
            let mode = ffi_mode(param.mode);
            let mut schema =
                self.lower_ffi_schema(&param.ty, mode == FfiMode::Shared, &mut HashSet::new());
            if let Some(pid) = pdef
                && let Some(&(lo, hi)) = self.typed.proofs.param_int_bounds.get(&pid)
            {
                apply_int_interval(&mut schema, lo, hi);
            }
            params.push(ForeignParam { name, mode, schema });
        }
        let mut result = self.lower_ffi_schema(&call.result, false, &mut HashSet::new());
        if let Some(proofs) = self.typed.proofs.exported_return_proofs.get(&def_id) {
            apply_return_proof_bounds(&mut result, proofs);
        }
        let symbol = self.extract_str_attr(def.name.span.file, def.stmt, "Symbol");
        Some(ExportedFn {
            name: def.name.value.clone(),
            symbol,
            function: fn_id,
            params,
            result,
            is_async,
        })
    }

    fn extract_str_attr(
        &self,
        file: lang_source::span::FileId,
        stmt: Option<lang_syntax::syntax::StmtId>,
        attr_name: &str,
    ) -> Option<String> {
        let stmt_id = stmt?;
        let ast = &self.typed.hir.file(file).ast;
        let attrs = &ast.stmt(stmt_id).value.attrs;
        for &attr_expr in attrs {
            if let lang_syntax::syntax::Expr::Wrap { path, args } = &ast.expr(attr_expr).value
                && path
                    .segments
                    .last()
                    .is_some_and(|s| s.name.value == attr_name)
                && let [arg] = args.as_slice()
                && let lang_syntax::syntax::Expr::Literal(lit) = &ast.expr(arg.value).value
            {
                let raw = lit.text.as_str();
                let inner = raw
                    .strip_prefix('"')
                    .and_then(|s| s.strip_suffix('"'))
                    .unwrap_or(raw);
                return Some(inner.to_owned());
            }
        }
        None
    }

    pub(super) fn lower_ffi_schema(
        &mut self,
        ty: &Ty,
        shared_cb: bool,
        active: &mut HashSet<DefinitionId>,
    ) -> FfiSchema {
        match ty {
            Ty::Unit => FfiSchema::Unit,
            Ty::Bool => FfiSchema::Bool,
            Ty::Int => FfiSchema::Int {
                min: None,
                max: None,
                safe_js_number: false,
            },
            Ty::F32 => FfiSchema::F32 {
                finite: false,
                non_nan: false,
                min: None,
                max: None,
            },
            Ty::F64 => FfiSchema::F64 {
                finite: false,
                non_nan: false,
                min: None,
                max: None,
            },
            Ty::Str => FfiSchema::Str,
            Ty::Bytes => FfiSchema::Bytes,
            Ty::Literal(val) => match value_to_ffi_literal(val) {
                Some(lit) => FfiSchema::LiteralUnion(vec![lit]),
                None => FfiSchema::Any,
            },
            Ty::Refined(base, refs) => self.lower_refined_schema(base, refs, shared_cb, active),
            Ty::Array(member) => FfiSchema::Array {
                elem: Box::new(self.lower_ffi_schema(&member.ty, false, active)),
                elem_mode: ffi_mode(member.mode.mode),
                fixed_len: None,
            },
            Ty::Tuple(members) => FfiSchema::Tuple(
                members
                    .iter()
                    .map(|m| self.lower_ffi_schema(&m.ty, false, active))
                    .collect(),
            ),
            Ty::Map(k, v) => FfiSchema::Map {
                key: Box::new(self.lower_ffi_schema(k, false, active)),
                val: Box::new(self.lower_ffi_schema(&v.ty, false, active)),
                val_mode: ffi_mode(v.mode.mode),
            },
            Ty::Record(fields, _) => {
                let shape_fields: Vec<(String, bool)> = fields
                    .iter()
                    .map(|(k, m)| (k.clone(), m.ty.erased_base() == Ty::F64))
                    .collect();
                let shape_id = self.intern_record_shape(shape_fields);
                let mut ffi_fields = Vec::with_capacity(fields.len());
                let mut acyclic = true;
                for (slot_idx, (name, member)) in fields.iter().enumerate() {
                    let slot_var = member.mode.variable;
                    let mode = ffi_mode(member.mode.mode);
                    if slot_var || mode != FfiMode::Plain {
                        acyclic = false;
                    }
                    ffi_fields.push(FfiField {
                        name: name.clone(),
                        ril_slot: slot_idx,
                        slot_var,
                        mode,
                        schema: self.lower_ffi_schema(&member.ty, false, active),
                    });
                }
                FfiSchema::Record {
                    shape_id,
                    name: None,
                    fields: ffi_fields,
                    acyclic,
                    sealed: false,
                    min_align: None,
                    packed: false,
                }
            }
            Ty::Callable(sig) => {
                let is_async = sig.effects.iter().any(|eff| {
                    self.typed
                        .hir
                        .effect_by_label(eff)
                        .is_some_and(|eid| self.typed.hir.is_ffi_async_effect(eid))
                });
                let params = sig
                    .parameters
                    .iter()
                    .filter(|p| !p.is_meta)
                    .map(|p| {
                        let m = ffi_mode(p.mode);
                        (
                            m,
                            self.lower_ffi_schema(&p.ty, m == FfiMode::Shared, active),
                        )
                    })
                    .collect();
                let result = Box::new(self.lower_ffi_schema(&sig.result, false, active));
                FfiSchema::Callable {
                    params,
                    result,
                    is_async,
                    shared: shared_cb,
                    zero_capture: false,
                }
            }
            Ty::Adt(adt) => {
                let def_id = adt.definition;
                let name = self.typed.hir.definition(def_id).name.value.clone();
                if self.typed.hir.is_ffi_handle(def_id) {
                    return FfiSchema::Handle { name };
                }
                if self.typed.hir.is_ffi_owned_handle(def_id) {
                    let tag = adt
                        .arguments
                        .first()
                        .and_then(|a| match a {
                            GenericValue::Type(Ty::Adt(tag_adt)) => Some(
                                self.typed
                                    .hir
                                    .definition(tag_adt.definition)
                                    .name
                                    .value
                                    .clone(),
                            ),
                            _ => None,
                        })
                        .unwrap_or_else(|| "Owned".to_owned());
                    return FfiSchema::OwnedHandle { tag };
                }
                if self.typed.hir.is_ffi_cfn(def_id) {
                    if let Some(GenericValue::Type(inner_ty)) = adt.arguments.first()
                        && let FfiSchema::Callable {
                            params,
                            result,
                            is_async,
                            shared,
                            ..
                        } = self.lower_ffi_schema(inner_ty, false, active)
                    {
                        return FfiSchema::Callable {
                            params,
                            result,
                            is_async,
                            shared,
                            zero_capture: true,
                        };
                    }
                    return FfiSchema::Any;
                }
                match self.typed.hir.std_type(def_id) {
                    Some(StdType::SysBuffer) => {
                        let elem_ty = adt
                            .arguments
                            .first()
                            .and_then(|a| match a {
                                GenericValue::Type(t) => Some(t),
                                _ => None,
                            })
                            .unwrap_or(&Ty::Unknown);
                        let elem = self.lower_ffi_schema(elem_ty, false, active);
                        return FfiSchema::Buffer {
                            elem: Box::new(elem),
                        };
                    }
                    Some(StdType::Option) => {
                        let inner_ty = adt
                            .arguments
                            .first()
                            .and_then(|a| match a {
                                GenericValue::Type(t) => Some(t),
                                _ => None,
                            })
                            .unwrap_or(&Ty::Unknown);
                        let inner = self.lower_ffi_schema(inner_ty, false, active);
                        let flatten_null =
                            !matches!(inner, FfiSchema::Option { .. } | FfiSchema::Unit);
                        return FfiSchema::Option {
                            inner: Box::new(inner),
                            flatten_null,
                        };
                    }
                    Some(StdType::Result) => {
                        let ok_ty = adt
                            .arguments
                            .first()
                            .and_then(|a| match a {
                                GenericValue::Type(t) => Some(t),
                                _ => None,
                            })
                            .unwrap_or(&Ty::Unknown);
                        let err_ty = adt
                            .arguments
                            .get(1)
                            .and_then(|a| match a {
                                GenericValue::Type(t) => Some(t),
                                _ => None,
                            })
                            .unwrap_or(&Ty::Unknown);
                        let is_ffi_error = matches!(
                            err_ty.base_ty(),
                            Ty::Adt(e_adt) if self.typed.hir.is_ffi_error(e_adt.definition)
                        );
                        let is_ffi_fault = matches!(
                            err_ty.base_ty(),
                            Ty::Adt(e_adt) if self.typed.hir.is_ffi_fault(e_adt.definition)
                        );
                        return FfiSchema::Result {
                            ok: Box::new(self.lower_ffi_schema(ok_ty, false, active)),
                            err: Box::new(self.lower_ffi_schema(err_ty, false, active)),
                            is_ffi_error,
                            is_ffi_fault,
                        };
                    }
                    _ => {}
                }
                if !active.insert(def_id) {
                    return FfiSchema::Opaque { name };
                }
                let res = match adt.kind {
                    AdtKind::Nominal => {
                        if let Some(layout) = self.typed.adts.nominal_layouts.get(&def_id).cloned()
                        {
                            if self.layout_is_ffi_handle(&layout, &mut HashSet::new()) {
                                FfiSchema::Handle { name }
                            } else {
                                let is_sealed = adt.is_sealed()
                                    || self
                                        .typed
                                        .adts
                                        .field_visibilities
                                        .get(&def_id)
                                        .is_some_and(|m| m.values().any(|v| v.is_sealed()));
                                let layout_attrs = self.typed.layout_attrs(def_id);
                                let mut inner = self.lower_ffi_schema(&layout, false, active);
                                if let FfiSchema::Record {
                                    name: rec_name,
                                    fields,
                                    sealed,
                                    min_align,
                                    packed,
                                    ..
                                } = &mut inner
                                {
                                    *rec_name = Some(name);
                                    *sealed = is_sealed;
                                    *min_align = layout_attrs.min_align;
                                    *packed = layout_attrs.is_packed;
                                    if layout_attrs.is_c
                                        && let Some(order) = self.typed.adt_decl_field_order(def_id)
                                        && order.len() == fields.len()
                                    {
                                        let mut reordered = Vec::with_capacity(fields.len());
                                        for fname in &order {
                                            if let Some(pos) =
                                                fields.iter().position(|f| &f.name == fname)
                                            {
                                                reordered.push(fields.remove(pos));
                                            }
                                        }
                                        reordered.append(fields);
                                        *fields = reordered;
                                    }
                                }
                                inner
                            }
                        } else {
                            FfiSchema::Opaque { name }
                        }
                    }
                    AdtKind::Sum => {
                        if let Some(variants) =
                            self.typed.adts.sum_variant_payloads.get(&def_id).cloned()
                        {
                            let mut ffi_variants = Vec::with_capacity(variants.len());
                            for (vname, payloads) in variants {
                                let tag_id = self.intern_tag(&vname);
                                let lowered_payloads = payloads
                                    .iter()
                                    .map(|p| self.lower_ffi_schema(p, false, active))
                                    .collect();
                                ffi_variants.push(FfiVariant {
                                    tag: vname,
                                    tag_id,
                                    payloads: lowered_payloads,
                                });
                            }
                            FfiSchema::Sum {
                                name,
                                variants: ffi_variants,
                                acyclic: true,
                            }
                        } else {
                            FfiSchema::Opaque { name }
                        }
                    }
                };
                active.remove(&def_id);
                res
            }
            _ => FfiSchema::Any,
        }
    }

    fn layout_is_ffi_handle(&self, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
        match ty.base_ty() {
            Ty::Adt(adt) => {
                if self.typed.hir.is_ffi_handle(adt.definition) {
                    return true;
                }
                if adt.kind == AdtKind::Nominal
                    && seen.insert(adt.definition)
                    && let Some(inner) = self.typed.adts.nominal_layouts.get(&adt.definition)
                {
                    return self.layout_is_ffi_handle(inner, seen);
                }
                false
            }
            _ => false,
        }
    }

    fn lower_refined_schema(
        &mut self,
        base: &Ty,
        refs: &[TypeRefinement],
        shared_cb: bool,
        active: &mut HashSet<DefinitionId>,
    ) -> FfiSchema {
        for r in refs {
            if let TypeRefinement::ValueUnion(members) = r {
                let mut lits = Vec::new();
                let mut all_lits = true;
                for m in members {
                    match m {
                        ValueUnionMember::Literal(v) => {
                            if let Some(lit) = value_to_ffi_literal(v) {
                                lits.push(lit);
                            } else {
                                all_lits = false;
                            }
                        }
                        ValueUnionMember::IntRange { .. } => all_lits = false,
                    }
                }
                if all_lits && !lits.is_empty() {
                    return FfiSchema::LiteralUnion(lits);
                }
            }
        }
        let mut schema = self.lower_ffi_schema(base, shared_cb, active);
        for r in refs {
            match r {
                TypeRefinement::IntRange { lo, hi, inclusive } => {
                    if let FfiSchema::Int {
                        min,
                        max,
                        safe_js_number,
                    } = &mut schema
                    {
                        if let Some(BoundExpr::Const(v)) = lo {
                            *min = Some(min.map_or(*v, |cur| cur.max(*v)));
                        }
                        if let Some(BoundExpr::Const(v)) = hi {
                            let eff = if *inclusive { *v } else { *v - 1 };
                            *max = Some(max.map_or(eff, |cur| cur.min(eff)));
                        }
                        if let (Some(lo_v), Some(hi_v)) = (*min, *max)
                            && lo_v >= JS_SAFE_INT_MIN
                            && hi_v <= JS_SAFE_INT_MAX
                        {
                            *safe_js_number = true;
                        }
                    }
                }
                TypeRefinement::FloatRange { lo, hi, .. } => {
                    if let FfiSchema::F32 {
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
                    } = &mut schema
                    {
                        *finite = true;
                        *non_nan = true;
                        if let Some(FloatBound::Const(bits)) = lo {
                            *min = Some(f64::from_bits(*bits));
                        }
                        if let Some(FloatBound::Const(bits)) = hi {
                            *max = Some(f64::from_bits(*bits));
                        }
                    }
                }
                TypeRefinement::ArrayLen {
                    lo: Some(BoundExpr::Const(a)),
                    hi: Some(BoundExpr::Const(b)),
                    inclusive: true,
                } if a == b => {
                    if let FfiSchema::Array { fixed_len, .. } = &mut schema
                        && let Ok(n) = usize::try_from(*a)
                    {
                        *fixed_len = Some(n);
                    }
                }
                TypeRefinement::NamedGuard { tf_id, .. } => {
                    let gname = self.typed.hir.definition(*tf_id).name.value.as_str();
                    match (&mut schema, gname) {
                        (
                            FfiSchema::F32 {
                                finite, non_nan, ..
                            }
                            | FfiSchema::F64 {
                                finite, non_nan, ..
                            },
                            "Finite" | "Finite32",
                        ) => {
                            *finite = true;
                            *non_nan = true;
                        }
                        (
                            FfiSchema::F32 { non_nan, .. } | FfiSchema::F64 { non_nan, .. },
                            "NonNaN" | "NonNaN32",
                        ) => {
                            *non_nan = true;
                        }
                        (
                            FfiSchema::F64 {
                                finite,
                                non_nan,
                                min,
                                ..
                            },
                            "NonNegF",
                        ) => {
                            *finite = true;
                            *non_nan = true;
                            *min = Some(0.0);
                        }
                        (FfiSchema::Int { min, .. }, "Nat") => {
                            *min = Some(min.map_or(0, |cur| cur.max(0)));
                        }
                        (FfiSchema::Int { min, .. }, "Positive") => {
                            *min = Some(min.map_or(1, |cur| cur.max(1)));
                        }
                        _ => {}
                    }
                }
                _ => {}
            }
        }
        schema
    }
}

fn value_to_ffi_literal(val: &Value) -> Option<FfiLiteral> {
    match val {
        Value::Bool(b) => Some(FfiLiteral::Bool(*b)),
        Value::Int(n) => n.to_i64().map(FfiLiteral::Int),
        Value::Str(s) => Some(FfiLiteral::Str(s.clone())),
        _ => None,
    }
}
