use std::{collections::BTreeMap, path::Path};

use lang_hir::{DefinitionKind, Program, Resolution};
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, ObservationAnchor, SourceFile, Span},
};
use lang_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::{
        Ast, GenericArg, GenericParam, Mode, RepVisibility, StmtId, StmtKind, Type, TypeDefinition,
        TypeId, Variant, Visibility,
    },
};
use lang_ty::{
    CompositeKind, FlatLayoutMeta, ImportedTypeMeta, Ty, TypedProgram, WritableKind,
    proofs::{ExportProof, export_proofs_entail},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::{Analysis, Summary, ViaDomain};

mod labels;
mod macros;
use labels::EffectSlots;

const BINARY_MAGIC: &[u8; 5] = b"RILI\x00";
pub const FORMAT_VERSION: u32 = 1;

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Interface {
    pub format_version: u32,
    pub abi_hash: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub eval_hash: String,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub eval_items: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub codegen_abi_hash: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub target: String,
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub runtime: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub package_name: Option<String>,
    pub functions: BTreeMap<String, Export>,
    pub declarations: BTreeMap<String, Declaration>,
    pub modules: BTreeMap<String, String>,
    pub observations: BTreeMap<String, Vec<ObservationAnchor>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub blobs: BTreeMap<String, Vec<u8>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub behavior: BTreeMap<String, crate::behavior::BehaviorSummary>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ExportMode {
    Plain,
    Mut,
    Shared,
    Ref,
    New,
    Via,
}

impl From<lang_syntax::syntax::Mode> for ExportMode {
    fn from(mode: lang_syntax::syntax::Mode) -> Self {
        match mode {
            lang_syntax::syntax::Mode::Plain => Self::Plain,
            lang_syntax::syntax::Mode::Mut => Self::Mut,
            lang_syntax::syntax::Mode::Shared => Self::Shared,
            lang_syntax::syntax::Mode::Ref => Self::Ref,
            lang_syntax::syntax::Mode::New => Self::New,
            lang_syntax::syntax::Mode::Via => Self::Via,
        }
    }
}

impl From<ExportMode> for lang_syntax::syntax::Mode {
    fn from(mode: ExportMode) -> Self {
        match mode {
            ExportMode::Plain => Self::Plain,
            ExportMode::Mut => Self::Mut,
            ExportMode::Shared => Self::Shared,
            ExportMode::Ref => Self::Ref,
            ExportMode::New => Self::New,
            ExportMode::Via => Self::Via,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Export {
    pub signature: String,
    pub shape: String,
    pub public: bool,
    pub compile_time: bool,
    pub generics: Vec<Generic>,
    pub parameter_defaults: Vec<Option<String>>,
    pub meta_parameters: Vec<bool>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parameter_modes: Vec<ExportMode>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub parameter_proofs: Vec<ExportProof>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub return_proofs: Vec<ExportProof>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forbid_behaviors: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub forbid_effects: Vec<String>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub forbid_all_effects: bool,
    #[serde(default, skip_serializing_if = "EffectSlots::is_empty")]
    effect_slots: EffectSlots,
    pub summary: Summary,
    pub domain: ViaDomain,
    #[serde(skip)]
    span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Declaration {
    pub shape: String,
    pub generics: Vec<Generic>,
    pub public: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub must_consume: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub must_consume_params: Vec<usize>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub invariants: Vec<ExportProof>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_meta: Option<ImportedTypeMeta>,
    #[serde(skip)]
    span: Span,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Generic {
    pub name: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub requires_key: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub arithmetic_result: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_effect: bool,
    pub bounds: Vec<String>,
    pub guards: Vec<String>,
    pub default: Option<String>,
}

impl Interface {
    pub fn build(program: &TypedProgram, analysis: &Analysis) -> Self {
        let mut functions = BTreeMap::new();
        let mut behavior = BTreeMap::new();
        for (&id, callable) in &program.callables {
            let def = program.hir.definition(id);
            if def.kind != DefinitionKind::Function
                || def.visibility == Visibility::Private
                || program.hir.is_stdlib_file(def.name.span.file)
            {
                continue;
            }
            let Some(stmt) = def.stmt else {
                continue;
            };
            let ast = &program.hir.file(def.name.span.file).ast;
            let StmtKind::Function(function) = &ast.stmt(stmt).value.kind else {
                continue;
            };
            let key = program.hir.export_name(id);
            if let Some(beh) = analysis.behavior.summaries.get(&id)
                && !beh.is_empty()
            {
                behavior.insert(key.clone(), beh.clone());
            }
            let signature = format!("{}", Ty::Callable(callable.clone()).display(&program.hir));
            let mut shape = (**callable).clone();
            if function.body.is_some() || analysis.imported_functions.contains(&id) {
                shape.effects.clear();
                shape
                    .state
                    .retain(|clause| matches!(clause, lang_ty::StateClause::DetachBindings(_)));
            }
            shape.forbid_behaviors.clear();
            shape.forbid_effects.clear();
            shape.forbid_all_effects = false;
            shape.explicit_behaviors.clear();
            shape.preconditions.clear();
            shape.postconditions.clear();
            let shape = Ty::Callable(std::sync::Arc::new(shape)).erased_base_display(&program.hir);
            let mut forbid_behaviors: Vec<String> = callable
                .effective_forbid_behaviors()
                .into_iter()
                .map(|b| b.as_str().to_owned())
                .collect();
            forbid_behaviors.sort();
            forbid_behaviors.dedup();
            let mut forbid_effects = callable.forbid_effects.clone();
            forbid_effects.sort();
            forbid_effects.dedup();
            let forbid_all_effects = callable.forbid_all_effects;
            functions.insert(
                key,
                Export {
                    signature,
                    shape,
                    public: def.visibility == Visibility::Public,
                    compile_time: function.is_meta,
                    generics: generics(program, ast, &function.generics),
                    parameter_defaults: function
                        .signature
                        .params
                        .iter()
                        .map(|param| {
                            param
                                .default
                                .map(|expr| fingerprint(program, ast.expr(expr).span))
                        })
                        .collect(),
                    meta_parameters: if function.is_meta {
                        vec![false; callable.parameters.len()]
                    } else {
                        callable
                            .parameters
                            .iter()
                            .map(|param| param.is_meta)
                            .collect()
                    },
                    parameter_modes: callable
                        .parameters
                        .iter()
                        .map(|param| ExportMode::from(param.mode))
                        .collect(),
                    parameter_proofs: program
                        .proofs
                        .exported_param_proofs
                        .get(&id)
                        .cloned()
                        .unwrap_or_default(),
                    return_proofs: program
                        .proofs
                        .exported_return_proofs
                        .get(&id)
                        .cloned()
                        .unwrap_or_default(),
                    forbid_behaviors,
                    forbid_effects,
                    forbid_all_effects,
                    effect_slots: EffectSlots::new(callable),
                    summary: analysis.summaries.get(&id).cloned().unwrap_or_default(),
                    domain: analysis
                        .via
                        .get(&id)
                        .map_or_else(ViaDomain::default, ViaDomain::compact),
                    span: def.name.span,
                },
            );
        }
        let mut declarations = program
            .hir
            .definitions()
            .filter_map(|(id, def)| {
                if def.visibility == Visibility::Private
                    || program.hir.is_stdlib_file(def.name.span.file)
                {
                    return None;
                }
                let stmt = def.stmt?;
                let ast = &program.hir.file(def.name.span.file).ast;
                let (shape, params, must_consume, must_consume_params, invariants, type_meta) =
                    match (&ast.stmt(stmt).value.kind, def.kind) {
                        (StmtKind::Type(decl), DefinitionKind::Type | DefinitionKind::Sum(_)) => {
                            let param_ids: Vec<_> = decl
                                .type_params()
                                .iter()
                                .map(|p| match program.hir.resolve(p.name.span) {
                                    Some(lang_hir::Resolution::Definition(pid)) => Some(pid),
                                    _ => None,
                                })
                                .collect();
                            let self_args: Vec<_> = param_ids
                                .iter()
                                .filter_map(|opt| {
                                    opt.map(|pid| {
                                        lang_ty::GenericValue::Type(lang_ty::Ty::Param(pid))
                                    })
                                })
                                .collect();
                            let adt_kind = if matches!(decl.definition, TypeDefinition::Sum(_))
                                || decl.is_sum_type_fn()
                            {
                                lang_ty::AdtKind::Sum
                            } else {
                                lang_ty::AdtKind::Nominal
                            };
                            let self_adt = lang_ty::Adt {
                                definition: id,
                                kind: adt_kind,
                                rep_vis: decl.rep_vis,
                                is_linear: decl.is_linear,
                                defining_scope: def.scope,
                                visibility: def.visibility,
                                arguments: self_args,
                            };
                            let self_ty = lang_ty::Ty::Adt(std::sync::Arc::new(self_adt.clone()));
                            let is_must_consume = program.is_must_consume(&self_ty);
                            let has_sealed_fields = program
                                .adts
                                .field_visibilities
                                .get(&id)
                                .is_some_and(|m| !m.is_empty());
                            let is_sealed_payload = decl.rep_vis.is_sealed();
                            let is_sealed_any = is_sealed_payload || has_sealed_fields;
                            let mc_params: Vec<usize> = if is_sealed_any {
                                param_ids
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(i, opt)| {
                                        let pid = (*opt)?;
                                        program
                                            .type_param_in_must_consume_position(&self_ty, pid)
                                            .then_some(i)
                                    })
                                    .collect()
                            } else {
                                Vec::new()
                            };
                            let composite_kind = match &decl.definition {
                                TypeDefinition::Sum(_) => {
                                    if program.is_pure_tag_sum_adt(&self_adt) {
                                        Some(CompositeKind::No)
                                    } else {
                                        Some(CompositeKind::Yes)
                                    }
                                }
                                TypeDefinition::Function(
                                    _,
                                    lang_syntax::syntax::TypeFnReturn::Sum,
                                    _,
                                ) => {
                                    if program.adts.dependent_adts.contains(&id)
                                        && !param_ids.is_empty()
                                    {
                                        None
                                    } else if program.is_pure_tag_sum_adt(&self_adt) {
                                        Some(CompositeKind::No)
                                    } else {
                                        Some(CompositeKind::Yes)
                                    }
                                }
                                TypeDefinition::Data(_)
                                | TypeDefinition::Function(
                                    _,
                                    lang_syntax::syntax::TypeFnReturn::Nominal,
                                    _,
                                ) => {
                                    let unwrapped = program.unwrap_wrapper(&self_ty);
                                    if let lang_ty::Ty::Param(pid) = unwrapped.erased_base()
                                        && let Some(idx) =
                                            param_ids.iter().position(|p| *p == Some(pid))
                                    {
                                        Some(CompositeKind::Param(idx))
                                    } else {
                                        match program.is_composite(&self_ty) {
                                            Some(true) => Some(CompositeKind::Yes),
                                            Some(false) => Some(CompositeKind::No),
                                            None => None,
                                        }
                                    }
                                }
                                TypeDefinition::Unit => Some(CompositeKind::No),
                                TypeDefinition::Sealed
                                | TypeDefinition::Function(..)
                                | TypeDefinition::BuiltinFunction(..) => None,
                            };
                            let inherent_probe = lang_ty::Ty::Array(Box::new(lang_ty::Member {
                                mode: lang_ty::MemberMode {
                                    variable: false,
                                    mode: lang_syntax::syntax::Mode::Shared,
                                },
                                ty: lang_ty::Ty::Int,
                            }));
                            let writable_kind = match &decl.definition {
                                TypeDefinition::Data(_)
                                | TypeDefinition::Sum(_)
                                | TypeDefinition::Function(
                                    _,
                                    lang_syntax::syntax::TypeFnReturn::Nominal
                                    | lang_syntax::syntax::TypeFnReturn::Sum,
                                    _,
                                ) => match program.is_writable(&self_ty) {
                                    Some(true) => Some(WritableKind::Yes),
                                    Some(false) => Some(WritableKind::No),
                                    None => {
                                        let writable_probe =
                                            lang_ty::Ty::Array(Box::new(lang_ty::Member {
                                                mode: lang_ty::MemberMode::PLAIN,
                                                ty: lang_ty::Ty::Int,
                                            }));
                                        let mut any_writable = Vec::new();
                                        let mut any_inherent = Vec::new();
                                        for (idx, opt_pid) in param_ids.iter().enumerate() {
                                            if opt_pid.is_none() {
                                                continue;
                                            }
                                            let make_probe = |probe_ty: lang_ty::Ty| {
                                                let probe_args: Vec<_> = param_ids
                                                    .iter()
                                                    .enumerate()
                                                    .map(|(j, _)| {
                                                        lang_ty::GenericValue::Type(if j == idx {
                                                            probe_ty.clone()
                                                        } else {
                                                            lang_ty::Ty::Int
                                                        })
                                                    })
                                                    .collect();
                                                let mut probe_adt = self_adt.clone();
                                                probe_adt.arguments = probe_args;
                                                lang_ty::Ty::Adt(std::sync::Arc::new(probe_adt))
                                            };
                                            if program
                                                .is_writable(&make_probe(writable_probe.clone()))
                                                == Some(true)
                                            {
                                                any_writable.push(idx);
                                            } else if program
                                                .is_writable(&make_probe(inherent_probe.clone()))
                                                == Some(true)
                                            {
                                                any_inherent.push(idx);
                                            }
                                        }
                                        if any_writable.is_empty() && any_inherent.is_empty() {
                                            Some(WritableKind::No)
                                        } else {
                                            Some(WritableKind::Conditional {
                                                any_writable,
                                                any_inherent,
                                            })
                                        }
                                    }
                                },
                                TypeDefinition::Unit => Some(WritableKind::No),
                                TypeDefinition::Sealed
                                | TypeDefinition::Function(..)
                                | TypeDefinition::BuiltinFunction(..) => None,
                            };
                            let inherent_live_kind = match &decl.definition {
                                TypeDefinition::Data(_)
                                | TypeDefinition::Sum(_)
                                | TypeDefinition::Function(
                                    _,
                                    lang_syntax::syntax::TypeFnReturn::Nominal
                                    | lang_syntax::syntax::TypeFnReturn::Sum,
                                    _,
                                ) => match program.carries_inherent_live_authority(&self_ty) {
                                    Some(true) => Some(lang_ty::InherentLiveKind::Yes),
                                    Some(false) => Some(lang_ty::InherentLiveKind::No),
                                    None => {
                                        let mut indices = Vec::new();
                                        for (idx, opt_pid) in param_ids.iter().enumerate() {
                                            if opt_pid.is_none() {
                                                continue;
                                            }
                                            let probe_args: Vec<_> = param_ids
                                                .iter()
                                                .enumerate()
                                                .map(|(j, _)| {
                                                    lang_ty::GenericValue::Type(if j == idx {
                                                        inherent_probe.clone()
                                                    } else {
                                                        lang_ty::Ty::Int
                                                    })
                                                })
                                                .collect();
                                            let mut probe_adt = self_adt.clone();
                                            probe_adt.arguments = probe_args;
                                            let probe_ty =
                                                lang_ty::Ty::Adt(std::sync::Arc::new(probe_adt));
                                            if program.carries_inherent_live_authority(&probe_ty)
                                                == Some(true)
                                            {
                                                indices.push(idx);
                                            }
                                        }
                                        if indices.is_empty() {
                                            Some(lang_ty::InherentLiveKind::No)
                                        } else {
                                            Some(lang_ty::InherentLiveKind::AnyOf(indices))
                                        }
                                    }
                                },
                                TypeDefinition::Unit => Some(lang_ty::InherentLiveKind::No),
                                TypeDefinition::Sealed
                                | TypeDefinition::Function(..)
                                | TypeDefinition::BuiltinFunction(..) => None,
                            };
                            let flat_layout = match program.flat_layout_info(&self_ty) {
                                Some(Some((size, align))) => Some(FlatLayoutMeta::Fixed {
                                    size,
                                    align,
                                    immediate_scalar: program.is_immediate_nogc_scalar(&self_ty),
                                    sret_bytes: program.flat_sret_bytes(&self_ty),
                                }),
                                Some(None) => Some(FlatLayoutMeta::NotFlat),
                                None => None,
                            };
                            let (thread_local, owns_params) =
                                program.thread_local_summary(&self_ty, &param_ids);
                            let port_attrs = program
                                .adts
                                .portability_attrs
                                .get(&id)
                                .cloned()
                                .unwrap_or_default();
                            let covariant_params = if program.adts.dependent_adts.contains(&id)
                                || program.adts.gadt_sums.contains(&id)
                            {
                                Vec::new()
                            } else if matches!(
                                decl.definition,
                                TypeDefinition::Data(_)
                                    | TypeDefinition::Function(
                                        _,
                                        lang_syntax::syntax::TypeFnReturn::Nominal,
                                        _
                                    )
                            ) && let Some(layout) = program.adts.nominal_layouts.get(&id)
                            {
                                param_ids
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(idx, &pid)| {
                                        let pid = pid?;
                                        if !port_attrs.owns_params.contains(&idx)
                                            && layout_mentions_param(layout, pid)
                                            && layout_covariant_in(layout, pid)
                                        {
                                            Some(idx)
                                        } else {
                                            None
                                        }
                                    })
                                    .collect()
                            } else if matches!(
                                decl.definition,
                                TypeDefinition::Sum(_)
                                    | TypeDefinition::Function(
                                        _,
                                        lang_syntax::syntax::TypeFnReturn::Sum,
                                        _
                                    )
                            ) && let Some(variants) =
                                program.adts.sum_variant_payloads.get(&id)
                            {
                                let modes_by_var = program.adts.sum_variant_member_modes.get(&id);
                                param_ids
                                    .iter()
                                    .enumerate()
                                    .filter_map(|(idx, &pid)| {
                                        let pid = pid?;
                                        if port_attrs.owns_params.contains(&idx) {
                                            return None;
                                        }
                                        let mut mentions = false;
                                        for (tag, payload_tys) in variants {
                                            let var_modes = modes_by_var.and_then(|m| m.get(tag));
                                            for (p_idx, p_ty) in payload_tys.iter().enumerate() {
                                                if layout_mentions_param(p_ty, pid) {
                                                    mentions = true;
                                                    let is_mut = var_modes
                                                        .and_then(|ms| ms.get(p_idx))
                                                        .is_some_and(|m| {
                                                            m.variable
                                                                || matches!(
                                                                    m.mode,
                                                                    Mode::Mut | Mode::Shared
                                                                )
                                                        });
                                                    if is_mut || !layout_covariant_in(p_ty, pid) {
                                                        return None;
                                                    }
                                                }
                                            }
                                        }
                                        mentions.then_some(idx)
                                    })
                                    .collect()
                            } else {
                                Vec::new()
                            };
                            let meta = (is_sealed_any
                                || port_attrs.must_inspect
                                || port_attrs.opaque
                                || port_attrs.no_borrow)
                                .then(|| {
                                    let (key_eligible, key_components) =
                                        program.key_eligibility(&self_ty, &param_ids);
                                    ImportedTypeMeta {
                                        writable: writable_kind.clone(),
                                        inherent_live: inherent_live_kind.clone(),
                                        composite: composite_kind,
                                        has_sealed_fields,
                                        key_eligible,
                                        key_components,
                                        key_parameters: param_ids
                                            .iter()
                                            .enumerate()
                                            .filter_map(|(index, id)| {
                                                id.is_some_and(|id| {
                                                    program.key_parameters.contains(&id)
                                                })
                                                .then_some(index)
                                            })
                                            .collect(),
                                        equatable: compute_equatable(program, &self_ty),
                                        clonable: compute_clonable(program, &self_ty),
                                        meta_exportable: compute_meta_exportable(program, &self_ty),
                                        has_live_members: compute_has_live_members(
                                            program, &self_ty,
                                        ),
                                        pure_data: program.is_pure_data_for_export(&self_ty),
                                        flat_layout,
                                        thread_local,
                                        owns_params,
                                        must_inspect: port_attrs.must_inspect,
                                        opaque: port_attrs.opaque,
                                        no_borrow: port_attrs.no_borrow,
                                        covariant_params,
                                    }
                                });
                            let body = if is_sealed_payload {
                                let base = match (&decl.definition, &writable_kind, composite_kind)
                                {
                                    (TypeDefinition::Sum(_), _, Some(CompositeKind::No)) => {
                                        "sealed value sum".into()
                                    }
                                    (TypeDefinition::Sum(_), Some(WritableKind::Yes), _) => {
                                        "sealed writable sum".into()
                                    }
                                    (TypeDefinition::Sum(_), _, _) => "sealed sum".into(),
                                    (_, Some(WritableKind::Yes), _) => "sealed writable".into(),
                                    (
                                        _,
                                        Some(WritableKind::Conditional {
                                            any_writable,
                                            any_inherent,
                                        }),
                                        _,
                                    ) => {
                                        format!(
                                            "sealed writable({any_writable:?},{any_inherent:?})"
                                        )
                                    }
                                    (_, _, Some(CompositeKind::No)) => "sealed value".into(),
                                    (_, _, Some(CompositeKind::Param(idx))) => {
                                        format!("sealed param({idx})")
                                    }
                                    (_, _, Some(CompositeKind::Yes)) => "sealed composite".into(),
                                    _ => "sealed".into(),
                                };
                                if is_must_consume {
                                    format!("{base} must_consume")
                                } else {
                                    base
                                }
                            } else {
                                match &decl.definition {
                                    TypeDefinition::Data(ty) if has_sealed_fields => {
                                        let peeled = lang_hir::Program::peel_refined_ty(ast, *ty);
                                        if let Type::Record { fields, .. } = &ast.ty(peeled).value {
                                            let mut pub_fields: Vec<_> = fields
                                                .iter()
                                                .filter(|f| {
                                                    f.visibility == RepVisibility::Transparent
                                                })
                                                .map(|f| {
                                                    format!(
                                                        "{}: {}",
                                                        f.name.value,
                                                        type_shape(program, ast, f.ty)
                                                    )
                                                })
                                                .collect();
                                            pub_fields.sort();
                                            format!(".{{ {}, ..sealed }}", pub_fields.join(", "))
                                        } else {
                                            type_shape(program, ast, *ty)
                                        }
                                    }
                                    TypeDefinition::Data(ty) => {
                                        let shape_ty = if decl.kind
                                            == lang_syntax::syntax::TypeKind::Nominal
                                        {
                                            lang_hir::Program::peel_refined_ty(ast, *ty)
                                        } else {
                                            *ty
                                        };
                                        type_shape(program, ast, shape_ty)
                                    }
                                    TypeDefinition::Unit => "unit".into(),
                                    TypeDefinition::Sealed => "sealed".into(),
                                    TypeDefinition::Function(_, ret, body) => format!(
                                        "type function {} {}",
                                        type_fn_ret_shape(program, ast, ret),
                                        fingerprint(program, ast.expr(*body).span)
                                    ),
                                    TypeDefinition::BuiltinFunction(_, ret) => format!(
                                        "builtin type function {}",
                                        type_fn_ret_shape(program, ast, ret)
                                    ),
                                    TypeDefinition::Sum(variants) => {
                                        let mut shape: Vec<_> = variants
                                            .iter()
                                            .map(|variant| match variant {
                                                Variant::Constructor {
                                                    name,
                                                    payload,
                                                    result,
                                                    ..
                                                } => {
                                                    let base = payload.as_ref().map_or_else(
                                                        || name.value.clone(),
                                                        |types| {
                                                            let fields: Vec<_> = types
                                                                .iter()
                                                                .map(|(st, ty)| {
                                                                    let prefix = storage_shape(st);
                                                                    let t = type_shape(
                                                                        program, ast, *ty,
                                                                    );
                                                                    if prefix.is_empty() {
                                                                        t
                                                                    } else {
                                                                        format!("{prefix} {t}")
                                                                    }
                                                                })
                                                                .collect();
                                                            format!(
                                                                "{}({})",
                                                                name.value,
                                                                fields.join(", ")
                                                            )
                                                        },
                                                    );
                                                    if let Some(res) = result {
                                                        format!(
                                                            "{base} -> {}",
                                                            type_shape(program, ast, *res)
                                                        )
                                                    } else {
                                                        base
                                                    }
                                                }
                                                Variant::Spread(ty) => {
                                                    format!("..{}", type_shape(program, ast, *ty))
                                                }
                                            })
                                            .collect();
                                        shape.sort();
                                        format!("{{ {} }}", shape.join("; "))
                                    }
                                }
                            };
                            let parameters = decl.type_params();
                            let invariants = if is_sealed_any {
                                Vec::new()
                            } else {
                                program
                                    .proofs
                                    .exported_type_invariants
                                    .get(&id)
                                    .cloned()
                                    .unwrap_or_default()
                            };
                            (
                                format!("{:?} {body}", decl.kind),
                                parameters,
                                is_must_consume,
                                mc_params,
                                invariants,
                                meta,
                            )
                        }
                        (
                            StmtKind::Effect {
                                rep_vis,
                                is_ctl,
                                generics,
                                operations,
                                ..
                            },
                            DefinitionKind::Effect(_),
                        ) => {
                            let mut members: Vec<_> = operations
                                .iter()
                                .filter_map(|&stmt_id| {
                                    if let StmtKind::Function(op) = &ast.stmt(stmt_id).value.kind {
                                        let kind = if op.signature.is_ctl { "ctl" } else { "fn" };
                                        Some(format!("{kind} {}", op.name.value))
                                    } else {
                                        None
                                    }
                                })
                                .collect();
                            members.sort();
                            let seal = rep_vis
                                .as_str()
                                .map_or_else(String::new, |s| format!("({s})"));
                            let ctl = if *is_ctl { " @ctl" } else { "" };
                            (
                                format!("eff{seal}{ctl} {{ {} }}", members.join("; ")),
                                generics.as_slice(),
                                false,
                                Vec::new(),
                                Vec::new(),
                                None,
                            )
                        }
                        (
                            StmtKind::EffectAlias {
                                generics, items, ..
                            },
                            DefinitionKind::EffectAlias,
                        ) => {
                            let mut members: Vec<_> =
                                items.iter().map(|item| path_shape(program, item)).collect();
                            members.sort();
                            members.dedup();
                            (
                                format!("eff = {}", members.join(" + ")),
                                generics.as_slice(),
                                false,
                                Vec::new(),
                                Vec::new(),
                                None,
                            )
                        }
                        (StmtKind::Binding(binding), DefinitionKind::Constant) => {
                            let ty = program.bindings.get(&id)?;
                            let mut shape = ty.qualified_display(&program.hir).to_string();
                            if binding.is_meta
                                && let Some(value) = binding.value.and_then(|id| {
                                    program.staging.static_values.get(&ast.expr(id).span)
                                })
                            {
                                shape = format!("meta {shape} = {}", lang_ty::render_shape(value));
                            }
                            (shape, &[][..], false, Vec::new(), Vec::new(), None)
                        }
                        _ => return None,
                    };
                Some((
                    program.hir.export_name(id),
                    Declaration {
                        shape,
                        generics: generics(program, ast, params),
                        public: def.visibility == Visibility::Public,
                        must_consume,
                        must_consume_params,
                        invariants,
                        type_meta,
                        span: def.name.span,
                    },
                ))
            })
            .collect();
        let mut sealed_layouts = BTreeMap::new();
        for (id, def) in program.hir.definitions() {
            if def.visibility == Visibility::Private
                || program.hir.is_stdlib_file(def.name.span.file)
            {
                continue;
            }
            let Some(stmt) = def.stmt else {
                continue;
            };
            let ast = &program.hir.file(def.name.span.file).ast;
            if let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind
                && (decl.rep_vis.is_sealed() || program.adts.field_visibilities.contains_key(&id))
            {
                let layout = match &decl.definition {
                    TypeDefinition::Data(ty) => type_shape(program, ast, *ty),
                    TypeDefinition::Unit => "unit".into(),
                    TypeDefinition::Sealed => "foreign".into(),
                    TypeDefinition::Function(_, ret, body) => format!(
                        "{}:{}",
                        type_fn_ret_shape(program, ast, ret),
                        fingerprint(program, ast.expr(*body).span)
                    ),
                    TypeDefinition::BuiltinFunction(_, ret) => type_fn_ret_shape(program, ast, ret),
                    TypeDefinition::Sum(variants) => format!("sum:{}", variants.len()),
                };
                sealed_layouts.insert(program.hir.export_name(id), layout);
            }
        }
        let mut blobs = BTreeMap::new();
        let mut observations = BTreeMap::new();
        let modules = program
            .hir
            .files()
            .filter(|file| {
                matches!(file.kind, FileKind::Module | FileKind::Interface)
                    && file.path.starts_with("pkg")
            })
            .map(|file| {
                let path = file.path.display().to_string();
                let (source, anchors) = declaration_source(
                    file,
                    &program.hir,
                    &program.staging.embedded_resources,
                    &mut blobs,
                );
                if !anchors.is_empty() {
                    observations.insert(path.clone(), anchors);
                }
                (path, source)
            })
            .collect();
        let mut eval_items = collect_eval_items(program, &blobs);
        macros::collect(program, &mut declarations, &mut eval_items);
        let mut result = Self {
            format_version: FORMAT_VERSION,
            abi_hash: String::new(),
            eval_hash: String::new(),
            eval_items,
            codegen_abi_hash: String::new(),
            target: program.hir.target.as_str().to_owned(),
            runtime: analysis.no.runtime_abi_label().to_owned(),
            package_name: program.hir.package_name("pkg").map(str::to_owned),
            functions,
            declarations,
            modules,
            observations,
            blobs,
            behavior,
        };
        result.abi_hash = result.compute_hash();
        result.eval_hash = result.compute_eval_hash();
        result.codegen_abi_hash = result.compute_codegen_hash(&sealed_layouts);
        result
    }

    fn compute_eval_hash(&self) -> String {
        let data = serde_json::to_vec(&(&self.eval_items, &self.blobs, &self.observations))
            .unwrap_or_else(|err| lang_source::ice!("eval hash serialization failed: {err}"));
        let mut hash = Sha256::new();
        hash.update(data);
        for (path, anchors) in &self.observations {
            for anchor in anchors {
                if let Some(text) = self
                    .modules
                    .get(path)
                    .and_then(|module| module.get(anchor.start..anchor.end))
                {
                    hash.update(text.as_bytes());
                }
            }
        }
        format!("{:x}", hash.finalize())
    }

    fn compute_hash(&self) -> String {
        let sealed = self.sealed_modules();
        let data = serde_json::to_vec(&(
            self.format_version,
            &self.package_name,
            &self.functions,
            &self.declarations,
            &sealed,
        ))
        .unwrap_or_else(|err| lang_source::ice!("interface export serialization failed: {err}"));
        format!("{:x}", Sha256::digest(data))
    }

    fn sealed_modules(&self) -> BTreeMap<String, String> {
        self.modules
            .iter()
            .map(|(path, src)| (path.clone(), seal_opaque_representations(path, src)))
            .collect()
    }

    fn compute_codegen_hash(&self, opaque_layouts: &BTreeMap<String, String>) -> String {
        let data = serde_json::to_vec(&(
            &self.abi_hash,
            opaque_layouts,
            &self.behavior,
            &self.runtime,
        ))
        .unwrap_or_else(|err| lang_source::ice!("codegen hash serialization failed: {err}"));
        format!("{:x}", Sha256::digest(data))
    }

    /// Encodes the interface into the canonical binary `RILI\x00` envelope with header SHA-256.
    pub fn encode(&self) -> Result<Vec<u8>, serde_json::Error> {
        let payload = serde_json::to_vec(self)?;
        let digest = Sha256::digest(&payload);
        let len = u32::try_from(payload.len()).unwrap_or(u32::MAX);
        let mut out = Vec::with_capacity(BINARY_MAGIC.len() + 4 + 32 + 4 + payload.len());
        out.extend_from_slice(BINARY_MAGIC);
        out.extend_from_slice(&self.format_version.to_le_bytes());
        out.extend_from_slice(&digest);
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&payload);
        Ok(out)
    }

    /// Encodes the interface as human-readable JSON (`--emit-interface-json`).
    pub fn encode_json(&self) -> Result<Vec<u8>, serde_json::Error> {
        serde_json::to_vec_pretty(self)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        if let Some(rest) = bytes.strip_prefix(BINARY_MAGIC) {
            let (header, payload) = rest
                .split_at_checked(40)
                .ok_or_else(|| "truncated binary .rili header".to_owned())?;
            let (ver_bytes, after_ver) = header
                .split_at_checked(4)
                .ok_or_else(|| "truncated binary .rili version".to_owned())?;
            let (expected_digest, len_bytes) = after_ver
                .split_at_checked(32)
                .ok_or_else(|| "truncated binary .rili digest".to_owned())?;
            let version = u32::from_le_bytes(
                ver_bytes
                    .try_into()
                    .map_err(|_| "invalid binary .rili version".to_owned())?,
            );
            if version != FORMAT_VERSION {
                return Err(format!("unsupported .rili format version {version}"));
            }
            let payload_len = u32::from_le_bytes(
                len_bytes
                    .try_into()
                    .map_err(|_| "invalid binary .rili length".to_owned())?,
            ) as usize;
            if payload.len() != payload_len {
                return Err("binary .rili payload length mismatch".into());
            }
            let actual_digest = Sha256::digest(payload);
            if actual_digest.as_slice() != expected_digest {
                return Err(".rili binary payload checksum mismatch".into());
            }
            let value: Self = serde_json::from_slice(payload).map_err(|err| err.to_string())?;
            if value.format_version != FORMAT_VERSION {
                return Err(".rili header version does not match payload version".into());
            }
            return Ok(value);
        }
        #[derive(Deserialize)]
        struct Version {
            format_version: u32,
        }
        let Version { format_version } =
            serde_json::from_slice(bytes).map_err(|err| err.to_string())?;
        if format_version != FORMAT_VERSION {
            return Err(format!("unsupported .rili format version {format_version}"));
        }
        let value: Self = serde_json::from_slice(bytes).map_err(|err| err.to_string())?;
        if value.compute_hash() != value.abi_hash {
            return Err(".rili ABI hash does not match its contents".into());
        }
        Ok(value)
    }

    /// Look up a module under its original name and return its bodyless declarations.
    pub fn module(&self, mounted: &Path) -> Option<(&str, &str)> {
        let relative = mounted.iter().skip(1).collect::<std::path::PathBuf>();
        let original = Path::new("pkg").join(relative);
        self.modules
            .get_key_value(original.to_str()?)
            .map(|(key, declarations)| (key.as_str(), declarations.as_str()))
    }

    pub fn compare(&self, revision: &Self) -> Vec<Diagnostic> {
        let mut diagnostics = Vec::new();
        if self.package_name != revision.package_name {
            diagnostics.push(Diagnostic::error(
                Code::E0552,
                Span::default(),
                format!(
                    "incompatible package name change: {:?} -> {:?}",
                    self.package_name, revision.package_name
                ),
            ));
        }
        for (name, baseline) in &self.functions {
            let revised = revision.functions.get(name);
            let baseline_modes: Vec<lang_syntax::syntax::Mode> = baseline
                .parameter_modes
                .iter()
                .copied()
                .map(Into::into)
                .collect();
            let compatible = revised.is_some_and(|export| {
                baseline.shape == export.shape
                    && (!baseline.public || export.public)
                    && baseline.compile_time == export.compile_time
                    && baseline.generics == export.generics
                    && baseline.meta_parameters == export.meta_parameters
                    && baseline
                        .parameter_defaults
                        .iter()
                        .zip(&export.parameter_defaults)
                        .all(|(old, new)| old.is_none() || new.is_some())
                    && export_proofs_entail(&baseline.parameter_proofs, &export.parameter_proofs)
                    && lang_ty::proofs::export_proofs_entail_post(
                        &baseline.parameter_proofs,
                        &baseline_modes,
                        &export.return_proofs,
                        &baseline.return_proofs,
                    )
                    && if baseline.domain.is_empty() {
                        baseline.summary.subsumes(&export.summary)
                    } else {
                        baseline.domain.subsumes(&export.domain)
                    }
                    && {
                        let base_beh = self.behavior.get(name);
                        let rev_beh = revision.behavior.get(name);
                        // Adding GC or manual heap allocation to a previously zero-GC/zero-alloc
                        // exported function is a breaking change; uncolored implicit behaviors
                        // (panic/abort/diverge) remain governed by explicit `@no(...)` contracts.
                        let mono = |get: fn(&crate::behavior::BehaviorSummary) -> bool| {
                            base_beh.is_some_and(get) || !rev_beh.is_some_and(get)
                        };
                        mono(|b| b.may_gc) && mono(|b| b.may_alloc)
                    }
                    && (!baseline.forbid_all_effects || export.forbid_all_effects)
                    && baseline
                        .forbid_behaviors
                        .iter()
                        .all(|b| export.forbid_all_effects || export.forbid_behaviors.contains(b))
                    && baseline
                        .forbid_effects
                        .iter()
                        .all(|e| export.forbid_all_effects || export.forbid_effects.contains(e))
            });
            if !compatible {
                let mut diag = Diagnostic::error(
                    Code::E0552,
                    revised.map_or(baseline.span, |entry| entry.span),
                    format!("incompatible published interface for {name}"),
                );
                if let Some(export) = revised {
                    if !export_proofs_entail(&baseline.parameter_proofs, &export.parameter_proofs) {
                        diag = diag.with_note(
                            "parameter static preconditions were strengthened relative to the published interface",
                        );
                    }
                    if !lang_ty::proofs::export_proofs_entail_post(
                        &baseline.parameter_proofs,
                        &baseline_modes,
                        &export.return_proofs,
                        &baseline.return_proofs,
                    ) {
                        diag = diag.with_note(
                            "return static postconditions were weakened relative to the published interface",
                        );
                    }
                    let base_beh = self.behavior.get(name);
                    let rev_beh = revision.behavior.get(name);
                    if !base_beh.is_some_and(|b| b.may_gc) && rev_beh.is_some_and(|b| b.may_gc) {
                        diag = diag.with_note(
                            "exported function gained GC allocation relative to the published zero-GC interface",
                        );
                    }
                    if !base_beh.is_some_and(|b| b.may_alloc)
                        && rev_beh.is_some_and(|b| b.may_alloc)
                    {
                        diag = diag.with_note(
                            "exported function gained heap allocation relative to the published interface",
                        );
                    }
                }
                diagnostics.push(diag);
            }
        }
        for (name, baseline) in &self.declarations {
            let revised = revision.declarations.get(name);
            if !revised.is_some_and(|entry| {
                baseline.shape == entry.shape
                    && baseline.generics == entry.generics
                    && baseline.must_consume == entry.must_consume
                    && baseline.must_consume_params == entry.must_consume_params
                    && export_proofs_entail(&baseline.invariants, &entry.invariants)
                    && export_proofs_entail(&entry.invariants, &baseline.invariants)
                    && (!baseline.public || entry.public)
            }) {
                diagnostics.push(Diagnostic::error(
                    Code::E0552,
                    revised.map_or(baseline.span, |entry| entry.span),
                    format!("incompatible published declaration for {name}"),
                ));
            }
        }
        diagnostics
    }
}

fn declaration_source(
    file: &lang_hir::File,
    hir: &lang_hir::Program,
    embedded_resources: &std::collections::HashMap<Span, (String, std::sync::Arc<[u8]>)>,
    blobs: &mut BTreeMap<String, Vec<u8>>,
) -> (String, Vec<ObservationAnchor>) {
    fn body_touches_stripped_same_file_internals(
        hir: &lang_hir::Program,
        file: &lang_hir::File,
        embedded_resources: &std::collections::HashMap<Span, (String, std::sync::Arc<[u8]>)>,
        body_span: Span,
    ) -> bool {
        hir.references_within(body_span).any(|(_, def_id)| {
            let def = hir.definition(def_id);
            if def.name.span.file != file.id {
                return false;
            }
            let Some(stmt_id) = def.stmt else {
                return false;
            };
            let stmt = file.ast.stmt(stmt_id);
            match &stmt.value.kind {
                StmtKind::Type(decl) => {
                    if decl.rep_vis.is_sealed() {
                        return true;
                    }
                    if let TypeDefinition::Data(ty) = decl.definition {
                        let peeled = lang_hir::Program::peel_refined_ty(&file.ast, ty);
                        if let Type::Record { fields, .. } = &file.ast.ty(peeled).value
                            && fields.iter().any(|f| f.visibility.is_sealed())
                        {
                            return true;
                        }
                    }
                    false
                }
                StmtKind::ForeignUse { .. } => stmt.value.visibility != Visibility::Public,
                StmtKind::Function(f)
                    if !f.is_meta
                        && stmt.value.visibility == Visibility::Private
                        && hir.operation_effect(def_id).is_none()
                        && (stmt.span.start < body_span.start || stmt.span.end > body_span.end) =>
                {
                    true
                }
                StmtKind::Function(f)
                    if f.is_meta && stmt.value.visibility != Visibility::Public =>
                {
                    embedded_resources.keys().any(|s| {
                        s.file == stmt.span.file
                            && s.start >= stmt.span.start
                            && s.end <= stmt.span.end
                    })
                }
                StmtKind::Binding(b)
                    if b.is_meta && stmt.value.visibility != Visibility::Public =>
                {
                    embedded_resources.keys().any(|s| {
                        s.file == stmt.span.file
                            && s.start >= stmt.span.start
                            && s.end <= stmt.span.end
                    })
                }
                _ => false,
            }
        })
    }

    fn span_embedded(
        stmt_span: Span,
        embedded: &std::collections::HashMap<Span, (String, std::sync::Arc<[u8]>)>,
    ) -> Vec<(Span, &std::sync::Arc<[u8]>)> {
        embedded
            .iter()
            .filter(|(s, _)| {
                s.file == stmt_span.file && s.start >= stmt_span.start && s.end <= stmt_span.end
            })
            .map(|(s, (_, bytes))| (*s, bytes))
            .collect()
    }

    fn rewrite_embedded(
        embedded: &[(Span, &std::sync::Arc<[u8]>)],
        replacements: &mut Vec<(Span, String)>,
        blobs: &mut BTreeMap<String, Vec<u8>>,
    ) {
        for &(path_span, bytes) in embedded {
            let digest = format!("{:x}", Sha256::digest(bytes.as_ref()));
            blobs
                .entry(digest.clone())
                .or_insert_with(|| bytes.as_ref().to_vec());
            replacements.push((path_span, format!("\"blob:{digest}\"")));
        }
    }

    fn omit_bodies(
        file: &lang_hir::File,
        hir: &lang_hir::Program,
        embedded_resources: &std::collections::HashMap<Span, (String, std::sync::Arc<[u8]>)>,
        items: &[StmtId],
        replacements: &mut Vec<(Span, String)>,
        blobs: &mut BTreeMap<String, Vec<u8>>,
    ) {
        let file_text = file.source_text();
        let ast = &file.ast;
        for &item in items {
            let stmt = ast.stmt(item);
            match &stmt.value.kind {
                StmtKind::Function(function)
                    if function.is_with
                        && stmt.value.visibility == Visibility::Public
                        && function.body.is_some_and(|b| {
                            !body_touches_stripped_same_file_internals(
                                hir,
                                file,
                                embedded_resources,
                                ast.expr(b).span,
                            )
                        }) =>
                {
                    let embedded = span_embedded(stmt.span, embedded_resources);
                    if !embedded.is_empty() {
                        rewrite_embedded(&embedded, replacements, blobs);
                    }
                }
                StmtKind::Function(function) if !function.is_meta => {
                    omit_bodies(
                        file,
                        hir,
                        embedded_resources,
                        &function.helpers,
                        replacements,
                        blobs,
                    );
                    if let Some(body) = function.body {
                        if let Some(prefix) = macros::function_prefix(file, stmt.span, body) {
                            replacements.push((prefix, String::new()));
                        }
                        let repl = if function.helpers.is_empty() {
                            String::new()
                        } else {
                            "{}".to_owned()
                        };
                        replacements.push((ast.expr(body).span, repl));
                    }
                }
                StmtKind::Function(function) if function.is_meta => {
                    let embedded = span_embedded(stmt.span, embedded_resources);
                    if !embedded.is_empty() {
                        if stmt.value.visibility != Visibility::Public {
                            replacements.push((stmt.span, String::new()));
                        } else {
                            rewrite_embedded(&embedded, replacements, blobs);
                        }
                    }
                }
                StmtKind::Macro(_) => {
                    let embedded = span_embedded(stmt.span, embedded_resources);
                    rewrite_embedded(&embedded, replacements, blobs);
                }
                StmtKind::Binding(binding) if binding.is_meta => {
                    let embedded = span_embedded(stmt.span, embedded_resources);
                    if !embedded.is_empty() {
                        if stmt.value.visibility != Visibility::Public {
                            replacements.push((stmt.span, String::new()));
                        } else {
                            rewrite_embedded(&embedded, replacements, blobs);
                        }
                    }
                }
                StmtKind::Type(decl) if decl.rep_vis.is_sealed() => {
                    if decl.rep_vis == RepVisibility::Package
                        && let Some(vis_span) = decl.rep_vis_span
                    {
                        replacements.push((vis_span, "sub".to_owned()));
                    }
                    match decl.definition {
                        TypeDefinition::Data(_)
                        | TypeDefinition::Function(
                            _,
                            lang_syntax::syntax::TypeFnReturn::Nominal
                            | lang_syntax::syntax::TypeFnReturn::Sum,
                            _,
                        ) => {
                            if let Some(body_span) = decl.body_span {
                                replacements.push((body_span, String::new()));
                            }
                        }
                        TypeDefinition::Sum(_) => {
                            if let Some(body_span) = decl.body_span {
                                replacements.push((body_span, "{}".to_owned()));
                            }
                        }
                        _ => {}
                    }
                }
                StmtKind::Type(decl) => {
                    if let TypeDefinition::Data(ty) = decl.definition {
                        let peeled = lang_hir::Program::peel_refined_ty(ast, ty);
                        if let Type::Record { fields, .. } = &ast.ty(peeled).value
                            && fields.iter().any(|f| f.visibility.is_sealed())
                            && let Some(body_span) = decl.body_span
                        {
                            let visible_fields: Vec<String> = fields
                                .iter()
                                .filter(|f| !f.visibility.is_sealed())
                                .map(|f| {
                                    file_text
                                        .get(f.span.start..f.span.end)
                                        .unwrap_or_default()
                                        .to_owned()
                                })
                                .collect();
                            let body = if visible_fields.is_empty() {
                                "(.{})".to_owned()
                            } else {
                                format!("(.{{ {} }})", visible_fields.join(", "))
                            };
                            replacements.push((body_span, body));
                        }
                    }
                }
                StmtKind::Sub { items, .. } => {
                    omit_bodies(file, hir, embedded_resources, items, replacements, blobs);
                }
                StmtKind::Expr(_) => {
                    replacements.push((stmt.span, String::new()));
                }
                StmtKind::ForeignUse { .. } if stmt.value.visibility != Visibility::Public => {
                    replacements.push((stmt.span, String::new()));
                }
                _ => {}
            }
        }
    }
    let mut replacements = Vec::new();
    omit_bodies(
        file,
        hir,
        embedded_resources,
        &file.ast.items,
        &mut replacements,
        blobs,
    );
    let retained = macros::preserve_static_calls(file, &mut replacements);
    macros::retain_foreign_modules(file, hir, &mut replacements);
    let mut source = String::new();
    let mut anchors = Vec::new();
    let mut cursor = 0;
    replacements.sort_unstable_by_key(|(span, _)| *span);
    for (span, repl) in replacements {
        source.push_str(
            file.source_text()
                .get(cursor..span.start)
                .unwrap_or_else(|| {
                    lang_source::ice!("overlapping interface replacements at {span:?}")
                }),
        );
        cursor = span.end;
        if let Some(site) = retained.get(&span)
            && let Some((original, location)) = file.original().source().observed_location(*site)
        {
            anchors.push(ObservationAnchor {
                start: source.len(),
                end: source.len() + repl.len(),
                original_start: original.start,
                line: location.line,
                column: location.column,
            });
        }
        source.push_str(&repl);
    }
    source.push_str(file.source_text().get(cursor..).unwrap_or_default());
    (source, anchors)
}

fn seal_opaque_representations(path: &str, text: &str) -> String {
    fn collect_opaque_rhs(
        ast: &Ast,
        items: &[StmtId],
        replacements: &mut Vec<(Span, &'static str)>,
    ) {
        for &item in items {
            match &ast.stmt(item).value.kind {
                StmtKind::Macro(definition) => {
                    replacements.push((definition.body.span(), ""));
                }
                StmtKind::Function(function) if function.is_meta || function.is_with => {
                    if let Some(body) = function.body {
                        replacements.push((ast.expr(body).span, ""));
                    }
                }
                StmtKind::Type(decl) if decl.rep_vis.is_sealed() => {
                    if decl.rep_vis == RepVisibility::Package
                        && let Some(vis_span) = decl.rep_vis_span
                    {
                        replacements.push((vis_span, "sub"));
                    }
                    if matches!(
                        decl.definition,
                        TypeDefinition::Data(_)
                            | TypeDefinition::Function(
                                _,
                                lang_syntax::syntax::TypeFnReturn::Nominal
                                    | lang_syntax::syntax::TypeFnReturn::Sum,
                                _,
                            )
                    ) && let Some(body_span) = decl.body_span
                    {
                        replacements.push((body_span, ""));
                    }
                }
                StmtKind::Sub { items, .. } => {
                    collect_opaque_rhs(ast, items, replacements);
                }
                _ => {}
            }
        }
    }
    let Ok(src) = SourceFile::from_bytes(
        FileId::from_path(Path::new(path)),
        path.into(),
        text.as_bytes(),
    ) else {
        return text.to_owned();
    };
    let lexed = lexer::lex_with_recovery(&src);
    if !lexed.diagnostics.is_empty() {
        return text.to_owned();
    }
    let parsed = parser::parse_with_recovery(&src, &lexed.tokens, FileKind::Interface);
    let mut replacements = Vec::new();
    collect_opaque_rhs(&parsed.ast, &parsed.ast.items, &mut replacements);
    if replacements.is_empty() {
        return text.to_owned();
    }
    let mut out = text.to_owned();
    replacements.sort_unstable_by_key(|(span, _)| *span);
    for (span, repl) in replacements.into_iter().rev() {
        out.replace_range(span.start..span.end, repl);
    }
    out
}

fn storage_shape(st: &lang_syntax::syntax::Storage) -> &'static str {
    match (st.variable, st.mode) {
        (true, Mode::Plain) => "var",
        (true, Mode::Mut) => "var mut",
        (true, Mode::Shared) => "var ^mut",
        (true, Mode::Ref) => "var ref",
        (true, Mode::Via) => "var via",
        (true, Mode::New) => "var new",
        (false, Mode::Plain) => "",
        (false, Mode::Mut) => "mut",
        (false, Mode::Shared) => "^mut",
        (false, Mode::Ref) => "ref",
        (false, Mode::Via) => "via",
        (false, Mode::New) => "new",
    }
}

fn type_fn_ret_shape(
    program: &TypedProgram,
    ast: &Ast,
    ret: &lang_syntax::syntax::TypeFnReturn,
) -> String {
    match ret {
        lang_syntax::syntax::TypeFnReturn::Type(id) => type_shape(program, ast, *id),
        lang_syntax::syntax::TypeFnReturn::Nominal => "type nom".into(),
        lang_syntax::syntax::TypeFnReturn::Sum => "type sum".into(),
    }
}

fn type_shape(program: &TypedProgram, ast: &Ast, id: TypeId) -> String {
    program
        .types
        .get(&ast.ty(id).span)
        .unwrap_or(&Ty::Unknown)
        .qualified_display(&program.hir)
        .to_string()
}

fn fingerprint(program: &TypedProgram, span: Span) -> String {
    let tokens: Vec<_> = program.hir.file(span.file).token_text(span).collect();
    let bytes = serde_json::to_vec(&tokens)
        .unwrap_or_else(|err| lang_source::ice!("token encoding failed: {err}"));
    format!("{:x}", Sha256::digest(bytes))
}

fn path_shape(program: &TypedProgram, path: &lang_syntax::syntax::Path) -> String {
    if let Some(Resolution::Definition(def)) = program.hir.resolve(path.span) {
        program.hir.export_name(def)
    } else {
        path.segments
            .iter()
            .map(|segment| segment.name.value.as_str())
            .collect::<Vec<_>>()
            .join("::")
    }
}

fn single_generic(program: &TypedProgram, ast: &Ast, param: &GenericParam) -> Generic {
    let mut bounds = Vec::new();
    for &ty in &param.bound {
        let effective_ty = match &ast.ty(ty).value {
            Type::Refined(None, _) => continue,
            Type::Refined(Some(base), _) => *base,
            _ => ty,
        };
        match program.types.get(&ast.ty(effective_ty).span) {
            Some(Ty::Domain(members)) => {
                for m in members {
                    bounds.push(m.qualified_display(&program.hir).to_string());
                }
            }
            Some(Ty::Never) => {}
            _ => bounds.push(type_shape(program, ast, effective_ty)),
        }
    }
    bounds.sort();
    bounds.dedup();
    let default = param.default.as_ref().map(|default| match default {
        GenericArg::Type(ty) => fingerprint(program, ast.ty(*ty).span),
        GenericArg::Value(expr) => fingerprint(program, ast.expr(*expr).span),
        GenericArg::Mode(storage) => format!("{:?} {}", storage.mode, storage.variable),
        GenericArg::Effect(_, span) => fingerprint(program, *span),
    });
    let mut guards: Vec<String> = ast
        .generic_param_named_guards(param)
        .into_iter()
        .map(|guard| path_shape(program, guard))
        .collect();
    guards.sort();
    guards.dedup();
    let id = program
        .hir
        .resolve(param.name.span)
        .and_then(Resolution::definition);
    Generic {
        name: param.name.value.clone(),
        requires_key: id.is_some_and(|id| program.key_parameters.contains(&id)),
        arithmetic_result: id.is_some_and(|id| program.arithmetic_parameters.contains(&id)),
        is_effect: param.is_effect,
        bounds,
        guards,
        default,
    }
}

fn generics(program: &TypedProgram, ast: &Ast, params: &[GenericParam]) -> Vec<Generic> {
    params
        .iter()
        .map(|param| single_generic(program, ast, param))
        .collect()
}

pub fn signatures(program: &TypedProgram) -> BTreeMap<String, String> {
    let mut result = BTreeMap::new();
    for (&id, callable) in &program.callables {
        let def = program.hir.definition(id);
        let ty = Ty::Callable(callable.clone())
            .display(&program.hir)
            .to_string();
        let signature = ty
            .strip_prefix("fn")
            .map_or_else(|| ty.clone(), |sig| format!("fn {}{sig}", def.name.value));
        result.insert(program.hir.export_name(id), signature.clone());
        result.entry(def.name.value.clone()).or_insert(signature);
    }
    result
}

pub fn module_names(program: &Program) -> impl Iterator<Item = &std::path::Path> {
    program.files().map(|file| file.path.as_path())
}

fn collect_eval_items(
    program: &TypedProgram,
    blobs: &BTreeMap<String, Vec<u8>>,
) -> BTreeMap<String, String> {
    use std::collections::{BTreeSet, VecDeque};

    let mut items = BTreeMap::new();
    for (id, def) in program.hir.definitions() {
        if def.visibility != Visibility::Public
            || def.name.span.file == FileId::BUILTIN
            || program.hir.is_stdlib_file(def.name.span.file)
        {
            continue;
        }
        let Some(stmt_id) = def.stmt else {
            continue;
        };
        let file = program.hir.file(def.name.span.file);
        let stmt = file.ast.stmt(stmt_id);
        let is_static_entry = matches!(
            &stmt.value.kind,
            StmtKind::Function(f) if f.is_meta || f.is_with
        ) || matches!(
            &stmt.value.kind,
            StmtKind::Type(d) if !d.rep_vis.is_sealed()
        ) || matches!(&stmt.value.kind, StmtKind::Binding(b) if b.is_meta);
        if !is_static_entry {
            continue;
        }
        // Walk transitive static dependencies in deterministic order to hash the full eval closure.
        let mut queue = VecDeque::from([id]);
        let mut seen = BTreeSet::from([id]);
        let mut closure_parts = Vec::new();
        while let Some(cur) = queue.pop_front() {
            let cur_def = program.hir.definition(cur);
            if cur_def.name.span.file == FileId::BUILTIN
                || program.hir.is_stdlib_file(cur_def.name.span.file)
            {
                continue;
            }
            let Some(cur_stmt_id) = cur_def.stmt else {
                continue;
            };
            let cur_file = program.hir.file(cur_def.name.span.file);
            let cur_stmt = cur_file.ast.stmt(cur_stmt_id);
            closure_parts.push(format!(
                "{}:{}",
                program.hir.export_name(cur),
                fingerprint(program, cur_stmt.span)
            ));
            for (path_span, (_, bytes)) in &program.staging.embedded_resources {
                if path_span.file == cur_stmt.span.file
                    && path_span.start >= cur_stmt.span.start
                    && path_span.end <= cur_stmt.span.end
                {
                    let digest = format!("{:x}", Sha256::digest(bytes.as_ref()));
                    let has_blob = blobs.contains_key(&digest);
                    closure_parts.push(format!(
                        "res:{}:{digest}:{has_blob}",
                        program.hir.export_name(cur)
                    ));
                }
            }
            for (_, target) in program.hir.references_within(cur_stmt.span) {
                if seen.insert(target) {
                    queue.push_back(target);
                }
            }
        }
        closure_parts.sort();
        let mut hasher = Sha256::new();
        for part in &closure_parts {
            hasher.update(part.as_bytes());
            hasher.update(b"\0");
        }
        items.insert(
            program.hir.export_name(id),
            format!("{:x}", hasher.finalize()),
        );
    }
    items
}

fn compute_equatable(program: &TypedProgram, ty: &Ty) -> bool {
    fn walk(
        program: &TypedProgram,
        ty: &Ty,
        seen: &mut std::collections::HashSet<lang_hir::DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Refined(base, _) => walk(program, base, seen),
            Ty::Callable(_) | Ty::TypeValue(_) | Ty::Entity(_) => false,
            Ty::Array(m) => walk(program, &m.ty, seen),
            Ty::Map(k, v) => walk(program, k, seen) && walk(program, &v.ty, seen),
            Ty::Set(e) => walk(program, e, seen),
            Ty::Record(fields, _) => fields.values().all(|m| walk(program, &m.ty, seen)),
            Ty::Tuple(items) => items.iter().all(|m| walk(program, &m.ty, seen)),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = if adt.is_linear {
                    false
                } else if adt.kind == lang_ty::AdtKind::Sum {
                    program
                        .sum_variant_payloads_instantiated(adt)
                        .is_none_or(|ps| ps.iter().all(|p| walk(program, p, seen)))
                } else {
                    program
                        .nominal_layout(adt)
                        .is_none_or(|rep| walk(program, &rep, seen))
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                res
            }
            Ty::Unknown => false,
            _ => true,
        }
    }
    walk(program, ty, &mut std::collections::HashSet::new())
}

fn compute_clonable(program: &TypedProgram, ty: &Ty) -> bool {
    fn walk(
        program: &TypedProgram,
        ty: &Ty,
        seen: &mut std::collections::HashSet<lang_hir::DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Refined(base, _) => walk(program, base, seen),
            Ty::TypeValue(_) | Ty::Entity(_) => false,
            Ty::Array(m) => walk(program, &m.ty, seen),
            Ty::Map(k, v) => walk(program, k, seen) && walk(program, &v.ty, seen),
            Ty::Set(e) => walk(program, e, seen),
            Ty::Record(fields, open) => {
                !open && fields.values().all(|m| walk(program, &m.ty, seen))
            }
            Ty::Tuple(items) => items.iter().all(|m| walk(program, &m.ty, seen)),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = if adt.is_linear {
                    false
                } else if adt.kind == lang_ty::AdtKind::Sum {
                    program
                        .sum_variant_payloads_instantiated(adt)
                        .is_none_or(|ps| ps.iter().all(|p| walk(program, p, seen)))
                } else {
                    program
                        .nominal_layout(adt)
                        .is_none_or(|rep| walk(program, &rep, seen))
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                res
            }
            Ty::Unknown => false,
            _ => true,
        }
    }
    walk(program, ty, &mut std::collections::HashSet::new())
}

fn compute_meta_exportable(program: &TypedProgram, ty: &Ty) -> bool {
    fn walk(
        program: &TypedProgram,
        ty: &Ty,
        seen: &mut std::collections::HashSet<lang_hir::DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Refined(base, _) => walk(program, base, seen),
            Ty::Callable(_) | Ty::TypeValue(_) | Ty::Entity(_) => false,
            Ty::Array(m) => {
                !matches!(m.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && walk(program, &m.ty, seen)
            }
            Ty::Map(k, v) => {
                !matches!(v.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && walk(program, k, seen)
                    && walk(program, &v.ty, seen)
            }
            Ty::Set(e) => walk(program, e, seen),
            Ty::Record(fields, _) => fields.values().all(|m| {
                !matches!(m.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && walk(program, &m.ty, seen)
            }),
            Ty::Tuple(items) => items.iter().all(|m| walk(program, &m.ty, seen)),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = if adt.is_linear {
                    false
                } else if adt.kind == lang_ty::AdtKind::Sum {
                    program
                        .sum_variant_payloads_instantiated(adt)
                        .is_none_or(|ps| ps.iter().all(|p| walk(program, p, seen)))
                } else {
                    program
                        .nominal_layout(adt)
                        .is_none_or(|rep| walk(program, &rep, seen))
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                res
            }
            Ty::Unknown => false,
            _ => true,
        }
    }
    walk(program, ty, &mut std::collections::HashSet::new())
}

fn compute_has_live_members(program: &TypedProgram, ty: &Ty) -> bool {
    fn walk(
        program: &TypedProgram,
        ty: &Ty,
        seen: &mut std::collections::HashSet<lang_hir::DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Refined(base, _) => walk(program, base, seen),
            Ty::Array(m) | Ty::Map(_, m) => {
                m.mode.variable || m.mode.mode != Mode::Plain || walk(program, &m.ty, seen)
            }
            Ty::Record(fields, _) => fields.values().any(|m| {
                m.mode.variable || m.mode.mode != Mode::Plain || walk(program, &m.ty, seen)
            }),
            Ty::Tuple(items) => items.iter().any(|m| {
                m.mode.variable || m.mode.mode != Mode::Plain || walk(program, &m.ty, seen)
            }),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let res = if adt.kind == lang_ty::AdtKind::Sum {
                    program
                        .sum_variant_payloads_instantiated(adt)
                        .is_some_and(|ps| ps.iter().any(|p| walk(program, p, seen)))
                } else {
                    program
                        .nominal_layout(adt)
                        .is_some_and(|rep| walk(program, &rep, seen))
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                res
            }
            Ty::Unknown => true,
            _ => false,
        }
    }
    walk(program, ty, &mut std::collections::HashSet::new())
}

fn layout_mentions_param(ty: &Ty, param_id: lang_hir::DefinitionId) -> bool {
    match ty {
        Ty::Param(id) => *id == param_id,
        Ty::Refined(base, _) => layout_mentions_param(base, param_id),
        Ty::Array(m) => layout_mentions_param(&m.ty, param_id),
        Ty::Map(k, v) => {
            layout_mentions_param(k, param_id) || layout_mentions_param(&v.ty, param_id)
        }
        Ty::Set(e) => layout_mentions_param(e, param_id),
        Ty::Tuple(ms) => ms.iter().any(|m| layout_mentions_param(&m.ty, param_id)),
        Ty::Record(fs, _) => fs.values().any(|m| layout_mentions_param(&m.ty, param_id)),
        Ty::Callable(sig) => {
            sig.parameters
                .iter()
                .any(|p| layout_mentions_param(&p.ty, param_id))
                || layout_mentions_param(&sig.result, param_id)
        }
        Ty::TypeFn { params, result } => {
            params.iter().any(|p| layout_mentions_param(p, param_id))
                || layout_mentions_param(result, param_id)
        }
        Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
            lang_ty::GenericValue::Type(t) => layout_mentions_param(t, param_id),
            _ => false,
        }),
        Ty::Projection(base, _) => layout_mentions_param(base, param_id),
        Ty::TypeValue(Some(t)) => layout_mentions_param(t, param_id),
        Ty::Domain(ms) => ms.iter().any(|t| layout_mentions_param(t, param_id)),
        _ => false,
    }
}

fn layout_covariant_in(ty: &Ty, param_id: lang_hir::DefinitionId) -> bool {
    match ty {
        Ty::Param(_) => true,
        Ty::Refined(base, _) => layout_covariant_in(base, param_id),
        Ty::Array(m) => {
            if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                !layout_mentions_param(&m.ty, param_id)
            } else {
                layout_covariant_in(&m.ty, param_id)
            }
        }
        Ty::Map(k, m) => {
            !layout_mentions_param(k, param_id)
                && if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                    !layout_mentions_param(&m.ty, param_id)
                } else {
                    layout_covariant_in(&m.ty, param_id)
                }
        }
        Ty::Set(e) => !layout_mentions_param(e, param_id),
        Ty::Tuple(ms) => ms.iter().all(|m| {
            if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                !layout_mentions_param(&m.ty, param_id)
            } else {
                layout_covariant_in(&m.ty, param_id)
            }
        }),
        Ty::Record(fs, _) => fs.values().all(|m| {
            if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                !layout_mentions_param(&m.ty, param_id)
            } else {
                layout_covariant_in(&m.ty, param_id)
            }
        }),
        Ty::Callable(sig) => {
            !sig.parameters
                .iter()
                .any(|p| layout_mentions_param(&p.ty, param_id))
                && layout_covariant_in(&sig.result, param_id)
        }
        Ty::TypeFn { params, result } => {
            !params.iter().any(|p| layout_mentions_param(p, param_id))
                && layout_covariant_in(result, param_id)
        }
        Ty::Projection(base, _) => !layout_mentions_param(base, param_id),
        Ty::Adt(adt) => !adt.arguments.iter().any(|arg| match arg {
            lang_ty::GenericValue::Type(t) => layout_mentions_param(t, param_id),
            _ => false,
        }),
        Ty::Unknown => false,
        _ => true,
    }
}
