use std::{collections::HashMap, sync::Arc};

use lang_hir::DefinitionId;
use lang_syntax::syntax::{self, Mode};

use super::{Adt, Callable, EffectRow, GenericValue, Member, Parameter, Ty};

pub(super) fn substitute_effect_row(
    row: &EffectRow,
    generics: &HashMap<DefinitionId, GenericValue>,
) -> EffectRow {
    let mut out = EffectRow {
        concrete: row.concrete.clone(),
        vars: Vec::new(),
        infers: row.infers.clone(),
        open: row.open,
    };
    for &var in &row.vars {
        if let Some(GenericValue::Effects(bound)) = generics.get(&var) {
            out.merge(bound);
        } else if !out.vars.contains(&var) {
            out.vars.push(var);
        }
    }
    out.concrete.sort();
    out.vars.sort();
    out.infers.sort();
    out
}

pub(super) fn substitute(ty: &Ty, generics: &HashMap<DefinitionId, GenericValue>) -> Ty {
    substitute_eval(ty, generics, &HashMap::new())
}

pub(super) fn substitute_eval(
    ty: &Ty,
    generics: &HashMap<DefinitionId, GenericValue>,
    value_param_tys: &HashMap<DefinitionId, Ty>,
) -> Ty {
    if generics.is_empty() && value_param_tys.is_empty() {
        return ty.clone();
    }
    transform(ty, &mut |ty| match ty {
        Ty::Param(id) => {
            if let Some(GenericValue::Type(ty)) = generics.get(id) {
                Some(ty.clone())
            } else {
                value_param_tys.get(id).cloned()
            }
        }
        Ty::Callable(call) if !call.effect_vars.is_empty() || !call.with_effect_vars.is_empty() => {
            let row = substitute_effect_row(
                &EffectRow {
                    concrete: call.effects.clone(),
                    vars: call.effect_vars.clone(),
                    infers: call.effect_infers.clone(),
                    open: call.open_effects,
                },
                generics,
            );
            let with_row = substitute_effect_row(
                &EffectRow {
                    concrete: call.with_effects.clone(),
                    vars: call.with_effect_vars.clone(),
                    infers: Vec::new(),
                    open: false,
                },
                generics,
            );
            Some(Ty::Callable(Arc::new(Callable {
                result: substitute(&call.result, generics),
                parameters: call
                    .parameters
                    .iter()
                    .map(|p| Parameter {
                        ty: substitute(&p.ty, generics),
                        ..p.clone()
                    })
                    .collect(),
                effects: row.concrete,
                effect_vars: row.vars,
                effect_infers: row.infers,
                open_effects: row.open,
                with_effects: with_row.concrete,
                with_effect_vars: with_row.vars,
                ..(**call).clone()
            })))
        }
        Ty::Adt(adt)
            if adt
                .arguments
                .iter()
                .any(|a| matches!(a, GenericValue::Effects(r) if !r.vars.is_empty())) =>
        {
            Some(Ty::Adt(Arc::new(Adt {
                arguments: adt
                    .arguments
                    .iter()
                    .map(|arg| match arg {
                        GenericValue::Type(t) => GenericValue::Type(substitute(t, generics)),
                        GenericValue::Effects(r) => {
                            GenericValue::Effects(substitute_effect_row(r, generics))
                        }
                        other => other.clone(),
                    })
                    .collect(),
                ..(**adt).clone()
            })))
        }
        _ => None,
    })
}

/// Read-only pre-order traversal of `ty`. Returning `false` from `f` skips descending into
/// the current node's children. Allocates nothing.
pub(crate) fn visit_ty(ty: &Ty, f: &mut impl FnMut(&Ty) -> bool) {
    if !f(ty) {
        return;
    }
    match ty {
        Ty::Adt(adt) => {
            for arg in &adt.arguments {
                if let GenericValue::Type(inner) = arg {
                    visit_ty(inner, f);
                }
            }
        }
        Ty::Tuple(items) => {
            for item in items {
                visit_ty(&item.ty, f);
            }
        }
        Ty::Record(items, _) => {
            for item in items.values() {
                visit_ty(&item.ty, f);
            }
        }
        Ty::Array(item) => visit_ty(&item.ty, f),
        Ty::Map(key, item) => {
            visit_ty(key, f);
            visit_ty(&item.ty, f);
        }
        Ty::Set(elem) => visit_ty(elem, f),
        Ty::Projection(inner, _) | Ty::TypeValue(Some(inner)) | Ty::Refined(inner, _) => {
            visit_ty(inner, f);
        }
        Ty::TypeFn { params, result } => {
            for param in params {
                visit_ty(param, f);
            }
            visit_ty(result, f);
        }
        Ty::Domain(items) | Ty::Fragment(_, items) => {
            for item in items {
                visit_ty(item, f);
            }
        }
        Ty::Callable(call) => {
            visit_ty(&call.result, f);
            for param in &call.parameters {
                visit_ty(&param.ty, f);
            }
        }
        _ => {}
    }
}

/// Short-circuiting read-only predicate over every node in `ty`. Allocates nothing.
pub(crate) fn any_ty(ty: &Ty, f: &mut impl FnMut(&Ty) -> bool) -> bool {
    if f(ty) {
        return true;
    }
    match ty {
        Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
            GenericValue::Type(inner) => any_ty(inner, f),
            _ => false,
        }),
        Ty::Tuple(items) => items.iter().any(|item| any_ty(&item.ty, f)),
        Ty::Record(items, _) => items.values().any(|item| any_ty(&item.ty, f)),
        Ty::Array(item) => any_ty(&item.ty, f),
        Ty::Map(key, item) => any_ty(key, f) || any_ty(&item.ty, f),
        Ty::Set(elem) => any_ty(elem, f),
        Ty::Projection(inner, _) | Ty::TypeValue(Some(inner)) | Ty::Refined(inner, _) => {
            any_ty(inner, f)
        }
        Ty::TypeFn { params, result } => params.iter().any(|p| any_ty(p, f)) || any_ty(result, f),
        Ty::Domain(items) | Ty::Fragment(_, items) => items.iter().any(|item| any_ty(item, f)),
        Ty::Callable(call) => {
            any_ty(&call.result, f) || call.parameters.iter().any(|p| any_ty(&p.ty, f))
        }
        _ => false,
    }
}

fn try_map_slice<T: Clone>(items: &[T], mut map: impl FnMut(&T) -> Option<T>) -> Option<Vec<T>> {
    let mut out: Option<Vec<T>> = None;
    for (idx, item) in items.iter().enumerate() {
        if let Some(new_item) = map(item) {
            let vec = out.get_or_insert_with(|| {
                let mut v = Vec::with_capacity(items.len());
                v.extend(items.iter().take(idx).cloned());
                v
            });
            vec.push(new_item);
        } else if let Some(vec) = &mut out {
            vec.push(item.clone());
        }
    }
    out
}

/// Single-pass copy-on-change type rewrite. Returns `None` when no descendant changed,
/// avoiding intermediate `Vec`/`BTreeMap`/`Arc` allocations along unchanged paths.
pub(crate) fn try_transform(ty: &Ty, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Option<Ty> {
    if let Some(replaced) = f(ty) {
        return Some(replaced);
    }
    match ty {
        Ty::Adt(adt) => try_map_slice(&adt.arguments, |arg| match arg {
            GenericValue::Type(inner) => try_transform(inner, f).map(GenericValue::Type),
            _ => None,
        })
        .map(|arguments| {
            Ty::Adt(Arc::new(Adt {
                arguments,
                ..(**adt).clone()
            }))
        }),
        Ty::Tuple(items) => try_map_slice(items, |item| {
            try_transform(&item.ty, f).map(|new_ty| Member {
                mode: item.mode,
                ty: new_ty,
            })
        })
        .map(Ty::Tuple),
        Ty::Record(items, open) => {
            let mut changed_at = None;
            let mut first_new = None;
            for (idx, (_, item)) in items.iter().enumerate() {
                if let Some(new_ty) = try_transform(&item.ty, f) {
                    changed_at = Some(idx);
                    first_new = Some(new_ty);
                    break;
                }
            }
            let target_idx = changed_at?;
            let mut out = std::collections::BTreeMap::new();
            for (idx, (name, item)) in items.iter().enumerate() {
                let member = if idx < target_idx {
                    item.clone()
                } else if idx == target_idx {
                    Member {
                        mode: item.mode,
                        ty: first_new.take().unwrap_or_else(|| item.ty.clone()),
                    }
                } else {
                    Member {
                        mode: item.mode,
                        ty: try_transform(&item.ty, f).unwrap_or_else(|| item.ty.clone()),
                    }
                };
                out.insert(name.clone(), member);
            }
            Some(Ty::Record(out, *open))
        }
        Ty::Array(item) => try_transform(&item.ty, f).map(|new_ty| {
            Ty::Array(Box::new(Member {
                mode: item.mode,
                ty: new_ty,
            }))
        }),
        Ty::Map(key, item) => {
            let new_key = try_transform(key, f);
            let new_val = try_transform(&item.ty, f);
            if new_key.is_none() && new_val.is_none() {
                return None;
            }
            Some(Ty::Map(
                Box::new(new_key.unwrap_or_else(|| (**key).clone())),
                Box::new(Member {
                    mode: item.mode,
                    ty: new_val.unwrap_or_else(|| item.ty.clone()),
                }),
            ))
        }
        Ty::Set(elem) => try_transform(elem, f).map(|new_elem| Ty::Set(Box::new(new_elem))),
        Ty::Projection(inner, key) => {
            try_transform(inner, f).map(|new_ty| Ty::Projection(Box::new(new_ty), *key))
        }
        Ty::TypeValue(Some(inner)) => {
            try_transform(inner, f).map(|new_ty| Ty::TypeValue(Some(Box::new(new_ty))))
        }
        Ty::TypeFn { params, result } => {
            let new_params = try_map_slice(params, |p| try_transform(p, f));
            let new_result = try_transform(result, f);
            if new_params.is_none() && new_result.is_none() {
                return None;
            }
            Some(Ty::TypeFn {
                params: new_params.unwrap_or_else(|| params.clone()),
                result: Box::new(new_result.unwrap_or_else(|| (**result).clone())),
            })
        }
        Ty::Domain(items) => try_map_slice(items, |item| try_transform(item, f)).map(Ty::Domain),
        Ty::Fragment(kind, args) => {
            try_map_slice(args, |item| try_transform(item, f)).map(|args| Ty::Fragment(*kind, args))
        }
        Ty::Refined(base, refs) => {
            try_transform(base, f).map(|new_base| Ty::with_refinements(new_base, refs.clone()))
        }
        Ty::Callable(call) => {
            let new_result = try_transform(&call.result, f);
            let new_params = try_map_slice(&call.parameters, |p| {
                try_transform(&p.ty, f).map(|nt| Parameter {
                    ty: nt,
                    ..p.clone()
                })
            });
            if new_result.is_none() && new_params.is_none() {
                return None;
            }
            Some(Ty::Callable(Arc::new(Callable {
                result: new_result.unwrap_or_else(|| call.result.clone()),
                parameters: new_params.unwrap_or_else(|| call.parameters.clone()),
                ..(**call).clone()
            })))
        }
        _ => None,
    }
}

pub(super) fn transform(ty: &Ty, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Ty {
    try_transform(ty, f).unwrap_or_else(|| ty.clone())
}

pub(super) fn unknown_callable() -> Callable {
    Callable {
        is_linear: false,
        is_with: false,
        parameters: Vec::new(),
        result: Ty::Unknown,
        result_mode: Mode::Plain,
        return_contained: Vec::new(),
        effects: Vec::new(),
        effect_vars: Vec::new(),
        effect_infers: Vec::new(),
        open_effects: false,
        with_effects: Vec::new(),
        with_effect_vars: Vec::new(),
        forbid_behaviors: Vec::new(),
        forbid_effects: Vec::new(),
        forbid_all_effects: false,
        explicit_behaviors: Vec::new(),
        state: Vec::new(),
        open_state: false,
        preconditions: Vec::new(),
        postconditions: Vec::new(),
        proof_formals: Vec::new(),
    }
}

pub(super) fn path_name(path: &syntax::Path) -> String {
    path.segments
        .iter()
        .map(|segment| segment.name.value.as_str())
        .collect::<Vec<_>>()
        .join("::")
}
