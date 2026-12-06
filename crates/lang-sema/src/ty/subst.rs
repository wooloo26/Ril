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
        direct_open: row.direct_open,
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
    transform(ty, &mut |ty| match ty {
        Ty::Param(id) => {
            if let Some(GenericValue::Type(ty)) = generics.get(id) {
                Some(ty.clone())
            } else {
                None
            }
        }
        Ty::Callable(call) if !call.effect_vars.is_empty() => {
            let row = substitute_effect_row(
                &EffectRow {
                    concrete: call.effects.clone(),
                    vars: call.effect_vars.clone(),
                    infers: call.effect_infers.clone(),
                    open: call.open_effects,
                    direct_open: call.direct_open_effects,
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
                direct_open_effects: row.direct_open,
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

pub(super) fn transform(ty: &Ty, f: &mut impl FnMut(&Ty) -> Option<Ty>) -> Ty {
    if let Some(replaced) = f(ty) {
        return replaced;
    }
    let wrap = |t, f: &mut _| Box::new(transform(t, f));
    let member = |m: &Member, f: &mut _| Member {
        mode: m.mode,
        ty: transform(&m.ty, f),
    };
    match ty {
        Ty::Adt(adt) => Ty::Adt(Arc::new(Adt {
            arguments: adt
                .arguments
                .iter()
                .map(|arg| match arg {
                    GenericValue::Type(ty) => GenericValue::Type(transform(ty, f)),
                    arg => arg.clone(),
                })
                .collect(),
            ..(**adt).clone()
        })),
        Ty::Tuple(items) => Ty::Tuple(items.iter().map(|item| member(item, f)).collect()),
        Ty::Record(items, open) => Ty::Record(
            items
                .iter()
                .map(|(name, item)| (name.clone(), member(item, f)))
                .collect(),
            *open,
        ),
        Ty::Array(item) => Ty::Array(Box::new(member(item, f))),
        Ty::Map(key, item) => Ty::Map(wrap(key, f), Box::new(member(item, f))),
        Ty::Draft(ty) => Ty::Draft(wrap(ty, f)),
        Ty::Projection(ty, key) => Ty::Projection(wrap(ty, f), *key),
        Ty::TypeValue(Some(ty)) => Ty::TypeValue(Some(wrap(ty, f))),
        Ty::TypeFn { params, result } => Ty::TypeFn {
            params: params.iter().map(|p| transform(p, f)).collect(),
            result: wrap(result, f),
        },
        Ty::Domain(items) => Ty::Domain(items.iter().map(|ty| transform(ty, f)).collect()),
        Ty::Refined(base, refs) => Ty::Refined(wrap(base, f), refs.clone()),
        Ty::Callable(call) => Ty::Callable(Arc::new(Callable {
            result: transform(&call.result, f),
            parameters: call
                .parameters
                .iter()
                .map(|p| Parameter {
                    ty: transform(&p.ty, f),
                    ..p.clone()
                })
                .collect(),
            ..(**call).clone()
        })),
        _ => ty.clone(),
    }
}

pub(super) fn unknown_callable() -> Callable {
    Callable {
        is_ctl: false,
        parameters: Vec::new(),
        result: Ty::Unknown,
        result_mode: Mode::Plain,
        effects: Vec::new(),
        effect_vars: Vec::new(),
        effect_infers: Vec::new(),
        open_effects: false,
        direct_open_effects: false,
        state: Vec::new(),
        open_state: false,
        preconditions: Vec::new(),
        postconditions: Vec::new(),
    }
}

pub(super) fn path_name(path: &syntax::Path) -> String {
    path.segments
        .iter()
        .map(|segment| segment.name.value.as_str())
        .collect::<Vec<_>>()
        .join("::")
}
