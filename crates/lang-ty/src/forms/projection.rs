use std::{collections::HashSet, sync::Arc};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Member as Coordinate, Mode};

use crate::{
    AdtKind, GenericValue, Member, Ty, Value,
    check::{Checker, Env, Phase, transform},
};

impl Checker<'_> {
    pub(crate) fn project(
        &mut self,
        env: &mut Env,
        field: &Coordinate,
        base: &Ty,
        span: Span,
        type_level: bool,
    ) -> Ty {
        let mut ty = self.normalize(base);
        while let Ty::Refined(inner, _) = ty {
            ty = self.normalize(&inner);
        }
        if let Coordinate::Computed(expr) = field
            && let syntax::Expr::Path(path) = &self.ast(env.ctx.file).expr(*expr).value
            && let Some(key) = self.resolve(path.span)
            && env
                .generics
                .meta_keys
                .get(&key)
                .is_some_and(|target| self.normalize(target) == ty)
            && !env.generics.values.contains_key(&key)
        {
            return Ty::Projection(Box::new(ty), key);
        }
        if let Ty::Param(id) = &ty {
            let id = *id;
            if let Some(GenericValue::Type(specialized)) = env.generics.values.get(&id) {
                ty = specialized.clone();
            } else if let Some(domains) = env.generics.domains.get(&id)
                && let [record @ Ty::Record(_, _)] = domains.as_slice()
            {
                ty = record.clone();
            }
        }
        if let Ty::Adt(adt) = &ty {
            match adt.kind {
                AdtKind::Nominal => {
                    if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) {
                        self.error(Code::E0308, span, "type representation is sealed");
                        return Ty::Unknown;
                    }
                    match field {
                        Coordinate::Name(name) => {
                            if !self.is_field_accessible_in(adt, &name.value, env.ctx.scope) {
                                self.error(Code::E0308, span, "field is sealed");
                                return Ty::Unknown;
                            }
                        }
                        Coordinate::Computed(_) | Coordinate::Index(_) => {
                            if !self.is_fully_accessible_in(adt, env.ctx.scope) {
                                self.error(Code::E0308, span, "type representation is sealed");
                                return Ty::Unknown;
                            }
                        }
                    }
                    if let Some(rep) = self.representation(env, adt) {
                        ty = self.normalize(&rep).erased_base();
                    }
                }
                AdtKind::Sum if type_level => {
                    if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) {
                        self.error(Code::E0308, span, "type representation is sealed");
                        return Ty::Unknown;
                    }
                    let variant_name = match field {
                        Coordinate::Name(name) => Some(name.value.clone()),
                        Coordinate::Computed(expr) => {
                            let mut meta_env = env.clone();
                            meta_env.ctx.phase = Phase::MetaValue;
                            match self.eval_root(&meta_env, *expr, false) {
                                Some(Value::Str(s)) => Some(s),
                                Some(_) => {
                                    self.error(
                                        Code::E0324,
                                        span,
                                        "sum variant projection requires a string variant name",
                                    );
                                    return Ty::Unknown;
                                }
                                None => None,
                            }
                        }
                        Coordinate::Index(_) => None,
                    };
                    if let Some(variant_name) = variant_name {
                        let variants = self.sum_variants(adt);
                        if let Some(payload) = variants.get(&variant_name) {
                            return match payload.as_slice() {
                                [] => Ty::Unit,
                                [one] => one.clone(),
                                many => {
                                    Ty::Tuple(many.iter().cloned().map(Member::plain).collect())
                                }
                            };
                        }
                        self.error(
                            Code::E0336,
                            span,
                            format!("unknown sum variant {variant_name}"),
                        );
                        return Ty::Unknown;
                    }
                }
                _ => {}
            }
        }
        let coordinate = match field {
            Coordinate::Name(name) => Some(Value::Str(name.value.clone())),
            Coordinate::Index(name) => name.value.parse().ok().map(Value::Int),
            Coordinate::Computed(expr) => {
                let mut meta_env = env.clone();
                meta_env.ctx.phase = Phase::MetaValue;
                self.eval_root(&meta_env, *expr, false)
            }
        };
        match (&ty, coordinate) {
            (Ty::Record(fields, open), Some(Value::Str(name))) => {
                fields.get(&name).map(|m| m.ty.clone()).unwrap_or_else(|| {
                    if !open {
                        self.error(Code::E0336, span, format!("unknown record field {name}"));
                    }
                    Ty::Unknown
                })
            }
            (Ty::Tuple(items), Some(Value::Int(index))) => {
                use num_traits::{Signed as _, ToPrimitive as _};
                if index.is_negative() {
                    self.error(Code::E0815, span, "negative static tuple coordinate");
                    return Ty::Unknown;
                }
                index
                    .to_usize()
                    .and_then(|index| items.get(index))
                    .map(|m| m.ty.clone())
                    .unwrap_or_else(|| {
                        self.error(Code::E0312, span, "tuple coordinate is out of bounds");
                        Ty::Unknown
                    })
            }
            (Ty::Record(..) | Ty::Tuple(_), None)
                if env.flags.checking_type_template || env.flags.checking_mapped_dependent =>
            {
                Ty::Unknown
            }
            (Ty::Record(..) | Ty::Tuple(_), None) => {
                self.error(Code::E0324, span, "projection coordinate must be static");
                Ty::Unknown
            }
            (Ty::Param(_), _) if env.flags.checking_mapped_dependent => Ty::Unknown,
            (Ty::Unknown | Ty::Never | Ty::Infer(_), _) => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0337,
                    span,
                    "member projection requires a valid record or tuple coordinate",
                );
                Ty::Unknown
            }
        }
    }

    pub(crate) fn declare_meta_key(&mut self, env: &mut Env, parameter: &syntax::Parameter) {
        let Some(key) = parameter
            .name
            .as_ref()
            .and_then(|name| self.resolve(name.span))
        else {
            return;
        };
        self.staging.meta_parameters.insert(key);
        for guard in &parameter.guards {
            if self.prelude_key(guard)
                && let Some(argument) = guard
                    .segments
                    .last()
                    .and_then(|member| member.arguments.first())
            {
                let owner = self.type_argument(env, argument);
                env.generics_mut().meta_keys.insert(key, owner);
                return;
            }
        }
    }

    fn prelude_key(&self, path: &syntax::Path) -> bool {
        self.resolve(path.span).is_some_and(|id| {
            matches!(
                self.hir.std_type(id),
                Some(lang_hir::StdType::KeyOf | lang_hir::StdType::SumTagOf)
            )
        })
    }

    fn has_key(&mut self, env: &Env, base: &Ty, key: &Value) -> bool {
        match (self.normalize(base), key) {
            (Ty::Record(fields, _), Value::Str(key)) => fields.contains_key(key),
            (Ty::Tuple(items), Value::Int(key)) => {
                use num_traits::ToPrimitive as _;
                key.to_usize().is_some_and(|index| index < items.len())
            }
            (Ty::Adt(adt), _)
                if adt.kind == AdtKind::Nominal
                    && self.is_fully_accessible_in(&adt, env.effective_scope()) =>
            {
                self.representation(env, &adt)
                    .is_some_and(|ty| self.has_key(env, &ty, key))
            }
            (Ty::Adt(adt), Value::Str(key))
                if adt.kind == AdtKind::Sum
                    && adt.is_payload_accessible_in(self.hir, env.effective_scope()) =>
            {
                self.sum_variants(&adt).contains_key(key)
            }
            (Ty::Unknown | Ty::Infer(_), _) => true,
            _ => false,
        }
    }

    pub(crate) fn specialize_projections(&mut self, env: &mut Env, ty: &Ty, span: Span) -> Ty {
        transform(ty, &mut |candidate| {
            let Ty::Projection(base, key) = candidate else {
                return None;
            };
            let Some(GenericValue::Data(key)) = env.generics.values.get(key) else {
                return None;
            };
            let field = match key {
                Value::Str(name) => Coordinate::Name(syntax::Name::new(name.clone(), span)),
                Value::Int(index) => Coordinate::Index(syntax::Name::new(index.to_string(), span)),
                _ => return Some(Ty::Unknown),
            };
            if !self.has_key(env, base, key) {
                return Some(Ty::Unknown);
            }
            Some(self.project(env, &field, base, span, true))
        })
    }

    pub(crate) fn is_must_consume_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        let mut visited = HashSet::new();
        self.is_must_consume_ty_inner(env, ty, &mut visited)
    }

    fn is_must_consume_ty_inner(
        &mut self,
        env: &Env,
        ty: &Ty,
        visited: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Callable(c) => c.is_ctl,
            Ty::Array(member) => self.is_must_consume_ty_inner(env, &member.ty, visited),
            Ty::Map(key, member) => {
                self.is_must_consume_ty_inner(env, &key, visited)
                    || self.is_must_consume_ty_inner(env, &member.ty, visited)
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.is_must_consume_ty_inner(env, &item.ty, visited)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|field| self.is_must_consume_ty_inner(env, &field.ty, visited)),
            Ty::Adt(adt) => {
                if adt.is_linear || self.imported.must_consume.contains(&adt.definition) {
                    return true;
                }
                if adt.arguments.is_empty() && !visited.insert(adt.definition) {
                    return false;
                }
                if let Some(params) = self
                    .imported
                    .must_consume_params
                    .get(&adt.definition)
                    .cloned()
                    && params.into_iter().any(|idx| {
                        matches!(
                            adt.arguments.get(idx),
                            Some(GenericValue::Type(arg))
                                if self.is_must_consume_ty_inner(env, arg, visited)
                        )
                    })
                {
                    return true;
                }
                if self
                    .guards
                    .must_consume_active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !crate::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                self.guards.must_consume_active.push(Arc::clone(&adt));
                let result = if adt.kind == AdtKind::Sum {
                    self.sum_variants(&adt)
                        .values()
                        .flatten()
                        .any(|payload| self.is_must_consume_ty_inner(env, payload, visited))
                } else {
                    self.representation(env, &adt)
                        .is_some_and(|rep| self.is_must_consume_ty_inner(env, &rep, visited))
                };
                self.guards.must_consume_active.pop();
                result
            }
            _ => false,
        }
    }

    pub(crate) fn eligible_key(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        let immutable = |m: &Member| m.mode == crate::MemberMode::PLAIN;
        match self.normalize(ty) {
            Ty::F32 | Ty::F64 | Ty::Callable(_) | Ty::TypeValue(_) => false,
            Ty::Array(member) => immutable(&member) && self.eligible_key(env, &member.ty, seen),
            Ty::Map(key, member) => {
                immutable(&member)
                    && self.eligible_key(env, &key, seen)
                    && self.eligible_key(env, &member.ty, seen)
            }
            Ty::Record(fields, open) => {
                !open
                    && fields
                        .values()
                        .all(|member| immutable(member) && self.eligible_key(env, &member.ty, seen))
            }
            Ty::Tuple(items) => items
                .iter()
                .all(|member| immutable(member) && self.eligible_key(env, &member.ty, seen)),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let result = if adt.is_linear {
                    false
                } else if adt.kind == AdtKind::Sum {
                    let variants = self.sum_variants(&adt);
                    if variants.is_empty()
                        && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                    {
                        meta.key_eligible
                    } else {
                        variants
                            .values()
                            .flatten()
                            .all(|payload| self.eligible_key(env, payload, seen))
                    }
                } else if let Some(ty) = self.representation(env, &adt) {
                    self.eligible_key(env, &ty, seen)
                } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    meta.key_eligible
                } else {
                    true
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                result
            }
            _ => true,
        }
    }

    pub(crate) fn meta_exportable(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Callable(_) | Ty::TypeValue(_) => false,
            Ty::Array(member) => {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &member.ty, seen)
            }
            Ty::Map(key, member) => {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &key, seen)
                    && self.meta_exportable(env, &member.ty, seen)
            }
            Ty::Record(fields, _) => fields.values().all(|member| {
                !matches!(member.mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && self.meta_exportable(env, &member.ty, seen)
            }),
            Ty::Tuple(items) => items
                .iter()
                .all(|member| self.meta_exportable(env, &member.ty, seen)),
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return false;
                }
                if !seen.insert(adt.definition) {
                    return true;
                }
                let result = if adt.kind == AdtKind::Sum {
                    let variants = self.sum_variants(&adt);
                    if variants.is_empty()
                        && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                    {
                        meta.meta_exportable
                    } else {
                        variants
                            .values()
                            .flatten()
                            .all(|payload| self.meta_exportable(env, payload, seen))
                    }
                } else if let Some(ty) = self.representation(env, &adt) {
                    self.meta_exportable(env, &ty, seen)
                } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    meta.meta_exportable
                } else {
                    true
                };
                if !adt.arguments.is_empty() {
                    seen.remove(&adt.definition);
                }
                result
            }
            Ty::Refined(base, _) => self.meta_exportable(env, &base, seen),
            _ => true,
        }
    }
}
