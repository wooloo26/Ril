use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, Resolution, StdType};
use lang_source::{diag::Code, span::Span};
use lang_syntax::{
    lexer::{Word, word_kind},
    syntax::{
        self, FieldTail, Mode, StmtKind, Type, TypeDecl, TypeDefinition, TypeId, TypeKind, Variant,
    },
};

use crate::{
    Adt, AdtKind, BoolSingletonPred, BoundExpr, Callable, GenericValue, Member, Parameter, Ty,
    TypeRefinement, Value, ValueUnionMember,
    check::{Checker, Env, Phase, unknown_callable},
    solver::Place,
};

impl Checker<'_> {
    pub(crate) fn type_expr(&mut self, env: &mut Env, id: TypeId) -> Ty {
        let node = self.ast(env.ctx.file).ty(id);
        let ty = match &node.value {
            Type::Named(path) => {
                if let Some(kind) = self.hir.fragment_kind(path) {
                    let mut arguments = Vec::new();
                    for argument in path.segments.iter().flat_map(|part| &part.arguments) {
                        let syntax::GenericArg::Type(ty) = argument else {
                            self.error(
                                Code::E0306,
                                node.span,
                                "a structural contract requires type arguments",
                            );
                            return Ty::Unknown;
                        };
                        arguments.push(self.type_expr(env, *ty));
                    }
                    if arguments.len() != kind.arity() {
                        self.error(
                            Code::E0314,
                            node.span,
                            format!("expected {} structural type arguments", kind.arity()),
                        );
                    }
                    Ty::Fragment(kind, arguments)
                } else if let Some((context, parameter)) = self
                    .hir
                    .file(env.ctx.file)
                    .inferred_template_parameter(path.span)
                {
                    let key = (env.ctx.file, context, parameter);
                    if let Some(ty) = self.infer.template_parameters.get(&key) {
                        ty.clone()
                    } else if let Some(actual) = self.types.get(&node.span).cloned()
                        && !matches!(actual, Ty::Unknown | Ty::Infer(_))
                    {
                        // Replay uses the solved annotation from the typed
                        // program, never a fresh variable in a new arena.
                        self.substitute_ty(&actual, &env.generics.values)
                    } else {
                        let ty = self.fresh();
                        self.infer.template_parameters.insert(key, ty.clone());
                        ty
                    }
                } else {
                    self.named_type(env, path)
                }
            }
            Type::Unit => Ty::Unit,
            Type::Tuple(items) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let out = Ty::Tuple(
                    items
                        .iter()
                        .map(|(mode, ty)| {
                            let member = self.member(env, mode, *ty);
                            if member.mode.variable {
                                self.error(
                                    Code::E0356,
                                    self.ast(env.ctx.file).ty(*ty).span,
                                    "tuple elements cannot be var",
                                );
                            }
                            member
                        })
                        .collect(),
                );
                env.flags.allow_domain = prev_domain;
                out
            }
            Type::Array(mode, item) => {
                // If `[Name]T` has a `mode_path` resolving to a range type alias (e.g. `[Nat]T`, `[Positive]T`)
                // or a compile-time `Constant` (e.g. `[MAX]T`), dispatch it as a length-refined array!
                if let Some(mpath) = &mode.mode_path
                    && !mode.bind_mode
                    && let Some(mid) = self.resolve(mpath.span)
                {
                    match self.hir.definition(mid).kind {
                        DefinitionKind::Type => {
                            let len_ty = self.named_type(env, mpath);
                            if let Ty::Refined(base, refs) = &len_ty
                                && **base == Ty::Int
                                && let Some(TypeRefinement::IntRange { lo, hi, inclusive }) =
                                    refs.first()
                            {
                                let prev_domain =
                                    std::mem::replace(&mut env.flags.allow_domain, false);
                                let elem = self.type_expr(env, *item);
                                env.flags.allow_domain = prev_domain;
                                return Ty::Refined(
                                    Box::new(Ty::Array(Box::new(Member {
                                        ty: elem,
                                        mode: crate::MemberMode {
                                            variable: false,
                                            mode: Mode::Plain,
                                        },
                                    }))),
                                    vec![TypeRefinement::ArrayLen {
                                        lo: lo.clone(),
                                        hi: hi.clone(),
                                        inclusive: *inclusive,
                                    }],
                                );
                            }
                        }
                        DefinitionKind::Constant => {
                            let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                            let elem = self.type_expr(env, *item);
                            env.flags.allow_domain = prev_domain;
                            let bound = match self.eval_constant_def(env, mid, mpath.span) {
                                Some(Value::Int(n))
                                    if let Some(c) = num_traits::ToPrimitive::to_i128(&n) =>
                                {
                                    if c < 0 {
                                        self.error(
                                            Code::E0323,
                                            mpath.span,
                                            "array length must be non-negative",
                                        );
                                    }
                                    BoundExpr::Const(c)
                                }
                                _ => BoundExpr::Place(Place::local(mid), 0),
                            };
                            return Ty::Refined(
                                Box::new(Ty::Array(Box::new(Member {
                                    ty: elem,
                                    mode: crate::MemberMode {
                                        variable: false,
                                        mode: Mode::Plain,
                                    },
                                }))),
                                vec![TypeRefinement::ArrayLen {
                                    lo: Some(bound.clone()),
                                    hi: Some(bound),
                                    inclusive: true,
                                }],
                            );
                        }
                        _ => {}
                    }
                }
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let member = self.member(env, mode, *item);
                env.flags.allow_domain = prev_domain;
                if member.mode.variable {
                    self.error(Code::E0356, node.span, "array elements cannot be var");
                }
                Ty::Array(Box::new(member))
            }
            Type::Map(key, mode, item) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let key = self.type_expr(env, *key);
                if !self.eligible_key(env, &key) {
                    self.error(
                        Code::E0328,
                        node.span,
                        "map key type does not support stable equality",
                    );
                }
                let member = self.member(env, mode, *item);
                env.flags.allow_domain = prev_domain;
                if member.mode.variable {
                    self.error(Code::E0356, node.span, "map elements cannot be var");
                }
                Ty::Map(Box::new(key), Box::new(member))
            }
            Type::Result(ok, err) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let ok = self.type_expr(env, *ok);
                let err = self.type_expr(env, *err);
                env.flags.allow_domain = prev_domain;
                self.make_result(ok, err)
            }
            Type::Option(item) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let item = self.type_expr(env, *item);
                env.flags.allow_domain = prev_domain;
                self.make_option(item)
            }
            Type::Record { fields, tail } => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let mut map = BTreeMap::new();
                let nominal = env.flags.nominal_fields == Some(node.span);
                let mut prior_names: std::collections::HashMap<DefinitionId, String> =
                    std::collections::HashMap::new();
                let mut prior_modes: std::collections::HashMap<DefinitionId, crate::MemberMode> =
                    std::collections::HashMap::new();
                for field in fields {
                    self.reject_colon_refinement(env, field.ty);
                    let mut member = self.member(env, &field.storage, field.ty);
                    if !prior_names.is_empty() {
                        let mut used = HashSet::new();
                        member.ty = member.ty.rewrite_prior_fields(&prior_names, &mut used);
                        for uid in used {
                            if let Some(pm) = prior_modes.get(&uid)
                                && (pm.variable || pm.mode != Mode::Plain)
                            {
                                self.error(
                                    Code::E0363,
                                    field.name.span,
                                    "dependent record field cannot reference a mutable or var earlier field",
                                );
                            }
                        }
                    }
                    if !field.attrs.is_empty() && !nominal {
                        self.error(
                            Code::E0708,
                            field.name.span,
                            "metadata requires a nominal root field",
                        );
                    } else if !field.attrs.is_empty() {
                        self.check_attr_specs(env, &field.attrs, Some("Field"));
                    }
                    if let Some(default) = field.default {
                        if !nominal {
                            self.error(
                                Code::E0404,
                                field.name.span,
                                "default requires a nominal root field",
                            );
                        } else if member.mode.mode != Mode::Plain
                            || field.storage.mode_path.is_some()
                            || field.storage.slot_path.is_some()
                        {
                            self.error(
                                Code::E0404,
                                field.name.span,
                                "field defaults require plain access",
                            );
                        }
                        self.check_pure_default(env, default, &member.ty);
                    }
                    self.define_name(&field.name, member.ty.clone());
                    if let Some(fid) = self.resolve(field.name.span) {
                        prior_names.insert(fid, field.name.value.clone());
                        prior_modes.insert(fid, member.mode);
                    }
                    map.insert(field.name.value.clone(), member);
                }
                let mut open = tail.is_some();
                if matches!(tail, Some(FieldTail::Open))
                    && !env.flags.allow_open_record
                    && !env.flags.checking_type_template
                    && env.ctx.phase == Phase::Runtime
                {
                    self.error(
                        Code::E0344,
                        node.span,
                        "open record tail is not permitted in a concrete type",
                    );
                }
                if let Some(FieldTail::Named(name)) = tail
                    && let Some(tail) = self
                        .resolve(name.span)
                        .and_then(|id| env.generics.values.get(&id))
                {
                    match tail {
                        GenericValue::Type(Ty::Record(other, remains_open)) => {
                            open = *remains_open;
                            for (field, member) in other {
                                if let std::collections::btree_map::Entry::Vacant(slot) =
                                    map.entry(field.clone())
                                {
                                    slot.insert(member.clone());
                                } else {
                                    self.error(
                                        Code::E0210,
                                        name.span,
                                        format!("record tail repeats field {field}"),
                                    );
                                }
                            }
                        }
                        GenericValue::Type(Ty::Unknown | Ty::Param(_)) => {}
                        _ => self.error(
                            Code::E0306,
                            name.span,
                            "row tail requires a structural record type",
                        ),
                    }
                }
                env.flags.allow_domain = prev_domain;
                Ty::Record(map, open)
            }
            Type::Callable(signature) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let out = Ty::Callable(Arc::new(self.callable(env, signature, false)));
                env.flags.allow_domain = prev_domain;
                out
            }
            Type::TypeFn {
                any_params,
                params,
                result,
            } => {
                if env.ctx.phase != Phase::TypeEval && !env.flags.allow_domain {
                    self.error(
                        Code::E0810,
                        node.span,
                        "type function type 'type fn(...) -> ...' is only valid in the static type layer",
                    );
                    return Ty::Unknown;
                }
                if *any_params {
                    self.error(
                        Code::E0306,
                        node.span,
                        "'type fn(..) -> ...' wildcard parameter list is only valid inside a type pattern",
                    );
                    return Ty::Unknown;
                }
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, true);
                let prev_bare = std::mem::replace(&mut env.flags.allow_bare_type, true);
                let mut lowered_params = Vec::with_capacity(params.len());
                for &p in params {
                    let pt = self.type_expr(env, p);
                    lowered_params.push(pt);
                }
                env.flags.allow_domain = false;
                let lowered_result = self.type_expr(env, *result);
                env.flags.allow_domain = prev_domain;
                env.flags.allow_bare_type = prev_bare;
                Ty::TypeFn {
                    params: lowered_params,
                    result: Box::new(lowered_result),
                }
            }
            Type::TypeValue(inner) => {
                if let Some(inner_id) = inner {
                    Ty::TypeValue(Some(Box::new(self.type_expr(env, *inner_id))))
                } else {
                    if !env.flags.allow_bare_type {
                        self.error(
                            Code::E0816,
                            node.span,
                            "bare 'type' is only allowed in 'type fn' signatures and return types",
                        );
                        return Ty::Unknown;
                    }
                    Ty::TypeValue(None)
                }
            }
            Type::Project { base, field } => {
                let base_node = self.ast(env.ctx.file).ty(*base);
                let base_span = base_node.span;
                if let Type::Raw(raw_base) = base_node.value {
                    let raw_ty = self.type_expr(env, raw_base);
                    self.project_raw_nominal(env, &raw_ty, field, base_span, node.span, true)
                        .1
                } else {
                    let ty = self.type_expr(env, *base);
                    self.project_with_base_end(
                        env,
                        field,
                        &ty,
                        node.span,
                        Some(base_span.end),
                        true,
                    )
                }
            }
            Type::Raw(base) => {
                let ty = self.type_expr(env, *base);
                self.unwrap_raw_ty(env, &ty, node.span)
            }
            Type::TypeSet(members) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, true);
                let evaluated: Vec<Ty> = members.iter().map(|&m| self.type_expr(env, m)).collect();
                env.flags.allow_domain = prev_domain;
                if let Some((base, union_members)) = Self::try_homogeneous_value_union(&evaluated) {
                    Ty::Refined(
                        Box::new(base),
                        vec![TypeRefinement::ValueUnion(union_members)],
                    )
                } else if !env.flags.allow_domain {
                    self.error(
                        Code::E0318,
                        node.span,
                        "untagged union is only valid for homogeneous value literals/ranges or generic domain bounds",
                    );
                    Ty::Unknown
                } else {
                    Ty::make_domain(self.hir, evaluated)
                }
            }
            Type::Refined(base_id, preds) => self.resolve_refined_type(env, *base_id, preds),
            Type::Range {
                start,
                end,
                inclusive,
            } => {
                if let Some(float_ty) = self.range_endpoints_float_ty(env, *start, *end) {
                    let lo = start.map(|e| self.resolve_float_bound_expr(env, e));
                    let hi = end.map(|e| self.resolve_float_bound_expr(env, e));
                    Ty::Refined(
                        Box::new(float_ty),
                        vec![TypeRefinement::FloatRange {
                            lo,
                            hi,
                            inclusive: *inclusive,
                        }],
                    )
                } else {
                    let lo = start.map(|e| self.resolve_bound_expr(env, e));
                    let hi = end.map(|e| self.resolve_bound_expr(env, e));
                    Ty::Refined(
                        Box::new(Ty::Int),
                        vec![TypeRefinement::IntRange {
                            lo,
                            hi,
                            inclusive: *inclusive,
                        }],
                    )
                }
            }
            Type::SizedArray { storage, len, elem } => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let member = self.member(env, storage, *elem);
                env.flags.allow_domain = prev_domain;
                if member.mode.variable {
                    self.error(Code::E0356, node.span, "array elements cannot be var");
                }
                let array_base = Ty::Array(Box::new(member));
                match len {
                    syntax::ArrayLen::Expr(e) => {
                        let bound = self.resolve_bound_expr(env, *e);
                        if let BoundExpr::Const(c) = &bound
                            && *c < 0
                        {
                            self.error(
                                Code::E0323,
                                self.ast(env.ctx.file).expr(*e).span,
                                "array length must be non-negative",
                            );
                        }
                        Ty::Refined(
                            Box::new(array_base),
                            vec![TypeRefinement::ArrayLen {
                                lo: Some(bound.clone()),
                                hi: Some(bound),
                                inclusive: true,
                            }],
                        )
                    }
                    syntax::ArrayLen::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let lo = start.map(|e| self.resolve_bound_expr(env, e));
                        let hi = end.map(|e| self.resolve_bound_expr(env, e));
                        Ty::Refined(
                            Box::new(array_base),
                            vec![TypeRefinement::ArrayLen {
                                lo,
                                hi,
                                inclusive: *inclusive,
                            }],
                        )
                    }
                    syntax::ArrayLen::PatternBinding(_) | syntax::ArrayLen::PatternWildcard => {
                        array_base
                    }
                }
            }
            Type::Literal(lit) => match super::super::literal(lit) {
                Ok(val)
                    if matches!(
                        val,
                        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Bytes(_)
                    ) =>
                {
                    Ty::Literal(val)
                }
                _ => {
                    self.error(
                        Code::E0318,
                        node.span,
                        "only bool, int, str, and bytes literals are valid singleton types",
                    );
                    Ty::Unknown
                }
            },
            Type::StaticExpr(expr) | Type::Macro(expr) => {
                self.resolve_static_expr_type(env, *expr, node.span)
            }
            Type::Mapped {
                storage,
                pattern,
                iterable,
                key,
                field,
            } => self.mapped_record(env, storage, *pattern, *iterable, *key, *field, node.span),
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => self.mapped_tuple(env, storage, *pattern, *iterable, *elem, id),
            Type::SumLiteral(items) => self.sum_literal(env, items, node.span),
            Type::PatternBinding(name) if env.flags.reify_pattern_bindings => {
                self.resolve(name.span).map_or(Ty::Unknown, Ty::Param)
            }
            Type::TupleAny
            | Type::CallablePattern { .. }
            | Type::NominalPattern { .. }
            | Type::SumPattern { .. }
            | Type::PatternBinding(_)
            | Type::PatternWildcard
            | Type::PatternLiteral(_) => Ty::Unknown,
        };
        self.types.insert(node.span, ty.clone());
        ty
    }

    pub(crate) fn eval_static_iterable_raw(
        &mut self,
        env: &Env,
        iterable: syntax::ExprId,
        span: Span,
    ) -> Result<Vec<Value>, super::super::eval::Signal> {
        let mut meta_env = env.clone();
        meta_env.ctx.phase = Phase::MetaValue;
        let expr_val = self.ast(env.ctx.file).expr(iterable).value.clone();
        if let syntax::Expr::Range {
            start: Some(lo),
            end: Some(hi),
            inclusive,
        } = expr_val
        {
            let lo_val = self.evaluate_static(&meta_env, lo)?;
            let hi_val = self.evaluate_static(&meta_env, hi)?;
            let (Value::Int(start), Value::Int(end)) = (lo_val, hi_val) else {
                return Err(super::super::eval::Signal::Error(
                    Code::E0341,
                    span,
                    "mapped range requires integer bounds",
                ));
            };
            let diff = &end - &start + if inclusive { 1 } else { 0 };
            if diff <= num_bigint::BigInt::from(0) {
                return Ok(Vec::new());
            }
            let Some(count) = num_traits::ToPrimitive::to_u64(&diff) else {
                return Err(super::super::eval::Signal::Error(
                    Code::E0811,
                    span,
                    "mapped range exceeded static evaluation budget",
                ));
            };
            if count > self.budget {
                return Err(super::super::eval::Signal::Error(
                    Code::E0811,
                    span,
                    "mapped range exceeded static evaluation budget",
                ));
            }
            let mut out = Vec::with_capacity(count as usize);
            for offset in 0..count {
                out.push(Value::Int(&start + num_bigint::BigInt::from(offset)));
            }
            return Ok(out);
        }
        let val = self.evaluate_static(&meta_env, iterable)?;
        match val {
            Value::Array(items) => Ok(items.into_vec()),
            Value::Str(text) => Ok(text.chars().map(|ch| Value::Str(ch.to_string())).collect()),
            Value::Map(entries) => Ok(entries
                .into_iter()
                .map(|(key, value)| Value::Tuple(vec![key, value]))
                .collect()),
            _ => Err(super::super::eval::Signal::Error(
                Code::E0341,
                span,
                "mapped construct requires an iterable of coordinates",
            )),
        }
    }

    fn sum_literal(&mut self, env: &mut Env, items: &[syntax::SumLiteralItem], span: Span) -> Ty {
        if !env.flags.allow_sum_literal {
            self.error(
                Code::E0318,
                span,
                "sum literal 'sum { ... }' is only allowed as the return value of a 'type fn ... -> type sum'",
            );
            return Ty::Unknown;
        }
        let mut variants: BTreeMap<String, Vec<Member>> = BTreeMap::new();
        let mut saw_dynamic = false;
        if !self.collect_sum_members(env, items, span, &mut variants, &mut saw_dynamic) {
            return Ty::Unknown;
        }
        if variants.is_empty() && !(env.flags.checking_type_template && saw_dynamic) {
            self.error(
                Code::E0318,
                span,
                "sum literal must produce at least one variant",
            );
        }
        Ty::SumSpec(variants)
    }

    fn collect_sum_members(
        &mut self,
        env: &mut Env,
        items: &[syntax::SumLiteralItem],
        span: Span,
        variants: &mut BTreeMap<String, Vec<Member>>,
        saw_dynamic: &mut bool,
    ) -> bool {
        for item in items {
            match item {
                syntax::SumLiteralItem::Static(variant) => match variant {
                    syntax::Variant::Constructor {
                        name,
                        payload,
                        result: _,
                        attrs,
                    } => {
                        self.check_attr_specs(env, attrs, Some("SumCase"));
                        let members = payload
                            .as_ref()
                            .map(|tys| {
                                tys.iter()
                                    .map(|(storage, ty)| {
                                        let m = self.member(env, storage, *ty);
                                        if m.mode.variable {
                                            self.error(
                                                Code::E0356,
                                                self.ast(env.ctx.file).ty(*ty).span,
                                                "variant payload elements cannot be var",
                                            );
                                        }
                                        m
                                    })
                                    .collect::<Vec<_>>()
                            })
                            .unwrap_or_default();
                        if variants.contains_key(&name.value) {
                            self.error(
                                Code::E0210,
                                name.span,
                                format!("duplicate sum variant '{}'", name.value),
                            );
                        } else {
                            variants.insert(name.value.clone(), members);
                        }
                    }
                    syntax::Variant::Spread(spread_ty) => {
                        let spread_span = self.ast(env.ctx.file).ty(*spread_ty).span;
                        match self.type_expr(env, *spread_ty) {
                            Ty::Adt(subset)
                                if subset.kind == AdtKind::Sum
                                    && self.adts.gadt_sums.contains(&subset.definition) =>
                            {
                                self.error(Code::E0366, spread_span, "GADT sum cannot be spread");
                            }
                            Ty::Adt(subset)
                                if subset.kind == AdtKind::Sum && !subset.is_sealed() =>
                            {
                                let subset_vars = self.sum_variants(&subset);
                                let subset_modes = self.sum_variant_modes_for(&subset);
                                for (vname, payload_tys) in subset_vars {
                                    let vmodes = subset_modes.get(&vname);
                                    let members: Vec<Member> = payload_tys
                                        .into_iter()
                                        .enumerate()
                                        .map(|(idx, ty)| Member {
                                            ty,
                                            mode: vmodes
                                                .and_then(|ms| ms.get(idx))
                                                .copied()
                                                .unwrap_or(crate::MemberMode::PLAIN),
                                        })
                                        .collect();
                                    match variants.entry(vname) {
                                        std::collections::btree_map::Entry::Occupied(occ) => {
                                            let dup = occ.key().clone();
                                            self.error(
                                                Code::E0210,
                                                spread_span,
                                                format!("duplicate sum variant '{dup}'"),
                                            );
                                        }
                                        std::collections::btree_map::Entry::Vacant(vac) => {
                                            vac.insert(members);
                                        }
                                    }
                                }
                            }
                            Ty::Adt(subset)
                                if subset.kind == AdtKind::Sum && subset.is_sealed() =>
                            {
                                self.error(
                                    Code::E0308,
                                    spread_span,
                                    "a sealed sum cannot be spread",
                                );
                            }
                            Ty::Unknown | Ty::Param(_) => {
                                *saw_dynamic = true;
                            }
                            _ => self.error(
                                Code::E0306,
                                spread_span,
                                "spread target must be a sum type",
                            ),
                        }
                    }
                },
                syntax::SumLiteralItem::Expansion(expansion) => {
                    *saw_dynamic = true;
                    match expansion {
                        syntax::TemplateExpansion::Each {
                            source,
                            pattern,
                            items,
                            ..
                        } => {
                            let values = match self.eval_static_iterable_raw(env, *source, span) {
                                Ok(values) => values,
                                Err(crate::eval::Signal::Dependent(_))
                                    if env.flags.checking_type_template =>
                                {
                                    continue;
                                }
                                Err(failure) => {
                                    self.diagnostics.push(failure.diagnostic(span));
                                    return false;
                                }
                            };
                            for value in values {
                                let mut local = env.clone();
                                self.map_static_bindings(&mut local, *pattern, &value);
                                if !self.collect_sum_members(
                                    &mut local,
                                    items,
                                    span,
                                    variants,
                                    saw_dynamic,
                                ) {
                                    return false;
                                }
                            }
                        }
                        syntax::TemplateExpansion::Select {
                            condition, yes, no, ..
                        } => {
                            let Some(test) = condition.as_single_expr() else {
                                self.error(
                                    Code::E0810,
                                    condition.span,
                                    "expected a static template condition",
                                );
                                return false;
                            };
                            let mut local = env.clone();
                            local.ctx.phase = Phase::MetaValue;
                            let selected = match self.evaluate_static(&local, test) {
                                Ok(Value::Bool(true)) => yes,
                                Ok(Value::Bool(false)) => no,
                                Ok(_) => {
                                    self.error(
                                        Code::E0301,
                                        condition.span,
                                        "expected a static boolean",
                                    );
                                    return false;
                                }
                                Err(crate::eval::Signal::Dependent(_))
                                    if env.flags.checking_type_template =>
                                {
                                    continue;
                                }
                                Err(failure) => {
                                    self.diagnostics.push(failure.diagnostic(condition.span));
                                    return false;
                                }
                            };
                            if !self.collect_sum_members(env, selected, span, variants, saw_dynamic)
                            {
                                return false;
                            }
                        }
                    }
                }
                syntax::SumLiteralItem::Generated { tag, payload } => {
                    *saw_dynamic = true;
                    let tag_span = self.ast(env.ctx.file).expr(*tag).span;
                    let mut local = env.clone();
                    let mut tag_env = local.clone();
                    tag_env.ctx.phase = Phase::MetaValue;
                    let tag_val = match self.evaluate_static(&tag_env, *tag) {
                        Ok(val) => val,
                        Err(crate::eval::Signal::Dependent(_)) => {
                            if env.flags.checking_type_template {
                                continue;
                            }
                            return false;
                        }
                        Err(failure) => {
                            if !env.flags.checking_type_template {
                                self.diagnostics.push(failure.diagnostic(tag_span));
                            }
                            continue;
                        }
                    };
                    let Value::Str(vname) = tag_val else {
                        self.error(
                            Code::E0341,
                            tag_span,
                            "generated sum variant name must evaluate to 'str'",
                        );
                        continue;
                    };
                    if lang_syntax::lexer::word_kind(&vname)
                        != Some(lang_syntax::lexer::Word::Pascal)
                    {
                        self.error(
                            Code::E0815,
                            tag_span,
                            format!("'{vname}' is not a valid PascalCase sum variant name"),
                        );
                        continue;
                    }
                    let members = payload
                        .as_ref()
                        .map(|tys| {
                            tys.iter()
                                .map(|(storage, ty)| {
                                    let m = self.member(&mut local, storage, *ty);
                                    if m.mode.variable {
                                        self.error(
                                            Code::E0356,
                                            self.ast(local.ctx.file).ty(*ty).span,
                                            "variant payload elements cannot be var",
                                        );
                                    }
                                    m
                                })
                                .collect::<Vec<_>>()
                        })
                        .unwrap_or_default();
                    match variants.entry(vname) {
                        std::collections::btree_map::Entry::Occupied(occ) => {
                            let dup = occ.key().clone();
                            self.error(
                                Code::E0210,
                                tag_span,
                                format!("duplicate sum variant '{dup}'"),
                            );
                        }
                        std::collections::btree_map::Entry::Vacant(vac) => {
                            vac.insert(members);
                        }
                    }
                }
            }
        }
        true
    }

    fn mapped_tuple(
        &mut self,
        env: &Env,
        storage: &syntax::Storage,
        pattern: syntax::PatternId,
        iterable: syntax::ExprId,
        elem: TypeId,
        source: TypeId,
    ) -> Ty {
        let span = self.ast(env.ctx.file).ty(source).span;
        let items = match self.eval_static_iterable_raw(env, iterable, span) {
            Ok(items) => items,
            Err(super::super::eval::Signal::Dependent(_)) => {
                return self
                    .pending_type(env, crate::model::ComputedTypeSource::MappedTuple(source))
                    .unwrap_or(Ty::Unknown);
            }
            Err(failure) => {
                if !env.flags.checking_type_template {
                    self.diagnostics.push(failure.diagnostic(span));
                }
                return Ty::Unknown;
            }
        };
        if !storage.is_plain() {
            self.error(
                Code::E0356,
                self.ast(env.ctx.file).ty(elem).span,
                "tuple elements cannot carry member storage modes",
            );
        }
        let mut members = Vec::with_capacity(items.len());
        for item in items {
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            members.push(self.member(&mut local, storage, elem));
        }
        match members.len() {
            0 => Ty::Unit,
            1 => {
                self.error(
                    Code::E0312,
                    span,
                    "single-element tuple type is not allowed; mapped tuple produced 1 element",
                );
                Ty::Unknown
            }
            _ => Ty::Tuple(members),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn mapped_record(
        &mut self,
        env: &Env,
        storage: &syntax::Storage,
        pattern: syntax::PatternId,
        iterable: syntax::ExprId,
        key_expr: syntax::ExprId,
        field: TypeId,
        span: Span,
    ) -> Ty {
        let items = match self.eval_static_iterable_raw(env, iterable, span) {
            Ok(items) => items,
            Err(crate::eval::Signal::Dependent(_)) => return Ty::Unknown,
            Err(failure) => {
                if !env.flags.checking_type_template {
                    self.diagnostics.push(failure.diagnostic(span));
                }
                return Ty::Unknown;
            }
        };
        let key_span = self.ast(env.ctx.file).expr(key_expr).span;
        let mut fields = BTreeMap::new();
        for item in items {
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            let mut key_env = local.clone();
            key_env.ctx.phase = Phase::MetaValue;
            let key_val = match self.evaluate_static(&key_env, key_expr) {
                Ok(val) => val,
                Err(crate::eval::Signal::Dependent(_)) => return Ty::Unknown,
                Err(failure) => {
                    if !env.flags.checking_type_template {
                        self.diagnostics.push(failure.diagnostic(key_span));
                    }
                    continue;
                }
            };
            let Value::Str(key) = key_val else {
                self.error(
                    Code::E0341,
                    key_span,
                    "mapped record key must evaluate to 'str'",
                );
                continue;
            };
            if word_kind(&key) != Some(Word::Value) {
                self.error(
                    Code::E0815,
                    key_span,
                    "mapped record key is not a valid field label",
                );
                continue;
            }
            let member = self.member(&mut local, storage, field);
            if fields.insert(key, member).is_some() {
                self.error(Code::E0210, key_span, "duplicate mapped record field");
            }
        }
        Ty::Record(fields, false)
    }

    pub(crate) fn member(&mut self, env: &mut Env, mode: &syntax::Storage, ty: TypeId) -> Member {
        let typed = self.type_expr(env, ty);
        let mode = self.member_mode(env, mode);
        if mode.variable || mode.mode != Mode::Plain {
            let span = self.ast(env.ctx.file).ty(ty).span;
            if self.is_must_consume_ty(env, &typed) {
                if mode.variable {
                    self.error(
                        Code::E0553,
                        span,
                        "must-consume member cannot be stored in a reassignable var slot",
                    );
                } else if mode.mode != Mode::Plain {
                    self.error(
                        Code::E0553,
                        span,
                        "must-consume member cannot carry a member access mode",
                    );
                }
            } else if matches!(mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                && self.is_no_borrow_ty(env, &typed)
            {
                self.error(
                    Code::E0553,
                    span,
                    "consume-only linear member cannot carry live access",
                );
            } else if matches!(mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                && self.is_non_writable_ty(env, &typed)
            {
                self.error(
                    Code::E0401,
                    span,
                    "non-writable members cannot carry live access",
                );
            } else if mode.mode == Mode::Via && self.is_non_writable_ty(env, &typed) {
                self.error(Code::E0550, span, "via is invalid on a non-writable member");
            }
        }
        Member { mode, ty: typed }
    }

    pub(crate) fn named_type(&mut self, env: &mut Env, path: &syntax::Path) -> Ty {
        let Some(last) = path.segments.last() else {
            return Ty::Unknown;
        };
        match last.name.value.as_str() {
            "bool" | "int" | "f32" | "f64" | "str" | "bytes" | "never" => {
                if !last.arguments.is_empty() {
                    self.error(
                        Code::E0340,
                        path.span,
                        "primitive type takes no type arguments",
                    );
                }
                return match last.name.value.as_str() {
                    "bool" => Ty::Bool,
                    "int" => Ty::Int,
                    "f32" => Ty::F32,
                    "f64" => Ty::F64,
                    "str" => Ty::Str,
                    "bytes" => Ty::Bytes,
                    _ => Ty::Never,
                };
            }
            _ => {}
        }
        let resolved = self.resolve(path.span);
        if let Some(id) = resolved {
            let std_ty = self.hir.std_type(id);
            let arg0 = |checker: &mut Self, env: &mut Env| {
                last.arguments
                    .first()
                    .map(|arg| checker.type_argument(env, arg))
                    .unwrap_or(Ty::Unknown)
            };
            if let Some(std_ty) = std_ty {
                match std_ty {
                    StdType::Set => {
                        if last.arguments.len() != 1 {
                            self.error(Code::E0340, path.span, "Set expects 1 type argument");
                            return Ty::Unknown;
                        }
                        let elem = arg0(self, env);
                        if !self.eligible_key(env, &elem) {
                            self.error(
                                Code::E0328,
                                path.span,
                                "set element type does not support stable equality",
                            );
                        }
                        return Ty::Set(Box::new(elem));
                    }
                    StdType::Option
                    | StdType::Result
                    | StdType::Ctl
                    | StdType::Access
                    | StdType::Slot
                    | StdType::Field
                    | StdType::AttrSpec
                    | StdType::MetaNonPortable
                    | StdType::MetaOwns
                    | StdType::MetaMustHandle
                    | StdType::MetaOpaque
                    | StdType::MetaConsumeOnly
                    | StdType::MetaStaticInit
                    | StdType::PlatformTargets
                    | StdType::PanicReport
                    | StdType::FfiHandle
                    | StdType::FfiOwnedHandle
                    | StdType::FfiError
                    | StdType::FfiFault
                    | StdType::FfiSymbol
                    | StdType::SysBuffer
                    | StdType::SysRegionToken
                    | StdType::SysLayout
                    | StdType::SysInterrupt
                    | StdType::SysAtomicCell
                    | StdType::SysStaticCriticalCell
                    | StdType::SysStaticIrqRing
                    | StdType::SyncMutexLock
                    | StdType::SyncChanTx
                    | StdType::SyncChanRx
                    | StdType::SyncSharedCell
                    | StdType::ConcScope
                    | StdType::ConcTask
                    | StdType::RingIoOp => {}
                    StdType::FfiAsync => {
                        self.error(
                            Code::E0306,
                            path.span,
                            format!("{} is an effect, not a data type", last.name.value),
                        );
                        return Ty::Unknown;
                    }
                    StdType::KeyOf
                    | StdType::SumTagOf
                    | StdType::Len
                    | StdType::Pre
                    | StdType::IsTag
                    | StdType::All => {
                        self.error(
                            Code::E0306,
                            path.span,
                            format!(
                                "{} is an erased static type function, not a data type",
                                last.name.value
                            ),
                        );
                        return Ty::Unknown;
                    }
                }
            }
        }
        let Some(id) = resolved else {
            if let Some(Resolution::Module(_)) = self.hir.resolve(path.span) {
                self.error(
                    Code::E0306,
                    path.span,
                    format!("{} names a module with no type binding", last.name.value),
                );
            }
            return Ty::Unknown;
        };
        let def = self.hir.definition(id);
        if def.kind == DefinitionKind::Generic {
            if self.hir.is_erased_index(id) {
                return Ty::Refined(
                    Box::new(Ty::Int),
                    vec![TypeRefinement::SingletonExpr(BoundExpr::Place(
                        Place::local(id),
                        0,
                    ))],
                );
            }
            return env
                .generics
                .values
                .get(&id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty.clone()),
                    _ => None,
                })
                .unwrap_or(Ty::Param(id));
        }
        if matches!(def.kind, DefinitionKind::Local | DefinitionKind::Constant) {
            if let Some(val) = self.static_constant_value(id).cloned() {
                if let Value::Type(inner) = val {
                    return *inner;
                }
                if matches!(
                    val,
                    Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Bytes(_)
                ) {
                    return Ty::Literal(val);
                }
            }
            if let Some(GenericValue::Data(Value::Type(inner))) = env.generics.values.get(&id) {
                return (**inner).clone();
            }
            if let Some(binding_ty) = self.bindings.get(&id).cloned() {
                let norm = self.normalize(&binding_ty);
                if let Ty::TypeValue(Some(inner)) = norm {
                    return *inner;
                }
                if matches!(norm, Ty::TypeValue(None)) {
                    return Ty::Unknown;
                }
            } else if def.kind == DefinitionKind::Constant
                && let Some(Value::Type(inner)) = self.eval_constant_def(env, id, path.span)
            {
                return *inner;
            } else if def.kind == DefinitionKind::Local {
                let def_ty = self.def_type(env, id, path.span, None, false);
                let norm = self.normalize(&def_ty);
                if let Ty::TypeValue(Some(inner)) = norm {
                    return *inner;
                }
                if matches!(norm, Ty::TypeValue(None)) {
                    return Ty::Unknown;
                }
            }
            let local_ty = self
                .bindings
                .get(&id)
                .map(|t| self.normalize(t).erased_base())
                .unwrap_or(Ty::Int);
            if matches!(local_ty, Ty::Int) {
                return Ty::Refined(
                    Box::new(Ty::Int),
                    vec![TypeRefinement::SingletonExpr(BoundExpr::Place(
                        Place::local(id),
                        0,
                    ))],
                );
            }
            if matches!(local_ty, Ty::Bool) {
                return Ty::Refined(
                    Box::new(Ty::Bool),
                    vec![TypeRefinement::SingletonExpr(BoundExpr::Place(
                        Place::local(id),
                        0,
                    ))],
                );
            }
            return local_ty;
        }
        let Some(stmt) = def.stmt else {
            return Ty::Unknown;
        };
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            self.error(
                Code::E0306,
                path.span,
                format!("{} does not denote a type", last.name.value),
            );
            return Ty::Unknown;
        };
        if matches!(
            decl.definition,
            TypeDefinition::Function(_, _, _) | TypeDefinition::BuiltinFunction(_, _)
        ) && self.is_value_type_fn(id)
        {
            let value_param_count = match &decl.definition {
                TypeDefinition::Function(ps, _, _) | TypeDefinition::BuiltinFunction(ps, _) => ps
                    .iter()
                    .filter(|p| super::is_value_generic_param(p))
                    .count(),
                _ => 0,
            };
            let supplied_args = last.arguments.len();
            if supplied_args >= value_param_count && value_param_count > 0 {
                let mut eval_env = env.clone();
                eval_env.ctx.phase = Phase::TypeEval;
                eval_env.flags.shadow = true;
                let ret_ty = self.check_inline_value_tf_call(&mut eval_env, id, path);
                let ret_norm = self.normalize(&ret_ty);
                if matches!(ret_norm, Ty::Bool) {
                    let pred = self.build_bool_singleton_pred(env, id, &last.arguments);
                    return Ty::Refined(
                        Box::new(Ty::Bool),
                        vec![TypeRefinement::BoolSingleton {
                            file: env.ctx.file,
                            pred,
                        }],
                    );
                }
                if matches!(ret_norm, Ty::Int) {
                    if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ProofLen)
                        && let [syntax::GenericArg::Value(arg_e)] = last.arguments.as_slice()
                        && let Some(place) = self.resolve_place(env, *arg_e)
                    {
                        return Ty::Refined(
                            Box::new(Ty::Int),
                            vec![TypeRefinement::SingletonExpr(BoundExpr::Len(place, 0))],
                        );
                    }
                    if self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::Pre)
                        && let [syntax::GenericArg::Value(arg_e)] = last.arguments.as_slice()
                        && let Some(place) = self.resolve_place(env, *arg_e)
                    {
                        return Ty::Refined(
                            Box::new(Ty::Int),
                            vec![TypeRefinement::SingletonExpr(BoundExpr::EntryVal(place, 0))],
                        );
                    }
                    if let Some(bound) = self.lower_value_tf_int_to_bound(env, id, &last.arguments)
                    {
                        return if let BoundExpr::Const(c) = bound {
                            Ty::Literal(Value::Int(c.into()))
                        } else {
                            Ty::Refined(
                                Box::new(Ty::Int),
                                vec![TypeRefinement::SingletonExpr(bound)],
                            )
                        };
                    }
                    return Ty::Int;
                }
                return ret_norm;
            }
            let full_name = path
                .segments
                .iter()
                .map(|s| s.name.value.as_str())
                .collect::<Vec<_>>()
                .join("::");
            self.error(
                Code::E0365,
                path.span,
                format!(
                    "static proof '{full_name}' cannot be used as a type; attach it with '|> {full_name}'"
                ),
            );
            return Ty::Unknown;
        }
        let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind else {
            return Ty::Unknown;
        };
        let params = decl.type_params();
        let (arguments, mut local) =
            self.type_arguments(env, id, params, &last.arguments, path.span);
        match &decl.definition {
            TypeDefinition::Data(body) if decl.kind == TypeKind::Alias => {
                if !self.guards.resolving.insert(id) {
                    self.error(Code::E0313, path.span, "cyclic transparent type alias");
                    return Ty::Unknown;
                }
                local.flags.allow_domain = true;
                let ty = self.type_expr(&mut local, *body);
                self.guards.resolving.remove(&id);
                if matches!(ty, Ty::Domain(_)) && !env.flags.allow_domain {
                    self.error(
                        Code::E0318,
                        path.span,
                        "closed type set is only valid as a generic domain bound or compile-time type value",
                    );
                    return Ty::Unknown;
                }
                ty
            }
            TypeDefinition::BuiltinFunction(
                _,
                syntax::TypeFnReturn::Nominal | syntax::TypeFnReturn::Sum,
            ) => self.adt(id, decl, arguments),
            TypeDefinition::Function(_, syntax::TypeFnReturn::Sum, _) => {
                if !local.generics.sym_values.is_empty() {
                    self.error(
                        Code::E0814,
                        path.span,
                        "sum type function arguments must be compile-time constants",
                    );
                    return Ty::Unknown;
                }
                self.adt(id, decl, arguments)
            }
            TypeDefinition::Function(params, syntax::TypeFnReturn::Nominal, body) => {
                let has_outer_ref = self.body_has_outer_refinement(def.name.span.file, *body);
                if !has_outer_ref && local.generics.sym_values.is_empty() {
                    return self.adt(id, decl, arguments);
                }
                if self.type_stack_exceeded() {
                    self.error(
                        Code::E0811,
                        path.span,
                        "type application exceeded the static step budget",
                    );
                    return Ty::Unknown;
                }
                let call_span = env.ctx.error_span.unwrap_or(path.span);
                let sym_preds = local.generics.sym_param_preds.clone();
                let use_symbolic = !local.generics.sym_values.is_empty()
                    || arguments.iter().any(
                        |v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()),
                    );
                self.guards.stack.push(id);
                local.ctx.phase = Phase::TypeEval;
                local.ctx.caller_scope = Some(env.effective_scope());
                local.ctx.error_span = Some(call_span);
                let evaluated_ty = if use_symbolic {
                    self.eval_type_fn_symbolic(&mut local, *body, path.span)
                } else {
                    match self.evaluate_static(&local, *body) {
                        Ok(Value::Type(ty)) => *ty,
                        other => {
                            let _ = self.finish_eval_unrecorded(call_span, other, true);
                            Ty::Unknown
                        }
                    }
                };
                self.guards.stack.pop();
                let (base_rep, mut preds) = match evaluated_ty {
                    Ty::Refined(inner, ps) => {
                        let lifted = ps
                            .into_iter()
                            .map(|r| match r {
                                TypeRefinement::Pred(pred) => TypeRefinement::Pred(
                                    pred.map_atoms(&mut |a| match a {
                                        crate::RefinementAtom::SelfVal(steps) => {
                                            let mut full = Vec::with_capacity(steps.len() + 1);
                                            full.push(crate::solver::PathStep::Inner);
                                            full.extend(steps.iter().copied());
                                            Some(crate::RefinementAtom::SelfVal(full))
                                        }
                                        crate::RefinementAtom::SelfLen(steps) => {
                                            let mut full = Vec::with_capacity(steps.len() + 1);
                                            full.push(crate::solver::PathStep::Inner);
                                            full.extend(steps.iter().copied());
                                            Some(crate::RefinementAtom::SelfLen(full))
                                        }
                                        other => Some(other.clone()),
                                    })
                                    .unwrap_or(pred),
                                ),
                                other => other,
                            })
                            .collect();
                        (*inner, lifted)
                    }
                    other => (other, Vec::new()),
                };
                if decl.is_linear && !preds.is_empty() {
                    self.diagnostics.push(
                        lang_source::diag::Diagnostic::error(
                            Code::E0120,
                            path.span,
                            "linear types cannot carry static invariants",
                        )
                        .with_help(
                            "remove static invariants from the `linear` type and enforce preconditions on its constructor functions instead",
                        ),
                    );
                }
                if !sym_preds.is_empty() {
                    preds.push(TypeRefinement::Pred(lang_solver::ProofPred::and(sym_preds)));
                }
                let adt_args: Vec<GenericValue> = params
                    .iter()
                    .zip(arguments)
                    .map(|(p, arg)| {
                        if crate::forms::is_value_generic_param(p) {
                            GenericValue::Data(Value::Unit)
                        } else {
                            arg
                        }
                    })
                    .collect();
                let adt_ty = self.adt(id, decl, adt_args.clone());
                if base_rep != Ty::Unknown {
                    if matches!(base_rep.erased_base(), Ty::Record(..)) {
                        self.adts.record_adts.insert(id);
                    }
                    let norm_args = self.finalize_generic_values(&adt_args);
                    let mut entries = self
                        .adts
                        .instantiated_nominal_layouts
                        .get(&id)
                        .cloned()
                        .unwrap_or_default();
                    if let Some((_, existing)) = entries.iter_mut().find(|(a, _)| *a == norm_args) {
                        *existing = base_rep;
                    } else {
                        entries.push((norm_args, base_rep));
                    }
                    self.adts.instantiated_nominal_layouts.insert(id, entries);
                }
                if preds.is_empty() {
                    adt_ty
                } else {
                    Ty::Refined(Box::new(adt_ty), preds)
                }
            }
            TypeDefinition::Function(_, syntax::TypeFnReturn::Type(_), body) => {
                if !local.generics.sym_values.is_empty() {
                    if self.type_stack_exceeded() {
                        self.error(
                            Code::E0811,
                            path.span,
                            "type application exceeded the static step budget",
                        );
                        return Ty::Unknown;
                    }
                    self.guards.stack.push(id);
                    local.ctx.phase = Phase::TypeEval;
                    local.ctx.caller_scope = Some(env.effective_scope());
                    local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(path.span));
                    let sym_preds = local.generics.sym_param_preds.clone();
                    let mut ty = self.eval_type_fn_symbolic(&mut local, *body, path.span);
                    self.guards.stack.pop();
                    if matches!(ty, Ty::Domain(_)) && !env.flags.allow_domain {
                        self.error(
                            Code::E0318,
                            path.span,
                            "closed type set is only valid as a generic domain bound or compile-time type value",
                        );
                        return Ty::Unknown;
                    }
                    if !sym_preds.is_empty() && ty != Ty::Unknown {
                        ty = Ty::with_refinement(
                            ty,
                            TypeRefinement::Pred(lang_solver::ProofPred::and(sym_preds)),
                        );
                    }
                    return ty;
                }
                if arguments.iter().any(|v| {
                    matches!(
                        v,
                        GenericValue::Type(ty)
                            if matches!(ty.erased_base(), Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
                    )
                }) {
                    if let [GenericValue::Type(arg_ty)] = arguments.as_slice()
                        && let Ty::Param(pid) = arg_ty.erased_base()
                        && let [only_param] = params
                        && let Some(param_def_id) = self.resolve(only_param.name.span)
                        && let Some(dom) = env.generics.domains.get(&pid).cloned()
                        && !dom.is_empty()
                        && !self.type_stack_exceeded()
                        && !local.flags.shadow
                    {
                        let call_span = env.ctx.error_span.unwrap_or(path.span);
                        self.guards.stack.push(id);
                        let mut all_identity = true;
                        for member in &dom {
                            let mut probe = local.clone();
                            probe.ctx.phase = Phase::TypeEval;
                            probe.ctx.caller_scope = Some(env.effective_scope());
                            probe.ctx.error_span = Some(call_span);
                            probe.flags.shadow = true;
                            probe
                                .generics_mut()
                                .values
                                .insert(param_def_id, GenericValue::Type(member.clone()));
                            match self.evaluate_static(&probe, *body) {
                                Ok(Value::Type(out_ty))
                                    if self.normalize(&out_ty) == self.normalize(member) => {}
                                _ => {
                                    all_identity = false;
                                    break;
                                }
                            }
                        }
                        self.guards.stack.pop();
                        if all_identity {
                            return Ty::Param(pid);
                        }
                    }
                    return Ty::Unknown;
                }
                if self.type_stack_exceeded() {
                    self.error(
                        Code::E0811,
                        path.span,
                        "type application exceeded the static step budget",
                    );
                    return Ty::Unknown;
                }
                let call_span = env.ctx.error_span.unwrap_or(path.span);
                let has_unresolved = arguments.iter().any(
                    |v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()),
                );
                self.guards.stack.push(id);
                local.ctx.phase = Phase::TypeEval;
                local.ctx.caller_scope = Some(env.effective_scope());
                local.ctx.error_span = Some(call_span);
                let prev_sealed = std::mem::replace(&mut self.sealed_type_match_hit, false);
                let raw_eval = if local.flags.shadow {
                    None
                } else {
                    Some(self.evaluate_static(&local, *body))
                };
                let hit_sealed = std::mem::replace(&mut self.sealed_type_match_hit, prev_sealed);
                let value = match raw_eval {
                    None => None,
                    Some(Err(crate::eval::Signal::Dependent(_))) if has_unresolved => None,
                    Some(Err(crate::eval::Signal::CompileError { .. })) if hit_sealed => {
                        self.error(Code::E0308, call_span, "type representation is sealed");
                        None
                    }
                    Some(other) => self.finish_eval_unrecorded(call_span, other, true),
                };
                self.guards.stack.pop();
                match value {
                    Some(Value::Type(ty)) => {
                        if matches!(*ty, Ty::Domain(_)) && !env.flags.allow_domain {
                            self.error(
                                Code::E0318,
                                path.span,
                                "closed type set is only valid as a generic domain bound or compile-time type value",
                            );
                            Ty::Unknown
                        } else {
                            *ty
                        }
                    }
                    Some(_) => {
                        self.error(
                            Code::E0306,
                            path.span,
                            "type function must produce a type value",
                        );
                        Ty::Unknown
                    }
                    None => Ty::Unknown,
                }
            }
            _ => self.adt(id, decl, arguments),
        }
    }

    pub(crate) fn adt(
        &self,
        id: DefinitionId,
        decl: &TypeDecl,
        arguments: Vec<GenericValue>,
    ) -> Ty {
        let def = self.hir.definition(id);
        let kind = match &decl.definition {
            TypeDefinition::Sum(_)
            | TypeDefinition::Function(_, syntax::TypeFnReturn::Sum, _)
            | TypeDefinition::BuiltinFunction(_, syntax::TypeFnReturn::Sum) => AdtKind::Sum,
            _ => AdtKind::Nominal,
        };
        Ty::Adt(Arc::new(Adt {
            definition: id,
            kind,
            rep_vis: decl.rep_vis,
            is_linear: decl.is_linear,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        }))
    }

    pub(crate) fn std_adt(&self, kind: StdType, arguments: Vec<GenericValue>) -> Ty {
        let Some(definition) = self.hir.std_type_id(kind) else {
            return Ty::Unknown;
        };
        let def = self.hir.definition(definition);
        if let Some(stmt) = def.stmt
            && let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind
        {
            return self.adt(definition, decl, arguments);
        }
        Ty::Adt(Arc::new(Adt {
            definition,
            kind: AdtKind::Sum,
            rep_vis: lang_syntax::syntax::RepVisibility::Transparent,
            is_linear: false,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        }))
    }

    pub(crate) fn make_option(&self, inner: Ty) -> Ty {
        self.std_adt(StdType::Option, vec![GenericValue::Type(inner)])
    }

    pub(crate) fn make_result(&self, ok: Ty, err: Ty) -> Ty {
        self.std_adt(
            StdType::Result,
            vec![GenericValue::Type(ok), GenericValue::Type(err)],
        )
    }

    fn body_has_outer_refinement(
        &self,
        file: lang_source::span::FileId,
        expr_id: syntax::ExprId,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr_id).value {
            syntax::Expr::Quote(syntax::QuoteTarget::Type(ty_id)) => {
                matches!(ast.ty(*ty_id).value, Type::Refined(..))
            }
            syntax::Expr::Block { statements, .. } => {
                statements.last().is_some_and(|&sid| {
                    matches!(
                        &ast.stmt(sid).value.kind,
                        StmtKind::Expr(e) if self.body_has_outer_refinement(file, *e)
                    )
                })
            }
            syntax::Expr::If { yes, no, .. } => {
                self.body_has_outer_refinement(file, *yes)
                    || no.is_some_and(|e| self.body_has_outer_refinement(file, e))
            }
            syntax::Expr::Match { arms, .. } => arms.iter().any(|arm| {
                matches!(
                    arm,
                    syntax::MatchArm::Case { body, .. } if self.body_has_outer_refinement(file, *body)
                )
            }),
            syntax::Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| {
                let b = match arm {
                    syntax::GuardArm::Wildcard(e) | syntax::GuardArm::Cond { body: e, .. } => *e,
                };
                self.body_has_outer_refinement(file, b)
            }),
            _ => false,
        }
    }

    pub(crate) fn resolve_dynamic_sum_variant(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        expected: Option<&Ty>,
    ) -> Ty {
        let Some((last, prefix_segs)) = path.segments.split_last() else {
            return Ty::Unknown;
        };
        let Some(prefix_last) = prefix_segs.last() else {
            return Ty::Unknown;
        };
        if lang_syntax::lexer::word_kind(&last.name.value) != Some(lang_syntax::lexer::Word::Pascal)
        {
            return Ty::Unknown;
        }
        let prefix_span = prefix_last.name.span;
        let prefix_path = syntax::Path {
            segments: prefix_segs.to_vec(),
            span: prefix_span,
        };
        // Resolve the prefix sum ADT (using expected type when arguments are omitted).
        let prefix_ty = if let Some(exp) = expected
            && prefix_last.arguments.is_empty()
            && let norm_exp = self.normalize(exp)
            && let Some(adt) = match &norm_exp {
                Ty::Adt(a) => Some(a),
                Ty::Refined(b, _) => match b.as_ref() {
                    Ty::Adt(a) => Some(a),
                    _ => None,
                },
                _ => None,
            }
            && self
                .resolve(prefix_span)
                .is_some_and(|id| id == adt.definition)
        {
            norm_exp
        } else {
            self.named_type(env, &prefix_path)
        };
        let norm_prefix = self.normalize(&prefix_ty);
        let base_prefix = match &norm_prefix {
            Ty::Refined(inner, _) => inner.as_ref(),
            other => other,
        };
        let Ty::Adt(adt) = base_prefix else {
            if !matches!(base_prefix, Ty::Unknown | Ty::Infer(_)) {
                self.error(
                    Code::E0209,
                    last.name.span,
                    "qualified name requires a module, sum, or effect",
                );
            }
            return Ty::Unknown;
        };
        if adt.kind != AdtKind::Sum {
            self.error(
                Code::E0209,
                last.name.span,
                "qualified name requires a module, sum, or effect",
            );
            return Ty::Unknown;
        }
        if !adt.is_payload_accessible_in(self.hir, env.ctx.scope) {
            self.error(Code::E0308, path.span, "sum constructors are sealed");
            return Ty::Unknown;
        }
        let variants = self.sum_variants(adt);
        let Some(payload_tys) = variants.get(&last.name.value).cloned() else {
            self.error(
                Code::E0336,
                last.name.span,
                format!(
                    "unknown variant '{}' on {}",
                    last.name.value,
                    Ty::Adt(Arc::clone(adt)).display(self.hir)
                ),
            );
            return Ty::Unknown;
        };
        let is_unit = payload_tys.is_empty();
        self.adts
            .resolved_sum_variants
            .insert(path.span, (last.name.value.clone(), is_unit));
        let adt_ty = Ty::Adt(Arc::clone(adt));
        if is_unit {
            return adt_ty;
        }
        let modes_map = self.sum_variant_modes_for(adt);
        let vmodes = modes_map.get(&last.name.value);
        let result_mode = if self.is_non_writable_ty(env, &adt_ty) {
            Mode::Plain
        } else {
            Mode::New
        };
        let params = payload_tys
            .into_iter()
            .enumerate()
            .map(|(idx, ty)| {
                let m = vmodes
                    .and_then(|ms| ms.get(idx))
                    .copied()
                    .unwrap_or(crate::MemberMode::PLAIN);
                let param_mode = match m.mode {
                    Mode::Shared => Mode::Shared,
                    Mode::Ref => Mode::Ref,
                    Mode::Mut | Mode::New => Mode::New,
                    Mode::Via => Mode::Via,
                    Mode::Plain => {
                        if self.is_non_writable_ty(env, &ty) {
                            Mode::Plain
                        } else {
                            Mode::Via
                        }
                    }
                };
                Parameter {
                    label: None,
                    ty,
                    mode: param_mode,
                    optional: false,
                    is_meta: false,
                }
            })
            .collect();
        self.variant_callable(params, adt_ty, result_mode)
    }

    // Constructors can be passed as functions. Carry the payload checks
    // in the callable so taking a reference cannot widen its input domain.
    fn variant_callable(
        &mut self,
        parameters: Vec<Parameter>,
        result: Ty,
        result_mode: Mode,
    ) -> Ty {
        let mut preconditions = Vec::new();
        let locals = std::collections::HashMap::new();
        for (param_idx, param) in parameters.iter().enumerate() {
            if Self::ty_contains_refinement(&param.ty) {
                let subject = crate::solver::ProofPlace {
                    param_idx,
                    path: Vec::new(),
                    is_entry: false,
                };
                self.export_ty_refinements(&param.ty, &subject, &locals, false, &mut preconditions);
            }
        }
        Ty::Callable(Arc::new(Callable {
            parameters,
            result,
            result_mode,
            preconditions,
            ..unknown_callable()
        }))
    }

    pub(crate) fn variant(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        path: Option<&syntax::Path>,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let def = self.hir.definition(id);
        let DefinitionKind::Variant(parent) = def.kind else {
            return Ty::Unknown;
        };
        let owner = self.hir.definition(parent);
        let Some(stmt) = owner.stmt else {
            return Ty::Unknown;
        };
        let StmtKind::Type(decl) = &self.ast(owner.name.span.file).stmt(stmt).value.kind else {
            return Ty::Unknown;
        };
        let TypeDefinition::Sum(variants) = &decl.definition else {
            return Ty::Unknown;
        };
        let explicit_parent_adt = if let Some(p) = path
            && p.segments.len() >= 2
            && let Some(parent_seg) = p.segments.get(p.segments.len() - 2)
            && !parent_seg.arguments.is_empty()
        {
            let (args, _) =
                self.type_arguments(env, parent, &decl.generics, &parent_seg.arguments, p.span);
            Some(self.adt(parent, decl, args))
        } else {
            None
        };
        let is_gadt = self.adts.gadt_sums.contains(&parent)
            || variants.iter().any(|v| {
                matches!(
                    v,
                    Variant::Constructor {
                        result: Some(_),
                        ..
                    }
                )
            });
        if is_gadt {
            let fresh_args: Vec<GenericValue> = decl
                .generics
                .iter()
                .map(|_| GenericValue::Type(self.fresh()))
                .collect();
            let fresh_adt = self.adt(parent, decl, fresh_args);
            let Ty::Adt(fresh_adt_arc) = &fresh_adt else {
                return Ty::Unknown;
            };
            if fresh_adt_arc.kind == AdtKind::Sum
                && !fresh_adt_arc.is_payload_accessible_in(self.hir, env.ctx.scope)
            {
                self.error(Code::E0308, span, "sum constructors are sealed");
                return Ty::Unknown;
            }
            let mut local = self.instantiate_adt(fresh_adt_arc);
            for variant in variants {
                if let Variant::Constructor {
                    name,
                    payload,
                    result,
                    ..
                } = variant
                    && name.value == def.name.value
                {
                    let result_ty = if let Some(res_ty_id) = result {
                        self.type_expr(&mut local, *res_ty_id)
                    } else {
                        fresh_adt.clone()
                    };
                    if let Some(exp_parent) = explicit_parent_adt {
                        self.require(env, span, &result_ty, &exp_parent);
                    } else if let Some(exp) = expected {
                        let norm_exp = self.normalize(exp);
                        let base_exp = match &norm_exp {
                            Ty::Refined(inner, _) => inner.as_ref(),
                            other => other,
                        };
                        let norm_res = self.normalize(&result_ty);
                        if let (Ty::Adt(res_adt), Ty::Adt(exp_adt)) = (&norm_res, base_exp)
                            && res_adt.definition == exp_adt.definition
                            && res_adt.arguments.len() == exp_adt.arguments.len()
                        {
                            for (ra, ea) in res_adt.arguments.iter().zip(&exp_adt.arguments) {
                                if let (GenericValue::Type(rt), GenericValue::Type(et)) = (ra, ea)
                                    && let Ty::Infer(v) = self.normalize(rt)
                                {
                                    let _ = self.bind_variable(v, et);
                                }
                            }
                        }
                    }
                    let result_ty = self.normalize(&result_ty);
                    let result_mode = if self.is_non_writable_ty(env, &result_ty) {
                        Mode::Plain
                    } else {
                        Mode::New
                    };
                    return if let Some(payload) = payload {
                        let params = payload
                            .iter()
                            .map(|(storage, ty)| {
                                let member = self.member(&mut local, storage, *ty);
                                let param_mode = match member.mode.mode {
                                    Mode::Shared => Mode::Shared,
                                    Mode::Ref => Mode::Ref,
                                    Mode::Mut | Mode::New => Mode::New,
                                    Mode::Via => Mode::Via,
                                    Mode::Plain => {
                                        if self.is_non_writable_ty(&local, &member.ty) {
                                            Mode::Plain
                                        } else {
                                            Mode::Via
                                        }
                                    }
                                };
                                Parameter {
                                    label: None,
                                    ty: member.ty,
                                    mode: param_mode,
                                    optional: false,
                                    is_meta: false,
                                }
                            })
                            .collect();
                        self.variant_callable(params, result_ty, result_mode)
                    } else {
                        result_ty
                    };
                }
            }
            return Ty::Unknown;
        }
        let expected_adt = expected.and_then(|e| {
            let mut cur = self.normalize(e);
            while let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
            }
            match cur {
                Ty::Adt(known) if known.definition == parent => Some(Ty::Adt(known)),
                _ => None,
            }
        });
        let adt = if let Some(exp_parent) = explicit_parent_adt {
            exp_parent
        } else if let Some(known) = expected_adt {
            known
        } else {
            let args = decl
                .generics
                .iter()
                .map(|_| GenericValue::Type(self.fresh()))
                .collect();
            self.adt(parent, decl, args)
        };
        let Ty::Adt(value) = &adt else {
            return Ty::Unknown;
        };
        if value.kind == AdtKind::Sum && !value.is_payload_accessible_in(self.hir, env.ctx.scope) {
            self.error(Code::E0308, span, "sum constructors are sealed");
            return Ty::Unknown;
        }
        let mut local = self.instantiate_adt(value);
        for variant in variants {
            if let Variant::Constructor { name, payload, .. } = variant
                && name.value == def.name.value
            {
                let result_mode = if self.is_non_writable_ty(env, &adt) {
                    Mode::Plain
                } else {
                    Mode::New
                };
                return if let Some(payload) = payload {
                    let params = payload
                        .iter()
                        .map(|(storage, ty)| {
                            let member = self.member(&mut local, storage, *ty);
                            let param_mode = match member.mode.mode {
                                Mode::Shared => Mode::Shared,
                                Mode::Ref => Mode::Ref,
                                Mode::Mut | Mode::New => Mode::New,
                                Mode::Via => Mode::Via,
                                Mode::Plain => {
                                    if self.is_non_writable_ty(&local, &member.ty) {
                                        Mode::Plain
                                    } else {
                                        Mode::Via
                                    }
                                }
                            };
                            Parameter {
                                label: None,
                                ty: member.ty,
                                mode: param_mode,
                                optional: false,
                                is_meta: false,
                            }
                        })
                        .collect();
                    self.variant_callable(params, adt, result_mode)
                } else {
                    adt
                };
            }
        }
        Ty::Unknown
    }

    fn try_homogeneous_value_union(members: &[Ty]) -> Option<(Ty, Vec<ValueUnionMember>)> {
        if members.is_empty() {
            return None;
        }
        let mut base: Option<Ty> = None;
        let mut out = Vec::new();
        for ty in members {
            match ty {
                Ty::Literal(val) => {
                    let b = Ty::literal_base(val);
                    if !matches!(b, Ty::Bool | Ty::Int | Ty::Str | Ty::Bytes) {
                        return None;
                    }
                    if let Some(prev) = &base {
                        if *prev != b {
                            return None;
                        }
                    } else {
                        base = Some(b);
                    }
                    out.push(ValueUnionMember::Literal(val.clone()));
                }
                Ty::Refined(inner, refs)
                    if **inner == Ty::Int
                        && refs.len() == 1
                        && let Some(TypeRefinement::IntRange { lo, hi, inclusive }) =
                            refs.first() =>
                {
                    if let Some(prev) = &base {
                        if *prev != Ty::Int {
                            return None;
                        }
                    } else {
                        base = Some(Ty::Int);
                    }
                    out.push(ValueUnionMember::IntRange {
                        lo: lo.clone(),
                        hi: hi.clone(),
                        inclusive: *inclusive,
                    });
                }
                Ty::Refined(inner, refs)
                    if refs.len() == 1
                        && let Some(TypeRefinement::ValueUnion(sub)) = refs.first() =>
                {
                    if let Some(prev) = &base {
                        if *prev != **inner {
                            return None;
                        }
                    } else {
                        base = Some((**inner).clone());
                    }
                    out.extend(sub.iter().cloned());
                }
                _ => return None,
            }
        }
        base.map(|b| (b, out))
    }

    pub(crate) fn resolve_bound_expr(&mut self, env: &Env, expr: syntax::ExprId) -> BoundExpr {
        let mut check_env = env.clone();
        check_env.ctx.phase = Phase::TypeEval;
        check_env.flags.shadow = true;
        let _ = self.expect(&mut check_env, expr, &Ty::Int);
        let node = self.ast(env.ctx.file).expr(expr);
        if !matches!(node.value, syntax::Expr::Literal(_)) {
            let mut eval_env = env.clone();
            eval_env.ctx.phase = Phase::TypeEval;
            eval_env.flags.shadow = false;
            eval_env.flags.require_concrete_types = true;
            if let Ok(Value::Int(n)) = self.evaluate_static(&eval_env, expr) {
                // A source span is shared by all instantiations of an alias.
                // Never publish a specialization's bound as a file constant.
                if !self
                    .hir
                    .references_within(node.span)
                    .any(|(_, id)| env.generics.values.contains_key(&id))
                {
                    self.staging
                        .static_values
                        .insert(node.span, Value::Int(n.clone()));
                }
                if let Some(n) = num_traits::ToPrimitive::to_i128(&n) {
                    return BoundExpr::Const(n);
                }
            }
        }
        self.lower_bound_expr(env, expr)
    }

    pub(crate) fn lower_bound_expr(&self, env: &Env, expr: syntax::ExprId) -> BoundExpr {
        use num_traits::ToPrimitive;
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        if let Some(Value::Int(n)) = self.staging.static_values.get(&node.span)
            && let Some(c) = n.to_i128()
            && !self.hir.references_within(node.span).any(|(_, id)| {
                env.generics.values.contains_key(&id) || env.generics.sym_values.contains_key(&id)
            })
        {
            return BoundExpr::Const(c);
        }
        match &node.value {
            syntax::Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty()
                && let [only] = statements.as_slice()
                && let StmtKind::Expr(tail) = ast.stmt(*only).value.kind =>
            {
                return self.lower_bound_expr(env, tail);
            }
            syntax::Expr::Literal(lit) => {
                if let Ok(Value::Int(n)) = super::super::literal(lit)
                    && let Some(c) = n.to_i128()
                {
                    return BoundExpr::Const(c);
                }
            }
            syntax::Expr::Unary { op, value } if op.value == "-" => {
                if let BoundExpr::Const(c) = self.lower_bound_expr(env, *value)
                    && let Some(neg) = c.checked_neg()
                {
                    return BoundExpr::Const(neg);
                }
            }
            syntax::Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(env.ctx.file, expr)
                    && let Some(place) = self.resolve_place(env, inner_arg)
                {
                    return BoundExpr::EntryLen(place, 0);
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(env.ctx.file, expr) {
                    if intr == lang_hir::Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                        && let Some(place) = self.resolve_place(env, *arg)
                    {
                        return BoundExpr::Len(place, 0);
                    }
                    if intr == lang_hir::Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(place) = self.resolve_place(env, *arg)
                    {
                        return BoundExpr::EntryVal(place, 0);
                    }
                }
                if let Some(id) = self.resolve(path.span) {
                    if let Some(crate::env::SymVal::Bound(b)) = env.generics.sym_values.get(&id) {
                        return b.clone();
                    }
                    if let Some(crate::GenericValue::Data(Value::Int(n))) =
                        env.generics.values.get(&id)
                        && let Some(c) = n.to_i128()
                    {
                        return BoundExpr::Const(c);
                    }
                    if let Some(Value::Int(n)) = self.static_constant_value(id)
                        && let Some(c) = n.to_i128()
                    {
                        return BoundExpr::Const(c);
                    }
                    if matches!(
                        self.hir.definition(id).kind,
                        DefinitionKind::Local | DefinitionKind::Generic
                    ) {
                        return BoundExpr::Place(Place::local(id), 0);
                    }
                }
            }
            syntax::Expr::Member { safe: false, .. } | syntax::Expr::Raw { safe: false, .. } => {
                if let Some(place) = self.resolve_place(env, expr) {
                    return BoundExpr::Place(place, 0);
                }
            }
            syntax::Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_bound_expr(env, *left);
                let r = self.lower_bound_expr(env, *right);
                match (op.value.as_str(), l, r) {
                    ("+", BoundExpr::Const(a), BoundExpr::Const(b)) => {
                        if let Some(s) = a.checked_add(b) {
                            return BoundExpr::Const(s);
                        }
                    }
                    ("-", BoundExpr::Const(a), BoundExpr::Const(b)) => {
                        if let Some(s) = a.checked_sub(b) {
                            return BoundExpr::Const(s);
                        }
                    }
                    ("+", BoundExpr::Place(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::Place(p, o)) => {
                        if let Some(s) = o.checked_add(c) {
                            return BoundExpr::Place(p, s);
                        }
                    }
                    ("-", BoundExpr::Place(p, o), BoundExpr::Const(c)) => {
                        if let Some(s) = o.checked_sub(c) {
                            return BoundExpr::Place(p, s);
                        }
                    }
                    ("+", BoundExpr::Len(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::Len(p, o)) => {
                        if let Some(s) = o.checked_add(c) {
                            return BoundExpr::Len(p, s);
                        }
                    }
                    ("-", BoundExpr::Len(p, o), BoundExpr::Const(c)) => {
                        if let Some(s) = o.checked_sub(c) {
                            return BoundExpr::Len(p, s);
                        }
                    }
                    ("+", BoundExpr::EntryVal(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::EntryVal(p, o)) => {
                        if let Some(s) = o.checked_add(c) {
                            return BoundExpr::EntryVal(p, s);
                        }
                    }
                    ("-", BoundExpr::EntryVal(p, o), BoundExpr::Const(c)) => {
                        if let Some(s) = o.checked_sub(c) {
                            return BoundExpr::EntryVal(p, s);
                        }
                    }
                    ("+", BoundExpr::EntryLen(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::EntryLen(p, o)) => {
                        if let Some(s) = o.checked_add(c) {
                            return BoundExpr::EntryLen(p, s);
                        }
                    }
                    ("-", BoundExpr::EntryLen(p, o), BoundExpr::Const(c)) => {
                        if let Some(s) = o.checked_sub(c) {
                            return BoundExpr::EntryLen(p, s);
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        BoundExpr::Expr(env.ctx.file, expr)
    }

    pub(crate) fn range_endpoints_float_ty(
        &mut self,
        env: &Env,
        start: Option<syntax::ExprId>,
        end: Option<syntax::ExprId>,
    ) -> Option<Ty> {
        let mut check_env = env.clone();
        check_env.ctx.phase = Phase::TypeEval;
        check_env.flags.shadow = true;
        for expr in [start, end].into_iter().flatten() {
            let ty = self.expr(&mut check_env, expr, None);
            let base = self.normalize(&ty).erased_base();
            if self.is_float_scalar_in(&check_env.generics, &base) {
                return Some(base);
            }
        }
        None
    }

    pub(crate) fn range_endpoints_are_f64(
        &mut self,
        env: &Env,
        start: Option<syntax::ExprId>,
        end: Option<syntax::ExprId>,
    ) -> bool {
        self.range_endpoints_float_ty(env, start, end).is_some()
    }

    pub(crate) fn resolve_float_bound_expr(
        &mut self,
        env: &Env,
        expr: syntax::ExprId,
    ) -> crate::FloatBound {
        let mut check_env = env.clone();
        check_env.ctx.phase = Phase::TypeEval;
        check_env.flags.shadow = true;
        let _ = self.expect(&mut check_env, expr, &Ty::F64);
        let bound = self.lower_float_bound_expr(env, expr);
        if let crate::FloatBound::Const(bits) = bound
            && f64::from_bits(bits).is_nan()
        {
            self.error(
                Code::E0323,
                self.ast(env.ctx.file).expr(expr).span,
                "floating-point range bound cannot be NaN",
            );
        }
        bound
    }

    pub(crate) fn lower_float_bound_expr(
        &self,
        env: &Env,
        expr: syntax::ExprId,
    ) -> crate::FloatBound {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(expr);
        if let Some(Value::F64(bits)) = self.staging.static_values.get(&node.span) {
            return crate::FloatBound::Const(*bits);
        }
        match &node.value {
            syntax::Expr::Literal(lit) => {
                if let Ok(Value::F64(bits)) = super::super::literal(lit) {
                    return crate::FloatBound::Const(bits);
                }
            }
            syntax::Expr::Unary { op, value } if op.value == "-" => {
                if let crate::FloatBound::Const(bits) = self.lower_float_bound_expr(env, *value) {
                    return crate::FloatBound::Const((-f64::from_bits(bits)).to_bits());
                }
            }
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span) {
                    if let Some(Value::F64(bits)) = self.static_constant_value(id) {
                        return crate::FloatBound::Const(*bits);
                    }
                    if matches!(
                        self.hir.definition(id).kind,
                        DefinitionKind::Local | DefinitionKind::Generic
                    ) {
                        return crate::FloatBound::Place(Place::local(id));
                    }
                }
            }
            syntax::Expr::Member { safe: false, .. } | syntax::Expr::Raw { safe: false, .. } => {
                if let Some(place) = self.resolve_place(env, expr) {
                    return crate::FloatBound::Place(place);
                }
            }
            _ => {}
        }
        crate::FloatBound::Expr(env.ctx.file, expr)
    }

    pub(crate) fn lower_value_tf_int_to_bound(
        &self,
        env: &Env,
        tf_id: DefinitionId,
        args: &[syntax::GenericArg],
    ) -> Option<BoundExpr> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return None;
        };
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
            return None;
        };
        let mut bindings: std::collections::HashMap<DefinitionId, BoundExpr> =
            std::collections::HashMap::new();
        let mut arg_iter = args.iter();
        for param in params {
            if param.bound.is_empty() {
                continue;
            }
            let arg = arg_iter.next()?;
            let syntax::GenericArg::Value(arg_e) = arg else {
                return None;
            };
            let pid = self.resolve(param.name.span)?;
            let lowered = self.lower_bound_expr(env, *arg_e);
            bindings.insert(pid, lowered);
        }
        self.lower_tf_int_expr(def_file, *body, &bindings, 0)
    }

    fn lower_tf_int_expr(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        bindings: &std::collections::HashMap<DefinitionId, BoundExpr>,
        depth: u8,
    ) -> Option<BoundExpr> {
        use num_traits::ToPrimitive;
        if depth > 8 {
            return None;
        }
        let node = self.ast(file).expr(expr);
        match &node.value {
            syntax::Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() => {
                let [only] = statements.as_slice() else {
                    return None;
                };
                let syntax::StmtKind::Expr(inner) = self.ast(file).stmt(*only).value.kind else {
                    return None;
                };
                self.lower_tf_int_expr(file, inner, bindings, depth + 1)
            }
            syntax::Expr::Literal(lit) => {
                let Ok(Value::Int(n)) = super::super::literal(lit) else {
                    return None;
                };
                n.to_i128().map(BoundExpr::Const)
            }
            syntax::Expr::Unary { op, value } if op.value == "-" => {
                let BoundExpr::Const(c) =
                    self.lower_tf_int_expr(file, *value, bindings, depth + 1)?
                else {
                    return None;
                };
                c.checked_neg().map(BoundExpr::Const)
            }
            syntax::Expr::Path(path) => {
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr)
                    && let [arg] = val_args.as_slice()
                {
                    let inner = self.lower_tf_int_expr(file, *arg, bindings, depth + 1)?;
                    if intr == lang_hir::Intrinsic::ProofLen
                        && let BoundExpr::Place(p, 0) = inner
                    {
                        return Some(BoundExpr::Len(p, 0));
                    }
                    if intr == lang_hir::Intrinsic::Pre
                        && let BoundExpr::Place(p, 0) = inner
                    {
                        return Some(BoundExpr::EntryVal(p, 0));
                    }
                }
                let id = self.resolve(path.span)?;
                if let Some(bound) = bindings.get(&id) {
                    return Some(bound.clone());
                }
                if let Some(Value::Int(n)) = self.static_constant_value(id) {
                    return n.to_i128().map(BoundExpr::Const);
                }
                None
            }
            syntax::Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_tf_int_expr(file, *left, bindings, depth + 1)?;
                let r = self.lower_tf_int_expr(file, *right, bindings, depth + 1)?;
                match (op.value.as_str(), l, r) {
                    ("+", BoundExpr::Const(a), BoundExpr::Const(b)) => {
                        a.checked_add(b).map(BoundExpr::Const)
                    }
                    ("-", BoundExpr::Const(a), BoundExpr::Const(b)) => {
                        a.checked_sub(b).map(BoundExpr::Const)
                    }
                    ("+", BoundExpr::Place(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::Place(p, o)) => {
                        o.checked_add(c).map(|s| BoundExpr::Place(p, s))
                    }
                    ("-", BoundExpr::Place(p, o), BoundExpr::Const(c)) => {
                        o.checked_sub(c).map(|s| BoundExpr::Place(p, s))
                    }
                    ("+", BoundExpr::Len(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::Len(p, o)) => {
                        o.checked_add(c).map(|s| BoundExpr::Len(p, s))
                    }
                    ("-", BoundExpr::Len(p, o), BoundExpr::Const(c)) => {
                        o.checked_sub(c).map(|s| BoundExpr::Len(p, s))
                    }
                    ("+", BoundExpr::EntryVal(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::EntryVal(p, o)) => {
                        o.checked_add(c).map(|s| BoundExpr::EntryVal(p, s))
                    }
                    ("-", BoundExpr::EntryVal(p, o), BoundExpr::Const(c)) => {
                        o.checked_sub(c).map(|s| BoundExpr::EntryVal(p, s))
                    }
                    ("+", BoundExpr::EntryLen(p, o), BoundExpr::Const(c))
                    | ("+", BoundExpr::Const(c), BoundExpr::EntryLen(p, o)) => {
                        o.checked_add(c).map(|s| BoundExpr::EntryLen(p, s))
                    }
                    ("-", BoundExpr::EntryLen(p, o), BoundExpr::Const(c)) => {
                        o.checked_sub(c).map(|s| BoundExpr::EntryLen(p, s))
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn resolve_static_expr_type(&mut self, env: &Env, expr: syntax::ExprId, span: Span) -> Ty {
        let mut eval_env = env.clone();
        eval_env.ctx.phase = Phase::TypeEval;
        eval_env.flags.shadow = true;
        let expr_ty = self.expr(&mut eval_env, expr, None);
        let norm = self.normalize(&expr_ty).erased_base();
        match norm {
            Ty::Int => {
                let bound = self.lower_bound_expr(env, expr);
                if let BoundExpr::Const(c) = bound {
                    Ty::Literal(Value::Int(c.into()))
                } else {
                    Ty::Refined(
                        Box::new(Ty::Int),
                        vec![TypeRefinement::SingletonExpr(bound)],
                    )
                }
            }
            Ty::Bool => Ty::Refined(
                Box::new(Ty::Bool),
                vec![TypeRefinement::BoolSingleton {
                    file: env.ctx.file,
                    pred: BoolSingletonPred::Expr(expr),
                }],
            ),
            Ty::Str | Ty::Bytes => {
                let mut const_env = eval_env.clone();
                const_env.flags.shadow = false;
                if let Some(val) = self.eval_root(&const_env, expr, false)
                    && matches!(val, Value::Str(_) | Value::Bytes(_))
                {
                    Ty::Literal(val)
                } else {
                    norm
                }
            }
            Ty::TypeValue(inner) => {
                let mut const_env = eval_env.clone();
                const_env.flags.shadow = false;
                if let Some(Value::Type(ty)) = self.eval_root(&const_env, expr, false) {
                    *ty
                } else if let Some(ty) = inner {
                    *ty
                } else {
                    Ty::Unknown
                }
            }
            Ty::Unknown => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0318,
                    span,
                    "parenthesized static expression type must evaluate to a type, int, bool, str, or bytes",
                );
                Ty::Unknown
            }
        }
    }

    fn build_bool_singleton_pred(
        &self,
        env: &Env,
        tf_id: DefinitionId,
        angle_args: &[syntax::GenericArg],
    ) -> BoolSingletonPred {
        let value_args = angle_args
            .iter()
            .map(|arg| self.proof_value_argument(env.ctx.file, arg))
            .collect();
        BoolSingletonPred::Named { tf_id, value_args }
    }

    pub(crate) fn resolve_refined_type_with_base(
        &mut self,
        env: &mut Env,
        ty_id: TypeId,
        base_ty: Ty,
    ) -> Ty {
        let node = self.ast(env.ctx.file).ty(ty_id).clone();
        let Type::Refined(base_id, preds) = node.value else {
            return base_ty;
        };
        let ty = self.resolve_refined_type_inner(env, base_id, base_ty, &preds);
        self.types.insert(node.span, ty.clone());
        ty
    }

    pub(crate) fn infer_in_pred_base_ty(
        &mut self,
        env: &mut Env,
        target: &syntax::InTarget,
    ) -> Option<Ty> {
        match target {
            syntax::InTarget::Range { start, end, .. } => {
                if self.range_endpoints_are_f64(env, *start, *end) {
                    Some(Ty::F64)
                } else {
                    Some(Ty::Int)
                }
            }
            syntax::InTarget::Expr(target_expr) => {
                let expr_val = self.ast(env.ctx.file).expr(*target_expr).value.clone();
                if let syntax::Expr::Path(path) = &expr_val
                    && let Some(id) = self.hir.resolve_static_proof_guard(path)
                {
                    let angle_args: Vec<syntax::GenericArg> = path
                        .segments
                        .last()
                        .map(|s| s.arguments.clone())
                        .unwrap_or_default();
                    return self.static_proof_subject_type(env, id, &angle_args, path.span);
                }
                if let syntax::Expr::Closure { params, .. } = &expr_val
                    && let [p] = params.as_slice()
                    && let Some(pty) = p.ty
                {
                    return Some(self.type_expr(env, pty).erased_base());
                }
                let mut probe_env = env.clone();
                probe_env.ctx.phase = Phase::TypeEval;
                probe_env.flags.shadow = true;
                let target_ty = self.expr(&mut probe_env, *target_expr, None);
                match self.normalize(&target_ty).erased_base() {
                    Ty::Map(k, _) | Ty::Set(k) => Some((*k).clone()),
                    Ty::TypeFn { params, result }
                        if params.len() == 1 && matches!(result.as_ref(), Ty::Bool) =>
                    {
                        params.into_iter().next()
                    }
                    _ => None,
                }
            }
        }
    }

    #[inline(never)]
    fn resolve_refined_type(
        &mut self,
        env: &mut Env,
        base_id: Option<TypeId>,
        preds: &[syntax::RefinementPred],
    ) -> Ty {
        let base_ty = if let Some(b) = base_id {
            self.type_expr(env, b)
        } else if let Some(first) = preds.first() {
            match first {
                syntax::RefinementPred::Range { start, end, .. } => {
                    if self.range_endpoints_are_f64(env, *start, *end) {
                        Ty::F64
                    } else {
                        Ty::Int
                    }
                }
                syntax::RefinementPred::Named(path) => self.guard_parameter(env, path),
                syntax::RefinementPred::In { target, span } => {
                    if let Some(inferred) = self.infer_in_pred_base_ty(env, target) {
                        inferred
                    } else {
                        self.error(
                            Code::E0344,
                            *span,
                            "'in(...)' target does not uniquely determine the parameter type; write the explicit type before '|>'",
                        );
                        Ty::Unknown
                    }
                }
                syntax::RefinementPred::Expr(expr) => {
                    self.error(
                        Code::E0365,
                        self.ast(env.ctx.file).expr(*expr).span,
                        "inline refinement expression requires an explicit base type",
                    );
                    Ty::Unknown
                }
                syntax::RefinementPred::Lambda { span, .. } => {
                    self.error(
                        Code::E0365,
                        *span,
                        "refinement lambda '(\\x -> ...)' requires an explicit base type",
                    );
                    Ty::Unknown
                }
            }
        } else {
            Ty::Unknown
        };
        self.resolve_refined_type_inner(env, base_id, base_ty, preds)
    }

    #[inline(never)]
    fn resolve_refined_type_inner(
        &mut self,
        env: &mut Env,
        base_id: Option<TypeId>,
        base_ty: Ty,
        preds: &[syntax::RefinementPred],
    ) -> Ty {
        let mut cur = base_ty;
        let mut has_value_refinement = false;
        for pred in preds {
            match pred {
                syntax::RefinementPred::Named(path) => {
                    if let Some(tf_id) = self.resolve(path.span)
                        && self.hir.definition(tf_id).kind == DefinitionKind::Type
                    {
                        if self.is_type_transformer(tf_id) {
                            if has_value_refinement {
                                self.error(
                                    Code::E0365,
                                    path.span,
                                    "cannot pipe a value-refined type into a type transformer without parentheses; wrap the refined type in '(...)'",
                                );
                                cur = Ty::Unknown;
                            } else {
                                cur = self.apply_type_transformer_pipe(env, tf_id, path, cur);
                            }
                            continue;
                        }
                        if self.is_type_guard(tf_id) {
                            if !matches!(cur, Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
                                && !cur.has_unresolved_static_type()
                            {
                                self.apply_static_check(
                                    env,
                                    path,
                                    &GenericValue::Type(cur.clone()),
                                    path.span,
                                );
                            }
                            continue;
                        }
                    }
                    if let Some(tf_id) = self.hir.resolve_static_proof_guard(path) {
                        if matches!(cur, Ty::TypeValue(_)) {
                            let _ = tf_id;
                            continue;
                        }
                        let def = self.hir.definition(tf_id);
                        if let Some(stmt) = def.stmt
                            && let StmtKind::Type(decl) =
                                &self.ast(def.name.span.file).stmt(stmt).value.kind
                            && decl.kind == syntax::TypeKind::Alias
                            && let TypeDefinition::Data(target_ty) = &decl.definition
                        {
                            let mut alias_env = Env::new(def.name.span.file, def.scope);
                            let resolved = self.type_expr(&mut alias_env, *target_ty);
                            let norm = self.normalize(&resolved);
                            if let Ty::Refined(alias_base, alias_refs) = norm {
                                if !matches!(cur, Ty::Unknown | Ty::Infer(_))
                                    && !self.fits(env, &cur, &alias_base)
                                {
                                    self.error(
                                        Code::E0365,
                                        path.span,
                                        "refinement alias base type does not match subject type",
                                    );
                                }
                                has_value_refinement = true;
                                cur = Ty::with_refinements(cur, alias_refs);
                                continue;
                            }
                        }
                        let angle_args = path
                            .segments
                            .last()
                            .map(|s| s.arguments.as_slice())
                            .unwrap_or(&[]);
                        if !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_)) {
                            self.check_static_proof_args(env, tf_id, angle_args, path.span, &cur);
                        }
                        let value_args = self
                            .extract_static_proof_angle_args(env.ctx.file, tf_id, angle_args)
                            .unwrap_or_default();
                        has_value_refinement = true;
                        cur = Ty::with_refinement(
                            cur,
                            TypeRefinement::NamedGuard {
                                tf_id,
                                file: env.ctx.file,
                                value_args,
                                span: path.span,
                            },
                        );
                    } else {
                        self.error(
                            Code::E0365,
                            path.span,
                            "refinement predicate must be a boolean type function or range alias",
                        );
                    }
                }
                syntax::RefinementPred::Range {
                    start,
                    end,
                    inclusive,
                    span,
                } => {
                    let erased_base = self.normalize(&cur).erased_base();
                    has_value_refinement = true;
                    if self.is_float_scalar_in(&env.generics, &erased_base) {
                        let lo = start.map(|e| self.resolve_float_bound_expr(env, e));
                        let hi = end.map(|e| self.resolve_float_bound_expr(env, e));
                        cur = Ty::with_refinement(
                            cur,
                            TypeRefinement::FloatRange {
                                lo,
                                hi,
                                inclusive: *inclusive,
                            },
                        );
                    } else {
                        if !matches!(erased_base, Ty::Int | Ty::Unknown | Ty::Infer(_)) {
                            self.error(
                                Code::E0365,
                                *span,
                                "range refinement applies only to 'int', 'f32', or 'f64'",
                            );
                        }
                        let lo = start.map(|e| self.resolve_bound_expr(env, e));
                        let hi = end.map(|e| self.resolve_bound_expr(env, e));
                        cur = Ty::with_refinement(
                            cur,
                            TypeRefinement::IntRange {
                                lo,
                                hi,
                                inclusive: *inclusive,
                            },
                        );
                    }
                }
                syntax::RefinementPred::Expr(expr) => {
                    let is_bare_fn_path = {
                        let ast = self.ast(env.ctx.file);
                        if !ast.is_grouped(*expr)
                            && let syntax::Expr::Path(path) = &ast.expr(*expr).value
                        {
                            self.resolve(path.span)
                                .is_some_and(|id| {
                                    matches!(
                                        self.hir.definition(id).kind,
                                        lang_hir::DefinitionKind::Function
                                    )
                                })
                                .then_some(path.span)
                        } else {
                            None
                        }
                    };
                    if let Some(fn_span) = is_bare_fn_path {
                        self.error(
                            Code::E0365,
                            fn_span,
                            "runtime function cannot be used as a static refinement predicate; declare a 'type' predicate or boolean expression",
                        );
                        continue;
                    }
                    let mut saved_field_bindings: Vec<(DefinitionId, Option<Ty>)> = Vec::new();
                    if let Some(b) = base_id
                        && let Type::Record { fields, .. } = &self.ast(env.ctx.file).ty(b).value
                        && let Ty::Record(resolved_fields, _) = self.normalize(&cur).erased_base()
                    {
                        let field_names: Vec<(Span, String)> = fields
                            .iter()
                            .map(|f| (f.name.span, f.name.value.clone()))
                            .collect();
                        for (fspan, fname) in field_names {
                            if let Some(fid) = self.resolve(fspan)
                                && let Some(member) = resolved_fields.get(&fname)
                            {
                                let prev = self.bindings.insert(fid, member.ty.clone());
                                saved_field_bindings.push((fid, prev));
                            }
                        }
                    }
                    let mut pred_env = env.clone();
                    pred_env.ctx.phase = Phase::TypeEval;
                    pred_env.flags.shadow = true;
                    let _ = self.expect(&mut pred_env, *expr, &Ty::Bool);
                    for (fid, prev) in saved_field_bindings.into_iter().rev() {
                        if let Some(old) = prev {
                            self.bindings.insert(fid, old);
                        } else {
                            self.bindings.remove(&fid);
                        }
                    }
                    has_value_refinement = true;
                    cur = Ty::with_refinement(
                        cur,
                        TypeRefinement::ExprGuard {
                            file: env.ctx.file,
                            expr: *expr,
                            span: self.ast(env.ctx.file).expr(*expr).span,
                        },
                    );
                }
                syntax::RefinementPred::Lambda { param, body, span } => {
                    let param_id = self.resolve(param.span);
                    let prev_binding =
                        param_id.and_then(|pid| self.bindings.insert(pid, cur.erased_base()));
                    let mut pred_env = env.clone();
                    pred_env.ctx.phase = Phase::TypeEval;
                    pred_env.flags.shadow = true;
                    let _ = self.expect(&mut pred_env, *body, &Ty::Bool);
                    if let Some(pid) = param_id {
                        if let Some(old) = prev_binding {
                            self.bindings.insert(pid, old);
                        } else {
                            self.bindings.remove(&pid);
                        }
                    }
                    has_value_refinement = true;
                    if let Some(pid) = param_id
                        && let Some(pred) = self.lower_refinement_lambda_pred(env, pid, *body)
                    {
                        cur = Ty::with_refinement(cur, TypeRefinement::Pred(pred));
                    } else if !env.flags.shadow {
                        self.error(
                            Code::E0365,
                            *span,
                            "refinement lambda predicate is outside the decidable static proof fragment",
                        );
                    }
                }
                syntax::RefinementPred::In { target, span } => match target {
                    syntax::InTarget::Range {
                        start,
                        end,
                        inclusive,
                        span: rspan,
                    } => {
                        let erased_base = self.normalize(&cur).erased_base();
                        has_value_refinement = true;
                        if self.is_float_scalar_in(&env.generics, &erased_base) {
                            let lo = start.map(|e| self.resolve_float_bound_expr(env, e));
                            let hi = end.map(|e| self.resolve_float_bound_expr(env, e));
                            cur = Ty::with_refinement(
                                cur,
                                TypeRefinement::FloatRange {
                                    lo,
                                    hi,
                                    inclusive: *inclusive,
                                },
                            );
                        } else {
                            if !matches!(erased_base, Ty::Int | Ty::Unknown | Ty::Infer(_)) {
                                self.error(
                                    Code::E0365,
                                    *rspan,
                                    "range refinement applies only to 'int', 'f32', or 'f64'",
                                );
                            }
                            let lo = start.map(|e| self.resolve_bound_expr(env, e));
                            let hi = end.map(|e| self.resolve_bound_expr(env, e));
                            cur = Ty::with_refinement(
                                cur,
                                TypeRefinement::IntRange {
                                    lo,
                                    hi,
                                    inclusive: *inclusive,
                                },
                            );
                        }
                    }
                    syntax::InTarget::Expr(target_expr) => {
                        let target_span = self.ast(env.ctx.file).expr(*target_expr).span;
                        let target_val = self.ast(env.ctx.file).expr(*target_expr).value.clone();
                        if let syntax::Expr::Path(path) = &target_val
                            && let Some(tf_id) = self.hir.resolve_static_proof_guard(path)
                        {
                            let def = self.hir.definition(tf_id);
                            if let Some(stmt) = def.stmt
                                && let StmtKind::Type(decl) =
                                    &self.ast(def.name.span.file).stmt(stmt).value.kind
                                && decl.kind == syntax::TypeKind::Alias
                                && let TypeDefinition::Data(target_ty) = &decl.definition
                            {
                                let mut alias_env = Env::new(def.name.span.file, def.scope);
                                let resolved = self.type_expr(&mut alias_env, *target_ty);
                                let norm = self.normalize(&resolved);
                                if let Ty::Refined(alias_base, alias_refs) = norm {
                                    if !matches!(cur, Ty::Unknown | Ty::Infer(_))
                                        && !self.fits(env, &cur, &alias_base)
                                    {
                                        self.error(
                                            Code::E0306,
                                            path.span,
                                            "refinement alias base type does not match subject type",
                                        );
                                    }
                                    has_value_refinement = true;
                                    cur = Ty::with_refinements(cur, alias_refs);
                                    continue;
                                }
                            }
                            let angle_args = path
                                .segments
                                .last()
                                .map(|s| s.arguments.as_slice())
                                .unwrap_or(&[]);
                            if !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_)) {
                                self.check_static_proof_args(
                                    env, tf_id, angle_args, path.span, &cur,
                                );
                            }
                            let value_args = self
                                .extract_static_proof_angle_args(env.ctx.file, tf_id, angle_args)
                                .unwrap_or_default();
                            has_value_refinement = true;
                            cur = Ty::with_refinement(
                                cur,
                                TypeRefinement::NamedGuard {
                                    tf_id,
                                    file: env.ctx.file,
                                    value_args,
                                    span: path.span,
                                },
                            );
                            continue;
                        }
                        if let syntax::Expr::Closure { params, body, .. } = &target_val
                            && let [p] = params.as_slice()
                            && let Some(pname) = &p.name
                        {
                            if let Some(pty_id) = p.ty {
                                let pty = self.type_expr(env, pty_id);
                                if !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_))
                                    && !self.fits(env, &cur, &pty)
                                {
                                    self.error(
                                        Code::E0365,
                                        target_span,
                                        "predicate parameter type does not match subject type",
                                    );
                                }
                            }
                            let param_id = self.resolve(pname.span);
                            let prev_binding = param_id
                                .and_then(|pid| self.bindings.insert(pid, cur.erased_base()));
                            let mut pred_env = env.clone();
                            pred_env.ctx.phase = Phase::TypeEval;
                            pred_env.flags.shadow = true;
                            let _ = self.expect(&mut pred_env, *body, &Ty::Bool);
                            if let Some(pid) = param_id {
                                if let Some(old) = prev_binding {
                                    self.bindings.insert(pid, old);
                                } else {
                                    self.bindings.remove(&pid);
                                }
                            }
                            has_value_refinement = true;
                            if let Some(pid) = param_id
                                && let Some(pred) =
                                    self.lower_refinement_lambda_pred(env, pid, *body)
                            {
                                cur = Ty::with_refinement(cur, TypeRefinement::Pred(pred));
                            } else if !env.flags.shadow {
                                self.error(
                                    Code::E0365,
                                    *span,
                                    "refinement predicate is outside the decidable static proof fragment",
                                );
                            }
                            continue;
                        }
                        let mut target_env = env.clone();
                        target_env.ctx.phase = Phase::TypeEval;
                        let target_ty = self.expr(&mut target_env, *target_expr, None);
                        let norm_target = self.normalize(&target_ty).erased_base();
                        match norm_target {
                            Ty::Map(key_ty, _) => {
                                if !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_))
                                    && !self.fits(env, &cur, &key_ty)
                                {
                                    self.error(
                                        Code::E0301,
                                        *span,
                                        format!(
                                            "key type {} does not match map key type {}",
                                            cur.display(self.hir),
                                            key_ty.display(self.hir)
                                        ),
                                    );
                                }
                                let container_bound = self
                                    .resolve_place(env, *target_expr)
                                    .map(|p| BoundExpr::Place(p, 0))
                                    .unwrap_or(BoundExpr::Expr(env.ctx.file, *target_expr));
                                has_value_refinement = true;
                                cur = Ty::with_refinement(
                                    cur,
                                    TypeRefinement::Pred(lang_solver::ProofPred::Contains {
                                        container: crate::RefinementAtom::Bound(container_bound),
                                        key: crate::RefinementAtom::SelfVal(Vec::new()),
                                        negated: false,
                                    }),
                                );
                            }
                            Ty::Set(elem_ty) => {
                                if !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_))
                                    && !self.fits(env, &cur, &elem_ty)
                                {
                                    self.error(
                                        Code::E0301,
                                        *span,
                                        format!(
                                            "element type {} does not match Set element type {}",
                                            cur.display(self.hir),
                                            elem_ty.display(self.hir)
                                        ),
                                    );
                                }
                                let container_bound = self
                                    .resolve_place(env, *target_expr)
                                    .map(|p| BoundExpr::Place(p, 0))
                                    .unwrap_or(BoundExpr::Expr(env.ctx.file, *target_expr));
                                has_value_refinement = true;
                                cur = Ty::with_refinement(
                                    cur,
                                    TypeRefinement::Pred(lang_solver::ProofPred::Contains {
                                        container: crate::RefinementAtom::Bound(container_bound),
                                        key: crate::RefinementAtom::SelfVal(Vec::new()),
                                        negated: false,
                                    }),
                                );
                            }
                            Ty::TypeFn { params, result }
                                if matches!(result.as_ref(), Ty::Bool) && params.len() == 1 =>
                            {
                                if let Some(p0) = params.first()
                                    && !matches!(self.normalize(&cur), Ty::Unknown | Ty::Infer(_))
                                    && !self.fits(env, &cur, p0)
                                {
                                    self.error(
                                        Code::E0301,
                                        *span,
                                        format!(
                                            "subject type {} does not match predicate parameter type {}",
                                            cur.display(self.hir),
                                            p0.display(self.hir)
                                        ),
                                    );
                                }
                                has_value_refinement = true;
                            }
                            Ty::Unknown | Ty::Never | Ty::Infer(_) | Ty::Param(_) => {}
                            other => {
                                if !env.flags.shadow {
                                    self.error(
                                        Code::E0301,
                                        target_span,
                                        format!(
                                            "'in(target)' requires a numeric range, Map, Set, or unary static predicate, found {}",
                                            other.display(self.hir)
                                        ),
                                    );
                                }
                            }
                        }
                    }
                },
            }
        }
        cur
    }

    pub(crate) fn lower_sym_val(
        &self,
        env: &Env,
        expr: syntax::ExprId,
    ) -> Option<crate::env::SymVal> {
        let ast = self.ast(env.ctx.file);
        if let syntax::Expr::Block {
            statements,
            helpers,
        } = &ast.expr(expr).value
            && helpers.is_empty()
            && let [only] = statements.as_slice()
            && let StmtKind::Expr(tail) = ast.stmt(*only).value.kind
        {
            return self.lower_sym_val(env, tail);
        }
        if let syntax::Expr::Binary { op, .. } = &ast.expr(expr).value
            && op.value == "*"
        {
            let mut factors = Vec::new();
            if self.collect_sym_mul_factors(env, expr, &mut factors)
                && (2..=4).contains(&factors.len())
            {
                return Some(crate::env::SymVal::Mul(factors));
            }
        }
        if let syntax::Expr::Path(path) = &ast.expr(expr).value
            && let Some(id) = self.resolve(path.span)
            && let Some(sym) = env.generics.sym_values.get(&id)
        {
            return Some(sym.clone());
        }
        let b = self.lower_bound_expr(env, expr);
        if !matches!(b, BoundExpr::Expr(..)) {
            Some(crate::env::SymVal::Bound(b))
        } else {
            None
        }
    }

    fn collect_sym_mul_factors(
        &self,
        env: &Env,
        expr: syntax::ExprId,
        out: &mut Vec<BoundExpr>,
    ) -> bool {
        if out.len() > 4 {
            return false;
        }
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Binary { op, left, right } if op.value == "*" => {
                self.collect_sym_mul_factors(env, *left, out)
                    && self.collect_sym_mul_factors(env, *right, out)
            }
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span)
                    && let Some(crate::env::SymVal::Mul(sub)) = env.generics.sym_values.get(&id)
                {
                    if out.len() + sub.len() > 4 {
                        return false;
                    }
                    out.extend(sub.iter().cloned());
                    return true;
                }
                let b = self.lower_bound_expr(env, expr);
                if matches!(b, BoundExpr::Expr(..)) {
                    false
                } else {
                    out.push(b);
                    out.len() <= 4
                }
            }
            _ => {
                let b = self.lower_bound_expr(env, expr);
                if matches!(b, BoundExpr::Expr(..)) {
                    false
                } else {
                    out.push(b);
                    out.len() <= 4
                }
            }
        }
    }

    pub(crate) fn eval_type_fn_symbolic(
        &mut self,
        local: &mut Env,
        body: syntax::ExprId,
        call_span: Span,
    ) -> Ty {
        let node = self.ast(local.ctx.file).expr(body).clone();
        match &node.value {
            syntax::Expr::Quote(syntax::QuoteTarget::Type(ty_id)) => {
                let prev = local.flags.allow_domain;
                local.flags.allow_domain = true;
                let ty = self.type_expr(local, *ty_id);
                local.flags.allow_domain = prev;
                ty
            }
            syntax::Expr::Block { statements, .. } => {
                let mut block_env = local.clone();
                let mut result = Ty::Unknown;
                for (idx, &stmt_id) in statements.iter().enumerate() {
                    let last = idx + 1 == statements.len();
                    let stmt = self
                        .ast(block_env.ctx.file)
                        .stmt(stmt_id)
                        .value
                        .kind
                        .clone();
                    match stmt {
                        StmtKind::Binding(binding) => {
                            if let Some(val_expr) = binding.value
                                && let syntax::Pattern::Binding(_, name) =
                                    &self.ast(block_env.ctx.file).pattern(binding.pattern).value
                                && let Some(id) = self.resolve(name.span)
                            {
                                if let Ok(v) = self.evaluate_static(&block_env, val_expr) {
                                    block_env
                                        .generics_mut()
                                        .values
                                        .insert(id, crate::GenericValue::Data(v));
                                } else if let Some(sym) = self.lower_sym_val(&block_env, val_expr) {
                                    block_env.generics_mut().sym_values.insert(id, sym);
                                }
                            }
                        }
                        StmtKind::Expr(expr_id) if last => {
                            result = self.eval_type_fn_symbolic(&mut block_env, expr_id, call_span);
                        }
                        _ => {}
                    }
                }
                result
            }
            syntax::Expr::If {
                condition, yes, no, ..
            } => {
                if let Some(cond_expr) = condition.as_single_expr()
                    && let Ok(Value::Bool(b)) = self.evaluate_static(local, cond_expr)
                {
                    if b {
                        return self.eval_type_fn_symbolic(local, *yes, call_span);
                    } else if let Some(no_expr) = no {
                        return self.eval_type_fn_symbolic(local, *no_expr, call_span);
                    }
                }
                self.error(
                    Code::E0814,
                    call_span,
                    "type function cannot branch on a runtime or symbolic value to change layout",
                );
                Ty::Unknown
            }
            syntax::Expr::Match { .. } | syntax::Expr::GuardMatch { .. } => {
                self.error(
                    Code::E0814,
                    call_span,
                    "type function cannot branch on a runtime or symbolic value to change layout",
                );
                Ty::Unknown
            }
            _ => match self.evaluate_static(local, body) {
                Ok(Value::Type(ty)) => *ty,
                _ => {
                    self.error(
                        Code::E0814,
                        call_span,
                        "type function cannot compute erased type layout from a runtime or symbolic value",
                    );
                    Ty::Unknown
                }
            },
        }
    }

    fn lower_refinement_lambda_pred(
        &self,
        env: &Env,
        param_id: DefinitionId,
        expr: syntax::ExprId,
    ) -> Option<lang_solver::ProofPred<crate::RefinementAtom>> {
        use lang_solver::ProofPred;
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Literal(lit) => match super::super::literal(lit).ok()? {
                Value::Bool(true) => Some(ProofPred::True),
                Value::Bool(false) => Some(ProofPred::False),
                _ => None,
            },
            syntax::Expr::Unary { op, value } if op.value == "!" => self
                .lower_refinement_lambda_pred(env, param_id, *value)?
                .try_negate(),
            syntax::Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Some(ProofPred::and(vec![
                    self.lower_refinement_lambda_pred(env, param_id, *left)?,
                    self.lower_refinement_lambda_pred(env, param_id, *right)?,
                ])),
                "||" => Some(ProofPred::or(vec![
                    self.lower_refinement_lambda_pred(env, param_id, *left)?,
                    self.lower_refinement_lambda_pred(env, param_id, *right)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    self.lower_refinement_lambda_cmp(env, param_id, &op.value, *left, *right)
                }
                _ => None,
            },
            syntax::Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    let mut parts = Vec::new();
                    if let Some(lo) = start {
                        parts.push(
                            self.lower_refinement_lambda_cmp(env, param_id, ">=", *value, *lo)?,
                        );
                    }
                    if let Some(hi) = end {
                        let op = if *inclusive { "<=" } else { "<" };
                        parts.push(
                            self.lower_refinement_lambda_cmp(env, param_id, op, *value, *hi)?,
                        );
                    }
                    if parts.is_empty() {
                        None
                    } else {
                        Some(ProofPred::and(parts))
                    }
                }
                syntax::InTarget::Expr(target_expr) => {
                    let container = self.expr_to_refinement_atom(env, param_id, *target_expr)?;
                    let key = self.expr_to_refinement_atom(env, param_id, *value)?;
                    Some(ProofPred::Contains {
                        container,
                        key,
                        negated: false,
                    })
                }
            },
            _ => None,
        }
    }

    fn lower_refinement_lambda_cmp(
        &self,
        env: &Env,
        param_id: DefinitionId,
        op: &str,
        left: syntax::ExprId,
        right: syntax::ExprId,
    ) -> Option<lang_solver::ProofPred<crate::RefinementAtom>> {
        use crate::RefinementAtom;
        use lang_solver::ProofPred;
        // 1. Check product forms (`a * b == rhs`, `total == Len<m.data>`, `a * b <= rhs`).
        if matches!(op, "==" | "<=" | ">=") {
            let try_mul = |mul_e: syntax::ExprId,
                           rhs_e: syntax::ExprId|
             -> Option<ProofPred<RefinementAtom>> {
                let mut factors = Vec::new();
                if !self.collect_refinement_mul_factors(env, param_id, mul_e, &mut factors)
                    || !(2..=4).contains(&factors.len())
                {
                    return None;
                }
                let rhs = self.expr_to_refinement_atom(env, param_id, rhs_e)?;
                if op == "==" {
                    Some(ProofPred::MulEq {
                        factors,
                        rhs,
                        negated: false,
                    })
                } else if let [a, b] = factors.as_slice() {
                    Some(ProofPred::MulLe {
                        a: a.clone(),
                        b: b.clone(),
                        rhs,
                        negated: false,
                    })
                } else {
                    None
                }
            };
            match op {
                "==" => {
                    if let Some(p) = try_mul(left, right).or_else(|| try_mul(right, left)) {
                        return Some(p);
                    }
                }
                "<=" => {
                    if let Some(p) = try_mul(left, right) {
                        return Some(p);
                    }
                }
                ">=" => {
                    if let Some(p) = try_mul(right, left) {
                        return Some(p);
                    }
                }
                _ => {}
            }
        }
        // 2. Linear / difference comparison.
        let (l_atom, l_off) = self.expr_to_refinement_lin(env, param_id, left)?;
        let (r_atom, r_off) = self.expr_to_refinement_lin(env, param_id, right)?;
        // `(l_atom + l_off) op (r_atom + r_off)` <=> `l_atom - r_atom op (r_off - l_off)`
        let delta = r_off.checked_sub(l_off)?;
        match op {
            "==" => ProofPred::try_diff_eq(l_atom, r_atom, delta),
            "!=" => Some(ProofPred::diff_ne(l_atom, r_atom, delta)),
            "<=" => Some(ProofPred::diff_le(l_atom, r_atom, delta)),
            "<" => Some(ProofPred::diff_le(l_atom, r_atom, delta.checked_sub(1)?)),
            ">=" => Some(ProofPred::diff_le(r_atom, l_atom, delta.checked_neg()?)),
            ">" => Some(ProofPred::diff_le(
                r_atom,
                l_atom,
                delta.checked_neg()?.checked_sub(1)?,
            )),
            _ => None,
        }
    }

    fn collect_refinement_mul_factors(
        &self,
        env: &Env,
        param_id: DefinitionId,
        expr: syntax::ExprId,
        out: &mut Vec<crate::RefinementAtom>,
    ) -> bool {
        if out.len() > 4 {
            return false;
        }
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Binary { op, left, right } if op.value == "*" => {
                self.collect_refinement_mul_factors(env, param_id, *left, out)
                    && self.collect_refinement_mul_factors(env, param_id, *right, out)
            }
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span)
                    && let Some(crate::env::SymVal::Mul(sub)) = env.generics.sym_values.get(&id)
                {
                    if out.len() + sub.len() > 4 {
                        return false;
                    }
                    for b in sub {
                        out.push(crate::RefinementAtom::Bound(b.clone()));
                    }
                    return true;
                }
                if let Some(atom) = self.expr_to_refinement_atom(env, param_id, expr) {
                    out.push(atom);
                    out.len() <= 4
                } else {
                    false
                }
            }
            _ => {
                if let Some(atom) = self.expr_to_refinement_atom(env, param_id, expr) {
                    out.push(atom);
                    out.len() <= 4
                } else {
                    false
                }
            }
        }
    }

    fn expr_to_refinement_lin(
        &self,
        env: &Env,
        param_id: DefinitionId,
        expr: syntax::ExprId,
    ) -> Option<(Option<crate::RefinementAtom>, i128)> {
        use num_traits::ToPrimitive;
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Literal(lit) => {
                let Ok(Value::Int(n)) = super::super::literal(lit) else {
                    return None;
                };
                Some((None, n.to_i128()?))
            }
            syntax::Expr::Unary { op, value } if op.value == "-" => {
                let (None, c) = self.expr_to_refinement_lin(env, param_id, *value)? else {
                    return None;
                };
                Some((None, c.checked_neg()?))
            }
            syntax::Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let (la, lo) = self.expr_to_refinement_lin(env, param_id, *left)?;
                let (ra, ro) = self.expr_to_refinement_lin(env, param_id, *right)?;
                match (op.value.as_str(), la, ra) {
                    ("+", None, None) => Some((None, lo.checked_add(ro)?)),
                    ("-", None, None) => Some((None, lo.checked_sub(ro)?)),
                    ("+", Some(a), None) => Some((Some(a), lo.checked_add(ro)?)),
                    ("+", None, Some(a)) => Some((Some(a), lo.checked_add(ro)?)),
                    ("-", Some(a), None) => Some((Some(a), lo.checked_sub(ro)?)),
                    _ => None,
                }
            }
            _ => {
                let atom = self.expr_to_refinement_atom(env, param_id, expr)?;
                if let crate::RefinementAtom::Bound(BoundExpr::Const(c)) = atom {
                    Some((None, c))
                } else {
                    Some((Some(atom), 0))
                }
            }
        }
    }

    fn expr_to_refinement_self_path(
        &self,
        env: &Env,
        param_id: DefinitionId,
        expr: syntax::ExprId,
    ) -> Option<Vec<crate::solver::PathStep>> {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            syntax::Expr::Path(path) => {
                (self.resolve(path.span) == Some(param_id)).then_some(Vec::new())
            }
            syntax::Expr::Raw {
                base: inner,
                safe: false,
            } => {
                let mut steps = self.expr_to_refinement_self_path(env, param_id, *inner)?;
                steps.push(crate::solver::PathStep::Inner);
                Some(steps)
            }
            syntax::Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut steps = self.expr_to_refinement_self_path(env, param_id, *base)?;
                match member {
                    syntax::Member::Name(name) => {
                        steps.push(crate::solver::PathStep::field(&name.value));
                        Some(steps)
                    }
                    syntax::Member::Index(name) => {
                        let idx = name.value.parse::<usize>().ok()?;
                        steps.push(crate::solver::PathStep::Tuple(idx));
                        Some(steps)
                    }
                    syntax::Member::Computed(_) => None,
                }
            }
            _ => None,
        }
    }

    fn expr_to_refinement_atom(
        &self,
        env: &Env,
        param_id: DefinitionId,
        expr: syntax::ExprId,
    ) -> Option<crate::RefinementAtom> {
        use crate::RefinementAtom;
        use num_traits::ToPrimitive;
        if let Some(steps) = self.expr_to_refinement_self_path(env, param_id, expr) {
            return Some(RefinementAtom::SelfVal(steps));
        }
        let ast = self.ast(env.ctx.file);
        if let Some((_, lang_hir::Intrinsic::ProofLen, val_args)) =
            self.erased_type_fn_call(env.ctx.file, expr)
            && let [arg] = val_args.as_slice()
        {
            if let Some(steps) = self.expr_to_refinement_self_path(env, param_id, *arg) {
                return Some(RefinementAtom::SelfLen(steps));
            }
            if let Some(place) = self.resolve_place(env, *arg) {
                return Some(RefinementAtom::Bound(BoundExpr::Len(place, 0)));
            }
        }
        if let syntax::Expr::Call { callee, args } = &ast.expr(expr).value
            && let syntax::Expr::Path(path) = &ast.expr(*callee).value
            && let Some(cid) = self.resolve(path.span)
            && self.hir.intrinsic(cid) == Some(lang_hir::Intrinsic::Len)
            && let [arg] = args.as_slice()
            && let Some(steps) = self.expr_to_refinement_self_path(env, param_id, arg.value)
        {
            return Some(RefinementAtom::SelfLen(steps));
        }
        if let syntax::Expr::Path(path) = &ast.expr(expr).value
            && let Some(id) = self.resolve(path.span)
        {
            if let Some(crate::GenericValue::Data(Value::Int(n))) = env.generics.values.get(&id)
                && let Some(c) = n.to_i128()
            {
                return Some(RefinementAtom::Bound(BoundExpr::Const(c)));
            }
            if let Some(crate::env::SymVal::Bound(b)) = env.generics.sym_values.get(&id) {
                return Some(RefinementAtom::Bound(b.clone()));
            }
        }
        let bound = self.lower_bound_expr(env, expr);
        if !matches!(bound, BoundExpr::Expr(..)) {
            Some(RefinementAtom::Bound(bound))
        } else {
            None
        }
    }
}
