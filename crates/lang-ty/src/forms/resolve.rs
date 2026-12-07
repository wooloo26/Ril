use std::{
    collections::{BTreeMap, HashSet},
    sync::Arc,
};

use lang_hir::{DefinitionId, DefinitionKind, StdType};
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
    dbm::Place,
};

impl Checker<'_> {
    pub(crate) fn type_expr(&mut self, env: &mut Env, id: TypeId) -> Ty {
        let node = self.ast(env.ctx.file).ty(id);
        let ty = match &node.value {
            Type::Named(path) => self.named_type(env, path),
            Type::Unit => Ty::Unit,
            Type::Tuple(items) => {
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let out = Ty::Tuple(
                    items
                        .iter()
                        .map(|(mode, ty)| {
                            let member = self.member(env, mode, *ty);
                            if !mode.is_plain() {
                                self.error(
                                    Code::E0356,
                                    self.ast(env.ctx.file).ty(*ty).span,
                                    "tuple elements cannot carry member storage modes",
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
                // If `[Name]T` has a `mode_path` resolving to a range type alias (e.g. `[Nat]T`, `[Positive]T`),
                // dispatch it as a range-length array `[lo..hi]T` instead of a storage-mode array!
                if let Some(mpath) = &mode.mode_path
                    && !mode.bind_mode
                    && let Some(mid) = self.resolve(mpath.span)
                    && self.hir.definition(mid).kind == DefinitionKind::Type
                {
                    let len_ty = self.named_type(env, mpath);
                    if let Ty::Refined(base, refs) = &len_ty
                        && **base == Ty::Int
                        && let Some(TypeRefinement::IntRange { lo, hi, inclusive }) = refs.first()
                    {
                        let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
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
                if !self.eligible_key(env, &key, &mut HashSet::new()) {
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
                for field in fields {
                    self.reject_colon_refinement_or_range(env, field.ty);
                    let member = self.member(env, &field.storage, field.ty);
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
                                Code::E0359,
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
                                        Code::E0212,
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
                        "type function type 'type(...) -> ...' is only valid in the static type layer",
                    );
                    return Ty::Unknown;
                }
                if *any_params {
                    self.error(
                        Code::E0306,
                        node.span,
                        "'type(..) -> ...' wildcard parameter list is only valid inside a type pattern",
                    );
                    return Ty::Unknown;
                }
                let prev_domain = std::mem::replace(&mut env.flags.allow_domain, false);
                let mut lowered_params = Vec::with_capacity(params.len());
                for &p in params {
                    let pt = self.type_expr(env, p);
                    lowered_params.push(pt);
                }
                let lowered_result = self.type_expr(env, *result);
                env.flags.allow_domain = prev_domain;
                Ty::TypeFn {
                    params: lowered_params,
                    result: Box::new(lowered_result),
                }
            }
            Type::Unquote(expr) => {
                let mut local = env.clone();
                local.ctx.phase = Phase::TypeEval;
                if let Some(Value::Type(ty)) = self.eval_root(&local, *expr, false) {
                    *ty
                } else {
                    let ty = self.expr(&mut local, *expr, None);
                    if let Ty::TypeValue(Some(ty)) = ty {
                        *ty
                    } else {
                        self.require(&local, node.span, &ty, &Ty::TypeValue(None));
                        Ty::Unknown
                    }
                }
            }
            Type::Project { base, field } => {
                let ty = self.type_expr(env, *base);
                self.project(env, field, &ty, node.span, true)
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
                if self.range_endpoints_are_f64(env, *start, *end) {
                    let lo = start.map(|e| self.resolve_float_bound_expr(env, e));
                    let hi = end.map(|e| self.resolve_float_bound_expr(env, e));
                    Ty::Refined(
                        Box::new(Ty::F64),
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
            Type::StaticExpr(expr) => self.resolve_static_expr_type(env, *expr, node.span),
            Type::Mapped {
                storage,
                pattern,
                iterable,
                field,
            } => self.mapped_record(env, storage, *pattern, *iterable, *field, node.span),
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => self.mapped_tuple(env, storage, *pattern, *iterable, *elem, node.span),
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
            Value::Array(items) => Ok(items),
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

    fn mapped_tuple(
        &mut self,
        env: &Env,
        storage: &syntax::Storage,
        pattern: syntax::PatternId,
        iterable: syntax::ExprId,
        elem: TypeId,
        span: Span,
    ) -> Ty {
        let items = match self.eval_static_iterable_raw(env, iterable, span) {
            Ok(items) => items,
            Err(super::super::eval::Signal::Dependent(_)) => return Ty::Unknown,
            Err(failure) => {
                if !env.flags.checking_type_template {
                    self.diagnostics.push(failure.diagnostic(span));
                }
                return Ty::Unknown;
            }
        };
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

    fn mapped_record(
        &mut self,
        env: &Env,
        storage: &syntax::Storage,
        pattern: syntax::PatternId,
        iterable: syntax::ExprId,
        field: TypeId,
        span: Span,
    ) -> Ty {
        let mut meta_env = env.clone();
        meta_env.ctx.phase = Phase::MetaValue;
        let Some(iterable) = self.eval_root(&meta_env, iterable, !env.flags.checking_type_template)
        else {
            return Ty::Unknown;
        };
        let items: Vec<_> = match iterable {
            Value::Array(items) => items,
            Value::Str(text) => text.chars().map(|ch| Value::Str(ch.to_string())).collect(),
            Value::Map(entries) => entries
                .into_iter()
                .map(|(key, value)| Value::Tuple(vec![key, value]))
                .collect(),
            _ => {
                self.error(
                    Code::E0341,
                    span,
                    "mapped record requires an iterable of coordinates",
                );
                return Ty::Unknown;
            }
        };
        let mut fields = BTreeMap::new();
        for item in items {
            let key = match &item {
                Value::Str(key) => Some(key),
                Value::Record(record) => match record.get("key") {
                    Some(Value::Str(key)) => Some(key),
                    _ => None,
                },
                _ => None,
            };
            let Some(key) = key else {
                self.error(
                    Code::E0341,
                    span,
                    "mapped record coordinate has the wrong shape",
                );
                continue;
            };
            if word_kind(key) != Some(Word::Value) {
                self.error(
                    Code::E0815,
                    span,
                    "mapped record key is not a valid field label",
                );
                continue;
            }
            let mut local = env.clone();
            self.map_static_bindings(&mut local, pattern, &item);
            let member = self.member(&mut local, storage, field);
            if fields.insert(key.clone(), member).is_some() {
                self.error(Code::E0210, span, "duplicate mapped record field");
            }
        }
        Ty::Record(fields, false)
    }

    fn member(&mut self, env: &mut Env, mode: &syntax::Storage, ty: TypeId) -> Member {
        let typed = self.type_expr(env, ty);
        let mode = self.member_mode(env, mode);
        let span = self.ast(env.ctx.file).ty(ty).span;
        if self.is_ctl_ty(env, &typed) {
            if mode.variable {
                self.error(
                    Code::E0532,
                    span,
                    "ctl continuation cannot be stored in a reassignable var member",
                );
            } else if mode.mode != Mode::Plain {
                self.error(
                    Code::E0356,
                    span,
                    "ctl continuation is linear and cannot carry a member access mode",
                );
            }
        } else if self.is_must_consume_ty(env, &typed) {
            if mode.variable {
                self.error(
                    Code::E0532,
                    span,
                    "must-consume member cannot be stored in a reassignable var slot",
                );
            } else if mode.mode != Mode::Plain {
                self.error(
                    Code::E0356,
                    span,
                    "must-consume member cannot carry a member access mode",
                );
            }
        } else if matches!(mode.mode, Mode::Mut | Mode::Shared | Mode::Ref)
            && self.is_value_ty(env, &typed)
        {
            self.error(
                Code::E0402,
                span,
                "value-type members cannot carry live access",
            );
        } else if mode.mode == Mode::Via && self.is_value_only_ty(env, &typed) {
            self.error(Code::E0550, span, "via is redundant on a value-type member");
        }
        Member { mode, ty: typed }
    }

    pub(crate) fn named_type(&mut self, env: &mut Env, path: &syntax::Path) -> Ty {
        let Some(last) = path.segments.last() else {
            return Ty::Unknown;
        };
        match last.name.value.as_str() {
            "bool" | "int" | "f64" | "str" | "bytes" | "never" => {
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
            let is_prim = matches!(self.hir.definition(id).kind, DefinitionKind::Primitive(_));
            let prim_name = self.hir.definition(id).name.value.as_str();
            let arg0 = |checker: &mut Self, env: &mut Env| {
                last.arguments
                    .first()
                    .map(|arg| checker.type_argument(env, arg))
                    .unwrap_or(Ty::Unknown)
            };
            if let Some(std_ty) = std_ty {
                let expected_arity = match std_ty {
                    StdType::Derived => Some(1),
                    _ => None,
                };
                if let Some(expected) = expected_arity
                    && last.arguments.len() != expected
                {
                    self.error(Code::E0340, path.span, "incorrect number of type arguments");
                }
                match std_ty {
                    StdType::Option
                    | StdType::Result
                    | StdType::Set
                    | StdType::Access
                    | StdType::Slot
                    | StdType::Field
                    | StdType::AttrSpec
                    | StdType::PanicReport
                    | StdType::PanicError => {}
                    StdType::Derived => return Ty::Draft(Box::new(arg0(self, env))),
                    StdType::KeyOf
                    | StdType::Len
                    | StdType::Pre
                    | StdType::KeyIn
                    | StdType::IsTag
                    | StdType::Rank => {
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
            if is_prim && prim_name == "Type" {
                if last.arguments.len() > 1 {
                    self.error(Code::E0340, path.span, "Type takes at most one argument");
                }
                let inner = if last.arguments.is_empty() {
                    None
                } else {
                    Some(Box::new(arg0(self, env)))
                };
                return Ty::TypeValue(inner);
            }
        }
        let Some(id) = resolved else {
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
            if let Some(val) = self.static_constant_value(id).cloned()
                && matches!(
                    val,
                    Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Bytes(_)
                )
            {
                return Ty::Literal(val);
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
            TypeDefinition::Function(_, _) | TypeDefinition::BuiltinFunction(_, _)
        ) && self.is_value_type_fn(id)
        {
            let value_param_count = match &decl.definition {
                TypeDefinition::Function(ps, _) | TypeDefinition::BuiltinFunction(ps, _) => ps
                    .iter()
                    .filter(|p| !p.bound.is_empty() || !p.guards.is_empty())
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
                Code::E0306,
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
        let params = if let TypeDefinition::Function(params, _) = &decl.definition {
            params.as_slice()
        } else {
            decl.generics.as_slice()
        };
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
            TypeDefinition::Function(_, body) => {
                if arguments.iter().any(|v| {
                    matches!(
                        v,
                        GenericValue::Type(Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
                    )
                }) {
                    return Ty::Unknown;
                }
                if u64::try_from(self.guards.stack.len()).unwrap_or(u64::MAX)
                    >= self.budget.min(256)
                {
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
                let value = if local.flags.shadow {
                    None
                } else {
                    match self.evaluate_static(&local, *body) {
                        Err(crate::eval::Signal::Dependent(_)) if has_unresolved => None,
                        other => self.finish_eval_unrecorded(call_span, other, true),
                    }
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
            _ => {
                if self.hir.std_type(id) == Some(StdType::Set)
                    && let [GenericValue::Type(key)] = arguments.as_slice()
                    && !self.eligible_key(env, key, &mut HashSet::new())
                {
                    self.error(
                        Code::E0328,
                        path.span,
                        "set element type does not support stable equality",
                    );
                }
                self.adt(id, decl, arguments)
            }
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
            TypeDefinition::Sum(_) => AdtKind::Sum,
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

    pub(crate) fn variant(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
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
        let adt = if let Some(Ty::Adt(known)) = expected
            && known.definition == parent
        {
            Ty::Adt(Arc::clone(known))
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
                return if let Some(payload) = payload {
                    let params = payload
                        .iter()
                        .map(|&ty| Parameter {
                            label: None,
                            ty: self.type_expr(&mut local, ty),
                            mode: Mode::Via,
                            optional: false,
                            is_meta: false,
                        })
                        .collect();
                    Ty::Callable(Arc::new(Callable {
                        parameters: params,
                        result: adt,
                        result_mode: Mode::New,
                        ..unknown_callable()
                    }))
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
        let expr_span = self.ast(env.ctx.file).expr(expr).span;
        if !self.staging.static_values.contains_key(&expr_span)
            && !matches!(
                self.ast(env.ctx.file).expr(expr).value,
                syntax::Expr::Literal(_)
            )
        {
            let mut eval_env = env.clone();
            eval_env.ctx.phase = Phase::TypeEval;
            eval_env.flags.shadow = false;
            eval_env.flags.require_concrete_types = true;
            if let Ok(Value::Int(n)) = self.evaluate_static(&eval_env, expr) {
                self.staging.static_values.insert(expr_span, Value::Int(n));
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
        {
            return BoundExpr::Const(c);
        }
        match &node.value {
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
            syntax::Expr::Member { safe: false, .. } => {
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

    pub(crate) fn range_endpoints_are_f64(
        &mut self,
        env: &Env,
        start: Option<syntax::ExprId>,
        end: Option<syntax::ExprId>,
    ) -> bool {
        let mut check_env = env.clone();
        check_env.ctx.phase = Phase::TypeEval;
        check_env.flags.shadow = true;
        for expr in [start, end].into_iter().flatten() {
            let ty = self.expr(&mut check_env, expr, None);
            if matches!(self.normalize(&ty).erased_base(), Ty::F64) {
                return true;
            }
        }
        false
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
            syntax::Expr::Member { safe: false, .. } => {
                if let Some(place) = self.resolve_place(env, expr) {
                    return crate::FloatBound::Place(place);
                }
            }
            _ => {}
        }
        crate::FloatBound::Expr(env.ctx.file, expr)
    }

    fn lower_value_tf_int_to_bound(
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
        let TypeDefinition::Function(params, body) = &decl.definition else {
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
            Ty::Unknown => Ty::Unknown,
            _ => {
                self.error(
                    Code::E0318,
                    span,
                    "parenthesized static expression type must evaluate to int, bool, str, or bytes",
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
        if self.hir.intrinsic(tf_id) == Some(lang_hir::Intrinsic::KeyIn)
            && let [
                syntax::GenericArg::Value(k_e),
                syntax::GenericArg::Value(c_e),
            ] = angle_args
            && let Some(c_place) = self.resolve_place(env, *c_e)
        {
            return BoolSingletonPred::Has {
                container: c_place,
                key: *k_e,
            };
        }
        let value_args = angle_args
            .iter()
            .map(|a| match a {
                syntax::GenericArg::Value(e) => Some(crate::ProofAstArg::Expr(*e)),
                syntax::GenericArg::Type(ty_id) => self
                    .unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id)
                    .map(|(id, _)| crate::ProofAstArg::TypeFnRef(id)),
                _ => None,
            })
            .collect();
        BoolSingletonPred::Named { tf_id, value_args }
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
                syntax::RefinementPred::Expr(expr) => {
                    self.error(
                        Code::E0306,
                        self.ast(env.ctx.file).expr(*expr).span,
                        "inline refinement '(...)' requires an explicit base type",
                    );
                    Ty::Unknown
                }
            }
        } else {
            Ty::Unknown
        };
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
                                    Code::E0306,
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
                        self.check_static_proof_args(env, tf_id, angle_args, path.span, &cur);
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
                            Code::E0306,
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
                    if matches!(erased_base, Ty::F64) {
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
                                Code::E0306,
                                *span,
                                "range refinement applies only to 'int' or 'f64'",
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
            }
        }
        cur
    }
}
