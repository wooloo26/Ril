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

use crate::ty::{
    Adt, AdtKind, Callable, GenericValue, Member, Parameter, Ty, Value,
    check::{Checker, Env, Phase, unknown_callable},
};

impl Checker<'_> {
    pub(in crate::ty) fn type_expr(&mut self, env: &mut Env, id: TypeId) -> Ty {
        let node = self.ast(env.file).ty(id);
        let ty = match &node.value {
            Type::Named(path) => self.named_type(env, path),
            Type::Unit => Ty::Unit,
            Type::Tuple(items) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let out = Ty::Tuple(
                    items
                        .iter()
                        .map(|(mode, ty)| {
                            let member = self.member(env, mode, *ty);
                            if !mode.is_plain() {
                                self.error(
                                    Code::E0356,
                                    self.ast(env.file).ty(*ty).span,
                                    "tuple elements cannot carry member storage modes",
                                );
                            }
                            member
                        })
                        .collect(),
                );
                env.allow_domain = prev_domain;
                out
            }
            Type::Array(mode, item) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let member = self.member(env, mode, *item);
                env.allow_domain = prev_domain;
                if member.mode.variable {
                    self.error(Code::E0356, node.span, "array elements cannot be var");
                }
                Ty::Array(Box::new(member))
            }
            Type::Map(key, mode, item) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let key = self.type_expr(env, *key);
                if !self.eligible_key(env, &key, &mut HashSet::new()) {
                    self.error(
                        Code::E0328,
                        node.span,
                        "map key type does not support stable equality",
                    );
                }
                let member = self.member(env, mode, *item);
                env.allow_domain = prev_domain;
                if member.mode.variable {
                    self.error(Code::E0356, node.span, "map elements cannot be var");
                }
                Ty::Map(Box::new(key), Box::new(member))
            }
            Type::Result(ok, err) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let ok = self.type_expr(env, *ok);
                let err = self.type_expr(env, *err);
                env.allow_domain = prev_domain;
                self.make_result(ok, err)
            }
            Type::Option(item) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let item = self.type_expr(env, *item);
                env.allow_domain = prev_domain;
                self.make_option(item)
            }
            Type::Record { fields, tail } => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let mut map = BTreeMap::new();
                let nominal = env.nominal_fields == Some(node.span);
                for field in fields {
                    let member = self.member(env, &field.storage, field.ty);
                    if !field.attrs.is_empty() && !nominal {
                        self.error(
                            Code::E0708,
                            field.name.span,
                            "metadata requires a nominal root field",
                        );
                    } else {
                        for &attribute in &field.attrs {
                            self.metadata(env, attribute);
                        }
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
                    && !env.allow_open_record
                    && !env.checking_type_template
                    && env.phase == Phase::Runtime
                {
                    self.error(
                        Code::E0344,
                        node.span,
                        "open record tail is not permitted in a concrete type",
                    );
                }
                if let Some(FieldTail::Named(name)) = tail
                    && let Some(tail) = self.resolve(name.span).and_then(|id| env.generics.get(&id))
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
                env.allow_domain = prev_domain;
                Ty::Record(map, open)
            }
            Type::Callable(signature) => {
                let prev_domain = std::mem::replace(&mut env.allow_domain, false);
                let out = Ty::Callable(Arc::new(self.callable(env, signature, false)));
                env.allow_domain = prev_domain;
                out
            }
            Type::TypeOf(expr) => {
                let mut shadow = env.clone();
                shadow.shadow = true;
                let ty = self.expr(&mut shadow, *expr, None);
                self.normalize(&ty)
            }
            Type::Unquote(expr) => {
                let mut local = env.clone();
                local.phase = Phase::TypeEval;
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
                if !env.allow_domain {
                    self.error(
                        Code::E0318,
                        node.span,
                        "closed type set is only valid as a generic domain bound or compile-time type value",
                    );
                    Ty::Unknown
                } else {
                    let evaluated: Vec<Ty> =
                        members.iter().map(|&m| self.type_expr(env, m)).collect();
                    Ty::make_domain(self.hir, evaluated)
                }
            }
            Type::Mapped {
                storage,
                pattern,
                iterable,
                field,
            } => self.mapped_record(env, storage, *pattern, *iterable, *field, node.span),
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
        meta_env.phase = Phase::MetaValue;
        let Some(iterable) = self.eval_root(&meta_env, iterable, !env.checking_type_template)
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
        let span = self.ast(env.file).ty(ty).span;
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

    pub(in crate::ty) fn named_type(&mut self, env: &mut Env, path: &syntax::Path) -> Ty {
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
                    | StdType::PanicReport
                    | StdType::PanicError => {}
                    StdType::Derived => return Ty::Draft(Box::new(arg0(self, env))),
                    StdType::KeyOf => {
                        self.error(
                            Code::E0306,
                            path.span,
                            "KeyOf is only valid as a static proof/check guard",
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
            return env
                .generics
                .get(&id)
                .and_then(|arg| match arg {
                    GenericValue::Type(ty) => Some(ty.clone()),
                    _ => None,
                })
                .unwrap_or(Ty::Param(id));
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
        if matches!(decl.definition, TypeDefinition::Function(_, _)) && self.is_bool_proof_tf(id) {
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
                if !self.resolving.insert(id) {
                    self.error(Code::E0313, path.span, "cyclic transparent type alias");
                    return Ty::Unknown;
                }
                local.allow_domain = true;
                let ty = self.type_expr(&mut local, *body);
                self.resolving.remove(&id);
                if matches!(ty, Ty::Domain(_)) && !env.allow_domain {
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
                if u64::try_from(self.stack.len()).unwrap_or(u64::MAX) >= self.budget.min(256) {
                    self.error(
                        Code::E0811,
                        path.span,
                        "type application exceeded the static step budget",
                    );
                    return Ty::Unknown;
                }
                let call_span = env.error_span.unwrap_or(path.span);
                let has_unresolved = arguments.iter().any(
                    |v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()),
                );
                self.stack.push(id);
                local.phase = Phase::TypeEval;
                local.caller_scope = Some(env.effective_scope());
                local.error_span = Some(call_span);
                let value = if local.shadow {
                    None
                } else {
                    match self.evaluate_static(&local, *body) {
                        Err(crate::ty::eval::Signal::Dependent(_)) if has_unresolved => None,
                        other => self.finish_eval_unrecorded(call_span, other, true),
                    }
                };
                self.stack.pop();
                match value {
                    Some(Value::Type(ty)) => {
                        if matches!(*ty, Ty::Domain(_)) && !env.allow_domain {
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

    pub(in crate::ty) fn adt(
        &self,
        id: DefinitionId,
        decl: &TypeDecl,
        arguments: Vec<GenericValue>,
    ) -> Ty {
        let def = self.hir.definition(id);
        let kind = match (&decl.definition, decl.kind) {
            (TypeDefinition::Sum(_), TypeKind::Opaque) => AdtKind::OpaqueSum,
            (TypeDefinition::Sum(_), _) => AdtKind::Sum,
            (_, TypeKind::Opaque) => AdtKind::Opaque,
            _ => AdtKind::Nominal,
        };
        Ty::Adt(Arc::new(Adt {
            definition: id,
            kind,
            pkg_opaque: decl.pkg_opaque,
            is_linear: decl.is_linear,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        }))
    }

    pub(in crate::ty) fn std_adt(&self, kind: StdType, arguments: Vec<GenericValue>) -> Ty {
        let Some(definition) = self.hir.std_type_id(kind) else {
            return Ty::Unknown;
        };
        let def = self.hir.definition(definition);
        let adt_kind = match kind {
            StdType::PanicReport | StdType::Set => AdtKind::Opaque,
            _ => AdtKind::Sum,
        };
        let pkg_opaque = def.stmt.is_some_and(|stmt| {
            matches!(
                &self.ast(def.name.span.file).stmt(stmt).value.kind,
                StmtKind::Type(decl) if decl.pkg_opaque
            )
        });
        Ty::Adt(Arc::new(Adt {
            definition,
            kind: adt_kind,
            pkg_opaque,
            is_linear: false,
            defining_scope: def.scope,
            visibility: def.visibility,
            arguments,
        }))
    }

    pub(in crate::ty) fn make_option(&self, inner: Ty) -> Ty {
        self.std_adt(StdType::Option, vec![GenericValue::Type(inner)])
    }

    pub(in crate::ty) fn make_result(&self, ok: Ty, err: Ty) -> Ty {
        self.std_adt(
            StdType::Result,
            vec![GenericValue::Type(ok), GenericValue::Type(err)],
        )
    }

    pub(in crate::ty) fn variant(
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
        if value.kind == AdtKind::OpaqueSum && !value.is_transparent_in(self.hir, env.scope) {
            self.error(Code::E0308, span, "opaque sum constructors are sealed");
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
}
