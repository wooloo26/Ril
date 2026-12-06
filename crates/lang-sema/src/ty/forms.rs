mod instantiate;
mod resolve;

use std::{collections::HashSet, sync::Arc};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{
    self, GenericArg, GenericParam, Member as Coordinate, Mode, StateKind, StmtKind, Type,
    TypeDecl, TypeDefinition, TypeKind,
};

use super::{
    AdtKind, Callable, GenericValue, Member, Parameter, Ty, Value,
    check::{Checker, Env, Phase, path_name, transform},
};

pub(in crate::ty) fn is_value_generic_param(param: &GenericParam) -> bool {
    param
        .name
        .value
        .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
}

pub(in crate::ty) fn partition_type_fn_params(
    params: &[GenericParam],
) -> (&[GenericParam], Option<&GenericParam>, &[GenericParam]) {
    let v = params
        .iter()
        .take_while(|p| is_value_generic_param(p))
        .count();
    if v == 0 {
        return (params, None, &[]);
    }
    let (value_params, type_params) = params.split_at(v);
    let Some((subject, trailing)) = value_params.split_first() else {
        return (type_params, None, &[]);
    };
    (type_params, Some(subject), trailing)
}

fn ty_mentions_any_param(ty: &Ty, params: &HashSet<DefinitionId>) -> bool {
    if params.is_empty() {
        return false;
    }
    let mut found = false;
    let _ = transform(ty, &mut |node| {
        if let Ty::Param(id) = node
            && params.contains(id)
        {
            found = true;
        }
        None
    });
    found
}

impl Checker<'_> {
    pub(super) fn nominal_fields(&self, env: &mut Env, declaration: &TypeDecl) {
        if declaration.kind != TypeKind::Alias
            && let TypeDefinition::Data(id) = declaration.definition
        {
            let node = self.ast(env.ctx.file).ty(id);
            if matches!(node.value, Type::Record { .. }) {
                env.flags.nominal_fields = Some(node.span);
            }
        }
    }

    pub(super) fn validate_defaults(&mut self, env: &Env, parameters: &[GenericParam]) {
        let mut started = false;
        for (index, parameter) in parameters.iter().enumerate() {
            if let Some(default) = &parameter.default {
                started = true;
                let span = match default {
                    GenericArg::Type(ty) => self.ast(env.ctx.file).ty(*ty).span,
                    GenericArg::Value(expr) => self.ast(env.ctx.file).expr(*expr).span,
                    GenericArg::Mode(_) => continue,
                    GenericArg::Effect(_, span) => *span,
                };
                let refs: HashSet<_> = self.hir.references_within(span).map(|(_, id)| id).collect();
                if parameters
                    .iter()
                    .skip(index)
                    .filter_map(|param| self.resolve(param.name.span))
                    .any(|id| refs.contains(&id))
                {
                    self.error(
                        Code::E0320,
                        span,
                        "default refers to itself or a subsequent generic parameter",
                    );
                }
            } else if started {
                self.error(
                    Code::E0316,
                    parameter.name.span,
                    "required generic parameter follows a default",
                );
            }
        }
    }

    pub(super) fn check_pure_default(&mut self, env: &Env, expr: syntax::ExprId, expected: &Ty) {
        let mut local = env.clone();
        local.clear_effects_seen();
        self.expect(&mut local, expr, expected);
        if local.has_effects_seen() {
            self.error(
                Code::E0409,
                self.ast(env.ctx.file).expr(expr).span,
                "default must be pure",
            );
        }
    }

    pub(super) fn check_guard(&mut self, env: &mut Env, guard: &syntax::Path, subject: &Ty) {
        if let Some(id) = self.hir.resolve_static_proof_guard(guard) {
            self.check_static_proof_guard(env, guard, id, subject);
        } else {
            self.error(
                Code::E0306,
                guard.span,
                "static proof guard must be a proof type function",
            );
        }
    }

    pub(in crate::ty) fn check_static_proof_guard(
        &mut self,
        env: &mut Env,
        guard: &syntax::Path,
        id: DefinitionId,
        subject: &Ty,
    ) {
        let angle_args: Vec<GenericArg> = guard
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();
        self.check_static_proof_args(env, id, &angle_args, guard.span, subject);
    }

    fn validate_static_proof_arg_expr(
        &mut self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
    ) -> bool {
        let node = self.ast(file).expr(expr);
        match &node.value {
            syntax::Expr::Literal(_) | syntax::Expr::Unit => true,
            syntax::Expr::Path(path) => {
                if let Some(seg) = path.segments.last() {
                    let mut ok = true;
                    for arg in &seg.arguments {
                        if let GenericArg::Value(arg_expr) = arg
                            && !self.validate_static_proof_arg_expr(file, *arg_expr)
                        {
                            ok = false;
                        }
                    }
                    ok
                } else {
                    true
                }
            }
            syntax::Expr::Unary { op, value } if matches!(op.value.as_str(), "-" | "!" | "~") => {
                self.validate_static_proof_arg_expr(file, *value)
            }
            syntax::Expr::Binary { left, op, right }
                if matches!(
                    op.value.as_str(),
                    "+" | "-"
                        | "*"
                        | "/"
                        | "%"
                        | "&"
                        | "|"
                        | "^"
                        | "<<"
                        | ">>"
                        | "=="
                        | "!="
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                        | "&&"
                        | "||"
                ) =>
            {
                let lhs_ok = self.validate_static_proof_arg_expr(file, *left);
                let rhs_ok = self.validate_static_proof_arg_expr(file, *right);
                lhs_ok && rhs_ok
            }
            syntax::Expr::Member {
                base,
                member: syntax::Member::Name(_) | syntax::Member::Index(_),
                safe: false,
            } => self.validate_static_proof_arg_expr(file, *base),
            syntax::Expr::Range { start, end, .. } => {
                if start.is_none() && end.is_none() {
                    self.error(
                        Code::E0120,
                        node.span,
                        "bare '..' is not a valid range in static proof",
                    );
                    return false;
                }
                let mut ok = true;
                if let Some(lo) = start
                    && !self.validate_static_proof_arg_expr(file, *lo)
                {
                    ok = false;
                }
                if let Some(hi) = end
                    && !self.validate_static_proof_arg_expr(file, *hi)
                {
                    ok = false;
                }
                ok
            }
            syntax::Expr::Call { callee, args, .. } => {
                let callee_expr = self.ast(file).expr(*callee);
                let callee_ok = if let syntax::Expr::Path(path) = &callee_expr.value
                    && let Some(id) = self.resolve(path.span)
                {
                    let def = self.hir.definition(id);
                    match def.kind {
                        lang_hir::DefinitionKind::Primitive(phase) => {
                            matches!(phase, lang_hir::PrimitivePhase::Static)
                        }
                        lang_hir::DefinitionKind::Function => self.is_meta_fn(id),
                        _ => false,
                    }
                } else {
                    false
                };
                if !callee_ok {
                    self.error(
                        Code::E0306,
                        callee_expr.span,
                        "only meta fn may be called in static proof arguments",
                    );
                    return false;
                }
                let args: Vec<_> = args.iter().map(|a| a.value).collect();
                let mut ok = true;
                for arg_expr in args {
                    if !self.validate_static_proof_arg_expr(file, arg_expr) {
                        ok = false;
                    }
                }
                ok
            }
            syntax::Expr::Closure { body, .. } => {
                let body = *body;
                self.validate_static_proof_arg_expr(file, body)
            }
            _ => {
                self.error(
                    Code::E0306,
                    node.span,
                    "static proof arguments in `<...>` must be pure expressions (literals, paths, projections, arithmetic, type functions, or meta fn calls)",
                );
                false
            }
        }
    }

    pub(in crate::ty) fn infer_range_proof_elem_ty(
        &mut self,
        env: &Env,
        start: Option<syntax::ExprId>,
        end: Option<syntax::ExprId>,
        hint: Option<&Ty>,
    ) -> Ty {
        if let Some(h) = hint {
            match self.normalize(h).erased_base() {
                Ty::F64 => return Ty::F64,
                Ty::Int => return Ty::Int,
                _ => {}
            }
        }
        let mut probe_env = env.clone();
        probe_env.ctx.phase = Phase::TypeEval;
        probe_env.flags.shadow = true;
        let saved = self.diagnostics.len();
        for bound in start.into_iter().chain(end) {
            let ty = self.expr(&mut probe_env, bound, None).erased_base();
            if ty == Ty::F64 {
                self.diagnostics.truncate(saved);
                return Ty::F64;
            }
            if ty == Ty::Int {
                self.diagnostics.truncate(saved);
                return Ty::Int;
            }
        }
        self.diagnostics.truncate(saved);
        Ty::Int
    }

    pub(in crate::ty) fn check_static_proof_args(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        angle_args: &[GenericArg],
        span: Span,
        subject: &Ty,
    ) {
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            self.error(
                Code::E0306,
                span,
                "static proof requires a predicate type function",
            );
            return;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def_file).ty(*ty_id).value,
                syntax::Type::Range { .. } | syntax::Type::Refined(..)
            )
        {
            let target_base = {
                let mut alias_env = Env::new(def_file, def.scope);
                self.type_expr(&mut alias_env, *ty_id).erased_base()
            };
            if !angle_args.is_empty() {
                self.error(
                    Code::E0340,
                    span,
                    "range or refinement alias guard does not accept extra arguments",
                );
            }
            self.require(env, span, subject, &target_base);
            return;
        }
        let (tf_params, tf_body_opt) = match &decl.definition {
            TypeDefinition::Function(params, body) => (params.clone(), Some(*body)),
            TypeDefinition::BuiltinFunction(params, _) => (params.clone(), None),
            _ => {
                self.error(
                    Code::E0306,
                    span,
                    "static proof requires a predicate type function",
                );
                return;
            }
        };
        if !self.is_bool_proof_tf(id) {
            self.error(
                Code::E0306,
                span,
                "static value proof requires a boolean-returning type function",
            );
            return;
        }
        let (type_params, Some(subject_param), trailing_params) =
            partition_type_fn_params(&tf_params)
        else {
            self.error(
                Code::E0306,
                span,
                "static value proof requires a type function with a value subject parameter",
            );
            return;
        };
        let mut tf_env = Env::new(def_file, def_scope);
        tf_env.ctx.phase = Phase::TypeEval;
        tf_env.ctx.caller_scope = Some(env.effective_scope());
        tf_env.ctx.error_span = Some(span);

        // Style A `<...>` argument order: trailing value args first, followed by optional explicit type args.
        let value_arg_count = angle_args.len().min(trailing_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        if explicit_type_args.len() > type_params.len() {
            self.error(Code::E0340, span, "too many arguments for static proof");
        }
        let mut subst = std::collections::HashMap::new();
        let mut type_param_ids = Vec::new();
        for (idx, tp) in type_params.iter().enumerate() {
            let Some(pid) = self.resolve(tp.name.span) else {
                continue;
            };
            let gv = if let Some(arg) = explicit_type_args.get(idx) {
                self.generic_argument(env, tp, arg, span)
            } else {
                GenericValue::Type(self.fresh())
            };
            subst.insert(pid, gv.clone());
            tf_env.generics_mut().values.insert(pid, gv);
            type_param_ids.push((idx, pid));
        }

        // Bind subject type (if it depends on an uninferred trailing type param via a
        // type function like `KeyType<C>`, `subject_param_ty` evaluates to `Ty::Unknown` here
        // and will be re-evaluated once trailing arguments resolve `tf_env.generics.values`).
        let subject_param_ty = self
            .value_generic_param_type(&mut tf_env, subject_param)
            .unwrap_or(Ty::Unknown);
        let subject_deferred = subject_param_ty == Ty::Unknown
            && (!subject_param.bound.is_empty() || !subject_param.guards.is_empty());
        if !subject_deferred {
            let expected_subject = super::check::substitute(&subject_param_ty, &subst);
            self.require(env, span, subject, &expected_subject);
        }

        // Bind trailing value arguments from `<...>`.
        for (idx, param) in trailing_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut tf_env, param)
                    .unwrap_or(Ty::Unknown);
                let expected_arg = super::check::substitute(&param_ty, &subst);
                match arg {
                    GenericArg::Value(arg_expr) => {
                        self.validate_static_proof_arg_expr(env.ctx.file, *arg_expr);
                        let arg_span = self.ast(env.ctx.file).expr(*arg_expr).span;
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        arg_env.clear_effects_seen();
                        let _ = self.expect(&mut arg_env, *arg_expr, &expected_arg);
                        if arg_env.has_effects_seen() {
                            self.error(
                                Code::E0409,
                                arg_span,
                                "static proof argument expression must be pure",
                            );
                        }
                    }
                    GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        let actual =
                            self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                        self.require(&arg_env, sub_path.span, &actual, &expected_arg);
                    }
                    GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_span)) =
                            self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        if let Some(actual) = self.type_fn_as_value_ty(env, sub_id) {
                            self.require(env, sub_span, &actual, &expected_arg);
                        } else {
                            self.error(
                                Code::E0314,
                                sub_span,
                                "expected value argument for static proof parameter",
                            );
                        }
                    }
                    _ => {
                        self.error(
                            Code::E0314,
                            span,
                            "expected value argument for static proof parameter",
                        );
                    }
                }
            } else if param.default.is_none() {
                self.error(Code::E0314, span, "missing required static proof argument");
            }
        }

        // Validate deduced type parameters (domain bounds & static checks like `T |> LenTarget`).
        for (idx, pid) in type_param_ids {
            let Some(tp) = type_params.get(idx) else {
                continue;
            };
            if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                let actual = self.normalize(actual);
                tf_env
                    .generics_mut()
                    .values
                    .insert(pid, GenericValue::Type(actual.clone()));
                if matches!(actual, Ty::Infer(_)) {
                    self.error(
                        Code::E0344,
                        span,
                        format!(
                            "could not infer type parameter {} of static proof {}",
                            tp.name.value, def.name.value
                        ),
                    );
                    continue;
                }
                self.check_domain_bound(env, &mut tf_env, tp, &actual, span);
                self.validate_static_checks(&mut tf_env, tp, &GenericValue::Type(actual), span);
            }
        }
        if subject_deferred {
            let subject_param_ty = self
                .value_generic_param_type(&mut tf_env, subject_param)
                .unwrap_or(Ty::Unknown);
            if subject_param_ty != Ty::Unknown {
                self.require(env, span, subject, &subject_param_ty);
            }
        }

        // Validate that the Type Function body returns `bool` (or `never`).
        if let Some(tf_body) = tf_body_opt {
            self.check_static_proof_shape(id, def_file, tf_body, span);
        }
    }

    pub(in crate::ty) fn check_where_proof(&mut self, env: &mut Env, path: &syntax::Path) {
        let Some(id) = self.hir.resolve_static_proof_guard(path) else {
            self.error(
                Code::E0306,
                path.span,
                "signature where proof requires a static proof type function",
            );
            return;
        };
        let span = path.span;
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else { return };
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            self.error(
                Code::E0306,
                span,
                "static proof requires a predicate type function",
            );
            return;
        };
        if let TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def_file).ty(*ty_id).value,
                syntax::Type::Range { .. } | syntax::Type::Refined(..)
            )
        {
            let target_base = {
                let mut alias_env = Env::new(def_file, def.scope);
                self.type_expr(&mut alias_env, *ty_id).erased_base()
            };
            let angle_args: Vec<GenericArg> = path
                .segments
                .last()
                .map(|s| s.arguments.clone())
                .unwrap_or_default();
            if angle_args.len() != 1 {
                self.error(
                    Code::E0340,
                    span,
                    "range or refinement alias in where clause expects 1 argument",
                );
            } else if let Some(GenericArg::Value(expr)) = angle_args.first() {
                let mut arg_env = env.clone();
                arg_env.flags.shadow = true;
                self.expect(&mut arg_env, *expr, &target_base);
            } else {
                self.error(
                    Code::E0306,
                    span,
                    "range or refinement alias argument must be a value",
                );
            }
            return;
        }
        let (tf_params, tf_body_opt) = match &decl.definition {
            TypeDefinition::Function(params, body) => (params.clone(), Some(*body)),
            TypeDefinition::BuiltinFunction(params, _) => (params.clone(), None),
            _ => {
                self.error(
                    Code::E0306,
                    span,
                    "static proof requires a predicate type function",
                );
                return;
            }
        };
        if !self.is_bool_proof_tf(id) {
            self.error(
                Code::E0306,
                span,
                "static value proof requires a boolean-returning type function",
            );
            return;
        }
        let (type_params, Some(subject_param), trailing_params) =
            partition_type_fn_params(&tf_params)
        else {
            self.error(
                Code::E0306,
                span,
                "static value proof requires a type function with a value parameter",
            );
            return;
        };
        let mut value_params = Vec::with_capacity(1 + trailing_params.len());
        value_params.push(subject_param);
        value_params.extend(trailing_params.iter());

        let angle_args: Vec<GenericArg> = path
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();

        let mut tf_env = Env::new(def_file, def_scope);
        tf_env.ctx.phase = Phase::TypeEval;
        tf_env.ctx.caller_scope = Some(env.effective_scope());
        tf_env.ctx.error_span = Some(span);

        let value_arg_count = angle_args.len().min(value_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        if explicit_type_args.len() > type_params.len() {
            self.error(Code::E0340, span, "too many arguments for static proof");
        }
        let mut subst = std::collections::HashMap::new();
        let mut type_param_ids = Vec::new();
        for (idx, tp) in type_params.iter().enumerate() {
            let Some(pid) = self.resolve(tp.name.span) else {
                continue;
            };
            let gv = if let Some(arg) = explicit_type_args.get(idx) {
                self.generic_argument(env, tp, arg, span)
            } else {
                GenericValue::Type(self.fresh())
            };
            subst.insert(pid, gv.clone());
            tf_env.generics_mut().values.insert(pid, gv);
            type_param_ids.push((idx, pid));
        }

        let mut deferred_checks: Vec<(usize, syntax::ExprId)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                match arg {
                    GenericArg::Value(arg_expr) => {
                        self.validate_static_proof_arg_expr(env.ctx.file, *arg_expr);
                        let arg_span = self.ast(env.ctx.file).expr(*arg_expr).span;
                        let param_ty = self
                            .value_generic_param_type(&mut tf_env, param)
                            .unwrap_or(Ty::Unknown);
                        if param_ty == Ty::Unknown
                            && (!param.bound.is_empty() || !param.guards.is_empty())
                        {
                            deferred_checks.push((idx, *arg_expr));
                            continue;
                        }
                        let expected_arg = super::check::substitute(&param_ty, &subst);
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        arg_env.clear_effects_seen();
                        let _ = self.expect(&mut arg_env, *arg_expr, &expected_arg);
                        if arg_env.has_effects_seen() {
                            self.error(
                                Code::E0409,
                                arg_span,
                                "static proof argument expression must be pure",
                            );
                        }
                    }
                    GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let param_ty = self
                            .value_generic_param_type(&mut tf_env, param)
                            .unwrap_or(Ty::Unknown);
                        let expected_arg = super::check::substitute(&param_ty, &subst);
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        let actual =
                            self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                        self.require(&arg_env, sub_path.span, &actual, &expected_arg);
                    }
                    GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_span)) =
                            self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let param_ty = self
                            .value_generic_param_type(&mut tf_env, param)
                            .unwrap_or(Ty::Unknown);
                        let expected_arg = super::check::substitute(&param_ty, &subst);
                        if let Some(actual) = self.type_fn_as_value_ty(env, sub_id) {
                            self.require(env, sub_span, &actual, &expected_arg);
                        } else {
                            self.error(
                                Code::E0314,
                                sub_span,
                                "expected value argument for static proof parameter",
                            );
                        }
                    }
                    _ => {
                        self.error(
                            Code::E0314,
                            span,
                            "expected value argument for static proof parameter",
                        );
                    }
                }
            } else if param.default.is_none() {
                self.error(Code::E0314, span, "missing required static proof argument");
            }
        }

        for (idx, pid) in type_param_ids {
            let Some(tp) = type_params.get(idx) else {
                continue;
            };
            if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                let actual = self.normalize(actual);
                tf_env
                    .generics_mut()
                    .values
                    .insert(pid, GenericValue::Type(actual.clone()));
                if matches!(actual, Ty::Infer(_)) {
                    self.error(
                        Code::E0344,
                        span,
                        format!(
                            "could not infer type parameter {} of static proof {}",
                            tp.name.value, def.name.value
                        ),
                    );
                    continue;
                }
                self.check_domain_bound(env, &mut tf_env, tp, &actual, span);
                self.validate_static_checks(&mut tf_env, tp, &GenericValue::Type(actual), span);
            }
        }

        for (idx, arg_expr) in deferred_checks {
            if let Some(param) = value_params.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut tf_env, param)
                    .unwrap_or(Ty::Unknown);
                if param_ty != Ty::Unknown {
                    let arg_span = self.ast(env.ctx.file).expr(arg_expr).span;
                    let mut arg_env = env.clone();
                    arg_env.flags.shadow = true;
                    arg_env.clear_effects_seen();
                    let _ = self.expect(&mut arg_env, arg_expr, &param_ty);
                    if arg_env.has_effects_seen() {
                        self.error(
                            Code::E0409,
                            arg_span,
                            "static proof argument expression must be pure",
                        );
                    }
                }
            }
        }

        if let Some(tf_body) = tf_body_opt {
            self.check_static_proof_shape(id, def_file, tf_body, span);
        }
    }

    pub(in crate::ty) fn ensure_type_fn_checked(&mut self, tf_id: DefinitionId) {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else { return };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return;
        };
        let TypeDefinition::Function(_, body) = decl.definition else {
            return;
        };
        let body_span = self.ast(file).expr(body).span;
        if !self.types.contains_key(&body_span) && self.guards.resolving.insert(tf_id) {
            let mut check_env = Env::new(file, def.scope);
            self.statement(&mut check_env, stmt, false);
            self.guards.resolving.remove(&tf_id);
        }
    }

    pub(in crate::ty) fn is_value_type_fn(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_value_type_fn_readonly(tf_id)
    }

    pub(in crate::ty) fn value_type_fn_in_type_arg(
        &self,
        file: lang_source::span::FileId,
        ty_id: syntax::TypeId,
    ) -> Option<(DefinitionId, syntax::Path)> {
        let Type::Named(path) = &self.ast(file).ty(ty_id).value else {
            return None;
        };
        if path
            .segments
            .last()
            .is_none_or(|seg| seg.arguments.is_empty())
        {
            return None;
        }
        let id = self.resolve(path.span)?;
        if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
            && self.is_value_type_fn_readonly(id)
        {
            Some((id, path.clone()))
        } else {
            None
        }
    }

    pub(in crate::ty) fn unapplied_type_fn_in_type_arg(
        &self,
        file: lang_source::span::FileId,
        ty_id: syntax::TypeId,
    ) -> Option<(DefinitionId, Span)> {
        let Type::Named(path) = &self.ast(file).ty(ty_id).value else {
            return None;
        };
        if !path
            .segments
            .last()
            .is_some_and(|seg| seg.arguments.is_empty())
        {
            return None;
        }
        let id = self.resolve(path.span)?;
        if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
            && self.is_value_type_fn_readonly(id)
        {
            Some((id, path.span))
        } else {
            None
        }
    }

    pub(in crate::ty) fn type_fn_as_value_ty(
        &mut self,
        env: &Env,
        tf_id: DefinitionId,
    ) -> Option<Ty> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return None;
        };
        match &decl.definition {
            TypeDefinition::Data(ty_id) if decl.kind == syntax::TypeKind::Alias => {
                match &self.ast(def_file).ty(*ty_id).value {
                    syntax::Type::Range { .. } | syntax::Type::Refined(..) => {
                        let mut alias_env = Env::new(def_file, def_scope);
                        let base = self.type_expr(&mut alias_env, *ty_id).erased_base();
                        Some(Ty::TypeFn {
                            params: vec![base],
                            result: Box::new(Ty::Bool),
                        })
                    }
                    _ => None,
                }
            }
            TypeDefinition::Function(params, body) => {
                if !self.is_value_type_fn(tf_id) {
                    return None;
                }
                let params = params.clone();
                let body = *body;
                let (type_params, Some(subject), trailing) = partition_type_fn_params(&params)
                else {
                    return None;
                };
                let mut tf_env = Env::new(def_file, def_scope);
                tf_env.ctx.phase = Phase::TypeEval;
                tf_env.ctx.caller_scope = Some(env.effective_scope());
                for tp in type_params {
                    if let Some(pid) = self.resolve(tp.name.span) {
                        tf_env
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(self.fresh()));
                    }
                }
                let mut param_tys = Vec::with_capacity(1 + trailing.len());
                param_tys.push(
                    self.value_generic_param_type(&mut tf_env, subject)
                        .unwrap_or(Ty::Unknown),
                );
                for p in trailing {
                    param_tys.push(
                        self.value_generic_param_type(&mut tf_env, p)
                            .unwrap_or(Ty::Unknown),
                    );
                }
                let body_span = self.ast(def_file).expr(body).span;
                let result = self
                    .types
                    .get(&body_span)
                    .map(|t| self.normalize(t))
                    .unwrap_or_else(|| {
                        if self.is_bool_proof_tf_readonly(tf_id) {
                            Ty::Bool
                        } else {
                            Ty::Unknown
                        }
                    });
                Some(Ty::TypeFn {
                    params: param_tys,
                    result: Box::new(result),
                })
            }
            TypeDefinition::BuiltinFunction(params, ret) => {
                let params = params.clone();
                let ret = *ret;
                let (type_params, Some(subject), trailing) = partition_type_fn_params(&params)
                else {
                    return None;
                };
                let mut tf_env = Env::new(def_file, def_scope);
                tf_env.ctx.phase = Phase::TypeEval;
                tf_env.ctx.caller_scope = Some(env.effective_scope());
                for tp in type_params {
                    if let Some(pid) = self.resolve(tp.name.span) {
                        tf_env
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(self.fresh()));
                    }
                }
                let mut param_tys = Vec::with_capacity(1 + trailing.len());
                param_tys.push(
                    self.value_generic_param_type(&mut tf_env, subject)
                        .unwrap_or(Ty::Unknown),
                );
                for p in trailing {
                    param_tys.push(
                        self.value_generic_param_type(&mut tf_env, p)
                            .unwrap_or(Ty::Unknown),
                    );
                }
                let result = self.type_expr(&mut tf_env, ret);
                Some(Ty::TypeFn {
                    params: param_tys,
                    result: Box::new(result),
                })
            }
            _ => None,
        }
    }

    pub(in crate::ty) fn is_type_transformer(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_type_transformer_readonly(tf_id)
    }

    pub(in crate::ty) fn is_type_transformer_readonly(&self, tf_id: DefinitionId) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return false;
        };
        if partition_type_fn_params(params).1.is_some() || params.is_empty() {
            return false;
        }
        let body_span = self.ast(file).expr(*body).span;
        if let Some(ty) = self.types.get(&body_span) {
            return matches!(self.normalize(ty), Ty::TypeValue(_));
        }
        self.expr_returns_quote(file, *body)
    }

    pub(in crate::ty) fn apply_type_transformer_pipe(
        &mut self,
        env: &mut Env,
        tf_id: DefinitionId,
        path: &syntax::Path,
        lhs_ty: Ty,
    ) -> Ty {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return Ty::Unknown;
        };
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Ty::Unknown;
        };
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return Ty::Unknown;
        };
        let params = params.clone();
        let body = *body;
        let Some((first_param, rest_params)) = params.split_first() else {
            self.error(
                Code::E0340,
                path.span,
                "type transformer requires at least one parameter",
            );
            return Ty::Unknown;
        };
        let angle_args: Vec<GenericArg> = path
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();
        if angle_args.len() > rest_params.len() {
            self.error(
                Code::E0340,
                path.span,
                "too many arguments for piped type function",
            );
            return Ty::Unknown;
        }
        let mut local = Env::new(def_file, def_scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(env.ctx.error_span.unwrap_or(path.span));
        local.generics_mut().domains = env.generics.domains.clone();
        let mut arguments = Vec::with_capacity(params.len());
        let first_val = GenericValue::Type(lhs_ty);
        if let Some(pid) = self.resolve(first_param.name.span) {
            local.generics_mut().values.insert(pid, first_val.clone());
        }
        arguments.push(first_val);
        for (idx, param) in rest_params.iter().enumerate() {
            let val = if let Some(arg) = angle_args.get(idx) {
                self.generic_argument(env, param, arg, path.span)
            } else if let Some(default) = &param.default {
                self.generic_argument(&mut local, param, default, path.span)
            } else {
                self.error(
                    Code::E0340,
                    path.span,
                    "missing argument for piped type function",
                );
                return Ty::Unknown;
            };
            if let Some(pid) = self.resolve(param.name.span) {
                local.generics_mut().values.insert(pid, val.clone());
            }
            arguments.push(val);
        }
        if arguments.iter().any(|v| {
            matches!(
                v,
                GenericValue::Type(Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
            )
        }) {
            return Ty::Unknown;
        }
        for (param, val) in params.iter().zip(&arguments) {
            self.validate_static_checks(&mut local, param, val, path.span);
        }
        if u64::try_from(self.guards.stack.len()).unwrap_or(u64::MAX) >= self.budget.min(256) {
            self.error(
                Code::E0811,
                path.span,
                "type application exceeded the static step budget",
            );
            return Ty::Unknown;
        }
        let call_span = env.ctx.error_span.unwrap_or(path.span);
        let has_unresolved = arguments
            .iter()
            .any(|v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()));
        self.guards.stack.push(tf_id);
        let value = if local.flags.shadow {
            None
        } else {
            match self.evaluate_static(&local, body) {
                Err(crate::ty::eval::Signal::Dependent(_)) if has_unresolved => None,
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

    pub(in crate::ty) fn apply_type_pipe_guards(
        &mut self,
        env: &mut Env,
        mut cur: Ty,
        guards: &[syntax::Path],
    ) -> (Ty, usize) {
        let mut consumed = 0usize;
        for path in guards {
            let Some(tf_id) = self.resolve(path.span) else {
                break;
            };
            if self.hir.definition(tf_id).kind != lang_hir::DefinitionKind::Type {
                break;
            }
            if self.is_type_transformer(tf_id) {
                cur = self.apply_type_transformer_pipe(env, tf_id, path, cur);
                consumed += 1;
            } else if self.is_type_guard(tf_id) {
                if !matches!(cur, Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
                    && !cur.has_unresolved_static_type()
                {
                    self.apply_static_check(env, path, &GenericValue::Type(cur.clone()), path.span);
                }
                consumed += 1;
            } else {
                break;
            }
        }
        (cur, consumed)
    }

    pub(in crate::ty) fn count_leading_type_pipe_guards(&self, guards: &[syntax::Path]) -> usize {
        let mut consumed = 0usize;
        for path in guards {
            let Some(tf_id) = self.resolve(path.span) else {
                break;
            };
            if self.hir.definition(tf_id).kind != lang_hir::DefinitionKind::Type {
                break;
            }
            if self.is_type_transformer_readonly(tf_id) || self.is_type_guard_readonly(tf_id) {
                consumed += 1;
            } else {
                break;
            }
        }
        consumed
    }

    pub(in crate::ty) fn is_type_guard(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_type_guard_readonly(tf_id)
    }

    pub(in crate::ty) fn is_type_guard_readonly(&self, tf_id: DefinitionId) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        let TypeDefinition::Function(params, body) = &decl.definition else {
            return false;
        };
        if partition_type_fn_params(params).1.is_some() {
            return false;
        }
        let body_span = self.ast(file).expr(*body).span;
        if let Some(ty) = self.types.get(&body_span) {
            return matches!(self.normalize(ty), Ty::Bool);
        }
        !self.expr_returns_quote(file, *body)
    }

    pub(in crate::ty) fn is_value_type_fn_readonly(&self, tf_id: DefinitionId) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        match &decl.definition {
            TypeDefinition::Data(ty_id)
                if decl.kind == syntax::TypeKind::Alias
                    && matches!(
                        self.ast(file).ty(*ty_id).value,
                        syntax::Type::Range { .. } | syntax::Type::Refined(..)
                    ) =>
            {
                true
            }
            TypeDefinition::BuiltinFunction(_, _) => true,
            TypeDefinition::Function(params, body) => {
                if partition_type_fn_params(params).1.is_none() {
                    return false;
                }
                let body_span = self.ast(file).expr(*body).span;
                if let Some(ty) = self.types.get(&body_span) {
                    let norm = self.normalize(ty);
                    return matches!(
                        norm,
                        Ty::Bool
                            | Ty::Int
                            | Ty::F64
                            | Ty::Str
                            | Ty::Bytes
                            | Ty::TypeFn { .. }
                            | Ty::Never
                    );
                }
                !self.expr_returns_quote(file, *body)
            }
            _ => false,
        }
    }

    pub(in crate::ty) fn is_bool_proof_tf(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_bool_proof_tf_readonly(tf_id)
    }

    pub(in crate::ty) fn is_bool_proof_tf_readonly(&self, tf_id: DefinitionId) -> bool {
        let def = self.hir.definition(tf_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(file).stmt(stmt).value.kind else {
            return false;
        };
        match &decl.definition {
            TypeDefinition::Data(ty_id)
                if decl.kind == syntax::TypeKind::Alias
                    && matches!(
                        self.ast(file).ty(*ty_id).value,
                        syntax::Type::Range { .. } | syntax::Type::Refined(..)
                    ) =>
            {
                true
            }
            TypeDefinition::BuiltinFunction(_, ret) => matches!(
                &self.ast(file).ty(*ret).value,
                syntax::Type::Named(p)
                    if p.segments.len() == 1
                        && p.segments.first().is_some_and(|s| s.name.value == "bool")
            ),
            TypeDefinition::Function(params, body) => {
                if partition_type_fn_params(params).1.is_none() {
                    return false;
                }
                let body_span = self.ast(file).expr(*body).span;
                if let Some(ty) = self.types.get(&body_span) {
                    return matches!(self.normalize(ty), Ty::Bool | Ty::Never);
                }
                !self.expr_returns_quote(file, *body)
            }
            _ => false,
        }
    }

    fn expr_returns_quote(&self, file: lang_source::span::FileId, expr: syntax::ExprId) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            syntax::Expr::Quote(_) => true,
            syntax::Expr::Block { statements, .. } => statements
                .last()
                .and_then(|&s| match ast.stmt(s).value.kind {
                    StmtKind::Expr(tail) => Some(self.expr_returns_quote(file, tail)),
                    _ => None,
                })
                .unwrap_or(false),
            syntax::Expr::If { yes, no, .. } => {
                self.expr_returns_quote(file, *yes)
                    || no.is_some_and(|e| self.expr_returns_quote(file, e))
            }
            syntax::Expr::Match { arms, .. } => {
                arms.iter().any(|a| self.expr_returns_quote(file, a.body))
            }
            syntax::Expr::GuardMatch { arms, .. } => arms.iter().any(|a| match a {
                syntax::GuardArm::Wildcard(b) | syntax::GuardArm::Cond { body: b, .. } => {
                    self.expr_returns_quote(file, *b)
                }
            }),
            _ => false,
        }
    }

    fn check_static_proof_shape(
        &mut self,
        tf_id: DefinitionId,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        report_span: Span,
    ) {
        self.ensure_type_fn_checked(tf_id);
        let body_span = self.ast(file).expr(expr).span;
        let ty = self
            .types
            .get(&body_span)
            .cloned()
            .map(|t| self.normalize(&t));
        match ty {
            Some(Ty::Bool | Ty::Never | Ty::Unknown) => {}
            _ => {
                self.error(
                    Code::E0306,
                    report_span,
                    "static value proof must return `bool`",
                );
            }
        }
    }

    pub(in crate::ty) fn resolve_domain_bound(
        &mut self,
        env: &mut Env,
        bound: &[syntax::TypeId],
    ) -> Option<Vec<Ty>> {
        if bound.is_empty() {
            return None;
        }
        let prev_open = env.flags.allow_open_record;
        let prev_domain = env.flags.allow_domain;
        env.flags.allow_open_record = true;
        env.flags.allow_domain = true;
        let mut flat = Vec::new();
        for &ty_id in bound {
            let ty = self.type_expr(env, ty_id);
            let norm = self.normalize(&ty);
            match norm {
                Ty::Domain(members) => {
                    for m in members {
                        if !matches!(m, Ty::Never) && !flat.contains(&m) {
                            flat.push(m);
                        }
                    }
                }
                Ty::Never => {}
                other => {
                    if !flat.contains(&other) {
                        flat.push(other);
                    }
                }
            }
        }
        env.flags.allow_open_record = prev_open;
        env.flags.allow_domain = prev_domain;
        Some(flat)
    }

    pub(in crate::ty) fn check_domain_bound(
        &mut self,
        caller: &Env,
        local: &mut Env,
        param: &GenericParam,
        actual: &Ty,
        span: Span,
    ) {
        let Some(domain) = self.resolve_domain_bound(local, &param.bound) else {
            return;
        };
        if domain.iter().any(|ty| matches!(ty, Ty::Unknown)) {
            // Dependent bound (e.g. `To: NextState<From>`) where an earlier parameter is still
            // abstract `Ty::Param`. If `actual` is itself a dependent parameter, defer to concrete
            // specialization; otherwise universally check against every member of the abstract
            // parameter's finite domain.
            if let Ty::Param(actual_id) = actual
                && caller
                    .generics
                    .dependent_bounds
                    .iter()
                    .any(|(dep_id, _)| dep_id == actual_id)
            {
                return;
            }
            let abstract_deps: Vec<(DefinitionId, Vec<Ty>)> = local
                .generics
                .values
                .iter()
                .filter_map(|(&k, v)| match v {
                    GenericValue::Type(Ty::Param(cid)) => {
                        let dom = caller.generics.domains.get(cid)?;
                        (!dom.is_empty() && dom.len() <= 16).then(|| (k, dom.clone()))
                    }
                    _ => None,
                })
                .collect();
            if let [(dep_key, dep_members)] = abstract_deps.as_slice() {
                for member in dep_members {
                    let mut inst_local = local.clone();
                    inst_local
                        .generics_mut()
                        .values
                        .insert(*dep_key, GenericValue::Type(member.clone()));
                    if let Some(inst_dom) = self.resolve_domain_bound(&mut inst_local, &param.bound)
                        && !inst_dom.iter().any(|t| matches!(t, Ty::Unknown))
                        && !self.domain_allows(caller, &inst_dom, actual)
                    {
                        self.error(
                            Code::E0306,
                            span,
                            format!(
                                "{} does not satisfy the domain of {}",
                                actual.display(self.hir),
                                param.name.value
                            ),
                        );
                        return;
                    }
                }
            }
            return;
        }
        if !self.domain_allows(caller, &domain, actual) {
            self.error(
                Code::E0306,
                span,
                format!(
                    "{} does not satisfy the domain of {}",
                    actual.display(self.hir),
                    param.name.value
                ),
            );
        }
    }

    fn domain_allows(&mut self, caller: &Env, domain: &[Ty], actual: &Ty) -> bool {
        if domain.iter().any(|ty| {
            matches!(ty, Ty::TypeValue(None))
                || matches!(
                    ty,
                    Ty::Adt(adt)
                        if matches!(
                            self.hir.std_type(adt.definition),
                            Some(lang_hir::StdType::Slot | lang_hir::StdType::Access)
                        )
                )
        }) {
            return true;
        }
        match actual {
            Ty::Infer(_) | Ty::Unknown => true,
            Ty::Param(id) => caller
                .generics
                .domains
                .get(id)
                .is_some_and(|actual_domain| {
                    actual_domain
                        .iter()
                        .all(|a| domain.iter().any(|ok| self.fits(caller, a, ok)))
                }),
            _ => domain.iter().any(|ok| self.fits(caller, actual, ok)),
        }
    }

    pub(super) fn generic_env(&mut self, env: &mut Env, params: &[GenericParam]) {
        // Pass 1: register non-value (type/mode) parameter domains first so leading
        // value parameters (Style A) may reference trailing type parameters.
        for param in params {
            if is_value_generic_param(param) {
                continue;
            }
            if let Some(id) = self.resolve(param.name.span)
                && !env.generics.values.contains_key(&id)
                && let Some(domain) = self.resolve_domain_bound(env, &param.bound)
            {
                if domain.iter().any(|ty| matches!(ty, Ty::Unknown)) {
                    env.generics_mut()
                        .dependent_bounds
                        .push((id, param.bound.clone()));
                    // Compute conservative union over earlier finite-domain parameters so
                    // downstream ADT bounds (e.g. `Conn<To>` where `To: NextState<From>`)
                    // know the upper bound of `To`.
                    let finite_prev: Vec<(DefinitionId, Vec<Ty>)> = env
                        .generics
                        .domains
                        .iter()
                        .filter(|(_, d)| !d.is_empty() && d.len() <= 16)
                        .map(|(&k, d)| (k, d.clone()))
                        .collect();
                    if let [(prev_id, prev_members)] = finite_prev.as_slice() {
                        let mut union = Vec::new();
                        let mut all_resolved = true;
                        for member in prev_members {
                            let mut probe = env.clone();
                            probe
                                .generics_mut()
                                .values
                                .insert(*prev_id, GenericValue::Type(member.clone()));
                            if let Some(sub) = self.resolve_domain_bound(&mut probe, &param.bound) {
                                if sub.iter().any(|t| matches!(t, Ty::Unknown)) {
                                    all_resolved = false;
                                    break;
                                }
                                for item in sub {
                                    if !union.contains(&item) {
                                        union.push(item);
                                    }
                                }
                            }
                        }
                        if all_resolved {
                            env.generics_mut().domains.insert(id, union);
                        }
                    }
                } else {
                    env.generics_mut().domains.insert(id, domain);
                }
            }
        }
        // Pass 2: resolve value parameter types (explicit `: Type` or omitted base type from leading `|> Proof`).
        let mut unresolved = Vec::new();
        for param in params {
            if !is_value_generic_param(param) {
                continue;
            }
            if let Some(&ty_id) = param.bound.first() {
                let base = self.type_expr(env, ty_id);
                let (ty, _) = self.apply_type_pipe_guards(env, base, &param.guards);
                if let Some(id) = self.resolve(param.name.span) {
                    self.bindings.insert(id, ty);
                }
            } else {
                unresolved.push(param);
            }
        }
        for param in unresolved {
            let ty = if let Some(guard) = param.guards.first() {
                if let Some(inferred) = self.value_generic_param_type(env, param) {
                    inferred
                } else {
                    self.error(
                        Code::E0344,
                        guard.span,
                        "first static proof does not uniquely determine the value parameter type; write the explicit type before '|>'",
                    );
                    Ty::Unknown
                }
            } else {
                self.error(
                    Code::E0544,
                    param.name.span,
                    "static value parameter needs a type or leading static proof",
                );
                Ty::Unknown
            };
            if let Some(id) = self.resolve(param.name.span) {
                self.bindings.insert(id, ty);
            }
        }
    }

    pub(super) fn state_clauses_from_obligations(
        &mut self,
        env: &mut Env,
        obligations: &syntax::Obligations,
    ) -> Vec<String> {
        let mut state = Vec::new();
        for clause in &obligations.state {
            let name = match clause.kind {
                StateKind::Share => "^mut",
                StateKind::Capture => "capture",
                StateKind::Environment => "up",
                StateKind::Return => "return",
            };
            if clause.bindings.is_empty() {
                state.push(name.into());
            } else {
                let bindings = clause
                    .bindings
                    .iter()
                    .map(|(storage, path)| {
                        let mode = super::mode_name(self.member_mode(env, storage));
                        let name = path_name(path);
                        if mode.is_empty() {
                            name
                        } else if name.is_empty() {
                            mode.into()
                        } else {
                            format!("{mode} {name}")
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                state.push(format!("{name}({bindings})"));
            }
        }
        state
    }

    pub(super) fn callable(
        &mut self,
        env: &mut Env,
        signature: &syntax::Signature,
        named: bool,
    ) -> Callable {
        // Read the complete signature before deciding which mode parameters
        // are in scope for a nested callable type.
        // 2-pass parameter resolution so proof-guarded parameters (e.g., `k |> In<m>` or
        // `i |> InBounds<xs>`) can reference sibling parameters even when declared earlier.
        let enclosing = env.flags.mode_scope.take();
        let mut resolved_tys: Vec<Option<Ty>> = vec![None; signature.params.len()];
        let mut saved_bindings: Vec<(DefinitionId, Option<Ty>)> = Vec::new();
        for (idx, param) in signature.params.iter().enumerate() {
            if let Some(ty_id) = param.ty {
                if param.name.is_some() {
                    self.reject_colon_refinement_or_range(env, ty_id);
                }
                let prev_open = env.flags.allow_open_record;
                env.flags.allow_open_record = named;
                let base_resolved = self.type_expr(env, ty_id);
                let (resolved, _) = self.apply_type_pipe_guards(env, base_resolved, &param.guards);
                env.flags.allow_open_record = prev_open;
                if let Some(name) = &param.name
                    && let Some(pid) = self.resolve(name.span)
                {
                    let prev = self.bindings.insert(pid, resolved.clone());
                    saved_bindings.push((pid, prev));
                }
                if let Some(slot) = resolved_tys.get_mut(idx) {
                    *slot = Some(resolved);
                }
            }
        }
        for (idx, param) in signature.params.iter().enumerate() {
            if resolved_tys.get(idx).and_then(Option::as_ref).is_some() {
                continue;
            }
            let resolved = if let Some(guard) = param.guards.first() {
                self.guard_parameter(env, guard)
            } else {
                if named && let Some(name) = &param.name {
                    self.error(
                        Code::E0544,
                        name.span,
                        "named parameter needs a type or a first guard",
                    );
                }
                self.fresh()
            };
            if let Some(name) = &param.name
                && let Some(pid) = self.resolve(name.span)
            {
                let prev = self.bindings.insert(pid, resolved.clone());
                saved_bindings.push((pid, prev));
            }
            if let Some(slot) = resolved_tys.get_mut(idx) {
                *slot = Some(resolved);
            }
        }
        let result_span = signature.result.map_or_else(
            || {
                signature
                    .guards
                    .first()
                    .map_or(signature.arrow_span, |g| g.span)
            },
            |ty| self.ast(env.ctx.file).ty(ty).span,
        );
        let params: Vec<_> = signature
            .params
            .iter()
            .zip(resolved_tys)
            .map(|(param, ty_opt)| {
                let ty = ty_opt.unwrap_or(Ty::Unknown);
                if param.is_meta {
                    self.declare_meta_key(env, param);
                }
                let is_ctl = self.is_ctl_ty(env, &ty);
                let is_linear_root = self.is_linear_root_ty(env, &ty);
                let is_user_linear = is_linear_root && !is_ctl;
                if matches!(param.mode, Mode::Ref | Mode::Mut | Mode::Shared)
                    && (is_ctl
                        || (is_user_linear && param.mode == Mode::Shared)
                        || (!is_user_linear && self.is_value_ty(env, &ty)))
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0401,
                        span,
                        if is_ctl {
                            "ctl continuation is linear and cannot carry an access mode"
                        } else if is_user_linear {
                            "linear type cannot carry shared ^mut access"
                        } else {
                            "value-type parameter cannot carry live access"
                        },
                    );
                }
                if param.mode == Mode::New && is_linear_root {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0411,
                        span,
                        if is_ctl {
                            "ctl continuation is linear and does not use new mode"
                        } else {
                            "linear type does not use new mode"
                        },
                    );
                }
                if param.mode == Mode::Via && (self.is_value_only_ty(env, &ty) || is_linear_root) {
                    let span = param.name.as_ref().map_or_else(
                        || {
                            param
                                .ty
                                .map_or(result_span, |ty| self.ast(env.ctx.file).ty(ty).span)
                        },
                        |name| name.span,
                    );
                    self.error(
                        Code::E0550,
                        span,
                        if is_ctl {
                            "via is invalid on a mode-free ctl continuation parameter"
                        } else if is_user_linear {
                            "via is invalid on a linear parameter"
                        } else {
                            "via is redundant on a value-type parameter"
                        },
                    );
                }
                if named && ty.contains_type_fn() && env.ctx.phase != Phase::TypeEval {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0810,
                        span,
                        "type function type 'type(...) -> ...' is only valid in the static type layer",
                    );
                }
                if named
                    && !param.is_meta
                    && env.ctx.phase == Phase::Runtime
                    && ty.contains_type_value()
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0816,
                        span,
                        "runtime parameter cannot contain a type value",
                    );
                }
                if param.default.is_some()
                    && matches!(param.mode, Mode::Mut | Mode::Shared | Mode::New | Mode::Via)
                {
                    let span = param.name.as_ref().map_or(result_span, |name| name.span);
                    self.error(
                        Code::E0404,
                        span,
                        "a writable, new, or mode-inferred parameter cannot have a default",
                    );
                }
                Parameter {
                    label: param
                        .name
                        .as_ref()
                        .map(|name| name.value.clone())
                        .filter(|name| name != "_"),
                    mode: param.mode,
                    ty,
                    optional: param.default.is_some(),
                    is_meta: param.is_meta,
                }
            })
            .collect();
        let (result, ret_consumed) = match signature.result {
            Some(ty) => {
                let base = self.type_expr(env, ty);
                self.apply_type_pipe_guards(env, base, &signature.guards)
            }
            None => (
                if let Some(guard) = signature.guards.first() {
                    self.guard_return(env, guard)
                } else {
                    self.error(
                        Code::E0544,
                        signature.arrow_span,
                        "return type requires a type or leading static proof",
                    );
                    Ty::Unknown
                },
                0,
            ),
        };
        if !named {
            let result_norm = self.normalize(&result);
            let check_subject = if let Ty::Adt(adt) = &result_norm
                && (result_norm.is_option(self.hir) || result_norm.is_result(self.hir))
                && let Some(crate::ty::GenericValue::Type(inner)) = adt.arguments.first()
            {
                inner.clone()
            } else {
                result_norm
            };
            for guard in signature.guards.get(ret_consumed..).unwrap_or(&[]) {
                self.check_guard(env, guard, &check_subject);
            }
            for wp in &signature.where_proofs {
                self.check_where_pred(env, &wp.pred);
            }
            self.validate_implicit_indices(env.ctx.file, signature);
        }
        let (preconditions, postconditions) =
            self.export_signature_proofs(env.ctx.file, signature, &result);
        for (pid, prev) in saved_bindings.into_iter().rev() {
            if let Some(old) = prev {
                self.bindings.insert(pid, old);
            } else {
                self.bindings.remove(&pid);
            }
        }
        env.flags.mode_scope = enclosing;
        let effect_row = self.effect_row_from_paths(env, &signature.obligations.effects);
        let effects = effect_row.concrete;
        let effect_vars = effect_row.vars;
        let effect_infers = effect_row.infers;
        let state = self.state_clauses_from_obligations(env, &signature.obligations);
        if !named && signature.is_ctl && env.ctx.phase != Phase::Runtime && !env.flags.shadow {
            self.error(
                Code::E0810,
                result_span,
                "ctl(...) continuation types are prohibited in static evaluation",
            );
        }
        if matches!(signature.result_mode, Mode::New | Mode::Ref | Mode::Shared)
            && self.is_linear_root_ty(env, &result)
        {
            self.error(
                Code::E0546,
                result_span,
                "linear type cannot carry a return access mode",
            );
        }
        let callable = Callable {
            is_ctl: !named && signature.is_ctl,
            parameters: params,
            result,
            result_mode: signature.result_mode,
            effects,
            effect_vars,
            effect_infers,
            open_effects: signature.obligations.open_effects || effect_row.open,
            direct_open_effects: signature.obligations.direct_open_effects
                || effect_row.direct_open,
            state,
            open_state: signature.obligations.open_state,
            preconditions,
            postconditions,
        };
        if let Some(enclosing) = enclosing {
            let template = callable.has_via_inputs() || enclosing && !named;
            if signature.result_mode == Mode::Infer && !template {
                self.error(
                    Code::E0412,
                    result_span,
                    "infer requires a via input in scope",
                );
            }
            for (syntax, param) in signature.params.iter().zip(&callable.parameters) {
                let span = syntax
                    .ty
                    .map_or(result_span, |ty| self.ast(env.ctx.file).ty(ty).span);
                self.check_nested_callable_modes(&param.ty, template, span);
            }
            self.check_nested_callable_modes(&callable.result, template, result_span);
        }
        callable
    }

    fn check_nested_callable_modes(&mut self, ty: &Ty, enclosing: bool, span: Span) {
        transform(ty, &mut |ty| {
            let Ty::Callable(callable) = ty else {
                return None;
            };
            let template = enclosing || callable.has_via_inputs();
            if callable.result_mode == Mode::Infer && !template {
                self.error(Code::E0412, span, "infer requires a via input in scope");
            }
            for param in &callable.parameters {
                self.check_nested_callable_modes(&param.ty, template, span);
            }
            self.check_nested_callable_modes(&callable.result, template, span);
            Some(Ty::Unknown)
        });
    }

    pub(in crate::ty) fn value_generic_param_type(
        &mut self,
        env: &mut Env,
        param: &GenericParam,
    ) -> Option<Ty> {
        if let Some(&ty_id) = param.bound.first() {
            let base = self.type_expr(env, ty_id);
            let (resolved, _) = self.apply_type_pipe_guards(env, base, &param.guards);
            return Some(resolved);
        }
        let guard = param.guards.first()?;
        let id = self.hir.resolve_static_proof_guard(guard)?;
        let angle_args: Vec<GenericArg> = guard
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();
        self.static_proof_subject_type(env, id, &angle_args, guard.span)
    }

    fn guard_parameter(&mut self, env: &Env, guard: &syntax::Path) -> Ty {
        let node_span = guard.span;
        if let Some(id) = self.hir.resolve_static_proof_guard(guard) {
            let angle_args: Vec<GenericArg> = guard
                .segments
                .last()
                .map(|s| s.arguments.clone())
                .unwrap_or_default();
            if let Some(inferred) = self.static_proof_subject_type(env, id, &angle_args, node_span)
            {
                return inferred;
            }
        }
        self.error(
            Code::E0344,
            node_span,
            "first static proof does not uniquely determine the parameter type; write the explicit type before '|>'",
        );
        Ty::Unknown
    }

    pub(in crate::ty) fn guard_return(&mut self, env: &Env, guard: &syntax::Path) -> Ty {
        let node_span = guard.span;
        if let Some(id) = self.hir.resolve_static_proof_guard(guard) {
            let angle_args: Vec<GenericArg> = guard
                .segments
                .last()
                .map(|s| s.arguments.clone())
                .unwrap_or_default();
            if let Some(inferred) = self.static_proof_subject_type(env, id, &angle_args, node_span)
            {
                return inferred;
            }
        }
        self.error(
            Code::E0344,
            node_span,
            "first static proof does not uniquely determine the return type; write the explicit type before '|>'",
        );
        Ty::Unknown
    }

    pub(in crate::ty) fn static_proof_subject_type(
        &mut self,
        env: &Env,
        id: DefinitionId,
        angle_args: &[GenericArg],
        span: Span,
    ) -> Option<Ty> {
        if !self.guards.resolving.insert(id) {
            return None;
        }
        let result = (|| {
            let def = self.hir.definition(id);
            let stmt = def.stmt?;
            let def_file = def.name.span.file;
            let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
                return None;
            };
            if let TypeDefinition::Data(ty_id) = &decl.definition
                && decl.kind == syntax::TypeKind::Alias
            {
                match &self.ast(def_file).ty(*ty_id).value {
                    syntax::Type::Range { .. } | syntax::Type::Refined(..) => {
                        let mut alias_env = Env::new(def_file, def.scope);
                        let resolved = self.type_expr(&mut alias_env, *ty_id);
                        return Some(resolved.erased_base());
                    }
                    _ => {}
                }
            }
            let tf_params = match &decl.definition {
                TypeDefinition::Function(tf_params, _)
                | TypeDefinition::BuiltinFunction(tf_params, _) => tf_params.clone(),
                _ => return None,
            };
            let (type_params, Some(subject_param), trailing_params) =
                partition_type_fn_params(&tf_params)
            else {
                return None;
            };
            let mut tf_env = Env::new(def_file, def.scope);
            tf_env.ctx.phase = Phase::TypeEval;
            tf_env.ctx.caller_scope = Some(env.effective_scope());
            let mut caller_env = env.clone();
            caller_env.flags.shadow = true;
            let value_arg_count = angle_args.len().min(trailing_params.len());
            let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
            let mut subst = std::collections::HashMap::new();
            let mut type_param_ids = Vec::new();
            for (idx, tp) in type_params.iter().enumerate() {
                let Some(pid) = self.resolve(tp.name.span) else {
                    continue;
                };
                let gv = if let Some(arg) = explicit_type_args.get(idx) {
                    self.generic_argument(&mut caller_env, tp, arg, span)
                } else {
                    GenericValue::Type(self.fresh())
                };
                subst.insert(pid, gv.clone());
                tf_env.generics_mut().values.insert(pid, gv);
                type_param_ids.push(pid);
            }
            // Match trailing value arguments (e.g., `m` in `In<m>`, `0..n` in `In<0..n>`,
            // `Nat` in `In<Nat>`, or `xs` in `InBounds<xs>`) so trailing type parameters
            // like `Target` or `C` can be deduced.
            for (idx, param) in trailing_params.iter().enumerate() {
                if let Some(arg) = angle_args.get(idx) {
                    let param_ty = self
                        .value_generic_param_type(&mut tf_env, param)
                        .unwrap_or(Ty::Unknown);
                    let expected_arg = super::check::substitute(&param_ty, &subst);
                    match arg {
                        GenericArg::Value(arg_expr) => {
                            let mut arg_env = caller_env.clone();
                            arg_env.ctx.phase = Phase::TypeEval;
                            arg_env.flags.shadow = true;
                            let _ = self.expect(&mut arg_env, *arg_expr, &expected_arg);
                        }
                        GenericArg::Type(ty_id)
                            if let Some((sub_id, _)) =
                                self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                        {
                            if let Some(actual) = self.type_fn_as_value_ty(&caller_env, sub_id) {
                                let _ = self.fits(&caller_env, &actual, &expected_arg);
                            }
                        }
                        GenericArg::Type(ty_id)
                            if let Some((sub_id, sub_path)) =
                                self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                        {
                            let mut arg_env = caller_env.clone();
                            arg_env.ctx.phase = Phase::TypeEval;
                            arg_env.flags.shadow = true;
                            let actual =
                                self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                            let _ = self.fits(&arg_env, &actual, &expected_arg);
                        }
                        _ => {}
                    }
                }
            }
            let mut unbound = HashSet::new();
            for pid in type_param_ids {
                if let Some(GenericValue::Type(actual)) = subst.get(&pid) {
                    let norm = self.normalize(actual);
                    if matches!(norm, Ty::Infer(_)) {
                        unbound.insert(pid);
                    } else {
                        tf_env
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(norm));
                    }
                }
            }
            let ty = self.value_generic_param_type(&mut tf_env, subject_param)?;
            let ty = self.normalize(&ty);
            if ty == Ty::Unknown
                || matches!(ty, Ty::Infer(_) | Ty::Domain(_))
                || ty_mentions_any_param(&ty, &unbound)
            {
                None
            } else {
                Some(ty)
            }
        })();
        self.guards.resolving.remove(&id);
        result
    }

    pub(super) fn project(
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
                AdtKind::Opaque | AdtKind::OpaqueSum
                    if !adt.is_transparent_in(self.hir, env.ctx.scope) =>
                {
                    self.error(Code::E0308, span, "opaque representation is sealed");
                    return Ty::Unknown;
                }
                AdtKind::Nominal | AdtKind::Opaque => {
                    if let Some(rep) = self.representation(env, adt) {
                        ty = rep;
                    }
                }
                AdtKind::Sum | AdtKind::OpaqueSum if type_level => {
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
            (Ty::Draft(inner), _) => self.project(env, field, inner, span, type_level),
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
            (Ty::Record(..) | Ty::Tuple(_), None) if env.flags.checking_type_template => {
                Ty::Unknown
            }
            (Ty::Record(..) | Ty::Tuple(_), None) => {
                self.error(Code::E0324, span, "projection coordinate must be static");
                Ty::Unknown
            }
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

    pub(super) fn declare_meta_key(&mut self, env: &mut Env, parameter: &syntax::Parameter) {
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
        self.resolve(path.span)
            .is_some_and(|id| self.hir.std_type(id) == Some(lang_hir::StdType::KeyOf))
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
                    || adt.kind == AdtKind::Opaque
                        && adt.is_transparent_in(self.hir, env.effective_scope()) =>
            {
                self.representation(env, &adt)
                    .is_some_and(|ty| self.has_key(env, &ty, key))
            }
            (Ty::Unknown | Ty::Infer(_), _) => true,
            _ => false,
        }
    }

    pub(super) fn specialize_projections(&mut self, env: &mut Env, ty: &Ty, span: Span) -> Ty {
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

    pub(in crate::ty) fn is_must_consume_ty(&mut self, env: &Env, ty: &Ty) -> bool {
        self.is_must_consume_ty_inner(env, ty)
    }

    fn is_must_consume_ty_inner(&mut self, env: &Env, ty: &Ty) -> bool {
        match self.normalize(ty) {
            Ty::Callable(c) => c.is_ctl,
            Ty::Array(member) => self.is_must_consume_ty_inner(env, &member.ty),
            Ty::Map(key, member) => {
                self.is_must_consume_ty_inner(env, &key)
                    || self.is_must_consume_ty_inner(env, &member.ty)
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.is_must_consume_ty_inner(env, &item.ty)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|field| self.is_must_consume_ty_inner(env, &field.ty)),
            Ty::Adt(adt) => {
                if adt.is_linear {
                    return true;
                }
                if self
                    .guards
                    .must_consume_active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !super::nested_type_argument(outer, &adt))
                {
                    return false;
                }
                self.guards.must_consume_active.push(Arc::clone(&adt));
                let result = if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                    self.sum_variants(&adt)
                        .values()
                        .flatten()
                        .any(|payload| self.is_must_consume_ty_inner(env, payload))
                } else {
                    self.representation(env, &adt)
                        .is_some_and(|rep| self.is_must_consume_ty_inner(env, &rep))
                };
                self.guards.must_consume_active.pop();
                result
            }
            _ => false,
        }
    }

    pub(super) fn eligible_key(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        let immutable = |m: &Member| m.mode == super::MemberMode::PLAIN;
        match self.normalize(ty) {
            Ty::F64 | Ty::Callable(_) | Ty::Draft(_) | Ty::TypeValue(_) => false,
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
                } else if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                    self.sum_variants(&adt)
                        .values()
                        .flatten()
                        .all(|payload| self.eligible_key(env, payload, seen))
                } else {
                    self.representation(env, &adt)
                        .is_none_or(|ty| self.eligible_key(env, &ty, seen))
                };
                seen.remove(&adt.definition);
                result
            }
            _ => true,
        }
    }

    pub(super) fn meta_exportable(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match self.normalize(ty) {
            Ty::Callable(_) | Ty::Draft(_) | Ty::TypeValue(_) => false,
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
                let result = if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                    self.sum_variants(&adt)
                        .values()
                        .flatten()
                        .all(|payload| self.meta_exportable(env, payload, seen))
                } else {
                    self.representation(env, &adt)
                        .is_none_or(|ty| self.meta_exportable(env, &ty, seen))
                };
                seen.remove(&adt.definition);
                result
            }
            Ty::Refined(base, _) => self.meta_exportable(env, &base, seen),
            _ => true,
        }
    }

    pub(in crate::ty) fn check_where_pred(&mut self, env: &mut Env, pred: &syntax::RefinementPred) {
        match pred {
            syntax::RefinementPred::Named(path) => self.check_where_proof(env, path),
            syntax::RefinementPred::Expr(expr) => {
                let mut pred_env = env.clone();
                pred_env.ctx.phase = Phase::TypeEval;
                pred_env.flags.shadow = true;
                pred_env.clear_effects_seen();
                let _ = self.expect(&mut pred_env, *expr, &Ty::Bool);
                if pred_env.has_effects_seen() {
                    self.error(
                        Code::E0409,
                        self.ast(env.ctx.file).expr(*expr).span,
                        "where predicate expression must be pure",
                    );
                }
            }
            syntax::RefinementPred::Range { span, .. } => {
                self.error(
                    Code::E0306,
                    *span,
                    "range refinement requires a subject value (write 'x |> lo..hi')",
                );
            }
        }
    }

    pub(in crate::ty) fn reject_colon_refinement_or_range(
        &mut self,
        env: &Env,
        ty_id: syntax::TypeId,
    ) {
        if env.flags.shadow {
            return;
        }
        let node = self.ast(env.ctx.file).ty(ty_id);
        match &node.value {
            Type::Range { .. } => {
                self.error(
                    Code::E0306,
                    node.span,
                    "range type belongs after '|>' (e.g. 'x |> 0..n') instead of ':'",
                );
            }
            Type::Named(path) => {
                if let Some(id) = self.resolve(path.span) {
                    let def = self.hir.definition(id);
                    if def.kind == lang_hir::DefinitionKind::Type
                        && let Some(stmt) = def.stmt
                        && let StmtKind::Type(decl) =
                            &self.ast(def.name.span.file).stmt(stmt).value.kind
                        && decl.kind == syntax::TypeKind::Alias
                        && let TypeDefinition::Data(target_ty) = &decl.definition
                        && matches!(
                            self.ast(def.name.span.file).ty(*target_ty).value,
                            Type::Range { .. } | Type::Refined(..)
                        )
                    {
                        self.error(
                            Code::E0306,
                            node.span,
                            "range or refinement alias belongs after '|>' (e.g. 'x |> Nat') instead of ':'",
                        );
                    }
                }
            }
            _ => {}
        }
    }

    pub(in crate::ty) fn validate_implicit_indices(
        &mut self,
        file: lang_source::span::FileId,
        sig: &syntax::Signature,
    ) {
        let indices = self.hir.signature_implicit_indices(sig.arrow_span).to_vec();
        if indices.is_empty() {
            return;
        }
        let mut counts: std::collections::HashMap<DefinitionId, usize> =
            std::collections::HashMap::new();
        let mut count_span = |span: Span| {
            for (_, def_id) in self.hir.references_within(span) {
                if indices.contains(&def_id) {
                    *counts.entry(def_id).or_insert(0) += 1;
                }
            }
        };
        for p in &sig.params {
            if let Some(ty) = p.ty {
                count_span(self.ast(file).ty(ty).span);
            }
            for g in &p.guards {
                count_span(g.span);
            }
        }
        if let Some(ret) = sig.result {
            count_span(self.ast(file).ty(ret).span);
        }
        for g in &sig.guards {
            count_span(g.span);
        }
        for wp in &sig.where_proofs {
            count_span(wp.span);
        }

        let mut determined: HashSet<DefinitionId> = HashSet::new();
        for p in &sig.params {
            if let Some(ty) = p.ty {
                self.collect_determined_indices(file, ty, &indices, &mut determined);
            }
        }

        for id in indices {
            let uses = counts.get(&id).copied().unwrap_or(0);
            let is_det = determined.contains(&id);
            if uses < 2 || !is_det {
                let def = self.hir.definition(id);
                let name = def.name.value.clone();
                let span = def.name.span;
                self.error(
                    Code::E0344,
                    span,
                    if !is_det {
                        format!(
                            "implicit erased index '{name}' is not determined by any parameter (use '[n]T', '[n + c]T', or 'x: n')"
                        )
                    } else {
                        format!(
                            "implicit erased index '{name}' must be referenced at least twice in the signature"
                        )
                    },
                );
            }
        }
    }

    fn collect_determined_indices(
        &self,
        file: lang_source::span::FileId,
        ty_id: syntax::TypeId,
        indices: &[DefinitionId],
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.ty(ty_id).value {
            Type::SizedArray { len, elem, .. } => {
                if let syntax::ArrayLen::Expr(e) = len {
                    self.collect_linear_index_var(file, *e, indices, out);
                }
                self.collect_determined_indices(file, *elem, indices, out);
            }
            Type::Named(path) => {
                if let Some(id) = self.resolve(path.span)
                    && indices.contains(&id)
                {
                    out.insert(id);
                }
            }
            Type::Refined(Some(base), _) | Type::Option(base) | Type::Array(_, base) => {
                self.collect_determined_indices(file, *base, indices, out);
            }
            Type::Tuple(items) => {
                for (_, item) in items {
                    self.collect_determined_indices(file, *item, indices, out);
                }
            }
            Type::Record { fields, .. } => {
                for f in fields {
                    self.collect_determined_indices(file, f.ty, indices, out);
                }
            }
            _ => {}
        }
    }

    fn collect_linear_index_var(
        &self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
        indices: &[DefinitionId],
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            syntax::Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span)
                    && indices.contains(&id)
                {
                    out.insert(id);
                }
            }
            syntax::Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let left_const = matches!(ast.expr(*left).value, syntax::Expr::Literal(_));
                let right_const = matches!(ast.expr(*right).value, syntax::Expr::Literal(_));
                if left_const {
                    self.collect_linear_index_var(file, *right, indices, out);
                } else if right_const {
                    self.collect_linear_index_var(file, *left, indices, out);
                }
            }
            _ => {}
        }
    }
}
