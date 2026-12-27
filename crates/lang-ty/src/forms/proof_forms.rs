use std::collections::{HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, GenericArg, GenericParam, StmtKind, Type, TypeDefinition};

use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
};

use super::{partition_type_fn_params, ty_mentions_any_param};

/// Shared state for Style-A value type-function applications
/// (`<value_args..., optional_type_args...>`).
pub(crate) struct StyleATfInit {
    pub(crate) tf_env: Env,
    pub(crate) subst: HashMap<DefinitionId, GenericValue>,
    pub(crate) type_param_ids: Vec<(usize, DefinitionId)>,
}

#[derive(Clone, Copy, Eq, PartialEq)]
pub(crate) enum StyleAArgMode {
    /// Static proof in `|>` or `where`: validates pure proof arg expressions in a shadow `TypeEval` env.
    StaticProof { allow_defer: bool },
    /// Inline value type-function call expression (e.g. `Proof::len<xs>`): checks in caller env.
    InlineExpr,
    /// Speculative subject-type deduction: silently fits arguments to infer trailing type parameters.
    DeduceOnly,
}

impl Checker<'_> {
    pub(crate) fn init_style_a_tf_env(
        &mut self,
        env: &mut Env,
        def_id: DefinitionId,
        type_params: &[GenericParam],
        explicit_type_args: &[GenericArg],
        span: Span,
        too_many_msg: Option<&str>,
    ) -> StyleATfInit {
        let def = self.hir.definition(def_id);
        let mut tf_env = Env::new(def.name.span.file, def.scope);
        tf_env.ctx.phase = Phase::TypeEval;
        tf_env.ctx.caller_scope = Some(env.effective_scope());
        if too_many_msg.is_some() {
            tf_env.ctx.error_span = Some(span);
        }
        if let Some(msg) = too_many_msg
            && explicit_type_args.len() > type_params.len()
        {
            self.error(Code::E0340, span, msg);
        }
        let mut subst = HashMap::new();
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
        StyleATfInit {
            tf_env,
            subst,
            type_param_ids,
        }
    }

    pub(crate) fn check_style_a_value_arg(
        &mut self,
        env: &mut Env,
        state: &mut StyleATfInit,
        param: &GenericParam,
        arg: &GenericArg,
        mode: StyleAArgMode,
        span: Span,
    ) -> Option<syntax::ExprId> {
        let missing_val_msg = match mode {
            StyleAArgMode::InlineExpr => {
                "expected value argument for static type function parameter"
            }
            StyleAArgMode::StaticProof { .. } | StyleAArgMode::DeduceOnly => {
                "expected value argument for static proof parameter"
            }
        };
        let param_ty = self
            .value_generic_param_type(&mut state.tf_env, param)
            .unwrap_or(Ty::Unknown);
        let expected_arg = crate::check::substitute(&param_ty, &state.subst);
        match arg {
            GenericArg::Value(arg_expr)
            | GenericArg::Angled {
                quote: arg_expr, ..
            } => {
                if matches!(mode, StyleAArgMode::StaticProof { .. }) {
                    self.validate_static_proof_arg_expr(env.ctx.file, *arg_expr);
                }
                let allow_defer = matches!(
                    mode,
                    StyleAArgMode::StaticProof { allow_defer: true } | StyleAArgMode::InlineExpr
                );
                if allow_defer
                    && param_ty == Ty::Unknown
                    && (!param.bound.is_empty() || !param.guards.is_empty())
                {
                    return Some(*arg_expr);
                }
                match mode {
                    StyleAArgMode::StaticProof { .. } => {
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
                    StyleAArgMode::InlineExpr => {
                        let _ = self.expect(env, *arg_expr, &expected_arg);
                    }
                    StyleAArgMode::DeduceOnly => {
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        let _ = self.expect(&mut arg_env, *arg_expr, &expected_arg);
                    }
                }
            }
            GenericArg::Type(ty_id)
                if let Some((sub_id, sub_path)) =
                    self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
            {
                match mode {
                    StyleAArgMode::InlineExpr => {
                        let actual = self.check_inline_value_tf_call(env, sub_id, &sub_path);
                        self.require(env, sub_path.span, &actual, &expected_arg);
                    }
                    StyleAArgMode::StaticProof { .. } => {
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        let actual =
                            self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                        self.require(&arg_env, sub_path.span, &actual, &expected_arg);
                    }
                    StyleAArgMode::DeduceOnly => {
                        let mut arg_env = env.clone();
                        arg_env.ctx.phase = Phase::TypeEval;
                        arg_env.flags.shadow = true;
                        let actual =
                            self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                        let _ = self.fits(&arg_env, &actual, &expected_arg);
                    }
                }
            }
            GenericArg::Type(ty_id)
                if let Some((sub_id, sub_span)) =
                    self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
            {
                if let Some(actual) = self.type_fn_as_value_ty(env, sub_id) {
                    if mode == StyleAArgMode::DeduceOnly {
                        let _ = self.fits(env, &actual, &expected_arg);
                    } else {
                        self.require(env, sub_span, &actual, &expected_arg);
                    }
                } else if mode != StyleAArgMode::DeduceOnly {
                    self.error(Code::E0314, sub_span, missing_val_msg);
                }
            }
            GenericArg::Type(ty_id)
                if let Some((cid, cspan)) = self.constant_in_type_arg(env.ctx.file, *ty_id) =>
            {
                let actual = self.def_type(env, cid, cspan, None, false);
                if mode == StyleAArgMode::DeduceOnly {
                    let _ = self.fits(env, &actual, &expected_arg);
                } else {
                    self.require(env, cspan, &actual, &expected_arg);
                }
            }
            GenericArg::Type(ty_id)
                if matches!(self.normalize(&expected_arg), Ty::TypeValue(_)) =>
            {
                let inner = self.type_expr(env, *ty_id);
                let actual = Ty::TypeValue(Some(Box::new(inner)));
                let ty_span = self.ast(env.ctx.file).ty(*ty_id).span;
                if mode == StyleAArgMode::DeduceOnly {
                    let _ = self.fits(env, &actual, &expected_arg);
                } else {
                    self.require(env, ty_span, &actual, &expected_arg);
                }
            }
            _ => {
                if mode != StyleAArgMode::DeduceOnly {
                    self.error(Code::E0314, span, missing_val_msg);
                }
            }
        }
        None
    }

    pub(crate) fn finalize_style_a_type_params(
        &mut self,
        env: &Env,
        state: &mut StyleATfInit,
        type_params: &[GenericParam],
        def_name: &str,
        span: Span,
        strict_proof: bool,
    ) {
        for &(idx, pid) in &state.type_param_ids {
            let Some(tp) = type_params.get(idx) else {
                continue;
            };
            if let Some(GenericValue::Type(actual)) = state.subst.get(&pid) {
                let actual = self.normalize(actual);
                state
                    .tf_env
                    .generics_mut()
                    .values
                    .insert(pid, GenericValue::Type(actual.clone()));
                if strict_proof {
                    if matches!(actual, Ty::Infer(_)) {
                        self.error(
                            Code::E0344,
                            span,
                            format!(
                                "could not infer type parameter {} of static proof {}",
                                tp.name.value, def_name
                            ),
                        );
                        continue;
                    }
                    self.check_domain_bound(env, &mut state.tf_env, tp, &actual, span);
                    self.validate_static_checks(
                        &mut state.tf_env,
                        tp,
                        &GenericValue::Type(actual),
                        span,
                    );
                } else if !matches!(actual, Ty::Infer(_) | Ty::Unknown) {
                    self.validate_static_checks(
                        &mut state.tf_env,
                        tp,
                        &GenericValue::Type(actual),
                        span,
                    );
                }
            }
        }
    }
    pub(crate) fn check_guard(&mut self, env: &mut Env, guard: &syntax::Path, subject: &Ty) {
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

    pub(crate) fn check_static_proof_guard(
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
            syntax::Expr::Quote(_) => true,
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

    pub(crate) fn infer_range_proof_elem_ty(
        &mut self,
        env: &Env,
        start: Option<syntax::ExprId>,
        end: Option<syntax::ExprId>,
        hint: Option<&Ty>,
    ) -> Ty {
        if let Some(h) = hint {
            let hb = self.normalize(h).erased_base();
            if self.is_float_scalar_in(&env.generics, &hb) {
                return hb;
            }
            if hb == Ty::Int {
                return Ty::Int;
            }
        }
        let mut probe_env = env.clone();
        probe_env.ctx.phase = Phase::TypeEval;
        probe_env.flags.shadow = true;
        let saved = self.diagnostics.len();
        for bound in start.into_iter().chain(end) {
            let ty = self.expr(&mut probe_env, bound, None).erased_base();
            if self.is_float_scalar_in(&probe_env.generics, &ty) {
                self.diagnostics.truncate(saved);
                return ty;
            }
            if ty == Ty::Int {
                self.diagnostics.truncate(saved);
                return Ty::Int;
            }
        }
        self.diagnostics.truncate(saved);
        Ty::Int
    }

    pub(crate) fn check_static_proof_args(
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
            && self.hir.is_refinement_alias_ty(def_file, *ty_id)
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
        // Style A `<...>` argument order: trailing value args first, followed by optional explicit type args.
        let value_arg_count = angle_args.len().min(trailing_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        let mut state = self.init_style_a_tf_env(
            env,
            id,
            type_params,
            explicit_type_args,
            span,
            Some("too many arguments for static proof"),
        );

        // Bind subject type (if it depends on an uninferred trailing type param via a
        // type function like `KeyType<C>`, `subject_param_ty` evaluates to `Ty::Unknown` here
        // and will be re-evaluated once trailing arguments resolve `tf_env.generics.values`).
        let subject_param_ty = self
            .value_generic_param_type(&mut state.tf_env, subject_param)
            .unwrap_or(Ty::Unknown);
        let subject_deferred = subject_param_ty == Ty::Unknown
            && (!subject_param.bound.is_empty() || !subject_param.guards.is_empty());
        if !subject_deferred {
            let expected_subject = crate::check::substitute(&subject_param_ty, &state.subst);
            self.require(env, span, subject, &expected_subject);
        }

        // Bind trailing value arguments from `<...>`.
        for (idx, param) in trailing_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                self.check_style_a_value_arg(
                    env,
                    &mut state,
                    param,
                    arg,
                    StyleAArgMode::StaticProof { allow_defer: false },
                    span,
                );
            } else if param.default.is_none() {
                self.error(Code::E0314, span, "missing required static proof argument");
            }
        }

        // Validate deduced type parameters (domain bounds & static checks like `T |> LenTarget`).
        self.finalize_style_a_type_params(
            env,
            &mut state,
            type_params,
            &def.name.value,
            span,
            true,
        );
        if subject_deferred {
            let subject_param_ty = self
                .value_generic_param_type(&mut state.tf_env, subject_param)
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

    pub(crate) fn check_where_recur(&mut self, env: &mut Env, measures: &[syntax::ExprId]) {
        for &expr in measures {
            let mut arg_env = env.clone();
            arg_env.ctx.phase = Phase::TypeEval;
            arg_env.flags.shadow = true;
            arg_env.clear_effects_seen();
            self.expect(&mut arg_env, expr, &Ty::Int);
            if arg_env.has_effects_seen() {
                self.error(
                    Code::E0409,
                    self.ast(env.ctx.file).expr(expr).span,
                    "termination measure must be pure",
                );
            }
        }
    }

    pub(crate) fn check_where_proof(&mut self, env: &mut Env, path: &syntax::Path) {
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
            && self.hir.is_refinement_alias_ty(def_file, *ty_id)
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

        let value_arg_count = angle_args.len().min(value_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        let mut state = self.init_style_a_tf_env(
            env,
            id,
            type_params,
            explicit_type_args,
            span,
            Some("too many arguments for static proof"),
        );

        let mut deferred_checks: Vec<(usize, syntax::ExprId)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                if let Some(deferred) = self.check_style_a_value_arg(
                    env,
                    &mut state,
                    param,
                    arg,
                    StyleAArgMode::StaticProof { allow_defer: true },
                    span,
                ) {
                    deferred_checks.push((idx, deferred));
                }
            } else if param.default.is_none() {
                self.error(Code::E0314, span, "missing required static proof argument");
            }
        }

        self.finalize_style_a_type_params(
            env,
            &mut state,
            type_params,
            &def.name.value,
            span,
            true,
        );

        for (idx, arg_expr) in deferred_checks {
            if let Some(param) = value_params.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut state.tf_env, param)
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

    pub(crate) fn ensure_type_fn_checked(&mut self, tf_id: DefinitionId) {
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

    pub(crate) fn is_value_type_fn(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_value_type_fn_readonly(tf_id)
    }

    pub(crate) fn value_type_fn_in_type_arg(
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

    pub(crate) fn unapplied_type_fn_in_type_arg(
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

    pub(crate) fn type_fn_as_value_ty(&mut self, env: &Env, tf_id: DefinitionId) -> Option<Ty> {
        let def = self.hir.definition(tf_id);
        let stmt = def.stmt?;
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return None;
        };
        match &decl.definition {
            TypeDefinition::Data(ty_id) if decl.kind == syntax::TypeKind::Alias => {
                if self.hir.is_refinement_alias_ty(def_file, *ty_id) {
                    let mut alias_env = Env::new(def_file, def.scope);
                    let base = self.type_expr(&mut alias_env, *ty_id).erased_base();
                    Some(Ty::TypeFn {
                        params: vec![base],
                        result: Box::new(Ty::Bool),
                    })
                } else {
                    None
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
                let mut tf_env = Env::new(def_file, def.scope);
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
                let mut tf_env = Env::new(def_file, def.scope);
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

    pub(crate) fn is_type_transformer(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_type_transformer_readonly(tf_id)
    }

    pub(crate) fn is_type_transformer_readonly(&self, tf_id: DefinitionId) -> bool {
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

    pub(crate) fn apply_type_transformer_pipe(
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
        let mut local = Env::new(def_file, def.scope);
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
                GenericValue::Type(ty)
                    if matches!(ty.erased_base(), Ty::Param(_) | Ty::Infer(_) | Ty::Unknown)
            )
        }) {
            if let [GenericValue::Type(arg_ty)] = arguments.as_slice()
                && let Ty::Param(pid) = arg_ty.erased_base()
                && let [only_param] = params.as_slice()
                && let Some(param_def_id) = self.resolve(only_param.name.span)
                && let Some(dom) = env.generics.domains.get(&pid).cloned()
                && !dom.is_empty()
                && !self.type_stack_exceeded()
                && !local.flags.shadow
            {
                let call_span = env.ctx.error_span.unwrap_or(path.span);
                self.guards.stack.push(tf_id);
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
                    match self.evaluate_static(&probe, body) {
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
        for (param, val) in params.iter().zip(&arguments) {
            self.validate_static_checks(&mut local, param, val, path.span);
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
        let has_unresolved = arguments
            .iter()
            .any(|v| matches!(v, GenericValue::Type(ty) if ty.has_unresolved_static_type()));
        self.guards.stack.push(tf_id);
        let value = if local.flags.shadow {
            None
        } else {
            match self.evaluate_static(&local, body) {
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

    pub(crate) fn apply_type_pipe_guards(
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

    pub(crate) fn count_leading_type_pipe_guards(&self, guards: &[syntax::Path]) -> usize {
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

    pub(crate) fn is_type_guard(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_type_guard_readonly(tf_id)
    }

    pub(crate) fn is_type_guard_readonly(&self, tf_id: DefinitionId) -> bool {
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

    pub(crate) fn is_value_type_fn_readonly(&self, tf_id: DefinitionId) -> bool {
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
                    && self.hir.is_refinement_alias_ty(file, *ty_id) =>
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
                            | Ty::F32
                            | Ty::F64
                            | Ty::Str
                            | Ty::Bytes
                            | Ty::TypeFn { .. }
                            | Ty::Param(_)
                            | Ty::Never
                    );
                }
                !self.expr_returns_quote(file, *body)
            }
            _ => false,
        }
    }

    pub(crate) fn is_bool_proof_tf(&mut self, tf_id: DefinitionId) -> bool {
        self.ensure_type_fn_checked(tf_id);
        self.is_bool_proof_tf_readonly(tf_id)
    }

    pub(crate) fn is_bool_proof_tf_readonly(&self, tf_id: DefinitionId) -> bool {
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
                    && self.hir.is_refinement_alias_ty(file, *ty_id) =>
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

    pub(crate) fn resolve_value_param_bound_ty(
        &mut self,
        env: &mut Env,
        bound: &[syntax::TypeId],
        allow_domain: bool,
    ) -> Option<Ty> {
        if bound.is_empty() {
            return None;
        }
        let prev = env.flags.allow_domain;
        if allow_domain {
            env.flags.allow_domain = true;
        }
        let res = if bound.len() == 1 {
            bound.first().map(|&id| self.type_expr(env, id))
        } else if allow_domain {
            let mut members = Vec::new();
            for &ty_id in bound {
                let resolved_ty = self.type_expr(env, ty_id);
                match self.normalize(&resolved_ty) {
                    Ty::Domain(inner) => {
                        for m in inner {
                            if !members.contains(&m) {
                                members.push(m);
                            }
                        }
                    }
                    other => {
                        if !members.contains(&other) {
                            members.push(other);
                        }
                    }
                }
            }
            Some(Ty::Domain(members))
        } else {
            let first_span = bound
                .first()
                .map(|&id| self.ast(env.ctx.file).ty(id).span)
                .unwrap_or_default();
            self.error(
                Code::E0318,
                first_span,
                "closed type set is only valid as a generic domain bound, compile-time type value, or erased type-function parameter",
            );
            Some(Ty::Unknown)
        };
        env.flags.allow_domain = prev;
        res
    }

    pub(crate) fn value_generic_param_type(
        &mut self,
        env: &mut Env,
        param: &GenericParam,
    ) -> Option<Ty> {
        if !param.bound.is_empty() {
            let allow_dom = env.ctx.phase == Phase::TypeEval || env.flags.checking_type_template;
            let base = self.resolve_value_param_bound_ty(env, &param.bound, allow_dom)?;
            let prev = env.flags.allow_domain;
            if allow_dom {
                env.flags.allow_domain = true;
            }
            let (resolved, _) = self.apply_type_pipe_guards(env, base, &param.guards);
            env.flags.allow_domain = prev;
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

    pub(super) fn guard_parameter(&mut self, env: &Env, guard: &syntax::Path) -> Ty {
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

    pub(crate) fn guard_return(&mut self, env: &Env, guard: &syntax::Path) -> Ty {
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

    pub(crate) fn static_proof_subject_type(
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
                && self.hir.is_refinement_alias_ty(def_file, *ty_id)
            {
                let mut alias_env = Env::new(def_file, def.scope);
                let resolved = self.type_expr(&mut alias_env, *ty_id);
                return Some(resolved.erased_base());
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
            let mut caller_env = env.clone();
            caller_env.flags.shadow = true;
            let value_arg_count = angle_args.len().min(trailing_params.len());
            let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
            let mut state = self.init_style_a_tf_env(
                &mut caller_env,
                id,
                type_params,
                explicit_type_args,
                span,
                None,
            );
            // Match trailing value arguments (e.g., `m` in `In<m>`, `0..n` in `In<0..n>`,
            // `Nat` in `In<Nat>`, or `xs` in `InBounds<xs>`) so trailing type parameters
            // like `Target` or `C` can be deduced.
            for (idx, param) in trailing_params.iter().enumerate() {
                if let Some(arg) = angle_args.get(idx) {
                    self.check_style_a_value_arg(
                        &mut caller_env,
                        &mut state,
                        param,
                        arg,
                        StyleAArgMode::DeduceOnly,
                        span,
                    );
                }
            }
            let mut unbound = HashSet::new();
            for (_, pid) in state.type_param_ids {
                if let Some(GenericValue::Type(actual)) = state.subst.get(&pid) {
                    let norm = self.normalize(actual);
                    if matches!(norm, Ty::Infer(_)) {
                        unbound.insert(pid);
                    } else {
                        state
                            .tf_env
                            .generics_mut()
                            .values
                            .insert(pid, GenericValue::Type(norm));
                    }
                }
            }
            let ty = self.value_generic_param_type(&mut state.tf_env, subject_param)?;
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
}
