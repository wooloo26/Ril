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
    /// Static blocks have their own result and control-flow boundary. An
    /// enclosing ordinary function or meta expression cannot supply either.
    pub(super) fn static_block_env(&self, env: &Env, result: &Ty) -> Env {
        let mut local = env.clone();
        local.ctx.phase = Phase::TypeEval;
        local.fn_ctx_mut().expected_return = Some(result.clone());
        local.fn_ctx_mut().current_fn = None;
        local.frame.recur_frame = None;
        local.clear_effects_seen();
        local
    }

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
        tf_env.generics_mut().domains = env.generics.domains.clone();
        tf_env.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        tf_env.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();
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
            GenericArg::Value(arg_expr) => {
                if matches!(mode, StyleAArgMode::StaticProof { .. }) {
                    self.validate_static_proof_arg_expr(env.ctx.file, *arg_expr);
                }
                let allow_defer = matches!(
                    mode,
                    StyleAArgMode::StaticProof { allow_defer: true } | StyleAArgMode::InlineExpr
                );
                if allow_defer && param_ty == Ty::Unknown && !param.bound.is_empty() {
                    return Some(*arg_expr);
                }
                match mode {
                    StyleAArgMode::StaticProof { .. } => {
                        let arg_span = self.ast(env.ctx.file).expr(*arg_expr).span;
                        let mut arg_env = self.static_block_env(env, &expected_arg);
                        arg_env.flags.shadow = true;
                        let is_block = matches!(
                            self.ast(env.ctx.file).expr(*arg_expr).value,
                            syntax::Expr::Block { .. }
                        );
                        if is_block {
                            // Only an actual static function can capture names.
                            // Other proof arguments may refer to symbolic places.
                            let free = self.static_free_values(env.ctx.file, *arg_expr);
                            if matches!(expected_arg.base_ty(), Ty::TypeFn { .. }) {
                                for id in free {
                                    if !self.staging.meta_parameters.contains(&id)
                                        && !env.generics.values.contains_key(&id)
                                    {
                                        self.error(
                                            Code::E0814,
                                            arg_span,
                                            "an erased predicate cannot capture a runtime local",
                                        );
                                    }
                                }
                            } else if free.is_empty()
                                && !self.hir.references_within(arg_span).any(|(_, id)| {
                                    self.hir.definition(id).kind
                                        == lang_hir::DefinitionKind::Generic
                                })
                            {
                                let mut concrete = arg_env.clone();
                                concrete.flags.shadow = false;
                                let outcome = self.evaluate_static(&concrete, *arg_expr);
                                if !matches!(outcome, Err(crate::eval::Signal::Dependent(_))) {
                                    self.finish_eval(arg_span, outcome, true);
                                }
                            }
                        }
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
                        if matches!(
                            self.ast(env.ctx.file).expr(*arg_expr).value,
                            syntax::Expr::Block { .. }
                        ) {
                            let mut local = self.static_block_env(env, &expected_arg);
                            // A concrete value supplied from meta code retains
                            // dual-phase primitives. Only a static callable
                            // needs the erased predicate signature here.
                            if env.ctx.phase == Phase::MetaValue
                                && !matches!(expected_arg.base_ty(), Ty::TypeFn { .. })
                            {
                                local.ctx.phase = Phase::MetaValue;
                            }
                            self.expect(&mut local, *arg_expr, &expected_arg);
                        } else {
                            self.expect(env, *arg_expr, &expected_arg);
                        }
                    }
                    StyleAArgMode::DeduceOnly => {
                        let mut arg_env = self.static_block_env(env, &expected_arg);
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

    /// Check calls even in nested statements, patterns and loop bodies.
    /// The regular type/effect checker handles expression forms. Whether a
    /// symbolic expression is decidable is a separate lowering decision.
    fn validate_static_proof_arg_expr(
        &mut self,
        file: lang_source::span::FileId,
        expr: syntax::ExprId,
    ) {
        use lang_syntax::visit::{AstVisitor, walk_expr, walk_stmt};
        struct Validate<'a, 'hir>(&'a mut Checker<'hir>);
        impl<'ast> AstVisitor<'ast> for Validate<'_, '_> {
            fn visit_stmt(&mut self, ast: &'ast syntax::Ast, id: syntax::StmtId) {
                let stmt = ast.stmt(id);
                if matches!(
                    stmt.value.kind,
                    StmtKind::Defer { .. } | StmtKind::With(_) | StmtKind::WithCall { .. }
                ) {
                    self.0
                        .error(Code::E0365, stmt.span, "a static proof must be pure");
                    return;
                }
                walk_stmt(self, ast, id);
            }

            fn visit_expr(&mut self, ast: &'ast syntax::Ast, id: syntax::ExprId) {
                let node = ast.expr(id);
                match &node.value {
                    syntax::Expr::Range {
                        start: None,
                        end: None,
                        ..
                    } => {
                        self.0.error(
                            Code::E0365,
                            node.span,
                            "bare '..' is not a valid range in static proof",
                        );
                    }
                    syntax::Expr::Call { callee, .. }
                    | syntax::Expr::Pipeline { target: callee, .. } => {
                        let callee = ast.expr(*callee);
                        if let syntax::Expr::Path(path) = &callee.value
                            && let Some(id) = self.0.resolve(path.span)
                            && !match self.0.hir.definition(id).kind {
                                lang_hir::DefinitionKind::Primitive(phase) => {
                                    matches!(phase, lang_hir::PrimitivePhase::Static)
                                }
                                lang_hir::DefinitionKind::Function => self.0.is_meta_fn(id),
                                lang_hir::DefinitionKind::Local
                                | lang_hir::DefinitionKind::Generic
                                | lang_hir::DefinitionKind::Variant(_) => true,
                                _ => false,
                            }
                        {
                            self.0.error(
                                Code::E0365,
                                callee.span,
                                "only meta fn may be called in static proof arguments",
                            );
                        }
                    }
                    _ => {}
                }
                walk_expr(self, ast, id);
            }
        }
        let ast = self.ast(file);
        Validate(self).visit_expr(ast, expr);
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
                Code::E0365,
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
            TypeDefinition::Function(params, _, body) => (params.clone(), Some(*body)),
            TypeDefinition::BuiltinFunction(params, _) => (params.clone(), None),
            _ => {
                self.error(
                    Code::E0365,
                    span,
                    "static proof requires a predicate type function",
                );
                return;
            }
        };
        if !self.is_bool_proof_tf(id) {
            self.error(
                Code::E0365,
                span,
                "static value proof requires a boolean-returning type function",
            );
            return;
        }
        let (type_params, Some(subject_param), trailing_params) =
            partition_type_fn_params(&tf_params)
        else {
            self.error(
                Code::E0365,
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
        let subject_deferred = subject_param_ty == Ty::Unknown && !subject_param.bound.is_empty();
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
                Code::E0365,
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
                Code::E0365,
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
            } else if let Some(GenericArg::Type(ty_id)) = angle_args.first()
                && let Some((cid, cspan)) = self.constant_in_type_arg(env.ctx.file, *ty_id)
            {
                let actual = self.def_type(env, cid, cspan, None, false);
                self.require(env, cspan, &actual, &target_base);
            } else if let Some(GenericArg::Type(ty_id)) = angle_args.first()
                && let Some((sub_id, sub_path)) =
                    self.value_type_fn_in_type_arg(env.ctx.file, *ty_id)
            {
                let mut arg_env = env.clone();
                arg_env.ctx.phase = Phase::TypeEval;
                arg_env.flags.shadow = true;
                let actual = self.check_inline_value_tf_call(&mut arg_env, sub_id, &sub_path);
                self.require(&arg_env, sub_path.span, &actual, &target_base);
            } else {
                self.error(
                    Code::E0365,
                    span,
                    "range or refinement alias argument must be a value",
                );
            }
            return;
        }
        let (tf_params, tf_body_opt) = match &decl.definition {
            TypeDefinition::Function(params, _, body) => (params.clone(), Some(*body)),
            TypeDefinition::BuiltinFunction(params, _) => (params.clone(), None),
            _ => {
                self.error(
                    Code::E0365,
                    span,
                    "static proof requires a predicate type function",
                );
                return;
            }
        };
        if !self.is_bool_proof_tf(id) {
            self.error(
                Code::E0365,
                span,
                "static value proof requires a boolean-returning type function",
            );
            return;
        }
        let (type_params, Some(subject_param), trailing_params) =
            partition_type_fn_params(&tf_params)
        else {
            self.error(
                Code::E0365,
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
        let TypeDefinition::Function(_, _, body) = decl.definition else {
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
            TypeDefinition::Function(params, ret, _body) => {
                if !self.is_value_type_fn(tf_id) {
                    return None;
                }
                let params = params.clone();
                let ret = *ret;
                let (type_params, Some(subject), trailing) = partition_type_fn_params(&params)
                else {
                    return None;
                };
                let mut tf_env = Env::new(def_file, def.scope);
                tf_env.ctx.phase = Phase::TypeEval;
                tf_env.flags.allow_bare_type = true;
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
                let result = match ret {
                    syntax::TypeFnReturn::Type(ret_ty) => self.type_expr(&mut tf_env, ret_ty),
                    syntax::TypeFnReturn::Nominal | syntax::TypeFnReturn::Sum => {
                        Ty::TypeValue(None)
                    }
                };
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
                tf_env.flags.allow_bare_type = true;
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
                let result = match ret {
                    syntax::TypeFnReturn::Type(ret_ty) => self.type_expr(&mut tf_env, ret_ty),
                    syntax::TypeFnReturn::Nominal | syntax::TypeFnReturn::Sum => {
                        Ty::TypeValue(None)
                    }
                };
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
        let TypeDefinition::Function(params, ret, body) = &decl.definition else {
            return false;
        };
        if partition_type_fn_params(params).1.is_some() || params.is_empty() {
            return false;
        }
        if match ret {
            syntax::TypeFnReturn::Nominal | syntax::TypeFnReturn::Sum => true,
            syntax::TypeFnReturn::Type(ret_ty) => matches!(
                &self.ast(file).ty(*ret_ty).value,
                syntax::Type::TypeValue(None)
            ),
        } {
            return true;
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
        let TypeDefinition::Function(params, _, body) = &decl.definition else {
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
        local.generics_mut().assumed_guards = env.generics.assumed_guards.clone();
        local.generics_mut().pattern_narrowed = env.generics.pattern_narrowed.clone();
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
        let TypeDefinition::Function(params, ret, body) = &decl.definition else {
            return false;
        };
        if partition_type_fn_params(params).1.is_some() {
            return false;
        }
        let syntax::TypeFnReturn::Type(ret_ty) = ret else {
            return false;
        };
        if matches!(
            &self.ast(file).ty(*ret_ty).value,
            syntax::Type::Named(p)
                if p.segments.len() == 1
                    && p.segments.first().is_some_and(|s| s.name.value == "bool")
        ) {
            return true;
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
            TypeDefinition::BuiltinFunction(_, ret) => {
                matches!(ret, syntax::TypeFnReturn::Type(_))
            }
            TypeDefinition::Function(params, ret, body) => {
                if partition_type_fn_params(params).1.is_none() {
                    return false;
                }
                let syntax::TypeFnReturn::Type(ret_ty) = ret else {
                    return false;
                };
                if matches!(
                    &self.ast(file).ty(*ret_ty).value,
                    syntax::Type::TypeValue(None)
                ) {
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
                ret,
                syntax::TypeFnReturn::Type(ret_ty)
                    if matches!(
                        &self.ast(file).ty(*ret_ty).value,
                        syntax::Type::Named(p)
                            if p.segments.len() == 1
                                && p.segments.first().is_some_and(|s| s.name.value == "bool")
                    )
            ),
            TypeDefinition::Function(params, ret, body) => {
                if partition_type_fn_params(params).1.is_none() {
                    return false;
                }
                let syntax::TypeFnReturn::Type(ret_ty) = ret else {
                    return false;
                };
                if matches!(
                    &self.ast(file).ty(*ret_ty).value,
                    syntax::Type::Named(p)
                        if p.segments.len() == 1
                            && p.segments.first().is_some_and(|s| s.name.value == "bool")
                ) {
                    return true;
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
            syntax::Expr::Match { arms, .. } => arms
                .iter()
                .any(|a| a.any_case(&mut |_, _, b| self.expr_returns_quote(file, b))),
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
                    Code::E0365,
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
        let prev_bare = env.flags.allow_bare_type;
        if allow_domain {
            env.flags.allow_domain = true;
        }
        if env.ctx.phase == Phase::TypeEval {
            env.flags.allow_bare_type = true;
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
        env.flags.allow_bare_type = prev_bare;
        res
    }

    pub(crate) fn value_generic_param_type(
        &mut self,
        env: &mut Env,
        param: &GenericParam,
    ) -> Option<Ty> {
        if !param.bound.is_empty() {
            let allow_dom = env.ctx.phase == Phase::TypeEval || env.flags.checking_type_template;
            return self.resolve_value_param_bound_ty(env, &param.bound, allow_dom);
        }
        None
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
                TypeDefinition::Function(tf_params, _, _)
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
