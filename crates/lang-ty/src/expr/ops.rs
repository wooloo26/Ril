use std::collections::HashSet;

use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId, StmtKind};
use num_traits::{Signed, Zero};

use crate::{
    AdtKind, Ty,
    check::{Checker, Env, Phase, substitute},
};

impl Checker<'_> {
    pub(crate) fn is_caller_target_inactive(&mut self, env: &Env) -> bool {
        if env.fn_ctx.enclosing_target_inactive {
            return true;
        }
        for fn_id in [env.fn_ctx.current_fn, env.fn_ctx.enclosing_fn]
            .into_iter()
            .flatten()
        {
            let fn_def = self.hir.definition(fn_id);
            let fn_file = fn_def.name.span.file;
            let fn_scope = fn_def.scope;
            if let Some(stmt_id) = fn_def.stmt
                && let Some(allowed) = self.stmt_target_allowlist(fn_file, fn_scope, stmt_id)
                && !allowed
                    .iter()
                    .any(|pat| self.hir.target.matches_target_pattern(pat))
            {
                return true;
            }
        }
        let enclosing_subs = self.hir.enclosing_sub_stmts(env.ctx.scope);
        for (sub_scope, sub_file, sub_stmt) in enclosing_subs {
            let parent_scope = self.hir.parent_scope(sub_scope).unwrap_or(sub_scope);
            if let Some(allowed) = self.stmt_target_allowlist(sub_file, parent_scope, sub_stmt)
                && !allowed
                    .iter()
                    .any(|pat| self.hir.target.matches_target_pattern(pat))
            {
                return true;
            }
        }
        false
    }

    pub(crate) fn check_target_availability(
        &mut self,
        env: &Env,
        id: DefinitionId,
        span: Span,
        path: Option<&syntax::Path>,
    ) {
        if env.flags.shadow
            || self.hir.is_stdlib_file(env.ctx.file)
            || self.is_caller_target_inactive(env)
        {
            return;
        }
        if let Some(info) = self.hir.decl_info(id)
            && !self.hir.target.matches_decl_target(&info.target)
        {
            let target_path = info.target.clone();
            let active = self.hir.target;
            self.error(
                Code::E0911,
                span,
                format!(
                    "foreign target '{target_path}' is incompatible with active target '{active}'"
                ),
            );
            return;
        }
        let def = self.hir.definition(id);
        let def_file = def.name.span.file;
        let def_scope = def.scope;
        let def_stmt = def.stmt;
        let active = self.hir.target;
        let unavailable =
            |allowed: Vec<String>| !allowed.iter().any(|pat| active.matches_target_pattern(pat));
        let direct = def_stmt.is_some_and(|stmt| {
            self.stmt_target_allowlist(def_file, def_scope, stmt)
                .is_some_and(unavailable)
        });
        if direct
            || self
                .hir
                .enclosing_sub_stmts(def_scope)
                .into_iter()
                .any(|(scope, file, stmt)| {
                    let parent = self.hir.parent_scope(scope).unwrap_or(scope);
                    self.stmt_target_allowlist(file, parent, stmt)
                        .is_some_and(unavailable)
                })
        {
            // Report the caller's path, including aliases and public re-exports.
            let name = path.map_or_else(
                || self.hir.definition(id).name.value.clone(),
                |p| {
                    p.segments
                        .iter()
                        .map(|s| s.name.value.as_str())
                        .collect::<Vec<_>>()
                        .join("::")
                },
            );
            self.error(
                Code::E0911,
                span,
                format!("'{name}' is unavailable on target '{active}'"),
            );
        }
    }

    pub(super) fn path_expr(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        expected: Option<&Ty>,
        called: bool,
    ) -> Ty {
        if let Some(id) = self.resolve(path.span) {
            self.check_target_availability(env, id, path.span, Some(path));
            let def = self.hir.definition(id);
            if self.hir.is_erased_index(id) {
                if env.ctx.phase != Phase::TypeEval && !env.flags.shadow {
                    self.error(
                        Code::E0817,
                        path.span,
                        format!(
                            "erased index '{}' cannot be evaluated outside erased type/proof context; bind a runtime value (e.g. 'len(xs)') or declare a 'meta' parameter instead",
                            def.name.value
                        ),
                    );
                }
                return Ty::Int;
            }
            if matches!(def.kind, DefinitionKind::Variant(_)) {
                return self.variant(env, id, Some(path), expected, path.span);
            }
            if !called
                && def.kind == DefinitionKind::Type
                && (self.is_value_type_fn(id) || self.is_type_guard(id))
            {
                let is_pre = self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::Pre);
                if env.ctx.phase != Phase::Runtime && (!is_pre || env.ctx.phase == Phase::TypeEval)
                {
                    let has_args = path
                        .segments
                        .last()
                        .is_some_and(|s| !s.arguments.is_empty());
                    if !has_args
                        && !self.is_type_guard_readonly(id)
                        && let Some(tf_ty) = self.type_fn_as_value_ty(env, id)
                    {
                        return tf_ty;
                    }
                    return self.check_inline_value_tf_call(env, id, path);
                }
                if !env.flags.shadow {
                    self.error(
                        Code::E0810,
                        path.span,
                        "erased type function cannot be evaluated in runtime context",
                    );
                }
                return Ty::Unknown;
            }
            if !called
                && def.kind == DefinitionKind::Type
                && self.hir.unit_constructor(id)
                && let Some(stmt) = def.stmt
                && let StmtKind::Type(decl) = &self.ast(def.name.span.file).stmt(stmt).value.kind
                && !decl.generics.is_empty()
            {
                let angle_args = path
                    .segments
                    .last()
                    .map(|s| s.arguments.as_slice())
                    .unwrap_or(&[]);
                let generics = decl.generics.clone();
                let (args, _) = self.type_arguments(env, id, &generics, angle_args, path.span);
                let StmtKind::Type(decl_ref) = &self.ast(def.name.span.file).stmt(stmt).value.kind
                else {
                    return Ty::Unknown;
                };
                return self.adt(id, decl_ref, args);
            }
            let mut ty = self.def_type(env, id, path.span, expected, called);
            if !called && let Some(eff_id) = self.hir.operation_effect(id) {
                let op_bindings = self.operation_instance(env, id, path);
                let label = self
                    .effects
                    .operation_effects
                    .get(&path.span)
                    .cloned()
                    .unwrap_or_else(|| self.hir.effect_label(eff_id));
                ty = substitute(&ty, &op_bindings);
                if let Ty::Callable(call) = ty {
                    let mut call = (*call).clone();
                    if !call.effects.iter().any(|e| e == &label) {
                        call.effects.push(label);
                    }
                    ty = Ty::Callable(std::sync::Arc::new(call));
                }
            }
            let ty = substitute(&ty, &env.generics.values);
            if matches!(
                def.kind,
                DefinitionKind::Local | DefinitionKind::Constant | DefinitionKind::Generic
            ) && path
                .segments
                .last()
                .is_some_and(|seg| !seg.arguments.is_empty())
                && !matches!(self.normalize(&ty), Ty::TypeFn { .. } | Ty::Unknown)
            {
                self.error(
                    Code::E0340,
                    path.span,
                    "this value does not take generic arguments",
                );
                return Ty::Unknown;
            }
            if !called
                && let Some(seg) = path.segments.last()
                && (!seg.arguments.is_empty() || def.kind == DefinitionKind::Function
                    && def.stmt.is_some_and(|stmt| {
                        matches!(&self.ast(def.name.span.file).stmt(stmt).value.kind,
                            StmtKind::Function(fun) if !fun.generics.is_empty() &&
                                (env.ctx.phase != Phase::Runtime || fun.generics.iter().any(crate::forms::is_value_generic_param)))
                    }))
            {
                let norm = self.normalize(&ty);
                if let Ty::TypeFn { params, result } = norm {
                    if env.ctx.phase == Phase::Runtime {
                        if !env.flags.shadow {
                            self.error(
                                Code::E0810,
                                path.span,
                                "erased type function cannot be evaluated in runtime context",
                            );
                        }
                        return Ty::Unknown;
                    }
                    if seg.arguments.len() != params.len() {
                        self.error(
                            Code::E0340,
                            path.span,
                            "incorrect number of arguments for static type function",
                        );
                    }
                    for (arg, expected_param) in seg.arguments.iter().zip(&params) {
                        match arg {
                            syntax::GenericArg::Value(arg_expr) => {
                                let _ = self.expect(env, *arg_expr, expected_param);
                            }
                            syntax::GenericArg::Type(ty_id)
                                if let Some((sub_id, sub_path)) =
                                    self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                            {
                                let actual =
                                    self.check_inline_value_tf_call(env, sub_id, &sub_path);
                                self.require(env, sub_path.span, &actual, expected_param);
                            }
                            syntax::GenericArg::Type(ty_id)
                                if let Some((sub_id, sub_span)) =
                                    self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                            {
                                if let Some(actual) = self.type_fn_as_value_ty(env, sub_id) {
                                    self.require(env, sub_span, &actual, expected_param);
                                } else {
                                    self.error(
                                        Code::E0314,
                                        sub_span,
                                        "expected value argument for static type function parameter",
                                    );
                                }
                            }
                            syntax::GenericArg::Type(ty_id)
                                if let Some((cid, cspan)) =
                                    self.constant_in_type_arg(env.ctx.file, *ty_id) =>
                            {
                                let actual = self.def_type(env, cid, cspan, None, false);
                                self.require(env, cspan, &actual, expected_param);
                            }
                            syntax::GenericArg::Type(ty_id)
                                if matches!(self.normalize(expected_param), Ty::TypeValue(_)) =>
                            {
                                let inner = self.type_expr(env, *ty_id);
                                let actual = Ty::TypeValue(Some(Box::new(inner)));
                                let ty_span = self.ast(env.ctx.file).ty(*ty_id).span;
                                self.require(env, ty_span, &actual, expected_param);
                            }
                            _ => {
                                self.error(
                                    Code::E0314,
                                    path.span,
                                    "expected value argument for static type function parameter",
                                );
                            }
                        }
                    }
                    return *result;
                }
                if matches!(
                    self.hir.definition(id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                ) {
                    let generic = self.call_argument_types(env, id, &seg.arguments, path.span);
                    let specialized = self.substitute_ty(&ty, &generic);
                    if env.ctx.phase != Phase::Runtime
                        && let Some(expected) = expected
                    {
                        // As for a closure, the receiving function type can
                        // determine a named static callback's type arguments.
                        self.fits(env, &specialized, expected);
                    }
                    self.validate_generic_uses(env, id, &generic, path.span);
                    if !env.flags.shadow
                        && env.ctx.phase == Phase::Runtime
                        && (self.proof_scratch.generic_inputs.contains_key(&path.span)
                            || generic
                                .values()
                                .any(|arg| matches!(arg, crate::GenericValue::Data(_))))
                    {
                        // Taking a function value specializes its generic
                        // arguments without evaluating ordinary defaults.
                        let def = self.hir.definition(id);
                        let mut callee = Env::new(def.name.span.file, def.scope);
                        callee.generics_mut().values.clone_from(&generic);
                        self.prepare_meta_parameters(
                            env,
                            callee,
                            def.name.span,
                            &[],
                            false,
                            &crate::staging::Application {
                                span: path.span,
                                supplied: &[],
                                inputs: &Default::default(),
                            },
                        );
                    }
                    // Taking a function value needs the same concrete callee
                    // environment as calling it, including effect instances.
                    if !env.flags.shadow && !generic.is_empty() {
                        if let Ty::Callable(template) = ty.base_ty() {
                            if !template.effects.is_empty() {
                                let labels = template
                                    .effects
                                    .iter()
                                    .map(|label| self.substitute_effect_label(label, &generic))
                                    .collect();
                                self.effects.instantiated_labels.insert(path.span, labels);
                            }
                            for (index, param) in template.parameters.iter().enumerate() {
                                if param.ty.any_nested_callable(&|c| !c.effects.is_empty()) {
                                    let applied = self
                                        .instantiate_callable_effects_in_ty(&param.ty, &generic);
                                    self.effects
                                        .callback_types
                                        .insert((path.span, id, index), applied);
                                }
                            }
                        }
                        self.generic_arguments.insert(path.span, generic);
                    }
                    return specialized;
                }
            }
            ty
        } else {
            if matches!(self.hir.resolve(path.span), Some(Resolution::Module(_))) {
                self.error(Code::E0319, path.span, "module cannot be used as a value");
                return Ty::Unknown;
            }
            if path.segments.len() >= 2
                && path.segments.last().is_some_and(|s| {
                    lang_syntax::lexer::word_kind(&s.name.value)
                        == Some(lang_syntax::lexer::Word::Pascal)
                })
            {
                return self.resolve_dynamic_sum_variant(env, path, expected);
            }
            Ty::Unknown
        }
    }

    pub(crate) fn check_inline_value_tf_call(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        path: &syntax::Path,
    ) -> Ty {
        let def = self.hir.definition(id);
        let Some(stmt) = def.stmt else {
            return Ty::Unknown;
        };
        let def_file = def.name.span.file;
        let StmtKind::Type(decl) = &self.ast(def_file).stmt(stmt).value.kind else {
            return Ty::Unknown;
        };
        if let syntax::TypeDefinition::Data(ty_id) = &decl.definition
            && decl.kind == syntax::TypeKind::Alias
            && matches!(
                self.ast(def_file).ty(*ty_id).value,
                syntax::Type::Range { .. }
            )
        {
            let angle_args: Vec<syntax::GenericArg> = path
                .segments
                .last()
                .map(|s| s.arguments.clone())
                .unwrap_or_default();
            if angle_args.len() != 1 {
                self.error(
                    Code::E0340,
                    path.span,
                    "range predicate expects 1 integer argument",
                );
            } else if let Some(syntax::GenericArg::Value(arg_expr)) = angle_args.first() {
                self.expect(env, *arg_expr, &Ty::Int);
            }
            return Ty::Bool;
        }
        let (tf_params, builtin_ret, body_span) = match &decl.definition {
            syntax::TypeDefinition::Function(params, ret, body) => (
                params.clone(),
                Some(*ret),
                Some(self.ast(def_file).expr(*body).span),
            ),
            syntax::TypeDefinition::BuiltinFunction(params, ret) => {
                (params.clone(), Some(*ret), None)
            }
            _ => return Ty::Unknown,
        };
        let angle_args: Vec<syntax::GenericArg> = path
            .segments
            .last()
            .map(|s| s.arguments.clone())
            .unwrap_or_default();
        let (type_params, subject_opt, trailing_params) =
            crate::forms::partition_type_fn_params(&tf_params);
        let Some(subject_param) = subject_opt else {
            // Pure type-parameter value type function (e.g. `IsInt<T>`).
            let _ = self.type_arguments(env, id, &tf_params, &angle_args, path.span);
            if let Some(span) = body_span
                && let Some(ty) = self.types.get(&span)
            {
                return self.normalize(ty);
            }
            return Ty::Bool;
        };
        let mut value_params = Vec::with_capacity(1 + trailing_params.len());
        value_params.push(subject_param);
        value_params.extend(trailing_params.iter());

        let value_arg_count = angle_args.len().min(value_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        let mut state = self.init_style_a_tf_env(
            env,
            id,
            type_params,
            explicit_type_args,
            path.span,
            Some("too many arguments for static type function"),
        );
        let mut deferred_checks: Vec<(usize, syntax::ExprId)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                if let Some(deferred) = self.check_style_a_value_arg(
                    env,
                    &mut state,
                    param,
                    arg,
                    crate::forms::proof_forms::StyleAArgMode::InlineExpr,
                    path.span,
                ) {
                    deferred_checks.push((idx, deferred));
                }
            } else if param.default.is_none() {
                self.error(
                    Code::E0314,
                    path.span,
                    "missing required static type function argument",
                );
            }
        }
        self.finalize_style_a_type_params(
            env,
            &mut state,
            type_params,
            &def.name.value,
            path.span,
            false,
        );
        for (idx, arg_expr) in deferred_checks {
            if let Some(param) = value_params.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut state.tf_env, param)
                    .unwrap_or(Ty::Unknown);
                let _ = self.expect(env, arg_expr, &param_ty);
            }
        }
        if let Some(syntax::TypeFnReturn::Type(ret_id)) = builtin_ret {
            let ret_ty = self.type_expr(&mut state.tf_env, ret_id);
            let resolved = substitute(&ret_ty, &state.subst);
            return self.normalize(&resolved);
        }
        if let Some(span) = body_span
            && let Some(ty) = self.types.get(&span)
        {
            return self.normalize(ty);
        }
        Ty::Bool
    }

    fn arithmetic_result(&mut self, env: &Env, operand: &Ty) -> Ty {
        let base = self.normalize(operand).erased_base();
        if let Ty::Param(id) = base
            && !env.flags.shadow
        {
            self.arithmetic_parameters.insert(id);
        }
        base
    }

    pub(super) fn unary(
        &mut self,
        env: &mut Env,
        op: &syntax::Name,
        value: ExprId,
        expected: Option<&Ty>,
    ) -> Ty {
        let inner_expected = match op.value.as_str() {
            "ref" | "^mut" | "new" | "-" => expected,
            _ => None,
        };
        let prev_live_arg = env.flags.in_live_arg;
        if matches!(op.value.as_str(), "ref" | "^mut") {
            env.flags.in_live_arg = true;
        }
        let ty = self.expr(env, value, inner_expected);
        env.flags.in_live_arg = prev_live_arg;
        match op.value.as_str() {
            "!" => {
                if !self.fits(env, &ty, &Ty::Bool) {
                    self.error(Code::E0301, op.span, "logical negation requires bool");
                }
                Ty::Bool
            }
            "-" => {
                self.require_domain(env, &ty, &[Ty::Int, Ty::F32, Ty::F64], op.span);
                // The result has the same scalar representation, but the
                // operand's interval need not contain its negation. Derive
                // result bounds from the operation before choosing a width.
                self.arithmetic_result(env, &ty)
            }
            "~" => {
                self.require_domain(env, &ty, &[Ty::Int], op.span);
                self.arithmetic_result(env, &ty)
            }
            "^" => self.propagate(env, ty, op.span),
            "ref" | "^mut"
                if !matches!(
                    self.ast(env.ctx.file).expr(value).value,
                    syntax::Expr::Closure { .. }
                ) && self.is_non_writable_ty(env, &ty)
                    && !(op.value == "ref"
                        && self.is_must_consume_ty(env, &ty)
                        && !self.is_no_borrow_ty(env, &ty)) =>
            {
                self.error(
                    Code::E0401,
                    op.span,
                    "non-writable types do not have live access modes",
                );
                ty
            }
            _ => ty,
        }
    }

    pub(super) fn binary(
        &mut self,
        env: &mut Env,
        id: ExprId,
        op: &syntax::Name,
        left: ExprId,
        right: ExprId,
        expected: Option<&Ty>,
    ) -> Ty {
        let span = self.ast(env.ctx.file).expr(id).span;
        let name = op.value.as_str();
        let assignment = matches!(name, "=" | "+=" | "-=" | "*=" | "/=" | "%=");
        let ast = self.ast(env.ctx.file);
        let previous = env.flags.unrefined;
        let previous_map_store = env.flags.map_store;
        if assignment {
            env.flags.unrefined = Some(ast.expr(left).span);
        }
        if name == "=" {
            env.flags.map_store = Some(ast.expr(left).span);
        }
        let left_expected_owned = if name == "??" {
            expected
                .filter(|e| !matches!(self.normalize(e), Ty::Unknown | Ty::Never))
                .map(|e| self.make_option(e.clone()))
        } else {
            None
        };
        let left_expected = if name == "??" {
            left_expected_owned.as_ref()
        } else {
            expected.filter(|_| matches!(name, "+" | "-" | "*" | "/" | "%"))
        };
        let a = self.expr(env, left, left_expected);
        env.flags.unrefined = previous;
        env.flags.map_store = previous_map_store;
        let a = self.normalize(&a);
        let right_expected = if name == "??" {
            a.as_option(self.hir)
        } else if matches!(name, "<<" | ">>") {
            None
        } else {
            Some(&a)
        };
        let gate_depth = env.frame.staging_gates.len();
        let saved_assumed_guards = if matches!(name, "&&" | "||") && env.ctx.phase != Phase::Runtime
        {
            Some(env.generics.assumed_guards.clone())
        } else {
            None
        };
        let saved_refinements = if matches!(name, "&&" | "||") {
            let saved = env.flow.refinements.clone();
            self.relate(env, left, name == "&&");
            if let Some(span) = self.stage_condition(env, left, false) {
                env.frame
                    .staging_gates
                    .push(crate::staging::StaticGate::Condition {
                        span,
                        expected: name == "&&",
                    });
            }
            Some(saved)
        } else if name == "??" && a.as_option(self.hir).is_some() {
            let mut present = env.flow.refinements.clone();
            let (dctx, absent) = env.split_dbm();
            self.relate_option_tag(dctx, &mut present.dbm, left, true);
            self.relate_option_tag(dctx, absent, left, false);
            Some(present)
        } else {
            None
        };
        let b = if matches!(name, "=" | "??") {
            self.value_expr(env, right, right_expected)
        } else {
            self.expr(env, right, right_expected)
        };
        env.frame.staging_gates.truncate(gate_depth);
        if let Some(saved_guards) = saved_assumed_guards {
            env.generics_mut().assumed_guards = saved_guards;
        }
        if let Some(saved) = saved_refinements {
            let mut merged_call_proofs = saved.call_proofs.clone();
            merged_call_proofs.extend(
                env.flow
                    .refinements
                    .call_proofs
                    .iter()
                    .map(|(k, v)| (*k, v.clone())),
            );
            env.flow.refinements = self.merge_refinement_states(&saved, &env.flow.refinements);
            env.flow.refinements.call_proofs = merged_call_proofs;
        }
        let b = self.normalize(&b);
        if !assignment
            && matches!(
                name,
                "+" | "-"
                    | "*"
                    | "/"
                    | "%"
                    | "<<"
                    | ">>"
                    | "&"
                    | "|"
                    | "^"
                    | "<"
                    | ">"
                    | "<="
                    | ">="
            )
        {
            for expression in [left, right] {
                let span = ast.expr(expression).span;
                if let Some((code, cause_span)) =
                    self.proof_scratch.narrow_errors.get(&span).copied()
                {
                    self.error_diag(
                        lang_source::diag::Diagnostic::error(
                            code,
                            span,
                            "operation depends on an invalidated narrowing",
                        )
                        .with_label(cause_span, "narrowing invalidated here"),
                    );
                    return Ty::Unknown;
                }
            }
        }
        if matches!(
            name,
            "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | ">" | "<=" | ">="
        ) && matches!(a, Ty::Infer(_))
            && !matches!(b, Ty::Infer(_) | Ty::Unknown)
        {
            self.fits(env, &a, &b);
        }
        let a = self.normalize(&a);
        if name == "??" {
            if let Some(ty) = a.as_option(self.hir) {
                let ty = ty.clone();
                self.require(env, op.span, &b, &ty);
                return ty;
            }
            if matches!(a, Ty::Unknown | Ty::Never) {
                return Ty::Unknown;
            }
            self.error(Code::E0714, op.span, "fallback requires an option");
            return Ty::Unknown;
        }
        if matches!(name, "&&" | "||") {
            let valid = self.fits(env, &a, &Ty::Bool) && self.fits(env, &b, &Ty::Bool);
            if !valid {
                self.error(
                    Code::E0301,
                    op.span,
                    "logical operators require bool operands",
                );
            }
            return Ty::Bool;
        }
        let comparison = matches!(name, "==" | "!=" | "<" | ">" | "<=" | ">=");
        let base = if assignment {
            name.strip_suffix('=').unwrap_or_default()
        } else {
            name
        };
        let equality = matches!(name, "==" | "!=");
        if !equality
            || !matches!(
                (&a, &b),
                (Ty::TypeValue(_), Ty::TypeValue(_)) | (Ty::Entity(_), Ty::Entity(_))
            )
        {
            self.require(env, op.span, &b, &a);
        }
        let a = self.normalize(&a);
        match base {
            "" => {}
            "+" | "-" | "*" | "/" | "%" => {
                self.require_domain(env, &a, &[Ty::Int, Ty::F32, Ty::F64], op.span);
            }
            "&" | "|" | "^" | "<<" | ">>" => self.require_domain(env, &a, &[Ty::Int], op.span),
            "<" | ">" | "<=" | ">=" => {
                self.require_domain(
                    env,
                    &a,
                    &[Ty::Int, Ty::F32, Ty::F64, Ty::Str, Ty::Bytes],
                    op.span,
                );
            }
            "==" | "!="
                if !(self.is_none(env, left) || self.is_none(env, right))
                    && !self.equatable(env, &a, &mut HashSet::new()) =>
            {
                self.error(Code::E0327, op.span, "type does not support equality");
            }
            _ => {}
        }
        if matches!(base, "/" | "%" | "<<" | ">>") {
            if let Some(integer) = self.literal_integer(env, right)
                && (matches!(base, "/" | "%") && integer.is_zero()
                    || matches!(base, "<<" | ">>") && integer.is_negative()
                    || base == "<<" && integer > num_bigint::BigInt::from(65_536_u32))
            {
                let msg = if base == "<<" && integer > num_bigint::BigInt::from(65_536_u32) {
                    "left shift count exceeds maximum of 65536 bits"
                } else {
                    "invalid literal divisor or shift count"
                };
                self.error(Code::E0361, self.ast(env.ctx.file).expr(right).span, msg);
            } else if !env.flags.shadow && a.erased_base() == Ty::Int && b.erased_base() == Ty::Int
            {
                if matches!(base, "/" | "%") {
                    if self.is_proved_nonzero(env, right) {
                        self.proofs.proved_ops.insert(span);
                    } else {
                        let right_span = self.ast(env.ctx.file).expr(right).span;
                        let mut scratch = env.flow.refinements.dbm.clone();
                        let ra = self.expr_to_atom(env.dbm_ctx(), &mut scratch, right);
                        let goal = crate::solver::ProofPred::diff_ne(Some(ra), None, 0);
                        let mut diag = lang_source::diag::Diagnostic::error(
                            Code::E0361,
                            right_span,
                            "divisor is not statically proved non-zero; guard with 'if d != 0' or require '|> NonZero'",
                        );
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            &scratch,
                            &goal,
                        );
                        self.diagnostics.push(diag);
                    }
                } else if base == "<<" {
                    if self.is_proved_valid_left_shift(env, right) {
                        self.proofs.proved_ops.insert(span);
                        if self.is_proved_small_shift(env, right) {
                            self.proofs.proved_small_shifts.insert(span);
                        }
                    } else {
                        let right_span = self.ast(env.ctx.file).expr(right).span;
                        let mut scratch = env.flow.refinements.dbm.clone();
                        let ra = self.expr_to_atom(env.dbm_ctx(), &mut scratch, right);
                        let goal = if !scratch.is_nonneg(&ra) {
                            crate::solver::ProofPred::diff_le(None, Some(ra), 0)
                        } else {
                            crate::solver::ProofPred::diff_le(Some(ra), None, 65_536)
                        };
                        let mut diag = lang_source::diag::Diagnostic::error(
                            Code::E0361,
                            right_span,
                            "left shift count is not statically proved in 0..=65536; guard with 'if in(k, 0..=65536)' or require '|> 0..=65536'",
                        );
                        self.attach_proof_failure_notes(
                            Some(&env.frame),
                            &mut diag,
                            &scratch,
                            &goal,
                        );
                        self.diagnostics.push(diag);
                    }
                } else if self.is_proved_nonneg(env, right) {
                    self.proofs.proved_ops.insert(span);
                } else {
                    let right_span = self.ast(env.ctx.file).expr(right).span;
                    let mut scratch = env.flow.refinements.dbm.clone();
                    let ra = self.expr_to_atom(env.dbm_ctx(), &mut scratch, right);
                    let goal = crate::solver::ProofPred::diff_le(None, Some(ra), 0);
                    let mut diag = lang_source::diag::Diagnostic::error(
                        Code::E0361,
                        right_span,
                        "shift count is not statically proved non-negative; guard with 'if k >= 0' or require '|> Nat'",
                    );
                    self.attach_proof_failure_notes(Some(&env.frame), &mut diag, &scratch, &goal);
                    self.diagnostics.push(diag);
                }
            }
        }
        if assignment {
            if !env.flags.shadow {
                self.check_sigma_frozen_field_mutation(env, left, ast.expr(left).span);
            }
            let norm_a = self.normalize(&a);
            if name != "=" {
                self.arithmetic_result(env, &norm_a);
            }
            if !env.flags.shadow && Self::ty_contains_refinement(&norm_a) {
                if name == "=" {
                    self.verify_ty_refinements(
                        env,
                        right,
                        &norm_a,
                        ast.expr(right).span,
                        "assigned value does not satisfy refined type",
                    );
                } else {
                    // Sound compound assignment check: compute `new_atom = old_atom op right`
                    // in a scratch DBM BEFORE mutating `env`, preventing circular self-proof
                    // on dynamic places like `xs[i] += 5`.
                    self.verify_compound_assign_refinements(
                        env,
                        name,
                        left,
                        right,
                        &norm_a,
                        ast.expr(right).span,
                    );
                }
            }
            // Compute arithmetic bounds for compound assignments BEFORE `assign_place`
            // mutates/invalidates the LHS place in the DBM, so relational guards like
            // `count < limit - c.pos` prove `c.pos += count` fits in I64 identically to
            // `c.pos = c.pos + count`.
            if !env.flags.shadow
                && env.ctx.phase == Phase::Runtime
                && matches!(name, "+=" | "-=" | "*=" | "/=" | "%=")
                && norm_a.erased_base() == Ty::Int
                && let Some(bounds) = self.compute_expr_int_bounds(env, id, &Ty::Int)
            {
                self.proofs.expr_int_bounds.insert(span, bounds);
            }
            if name == "=" {
                match &self.ast(env.ctx.file).expr(left).value {
                    syntax::Expr::Index {
                        base, safe: false, ..
                    } => {
                        if let Some(local_id) = self.resolve_local_in(env.ctx.file, *base) {
                            self.record_deferred_container_write(env, local_id, right);
                        }
                    }
                    syntax::Expr::Path(path) => {
                        if let Some(local_id) = self.resolve(path.span) {
                            self.taint_deferred_container(local_id);
                        }
                    }
                    _ => {}
                }
            }
            self.assign_place(env, name, left, right, ast.expr(left).span);
            if name == "="
                && let Some(place) = self.resolve_place(env, left)
            {
                self.remove_unpacked_subtree(env, &place);
            }
            self.mark_unpacked_prefixes_in_expr(env, left, false);
            Ty::Unit
        } else if comparison {
            Ty::Bool
        } else {
            self.arithmetic_result(env, &a)
        }
    }

    pub(super) fn equatable(
        &mut self,
        env: &Env,
        ty: &Ty,
        seen: &mut HashSet<DefinitionId>,
    ) -> bool {
        match ty {
            Ty::Callable(_) => false,
            Ty::Domain(members) => members.iter().all(|m| self.equatable(env, m, seen)),
            Ty::Param(id) => env
                .generics
                .domains
                .get(id)
                .cloned()
                .is_none_or(|ms| ms.iter().all(|m| self.equatable(env, m, seen))),
            Ty::Literal(_) => true,
            Ty::Refined(base, _) => self.equatable(env, base, seen),
            Ty::Array(item) => self.equatable(env, &item.ty, seen),
            Ty::Tuple(items) => items.iter().all(|item| self.equatable(env, &item.ty, seen)),
            Ty::Record(fields, _) => fields
                .values()
                .all(|field| self.equatable(env, &field.ty, seen)),
            Ty::Map(key, value) => {
                self.equatable(env, key, seen) && self.equatable(env, &value.ty, seen)
            }
            Ty::Set(elem) => self.equatable(env, elem, seen),
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let result = if adt.is_linear || self.is_opaque_def(adt.definition) {
                    false
                } else if adt.kind == AdtKind::Sum {
                    let variants = self.sum_variants(adt);
                    if variants.is_empty()
                        && let Some(meta) = self.imported.type_meta.get(&adt.definition)
                    {
                        meta.equatable
                    } else {
                        variants
                            .values()
                            .flatten()
                            .all(|payload| self.equatable(env, payload, seen))
                    }
                } else if let Some(ty) = self.representation(env, adt) {
                    self.equatable(env, &ty, seen)
                } else if let Some(meta) = self.imported.type_meta.get(&adt.definition) {
                    meta.equatable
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

    pub(super) fn require_domain(&mut self, env: &Env, actual: &Ty, valid: &[Ty], span: Span) {
        let mut current = actual.clone();
        loop {
            match &current {
                Ty::Refined(base, _) => {
                    current = (**base).clone();
                    continue;
                }
                Ty::Literal(v) => {
                    current = Ty::literal_base(v);
                    continue;
                }
                _ => {}
            }
            break;
        }
        let valid_type = match &current {
            Ty::Param(id) => env
                .generics
                .domains
                .get(id)
                .is_some_and(|domain| domain.iter().all(|item| valid.contains(item))),
            Ty::Domain(domain) => {
                !domain.is_empty() && domain.iter().all(|item| valid.contains(item))
            }
            Ty::Unknown | Ty::Never => true,
            Ty::Infer(id) => self.is_float_infer(*id) && valid.contains(&Ty::F64),
            _ => valid.contains(&current),
        };
        if !valid_type {
            self.error(
                Code::E0327,
                span,
                format!("operator does not accept {}", actual.display(self.hir)),
            );
        }
    }

    pub(super) fn check_in_expr(
        &mut self,
        env: &mut Env,
        value: ExprId,
        target: &syntax::InTarget,
        span: Span,
    ) -> Ty {
        match target {
            syntax::InTarget::Range { start, end, .. } => {
                let val_ty = self.expr(env, value, None);
                let val_base = self.normalize(&val_ty).erased_base();
                let elem_ty = match val_base {
                    Ty::Int => Ty::Int,
                    Ty::F32 => Ty::F32,
                    Ty::F64 => Ty::F64,
                    Ty::Infer(id) if self.is_float_infer(id) => val_base,
                    Ty::Param(_) if self.is_float_scalar_in(&env.generics, &val_base) => val_base,
                    Ty::Unknown | Ty::Never | Ty::Infer(_) => {
                        let inferred = start
                            .or(*end)
                            .map(|b| self.expr(env, b, None))
                            .map(|t| self.normalize(&t).erased_base());
                        let chosen = match inferred {
                            Some(Ty::F32) => Ty::F32,
                            Some(Ty::F64) => Ty::F64,
                            Some(Ty::Infer(id)) if self.is_float_infer(id) => Ty::Infer(id),
                            _ => Ty::Int,
                        };
                        self.require(
                            env,
                            self.ast(env.ctx.file).expr(value).span,
                            &val_ty,
                            &chosen,
                        );
                        chosen
                    }
                    _ => {
                        self.error(
                            Code::E0327,
                            self.ast(env.ctx.file).expr(value).span,
                            format!(
                                "'in(value, range)' requires int, f32, or f64, found {}",
                                val_ty.display(self.hir)
                            ),
                        );
                        Ty::Int
                    }
                };
                for &bound in start.iter().chain(end) {
                    self.expect(env, bound, &elem_ty);
                }
                Ty::Bool
            }
            syntax::InTarget::Expr(target_expr) => {
                let target_ty = self.expr(env, *target_expr, None);
                let norm_target = self.normalize(&target_ty).erased_base();
                match norm_target {
                    Ty::Map(key_ty, _) | Ty::Set(key_ty) => {
                        self.expect(env, value, &key_ty);
                    }
                    Ty::TypeValue(_) => {
                        if env.ctx.phase == Phase::Runtime {
                            self.error(
                                Code::E0816,
                                span,
                                "type-set membership 'in(<T>, <TypeSet>)' requires 'meta' or 'meta if'",
                            );
                        }
                        let val_ty = self.expr(env, value, None);
                        let val_norm = self.normalize(&val_ty).erased_base();
                        if !matches!(val_norm, Ty::TypeValue(_) | Ty::Unknown | Ty::Never) {
                            self.error(
                                Code::E0301,
                                self.ast(env.ctx.file).expr(value).span,
                                "first argument to type-set 'in(...)' must be a static type value '<T>'",
                            );
                        }
                    }
                    Ty::TypeFn { params, result }
                        if env.ctx.phase == Phase::TypeEval
                            && matches!(result.as_ref(), Ty::Bool)
                            && params.len() == 1 =>
                    {
                        if let Some(p0) = params.first() {
                            self.expect(env, value, p0);
                        }
                    }
                    Ty::Callable(cb)
                        if env.ctx.phase == Phase::TypeEval
                            && matches!(cb.result, Ty::Bool)
                            && cb.parameters.len() == 1 =>
                    {
                        if let Some(p0) = cb.parameters.first() {
                            self.expect(env, value, &p0.ty);
                        }
                    }
                    Ty::Param(_) if env.ctx.phase == Phase::TypeEval => {
                        let _ = self.expr(env, value, None);
                    }
                    Ty::Unknown | Ty::Never => {
                        let _ = self.expr(env, value, None);
                    }
                    other => {
                        let _ = self.expr(env, value, None);
                        self.error(
                            Code::E0301,
                            self.ast(env.ctx.file).expr(*target_expr).span,
                            format!(
                                "'in(value, target)' requires a numeric range, Map, Set, or meta type set, found {}",
                                other.display(self.hir)
                            ),
                        );
                    }
                }
                Ty::Bool
            }
        }
    }

    pub(super) fn narrow_meta_in_domain(&self, env: &mut Env, expr: ExprId, truth: bool) {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if op.value == "!" => {
                self.narrow_meta_in_domain(env, *value, !truth);
            }
            Expr::In {
                value,
                target: syntax::InTarget::Expr(target_expr),
                ..
            } => {
                let val_span = ast.expr(*value).span;
                let target_span = ast.expr(*target_expr).span;
                let Some(Ty::TypeValue(Some(lhs_ty))) =
                    self.types.get(&val_span).map(|t| self.normalize(t))
                else {
                    return;
                };
                let Ty::Param(param_id) = self.normalize(&lhs_ty) else {
                    return;
                };
                let Some(Ty::TypeValue(Some(rhs_ty))) =
                    self.types.get(&target_span).map(|t| self.normalize(t))
                else {
                    return;
                };
                let rhs_members: Vec<Ty> = match self.normalize(&rhs_ty) {
                    Ty::Domain(ms) => ms,
                    other => vec![other],
                };
                if truth {
                    let narrowed = if let Some(existing) = env.generics.domains.get(&param_id) {
                        existing
                            .iter()
                            .filter(|m| rhs_members.contains(m))
                            .cloned()
                            .collect()
                    } else {
                        rhs_members
                    };
                    if let [only] = narrowed.as_slice() {
                        env.generics_mut()
                            .values
                            .insert(param_id, crate::GenericValue::Type(only.clone()));
                    }
                    if !narrowed.is_empty() {
                        env.generics_mut().domains.insert(param_id, narrowed);
                    }
                } else if let Some(existing) = env.generics.domains.get(&param_id) {
                    let narrowed: Vec<Ty> = existing
                        .iter()
                        .filter(|m| !rhs_members.contains(m))
                        .cloned()
                        .collect();
                    if let [only] = narrowed.as_slice() {
                        env.generics_mut()
                            .values
                            .insert(param_id, crate::GenericValue::Type(only.clone()));
                    }
                    if !narrowed.is_empty() {
                        env.generics_mut().domains.insert(param_id, narrowed);
                    }
                }
            }
            _ => {}
        }
    }
}
