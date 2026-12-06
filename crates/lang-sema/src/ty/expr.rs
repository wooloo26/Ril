mod builtins;
mod calls;
mod composites;
mod recur;
mod sums;

use std::{collections::HashSet, sync::Arc};

use lang_hir::{DefinitionId, DefinitionKind, Resolution};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Argument, Condition, Expr, ExprId, Mode, StmtKind, Transfer};
use num_traits::{Signed, Zero};

use super::{
    AdtKind, Callable, LiteralError, Member, Parameter, Ty, Value,
    check::{Checker, Env, Phase, substitute, unknown_callable},
    literal,
};

impl Checker<'_> {
    pub(super) fn expect(&mut self, env: &mut Env, expr: ExprId, expected: &Ty) -> Ty {
        let found = self.expr(env, expr, Some(expected));
        self.require(
            env,
            self.ast(env.ctx.file).expr(expr).span,
            &found,
            expected,
        );
        found
    }

    pub(super) fn expr(&mut self, env: &mut Env, id: ExprId, expected: Option<&Ty>) -> Ty {
        let check_tail = std::mem::replace(&mut env.flags.checking_fn_tail, false);
        let mut tail_checked_inside = false;
        let node = self.ast(env.ctx.file).expr(id);
        let known = expected.map(|ty| self.normalize(ty));
        let expected = known.as_ref();
        let span = node.span;
        if let Some((base, steps)) = self.ast(env.ctx.file).navigation_chain(id) {
            let ty = self.navigation(env, base, &steps);
            self.types.insert(span, ty.clone());
            if check_tail {
                self.verify_fn_return_proofs(env, Some(id), span);
            }
            return ty;
        }
        let ty = match &node.value {
            Expr::Path(path) => self.path_expr(env, path, expected, false),
            Expr::Unit => Ty::Unit,
            Expr::Literal(value) => self.literal_type(value, span),
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let syntax::StringPart::Interpolation(value) = part {
                        let ty = self.expr(env, *value, None);
                        let base_ty = self.normalize(&ty).erased_base();
                        if !matches!(
                            base_ty,
                            Ty::Str | Ty::Bool | Ty::Int | Ty::F64 | Ty::Unknown | Ty::Never
                        ) {
                            self.error(
                                Code::E0301,
                                self.ast(env.ctx.file).expr(*value).span,
                                "interpolation requires str, bool, int, or f64",
                            );
                        }
                    }
                }
                Ty::Str
            }
            Expr::Block {
                statements,
                helpers,
            } => self.check_block(
                env,
                statements,
                helpers,
                expected,
                span,
                check_tail,
                &mut tail_checked_inside,
            ),
            Expr::With {
                handlers,
                statements,
                helpers,
            } => self.check_with(
                env,
                handlers,
                statements,
                helpers,
                expected,
                span,
                check_tail,
                &mut tail_checked_inside,
            ),
            Expr::Unary { op, value } => self.unary(env, op, *value),
            Expr::Binary { op, left, right } => self.binary(env, op, *left, *right, expected, span),
            Expr::Cast { value, target } => {
                let actual = self.expr(env, *value, None);
                let target = self.type_expr(env, *target);
                if !self.sum_subset(env, &actual, &target) {
                    self.require(env, span, &actual, &target);
                }
                target
            }
            Expr::Pipeline {
                value,
                pipe_span,
                mode,
                mode_span,
                target,
                propagate,
            } => {
                let argument = Argument {
                    name: None,
                    mode: *mode,
                    mode_span: *mode_span,
                    pipe_span: Some(*pipe_span),
                    value: *value,
                };
                let target_node = self.ast(env.ctx.file).expr(*target);
                let result = if let Expr::Call { callee, args } = &target_node.value {
                    let arguments = std::iter::once(argument)
                        .chain(args.iter().cloned())
                        .collect::<Vec<_>>();
                    self.call(env, id, *callee, &arguments, expected, span)
                } else if matches!(target_node.value, Expr::Wrap { .. }) {
                    self.expr(env, *value, None);
                    self.error(
                        Code::E0338,
                        target_node.span,
                        "nominal wrapper cannot be a direct pipeline target; use a closure",
                    );
                    Ty::Unknown
                } else {
                    self.call(env, id, *target, &[argument], expected, span)
                };
                if *propagate {
                    self.propagate(env, result, span)
                } else {
                    result
                }
            }
            Expr::Member { base, member, .. } => {
                let receiver = self.expr(env, *base, None);
                if receiver.is_option(self.hir)
                    && let Some((code, cause_span)) = self
                        .proof_scratch
                        .narrow_errors
                        .get(&self.ast(env.ctx.file).expr(*base).span)
                        .copied()
                {
                    self.error_diag(
                        lang_source::diag::Diagnostic::error(
                            code,
                            span,
                            "projection depends on an invalidated narrowing",
                        )
                        .with_label(cause_span, "narrowing invalidated here"),
                    );
                    return Ty::Unknown;
                }
                self.project(env, member, &receiver, span, false)
            }
            Expr::Raw(base) => {
                let base_ty = self.expr(env, *base, None);
                let norm = self.normalize(&base_ty);
                if let Ty::Draft(wrapped) = &norm
                    && let Ty::Adt(adt) = self.normalize(wrapped)
                    && self.has_type_invariants(adt.definition)
                {
                    self.error(
                        Code::E0536,
                        span,
                        "cannot project into a draft of a type with a static invariant; replace the whole value instead",
                    );
                }
                self.unwrap_raw_ty(env, &norm, span)
            }
            Expr::Index { base, index, .. } => {
                let base_ty = self.expr(env, *base, None);
                let ty = self.index(env, Some(*base), base_ty.clone(), *index, false, span);
                if !env.flags.shadow
                    && self.normalize(&base_ty) == Ty::Bytes
                    && self.normalize(&ty) == Ty::Int
                    && let Some(place) = self.resolve_place(env, id)
                {
                    env.flow.refinements.dbm.add_le(
                        crate::ty::dbm::Atom::Zero,
                        crate::ty::dbm::Atom::Val(place.clone()),
                        0,
                    );
                    env.flow.refinements.dbm.add_le(
                        crate::ty::dbm::Atom::Val(place),
                        crate::ty::dbm::Atom::Zero,
                        255,
                    );
                }
                ty
            }
            Expr::Range { start, end, .. } => {
                if env.ctx.phase == Phase::TypeEval {
                    let hint = match expected {
                        Some(Ty::TypeFn { params, .. }) => params.first(),
                        _ => None,
                    };
                    let elem_ty = self.infer_range_proof_elem_ty(env, *start, *end, hint);
                    for &value in start.iter().chain(end) {
                        self.expect(env, value, &elem_ty);
                    }
                    Ty::TypeFn {
                        params: vec![elem_ty],
                        result: Box::new(Ty::Bool),
                    }
                } else {
                    for &value in start.iter().chain(end) {
                        self.expect(env, value, &Ty::Int);
                    }
                    self.error(
                        Code::E0301,
                        span,
                        "range syntax '..' / '..=' is only valid in 'in(...)', 'recur' loops, slices, and match patterns",
                    );
                    Ty::Unknown
                }
            }
            Expr::In { value, target, .. } => self.check_in_expr(env, *value, target, span),
            Expr::Call { callee, args } => self.call(env, id, *callee, args, expected, span),
            Expr::Wrap { path, args } => self.wrap(env, path, args, expected, span),
            Expr::DynamicMember { path, member, args } => {
                self.dynamic_member(env, path, *member, args.as_deref(), expected, span)
            }
            Expr::Record { name, fields } => {
                self.record(env, name.as_ref(), fields, expected, span)
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                value,
            } => self.mapped_record_expr(
                env,
                name.as_ref(),
                storage,
                *pattern,
                *iterable,
                *value,
                expected,
                span,
            ),
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => self.mapped_tuple_expr(env, *pattern, *iterable, *value, expected, span),
            Expr::Array(items) => {
                let expected_base = expected.map(|t| {
                    let mut cur = self.normalize(t);
                    while let Ty::Refined(base, _) = cur {
                        cur = self.normalize(&base);
                    }
                    cur
                });
                let mut member = if let Some(Ty::Array(member)) = &expected_base {
                    self.literal_element(env, items.first().copied(), member)
                } else {
                    self.inferred_element(env, items.first().copied())
                };
                if items.is_empty() && expected.is_none() {
                    self.error(
                        Code::E0344,
                        span,
                        "empty array requires an expected element type",
                    );
                }
                for &item in items {
                    self.receive_literal_element(env, item, &mut member);
                }
                Ty::Array(Box::new(member))
            }
            Expr::Tuple(items) => {
                let expected_base = expected.map(|t| {
                    let mut cur = self.normalize(t);
                    while let Ty::Refined(base, _) = cur {
                        cur = self.normalize(&base);
                    }
                    cur
                });
                let mut members = Vec::new();
                for (position, &item) in items.iter().enumerate() {
                    let member = match &expected_base {
                        Some(Ty::Tuple(known)) => known.get(position),
                        _ => None,
                    };
                    let ty = self.expr(env, item, member.map(|m| &m.ty));
                    if !env.flags.shadow
                        && let Some(m) = member
                        && matches!(self.normalize(&m.ty), Ty::Refined(..) | Ty::Literal(_))
                    {
                        let item_span = self.ast(env.ctx.file).expr(item).span;
                        self.verify_ty_refinements(
                            env,
                            item,
                            &m.ty,
                            item_span,
                            "tuple element does not satisfy refined type",
                        );
                    }
                    members.push(Member {
                        mode: member.map_or(super::MemberMode::PLAIN, |m| {
                            self.literal_element(env, Some(item), m).mode
                        }),
                        ty,
                    });
                }
                Ty::Tuple(members)
            }
            Expr::Map(items) => {
                let expected_base = expected.map(|t| {
                    let mut cur = self.normalize(t);
                    while let Ty::Refined(base, _) = cur {
                        cur = self.normalize(&base);
                    }
                    cur
                });
                let (key, mut member) = match &expected_base {
                    Some(Ty::Map(key, value)) => (
                        (**key).clone(),
                        self.literal_element(env, items.first().map(|(_, value)| *value), value),
                    ),
                    _ => (
                        self.fresh(),
                        self.inferred_element(env, items.first().map(|(_, value)| *value)),
                    ),
                };
                if items.is_empty() && expected.is_none() {
                    self.error(
                        Code::E0344,
                        span,
                        "empty map requires expected key and value types",
                    );
                }
                for &(k, v) in items {
                    self.expect(env, k, &key);
                    self.receive_literal_element(env, v, &mut member);
                }
                if !self.eligible_key(env, &self.normalize(&key), &mut HashSet::new()) {
                    self.error(Code::E0328, span, "invalid map key type");
                }
                Ty::Map(Box::new(key), Box::new(member))
            }
            Expr::Quote(ty) => {
                let prev = env.flags.allow_domain;
                env.flags.allow_domain = true;
                let inner = self.type_expr(env, *ty);
                env.flags.allow_domain = prev;
                Ty::TypeValue(Some(Box::new(inner)))
            }
            Expr::Meta(inner) => self.check_meta(env, *inner, expected, span),
            Expr::MetaBlock { deps, body } => {
                self.check_meta_block(env, deps, *body, expected, span)
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => self.check_if(
                env,
                *is_meta,
                condition,
                *yes,
                *no,
                expected,
                span,
                check_tail,
                &mut tail_checked_inside,
            ),
            Expr::RecurLoop {
                inits,
                spec,
                body,
                exit,
            } => self.check_recur_loop(
                env,
                inits,
                spec,
                *body,
                *exit,
                expected,
                span,
                check_tail,
                &mut tail_checked_inside,
            ),
            Expr::RecurJump { args } => {
                if check_tail {
                    tail_checked_inside = true;
                }
                self.check_recur_jump(env, args, span)
            }
            Expr::Match {
                is_meta,
                value,
                arms,
                ..
            } => {
                let input = if *is_meta {
                    let mut scrut_env = env.clone();
                    scrut_env.ctx.phase = Phase::MetaValue;
                    if env.ctx.phase == Phase::Runtime {
                        scrut_env.flags.static_boundary =
                            Some(self.ast(env.ctx.file).expr(*value).span);
                    }
                    self.expr(&mut scrut_env, *value, None)
                } else {
                    self.expr(env, *value, None)
                };
                if check_tail {
                    tail_checked_inside = true;
                }
                self.check_match(
                    env,
                    *is_meta,
                    arms,
                    (*value, &input),
                    expected,
                    span,
                    check_tail,
                )
            }
            Expr::GuardMatch {
                is_meta,
                arms,
                helpers,
            } => {
                if check_tail {
                    tail_checked_inside = true;
                }
                self.check_guard_match(env, *is_meta, arms, helpers, expected, span, check_tail)
            }
            Expr::Closure {
                params,
                obligations,
                body,
            } => {
                if env.ctx.phase == Phase::Runtime
                    && !env.flags.shadow
                    && params.iter().any(|param| param.is_meta)
                {
                    self.error(
                        Code::E0810,
                        span,
                        "callables with meta parameters require a direct call",
                    );
                }
                self.closure(env, (span, params), obligations, *body, expected)
            }
            Expr::Accessor(segments) => {
                let label = match expected {
                    Some(Ty::Callable(call)) => call.parameters.first().map(|p| p.ty.clone()),
                    _ => None,
                }
                .unwrap_or(Ty::Unknown);
                let mut base = self.normalize(&label);
                let mut optional = false;
                for (safe, coordinate) in segments {
                    optional |= *safe;
                    base = if optional && let Some(inner) = base.as_option(self.hir).cloned() {
                        let next = self.project(env, coordinate, &inner, span, false);
                        if *safe && next.is_option(self.hir) {
                            next
                        } else {
                            self.make_option(next)
                        }
                    } else {
                        self.project(env, coordinate, &base, span, false)
                    };
                }
                Ty::Callable(Arc::new(Callable {
                    parameters: vec![Parameter {
                        label: None,
                        mode: Mode::Plain,
                        ty: label,
                        optional: false,
                        is_meta: false,
                    }],
                    result: base,
                    ..unknown_callable()
                }))
            }
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => {
                self.check_return(env, *value, span);
                Ty::Never
            }
            Expr::Hole => {
                self.error(Code::E0360, span, "unfinished expression hole");
                Ty::Never
            }
        };
        let ty = self.apply_refinement(env, id, ty);
        self.types.insert(span, ty.clone());
        if check_tail && !tail_checked_inside {
            self.verify_fn_return_proofs(env, Some(id), span);
        }
        ty
    }

    fn check_ctl_block_tail(
        &mut self,
        env: &mut Env,
        statements: &[syntax::StmtId],
        expected: Option<&Ty>,
        check_tail: bool,
        tail_checked_inside: &mut bool,
        ctl_arm_results: &mut Vec<Ty>,
    ) -> Ty {
        let mut result = Ty::Unit;
        let mut direct_handlers: Vec<syntax::Handler> = Vec::new();
        let mut saved_pre_direct: Option<HashSet<String>> = None;
        let mut handler_arm_effects: HashSet<String> = HashSet::new();
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            if let StmtKind::WithExpr { desugared, .. } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                let right = self.expr(env, desugared, expected);
                if result != Ty::Never {
                    result = right;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                break;
            }
            if let StmtKind::With(handler) = &self.ast(env.ctx.file).stmt(item).value.kind {
                if !handler.is_ctl {
                    let handler = handler.as_ref().clone();
                    if saved_pre_direct.is_none() {
                        saved_pre_direct = Some(std::mem::take(&mut env.flow.effects.effects_seen));
                    }
                    let body_so_far = std::mem::take(&mut env.flow.effects.effects_seen);
                    let _ = self.statement(env, item, last);
                    handler_arm_effects.extend(std::mem::take(&mut env.flow.effects.effects_seen));
                    env.flow.effects.effects_seen = body_so_far;
                    direct_handlers.push(handler);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    expected,
                    check_tail,
                    tail_checked_inside,
                    ctl_arm_results,
                );
                if result != Ty::Never {
                    result = body_res;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let handled = self.handled_effect_labels(env, std::slice::from_ref(handler));
                let mut residual: Vec<String> = body_effects
                    .into_iter()
                    .filter(|e| !handled.contains(e))
                    .collect();
                residual.sort();
                env.flow.effects.effects_seen = saved_effects;
                env.flow
                    .effects
                    .effects_seen
                    .extend(residual.iter().cloned());
                env.flow.effects.effect_vars_seen = saved_effect_vars;
                env.flow.effects.effect_vars_seen.extend(body_effect_vars);
                env.flow.effects.open_effects_seen = saved_open || body_open;
                env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
                let mut arm_env = env.clone();
                arm_env.flow.refinements = pre_refinements;
                if let Some(arm_res) = self.check_handler_arm(
                    &mut arm_env,
                    handler,
                    expected,
                    &residual,
                    (body_open, body_direct),
                ) {
                    ctl_arm_results.push(arm_res);
                }
                env.merge_effects_from(&arm_env);
                break;
            }
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, expected)
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if let Some(saved) = saved_pre_direct {
            let handled = self.handled_effect_labels(env, &direct_handlers);
            let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
            env.flow.effects.effects_seen = saved;
            env.flow.effects.effects_seen.extend(handler_arm_effects);
            env.flow
                .effects
                .effects_seen
                .extend(body_effects.into_iter().filter(|e| !handled.contains(e)));
        }
        result
    }

    fn handled_effect_labels(
        &mut self,
        env: &mut Env,
        handlers: &[syntax::Handler],
    ) -> HashSet<String> {
        let mut handled_ops: HashSet<(lang_hir::DefinitionId, String)> = HashSet::new();
        let mut candidates: Vec<(lang_hir::DefinitionId, String)> = Vec::new();
        for handler in handlers {
            if let Some(op_id) = self.resolve(handler.operation.span)
                && let Some(eff_def) = self.hir.operation_effect(op_id)
            {
                let _ = self.operation_instance(env, op_id, &handler.operation);
                let label = self
                    .effects
                    .operation_effects
                    .get(&handler.operation.span)
                    .cloned()
                    .unwrap_or_else(|| self.hir.effect_label(eff_def));
                handled_ops.insert((op_id, label.clone()));
                candidates.push((eff_def, label));
            }
        }
        let mut handled = HashSet::new();
        for (eff_def, label) in candidates {
            let ops: Vec<_> = self.hir.effect_operations(eff_def).collect();
            if !ops.is_empty()
                && ops.iter().all(|&op_id| {
                    handled_ops
                        .iter()
                        .any(|(h_op, h_lbl)| *h_op == op_id && h_lbl == &label)
                })
            {
                handled.insert(label);
            }
        }
        let handled_op_ids: HashSet<_> = handled_ops.iter().map(|(op_id, _)| *op_id).collect();
        let all_effects: Vec<_> = self
            .hir
            .definitions()
            .filter(|(_, d)| matches!(d.kind, lang_hir::DefinitionKind::Effect(_)))
            .map(|(id, _)| (id, self.hir.effect_label(id)))
            .collect();
        for (eff_def, label) in all_effects {
            let ops: Vec<_> = self.hir.effect_operations(eff_def).collect();
            if !ops.is_empty() && ops.iter().all(|op_id| handled_op_ids.contains(op_id)) {
                handled.insert(label);
            }
        }
        handled
    }

    fn strip_live_modes(ty: &Ty) -> Ty {
        match ty {
            Ty::Array(member) => {
                Ty::Array(Box::new(Member::plain(Self::strip_live_modes(&member.ty))))
            }
            Ty::Map(key, member) => Ty::Map(
                Box::new(Self::strip_live_modes(key)),
                Box::new(Member::plain(Self::strip_live_modes(&member.ty))),
            ),
            Ty::Record(fields, open) => Ty::Record(
                fields
                    .iter()
                    .map(|(name, member)| {
                        (
                            name.clone(),
                            Member::plain(Self::strip_live_modes(&member.ty)),
                        )
                    })
                    .collect(),
                *open,
            ),
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|member| Member::plain(Self::strip_live_modes(&member.ty)))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    pub(super) fn literal_type(&mut self, syntax: &syntax::Literal, span: Span) -> Ty {
        match literal(syntax) {
            Ok(Value::Int(_)) => Ty::Int,
            Ok(Value::F64(_)) => Ty::F64,
            Ok(Value::Str(_)) => Ty::Str,
            Ok(Value::Bytes(_)) => Ty::Bytes,
            Ok(Value::Bool(_)) => Ty::Bool,
            Err(LiteralError::Overflow) => {
                self.error(
                    Code::E0326,
                    span,
                    "floating literal is outside the finite f64 range",
                );
                Ty::Unknown
            }
            _ => Ty::Unknown,
        }
    }

    fn path_expr(
        &mut self,
        env: &mut Env,
        path: &syntax::Path,
        expected: Option<&Ty>,
        called: bool,
    ) -> Ty {
        if let Some(id) = self.resolve(path.span) {
            let def = self.hir.definition(id);
            if self.hir.is_erased_index(id) {
                if env.ctx.phase == Phase::Runtime && !env.flags.shadow {
                    self.error(
                        Code::E0817,
                        path.span,
                        format!(
                            "erased index '{}' cannot be evaluated at runtime; bind a runtime value (e.g. 'len(xs)') instead",
                            def.name.value
                        ),
                    );
                }
                return Ty::Int;
            }
            if matches!(def.kind, DefinitionKind::Variant(_)) {
                return self.variant(env, id, expected, path.span);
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
            let ty = self.def_type(env, id, path.span, called);
            let ty = substitute(&ty, &env.generics.values);
            if !called
                && let Some(seg) = path.segments.last()
                && !seg.arguments.is_empty()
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
                    return substitute(&ty, &generic);
                }
            }
            ty
        } else {
            if matches!(self.hir.resolve(path.span), Some(Resolution::Module(_))) {
                self.error(Code::E0319, path.span, "module cannot be used as a value");
            }
            Ty::Unknown
        }
    }

    pub(in crate::ty) fn check_inline_value_tf_call(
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
        let def_scope = def.scope;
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
            syntax::TypeDefinition::Function(params, body) => (
                params.clone(),
                None,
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
            super::forms::partition_type_fn_params(&tf_params);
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

        let mut tf_env = Env::new(def_file, def_scope);
        tf_env.ctx.phase = Phase::TypeEval;
        tf_env.ctx.caller_scope = Some(env.effective_scope());
        tf_env.ctx.error_span = Some(path.span);

        let value_arg_count = angle_args.len().min(value_params.len());
        let explicit_type_args = angle_args.get(value_arg_count..).unwrap_or(&[]);
        if explicit_type_args.len() > type_params.len() {
            self.error(
                Code::E0340,
                path.span,
                "too many arguments for static type function",
            );
        }
        let mut subst = std::collections::HashMap::new();
        let mut type_param_ids = Vec::new();
        for (idx, tp) in type_params.iter().enumerate() {
            let Some(pid) = self.resolve(tp.name.span) else {
                continue;
            };
            let gv = if let Some(arg) = explicit_type_args.get(idx) {
                self.generic_argument(env, tp, arg, path.span)
            } else {
                super::GenericValue::Type(self.fresh())
            };
            subst.insert(pid, gv.clone());
            tf_env.generics_mut().values.insert(pid, gv);
            type_param_ids.push((idx, pid));
        }
        let mut deferred_checks: Vec<(usize, syntax::ExprId)> = Vec::new();
        for (idx, param) in value_params.iter().enumerate() {
            if let Some(arg) = angle_args.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut tf_env, param)
                    .unwrap_or(Ty::Unknown);
                let expected_arg = substitute(&param_ty, &subst);
                match arg {
                    syntax::GenericArg::Value(arg_expr) => {
                        if param_ty == Ty::Unknown
                            && (!param.bound.is_empty() || !param.guards.is_empty())
                        {
                            deferred_checks.push((idx, *arg_expr));
                        } else {
                            let _ = self.expect(env, *arg_expr, &expected_arg);
                        }
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_path)) =
                            self.value_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        let actual = self.check_inline_value_tf_call(env, sub_id, &sub_path);
                        self.require(env, sub_path.span, &actual, &expected_arg);
                    }
                    syntax::GenericArg::Type(ty_id)
                        if let Some((sub_id, sub_span)) =
                            self.unapplied_type_fn_in_type_arg(env.ctx.file, *ty_id) =>
                    {
                        if let Some(actual) = self.type_fn_as_value_ty(env, sub_id) {
                            self.require(env, sub_span, &actual, &expected_arg);
                        } else {
                            self.error(
                                Code::E0314,
                                sub_span,
                                "expected value argument for static type function parameter",
                            );
                        }
                    }
                    _ => {
                        self.error(
                            Code::E0314,
                            path.span,
                            "expected value argument for static type function parameter",
                        );
                    }
                }
            } else if param.default.is_none() {
                self.error(
                    Code::E0314,
                    path.span,
                    "missing required static type function argument",
                );
            }
        }
        for (idx, pid) in type_param_ids {
            let Some(tp) = type_params.get(idx) else {
                continue;
            };
            if let Some(super::GenericValue::Type(actual)) = subst.get(&pid) {
                let actual = self.normalize(actual);
                tf_env
                    .generics_mut()
                    .values
                    .insert(pid, super::GenericValue::Type(actual.clone()));
                if !matches!(actual, Ty::Infer(_) | Ty::Unknown) {
                    self.validate_static_checks(
                        &mut tf_env,
                        tp,
                        &super::GenericValue::Type(actual),
                        path.span,
                    );
                }
            }
        }
        for (idx, arg_expr) in deferred_checks {
            if let Some(param) = value_params.get(idx) {
                let param_ty = self
                    .value_generic_param_type(&mut tf_env, param)
                    .unwrap_or(Ty::Unknown);
                let _ = self.expect(env, arg_expr, &param_ty);
            }
        }
        if let Some(ret_id) = builtin_ret {
            let ret_ty = self.type_expr(&mut tf_env, ret_id);
            let resolved = substitute(&ret_ty, &subst);
            return self.normalize(&resolved);
        }
        if let Some(span) = body_span
            && let Some(ty) = self.types.get(&span)
        {
            return self.normalize(ty);
        }
        Ty::Bool
    }

    fn unary(&mut self, env: &mut Env, op: &syntax::Name, value: ExprId) -> Ty {
        let ty = self.expr(env, value, None);
        match op.value.as_str() {
            "!" => {
                if !self.fits(env, &ty, &Ty::Bool) {
                    self.error(Code::E0350, op.span, "logical negation requires bool");
                }
                Ty::Bool
            }
            "-" => {
                self.require_domain(env, &ty, &[Ty::Int, Ty::F64], op.span);
                ty
            }
            "~" => {
                self.require_domain(env, &ty, &[Ty::Int], op.span);
                ty
            }
            "?" => self.propagate(env, ty, op.span),
            "ref" | "^mut" if self.is_value_ty(env, &ty) => {
                self.error(
                    Code::E0402,
                    op.span,
                    "value types do not have live access modes",
                );
                ty
            }
            _ => ty,
        }
    }

    fn binary(
        &mut self,
        env: &mut Env,
        op: &syntax::Name,
        left: ExprId,
        right: ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let name = op.value.as_str();
        let assignment = matches!(
            name,
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
        );
        let ast = self.ast(env.ctx.file);
        let previous = env.flags.unrefined;
        let previous_map_store = env.flags.map_store;
        if assignment {
            env.flags.unrefined = Some(ast.expr(left).span);
        }
        if name == "=" {
            env.flags.map_store = Some(ast.expr(left).span);
        }
        let a = self.expr(
            env,
            left,
            if name == "??" {
                None
            } else {
                expected.filter(|_| matches!(name, "+" | "-" | "*" | "/" | "%"))
            },
        );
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
        let saved_refinements = if matches!(name, "&&" | "||") {
            let saved = env.flow.refinements.clone();
            self.relate(env, left, name == "&&");
            if let Some(span) = self.stage_condition(env, left, false) {
                env.frame
                    .staging_gates
                    .push(super::staging::StaticGate::Condition {
                        span,
                        expected: name == "&&",
                    });
            }
            Some(saved)
        } else {
            None
        };
        let b = self.expr(env, right, right_expected);
        env.frame.staging_gates.truncate(gate_depth);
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
                    Code::E0350,
                    op.span,
                    "logical operators require bool operands",
                );
            }
            return Ty::Bool;
        }
        let comparison = matches!(name, "==" | "!=" | "<" | ">" | "<=" | ">=");
        if matches!(name, "==" | "!=") && [left, right].iter().any(|&expr| self.is_none(env, expr))
        {
            for (id, ty) in [(left, &a), (right, &b)] {
                if self.is_none(env, id) {
                    continue;
                }
                let span = ast.expr(id).span;
                if (self.proofs.narrowings.contains_key(&span)
                    && !ty.is_option(self.hir)
                    && !matches!(ty, Ty::Unknown))
                    || self.is_known_none(env, id)
                {
                    self.error(
                        Code::E0311,
                        span,
                        "None test contradicts the current narrowing",
                    );
                    return Ty::Bool;
                }
            }
        }
        let base = if assignment {
            name.strip_suffix('=').unwrap_or_default()
        } else {
            name
        };
        let equality = matches!(name, "==" | "!=");
        if !equality || !matches!((&a, &b), (Ty::TypeValue(_), Ty::TypeValue(_))) {
            self.require(env, op.span, &b, &a);
        }
        match base {
            "" => {}
            "+" | "-" | "*" | "/" | "%" => {
                self.require_domain(env, &a, &[Ty::Int, Ty::F64], op.span);
            }
            "&" | "|" | "^" | "<<" | ">>" => self.require_domain(env, &a, &[Ty::Int], op.span),
            "<" | ">" | "<=" | ">=" => {
                self.require_domain(env, &a, &[Ty::Int, Ty::F64, Ty::Str, Ty::Bytes], op.span);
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
                    || matches!(base, "<<" | ">>") && integer.is_negative())
            {
                self.error(
                    Code::E0361,
                    self.ast(env.ctx.file).expr(right).span,
                    "invalid literal divisor or shift count",
                );
            } else if !env.flags.shadow && a.erased_base() == Ty::Int && b.erased_base() == Ty::Int
            {
                if matches!(base, "/" | "%") {
                    if self.is_proved_nonzero(env, right) {
                        self.proofs.proved_ops.insert(span);
                    } else {
                        self.error(
                            Code::E0361,
                            self.ast(env.ctx.file).expr(right).span,
                            "divisor is not statically proved non-zero; guard with 'if d != 0' or require '|> NonZero'",
                        );
                    }
                } else if self.is_proved_nonneg(env, right) {
                    self.proofs.proved_ops.insert(span);
                    if base == "<<" && self.is_proved_small_shift(env, right) {
                        self.proofs.proved_small_shifts.insert(span);
                    }
                } else {
                    self.error(
                        Code::E0361,
                        self.ast(env.ctx.file).expr(right).span,
                        "shift count is not statically proved non-negative; guard with 'if k >= 0' or require '|> Nat'",
                    );
                }
            }
        }
        if assignment {
            if !env.flags.shadow && matches!(self.normalize(&a), Ty::Refined(..) | Ty::Literal(_)) {
                if name == "=" {
                    self.verify_ty_refinements(
                        env,
                        right,
                        &a,
                        ast.expr(right).span,
                        "assigned value does not satisfy refined type",
                    );
                } else {
                    self.assign_place(env, name, left, right, ast.expr(left).span);
                    self.verify_ty_refinements(
                        env,
                        left,
                        &a,
                        ast.expr(right).span,
                        "assigned value does not satisfy refined type",
                    );
                    return Ty::Unit;
                }
            }
            self.assign_place(env, name, left, right, ast.expr(left).span);
            Ty::Unit
        } else if comparison {
            Ty::Bool
        } else {
            a.erased_base()
        }
    }

    pub(super) fn is_none(&self, env: &Env, id: ExprId) -> bool {
        matches!(&self.ast(env.ctx.file).expr(id).value, Expr::Path(path) if path.segments.last().is_some_and(|part| part.name.value == "None"))
    }

    fn equatable(&mut self, env: &Env, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
        match ty {
            Ty::Callable(_) | Ty::Draft(_) => false,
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
            Ty::Adt(adt) if seen.insert(adt.definition) => {
                let result = if adt.is_linear {
                    false
                } else if matches!(adt.kind, AdtKind::Sum | AdtKind::OpaqueSum) {
                    self.sum_variants(adt)
                        .values()
                        .flatten()
                        .all(|payload| self.equatable(env, payload, seen))
                } else {
                    self.representation(env, adt)
                        .is_none_or(|ty| self.equatable(env, &ty, seen))
                };
                seen.remove(&adt.definition);
                result
            }
            _ => true,
        }
    }

    pub(super) fn literal_integer(&self, env: &Env, id: ExprId) -> Option<num_bigint::BigInt> {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(id).value {
            Expr::Literal(number) => match literal(number).ok()? {
                Value::Int(number) => Some(number),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.literal_integer(env, *value).map(|i| -i)
            }
            _ => None,
        }
    }

    fn require_domain(&mut self, env: &Env, actual: &Ty, valid: &[Ty], span: Span) {
        let mut current = actual.clone();
        loop {
            match &current {
                Ty::Adt(adt)
                    if adt.kind == AdtKind::Opaque
                        && adt.is_transparent_in(self.hir, env.ctx.scope) =>
                {
                    if let Some(rep) = self.representation(env, adt) {
                        current = rep;
                        continue;
                    }
                }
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
            Ty::Unknown | Ty::Never => true,
            Ty::Infer(_) => false,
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

    fn check_in_expr(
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
                    Ty::F64 => Ty::F64,
                    Ty::Unknown | Ty::Never | Ty::Infer(_) => {
                        let inferred = start
                            .or(*end)
                            .map(|b| self.expr(env, b, None))
                            .map(|t| self.normalize(&t).erased_base());
                        let chosen = match inferred {
                            Some(Ty::F64) => Ty::F64,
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
                                "'in(value, range)' requires int or f64, found {}",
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
                let mut norm_target = self.normalize(&target_ty).erased_base();
                while let Ty::Draft(inner) = norm_target {
                    norm_target = self.normalize(&inner).erased_base();
                }
                match norm_target {
                    Ty::Map(key_ty, _) => {
                        self.expect(env, value, &key_ty);
                    }
                    Ty::Adt(adt)
                        if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Set) =>
                    {
                        if let Some(super::GenericValue::Type(elem_ty)) = adt.arguments.first() {
                            self.expect(env, value, elem_ty);
                        } else {
                            let _ = self.expr(env, value, None);
                        }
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

    fn narrow_meta_in_domain(&self, env: &mut Env, expr: ExprId, truth: bool) {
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
                            .insert(param_id, super::GenericValue::Type(only.clone()));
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
                            .insert(param_id, super::GenericValue::Type(only.clone()));
                    }
                    if !narrowed.is_empty() {
                        env.generics_mut().domains.insert(param_id, narrowed);
                    }
                }
            }
            _ => {}
        }
    }

    pub(super) fn condition(&mut self, env: &mut Env, condition: &Condition) {
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Let { pattern, value, .. } => {
                    let ty = self.expr(env, *value, None);
                    self.pattern(env, *pattern, &ty);
                }
                syntax::ConditionItem::Expr(value) => {
                    let ty = self.expr(env, *value, Some(&Ty::Bool));
                    if !self.fits(env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0350,
                            self.ast(env.ctx.file).expr(*value).span,
                            "condition must be bool",
                        );
                    }
                }
            }
        }
    }

    /// Checks a `Condition` chain left-to-right in `yes_env` (interleaving type checking and
    /// positive narrowing) and returns a sound `no_env` (with no chain-local bindings) representing
    /// the joined failure state across all short-circuit failure exits.
    pub(super) fn check_condition_chain(
        &mut self,
        base_env: &Env,
        yes_env: &mut Env,
        condition: &Condition,
        require_pure_negation: bool,
    ) -> Env {
        if let [single] = condition.items.as_slice() {
            match single {
                syntax::ConditionItem::Expr(expr) => {
                    yes_env.clear_effects_seen();
                    let ty = self.expr(yes_env, *expr, Some(&Ty::Bool));
                    if !self.fits(yes_env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0350,
                            self.ast(yes_env.ctx.file).expr(*expr).span,
                            "condition must be bool",
                        );
                    }
                    let negate = if require_pure_negation {
                        let mut mv = HashSet::new();
                        let mut rc = HashSet::new();
                        let mut ho = false;
                        self.collect_loop_mutations(yes_env, *expr, &mut mv, &mut rc, &mut ho);
                        !yes_env.has_effects_seen() && mv.is_empty() && rc.is_empty() && !ho
                    } else {
                        true
                    };
                    let mut no_env = base_env.clone();
                    no_env.flow.refinements = yes_env.flow.refinements.clone();
                    no_env.merge_effects_from(yes_env);
                    self.relate(yes_env, *expr, true);
                    if negate {
                        self.relate(&mut no_env, *expr, false);
                    }
                    return no_env;
                }
                syntax::ConditionItem::Let { pattern, value, .. } => {
                    let ty = self.expr(yes_env, *value, None);
                    let mut no_env = base_env.clone();
                    no_env.flow.refinements = yes_env.flow.refinements.clone();
                    no_env.merge_effects_from(yes_env);
                    self.pattern(yes_env, *pattern, &ty);
                    self.assumption_item(yes_env, single, true);
                    self.assumption_item(&mut no_env, single, false);
                    return no_env;
                }
            }
        }

        let mut chain_defs = HashSet::new();
        let mut failure_refs: Option<super::narrowing::Refinements> = None;
        for item in &condition.items {
            match item {
                syntax::ConditionItem::Expr(expr) => {
                    yes_env.clear_effects_seen();
                    let ty = self.expr(yes_env, *expr, Some(&Ty::Bool));
                    if !self.fits(yes_env, &ty, &Ty::Bool) {
                        self.error(
                            Code::E0350,
                            self.ast(yes_env.ctx.file).expr(*expr).span,
                            "condition must be bool",
                        );
                    }
                    let negate = if require_pure_negation {
                        let mut mv = HashSet::new();
                        let mut rc = HashSet::new();
                        let mut ho = false;
                        self.collect_loop_mutations(yes_env, *expr, &mut mv, &mut rc, &mut ho);
                        !yes_env.has_effects_seen() && mv.is_empty() && rc.is_empty() && !ho
                    } else {
                        true
                    };
                    let mut fail_env = yes_env.clone();
                    if negate {
                        self.relate(&mut fail_env, *expr, false);
                    }
                    self.project_out_chain_defs(&mut fail_env.flow.refinements, &chain_defs);
                    failure_refs = Some(match failure_refs {
                        None => fail_env.flow.refinements,
                        Some(cur) => self.merge_refinement_states(&cur, &fail_env.flow.refinements),
                    });
                    self.relate(yes_env, *expr, true);
                }
                syntax::ConditionItem::Let { pattern, value, .. } => {
                    let ty = self.expr(yes_env, *value, None);
                    let mut fail_env = yes_env.clone();
                    self.assumption_item(&mut fail_env, item, false);
                    self.project_out_chain_defs(&mut fail_env.flow.refinements, &chain_defs);
                    failure_refs = Some(match failure_refs {
                        None => fail_env.flow.refinements,
                        Some(cur) => self.merge_refinement_states(&cur, &fail_env.flow.refinements),
                    });
                    self.pattern(yes_env, *pattern, &ty);
                    self.collect_pattern_def_ids(yes_env.ctx.file, *pattern, &mut chain_defs);
                    self.assumption_item(yes_env, item, true);
                }
            }
        }
        let mut no_env = base_env.clone();
        no_env.merge_effects_from(yes_env);
        if let Some(refs) = failure_refs {
            no_env.flow.refinements = refs;
        }
        no_env
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_block(
        &mut self,
        env: &mut Env,
        statements: &[syntax::StmtId],
        helpers: &[syntax::StmtId],
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
        tail_checked_inside: &mut bool,
    ) -> Ty {
        let saved_defers = env.frame.active_defers.len();
        for &helper in helpers {
            if !matches!(
                &self.ast(env.ctx.file).stmt(helper).value.kind,
                StmtKind::Function(_)
            ) {
                self.statement(env, helper, false);
            }
        }
        let has_ctl_stmt = statements
            .iter()
            .take_while(|&&item| {
                !matches!(
                    self.ast(env.ctx.file).stmt(item).value.kind,
                    StmtKind::WithExpr { .. }
                )
            })
            .any(|&item| {
                matches!(
                    &self.ast(env.ctx.file).stmt(item).value.kind,
                    StmtKind::With(h) if h.is_ctl
                )
            });
        let ctl_answer = if has_ctl_stmt {
            Some(expected.cloned().unwrap_or_else(|| self.fresh()))
        } else {
            None
        };
        let mut result = Ty::Unit;
        let mut ctl_arm_results = Vec::new();
        let mut direct_handlers: Vec<syntax::Handler> = Vec::new();
        let mut saved_pre_direct: Option<HashSet<String>> = None;
        let mut handler_arm_effects: HashSet<String> = HashSet::new();
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            if let StmtKind::WithExpr { desugared, .. } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                let right = self.expr(env, desugared, expected);
                if result != Ty::Never {
                    result = right;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                break;
            }
            if let StmtKind::With(handler) = &self.ast(env.ctx.file).stmt(item).value.kind {
                if !handler.is_ctl {
                    let handler = handler.as_ref().clone();
                    if saved_pre_direct.is_none() {
                        saved_pre_direct = Some(std::mem::take(&mut env.flow.effects.effects_seen));
                    }
                    let body_so_far = std::mem::take(&mut env.flow.effects.effects_seen);
                    let _ = self.statement(env, item, last);
                    handler_arm_effects.extend(std::mem::take(&mut env.flow.effects.effects_seen));
                    env.flow.effects.effects_seen = body_so_far;
                    direct_handlers.push(handler);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    ctl_answer.as_ref().or(expected),
                    check_tail,
                    tail_checked_inside,
                    &mut ctl_arm_results,
                );
                if result != Ty::Never {
                    result = body_res;
                }
                if result == Ty::Never {
                    env.flow.refinements.dbm.unsat = true;
                }
                let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let handled = self.handled_effect_labels(env, std::slice::from_ref(handler));
                let mut residual: Vec<String> = body_effects
                    .into_iter()
                    .filter(|e| !handled.contains(e))
                    .collect();
                residual.sort();
                env.flow.effects.effects_seen = saved_effects;
                env.flow
                    .effects
                    .effects_seen
                    .extend(residual.iter().cloned());
                env.flow.effects.effect_vars_seen = saved_effect_vars;
                env.flow.effects.effect_vars_seen.extend(body_effect_vars);
                env.flow.effects.open_effects_seen = saved_open || body_open;
                env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
                let mut arm_env = Box::new(env.clone());
                arm_env.flow.refinements = pre_refinements;
                if let Some(arm_res) = self.check_handler_arm(
                    &mut arm_env,
                    handler,
                    ctl_answer.as_ref(),
                    &residual,
                    (body_open, body_direct),
                ) {
                    ctl_arm_results.push(arm_res);
                }
                env.merge_effects_from(&arm_env);
                break;
            }
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, ctl_answer.as_ref().or(expected))
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if let Some(saved) = saved_pre_direct {
            let handled = self.handled_effect_labels(env, &direct_handlers);
            let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
            env.flow.effects.effects_seen = saved;
            env.flow.effects.effects_seen.extend(handler_arm_effects);
            env.flow
                .effects
                .effects_seen
                .extend(body_effects.into_iter().filter(|e| !handled.contains(e)));
        }
        if result == Ty::Unit
            && env.flow.refinements.dbm.unsat
            && let Some(&last_stmt) = statements.last()
            && matches!(
                self.ast(env.ctx.file).stmt(last_stmt).value.kind,
                StmtKind::Expr(e) if matches!(
                    self.ast(env.ctx.file).expr(e).value,
                    Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. }
                )
            )
        {
            result = Ty::Never;
        }
        env.frame.active_defers.truncate(saved_defers);
        for arm_res in ctl_arm_results {
            result = self.join(env, span, result, arm_res);
        }
        for &helper in helpers {
            if let StmtKind::Function(fun) = &self.ast(env.ctx.file).stmt(helper).value.kind {
                self.function(env, fun);
            }
        }
        if self.exposes_type(&result, |id| {
            let def = self.hir.definition(id);
            def.name.span.file == env.ctx.file
                && def.stmt.is_some_and(|stmt| helpers.contains(&stmt))
        }) {
            self.error(Code::E0315, span, "block result exposes a local type");
            Ty::Unknown
        } else {
            result
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_with(
        &mut self,
        env: &mut Env,
        handlers: &[syntax::Handler],
        statements: &[syntax::StmtId],
        helpers: &[syntax::StmtId],
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
        tail_checked_inside: &mut bool,
    ) -> Ty {
        let has_ctl = handlers.iter().any(|h| h.is_ctl);
        let answer_ty = if has_ctl {
            Some(expected.cloned().unwrap_or_else(|| self.fresh()))
        } else {
            None
        };
        for &helper in helpers {
            if !matches!(
                &self.ast(env.ctx.file).stmt(helper).value.kind,
                StmtKind::Function(_)
            ) {
                self.statement(env, helper, false);
            }
        }
        let mut arm_results = Vec::new();
        for handler in handlers {
            if !handler.is_ctl {
                self.check_handler_arm(env, handler, None, &[], (false, false));
            }
        }
        let pre_body_refinements = env.flow.refinements.clone();
        let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
        let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
        let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
        let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
        let saved_defers = env.frame.active_defers.len();
        let saved_recur = if has_ctl {
            env.frame.recur_frame.take()
        } else {
            None
        };
        let mut result = Ty::Unit;
        for (index, &item) in statements.iter().enumerate() {
            let last = index + 1 == statements.len();
            let right = if last
                && let StmtKind::Expr(expr) = self.ast(env.ctx.file).stmt(item).value.kind
            {
                if check_tail {
                    env.flags.checking_fn_tail = true;
                    *tail_checked_inside = true;
                }
                self.expr(env, expr, answer_ty.as_ref().or(expected))
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if result == Ty::Unit
            && env.flow.refinements.dbm.unsat
            && let Some(&last_stmt) = statements.last()
            && matches!(
                self.ast(env.ctx.file).stmt(last_stmt).value.kind,
                StmtKind::Expr(e) if matches!(
                    self.ast(env.ctx.file).expr(e).value,
                    Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. }
                )
            )
        {
            result = Ty::Never;
        }
        env.frame.active_defers.truncate(saved_defers);
        if has_ctl {
            env.frame.recur_frame = saved_recur;
        }
        let body_effects = std::mem::take(&mut env.flow.effects.effects_seen);
        let body_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
        let body_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
        let body_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
        let handled = self.handled_effect_labels(env, handlers);
        let mut residual: Vec<String> = body_effects
            .into_iter()
            .filter(|e| !handled.contains(e))
            .collect();
        residual.sort();
        env.flow.effects.effects_seen = saved_effects;
        env.flow
            .effects
            .effects_seen
            .extend(residual.iter().cloned());
        env.flow.effects.effect_vars_seen = saved_effect_vars;
        env.flow.effects.effect_vars_seen.extend(body_effect_vars);
        env.flow.effects.open_effects_seen = saved_open || body_open;
        env.flow.effects.direct_open_effects_seen = saved_direct || body_direct;
        if has_ctl {
            let mut arm_env = Box::new(env.clone());
            arm_env.flow.refinements = pre_body_refinements;
            for handler in handlers {
                if handler.is_ctl
                    && let Some(arm_res) = self.check_handler_arm(
                        &mut arm_env,
                        handler,
                        answer_ty.as_ref(),
                        &residual,
                        (body_open, body_direct),
                    )
                {
                    arm_results.push(arm_res);
                }
            }
            env.merge_effects_from(&arm_env);
        }
        for arm_res in arm_results {
            result = self.join(env, span, result, arm_res);
        }
        for &helper in helpers {
            if let StmtKind::Function(fun) = &self.ast(env.ctx.file).stmt(helper).value.kind {
                self.function(env, fun);
            }
        }
        if self.exposes_type(&result, |id| {
            let def = self.hir.definition(id);
            def.name.span.file == env.ctx.file
                && def.stmt.is_some_and(|stmt| helpers.contains(&stmt))
        }) {
            self.error(Code::E0315, span, "with block result exposes a local type");
            Ty::Unknown
        } else {
            result
        }
    }

    #[inline(never)]
    fn check_meta(
        &mut self,
        env: &mut Env,
        inner: ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if env.ctx.phase != Phase::Runtime {
            self.error(
                Code::E0810,
                span,
                "'meta' expression is only allowed in runtime code; compile-time code is already evaluated statically",
            );
        }
        let mut local = Box::new(env.clone());
        local.ctx.phase = Phase::MetaValue;
        local.fn_ctx_mut().expected_return = None;
        local.fn_ctx_mut().inferred_return = None;
        local.fn_ctx_mut().return_scope = None;
        local.frame.recur_frame = None;
        local.clear_effects_seen();
        if env.ctx.phase == Phase::Runtime {
            local.flags.static_boundary = Some(span);
        }
        let stripped_expected = expected.map(Self::strip_live_modes);
        let ty = self.expr(&mut local, inner, stripped_expected.as_ref());
        let norm = self.normalize(&ty);
        if !env.flags.shadow && local.has_effects_seen() {
            self.error(
                Code::E0810,
                span,
                "compile-time meta expression cannot perform runtime effects",
            );
        }
        let valid_output = if norm.contains_type_value() {
            self.error(
                Code::E0816,
                span,
                "type values cannot escape a compile-time meta expression into runtime code",
            );
            false
        } else if !self.meta_exportable(&local, &norm, &mut HashSet::new()) {
            self.error(
                Code::E0816,
                span,
                "meta expression result cannot cross into runtime code",
            );
            false
        } else {
            true
        };
        if !env.flags.shadow && env.ctx.phase == Phase::Runtime && valid_output {
            self.stage_static_expr(&local, inner, span);
        }
        norm
    }

    #[inline(never)]
    pub(super) fn record_drained_containers(&mut self, dbm: &super::dbm::Dbm, branch_span: Span) {
        let roots = dbm.zero_len_roots();
        if !roots.is_empty() {
            let decls: Vec<Span> = roots
                .into_iter()
                .map(|id| self.hir.definition(id).name.span)
                .collect();
            self.proofs
                .drained_containers
                .entry(branch_span)
                .or_default()
                .extend(decls);
        }
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_if(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
        tail_checked_inside: &mut bool,
    ) -> Ty {
        if is_meta {
            return self.check_meta_if(
                env,
                condition,
                yes,
                no,
                expected,
                span,
                check_tail,
                tail_checked_inside,
            );
        }
        let mut yes_env = Box::new(env.clone());
        let mut no_env = Box::new(self.check_condition_chain(env, &mut yes_env, condition, false));
        if !env.flags.shadow
            && env.ctx.phase == Phase::Runtime
            && !env.flow.refinements.dbm.unsat
            && (no_env.flow.refinements.dbm.unsat || yes_env.flow.refinements.dbm.unsat)
            && let Some(cond_expr) = condition.as_single_expr()
            && !matches!(
                self.ast(env.ctx.file).expr(cond_expr).value,
                Expr::Literal(_)
            )
            && !yes_env.has_effects_seen()
        {
            let mut mv = HashSet::new();
            let mut rc = HashSet::new();
            let mut ho = false;
            self.collect_loop_mutations(env, cond_expr, &mut mv, &mut rc, &mut ho);
            if mv.is_empty() && rc.is_empty() && !ho {
                let cond_span = self.ast(env.ctx.file).expr(cond_expr).span;
                self.proofs
                    .proved_conditions
                    .insert(cond_span, no_env.flow.refinements.dbm.unsat);
            }
        }
        self.record_drained_containers(
            &yes_env.flow.refinements.dbm,
            self.ast(env.ctx.file).expr(yes).span,
        );
        if let Some(no_id) = no {
            self.record_drained_containers(
                &no_env.flow.refinements.dbm,
                self.ast(env.ctx.file).expr(no_id).span,
            );
        } else {
            self.record_drained_containers(&no_env.flow.refinements.dbm, span);
        }
        let implicit_else_unsat = no.is_none() && no_env.flow.refinements.dbm.unsat;
        if check_tail && (no.is_some() || implicit_else_unsat) {
            yes_env.flags.checking_fn_tail = true;
            no_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let yes = self.expr(&mut yes_env, yes, expected);
        let no = if let Some(no) = no {
            self.expr(&mut no_env, no, expected)
        } else if implicit_else_unsat {
            Ty::Never
        } else {
            Ty::Unit
        };
        env.flow.refinements = self.merge_refinements(&yes_env, &no_env, &yes, &no);
        env.merge_effects_from(&yes_env);
        env.merge_effects_from(&no_env);
        self.join(env, span, yes, no)
    }

    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn check_meta_if(
        &mut self,
        env: &mut Env,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
        tail_checked_inside: &mut bool,
    ) -> Ty {
        let mut cond_env = Box::new(env.clone());
        cond_env.ctx.phase = if env.ctx.phase == Phase::Runtime {
            Phase::MetaValue
        } else {
            env.ctx.phase
        };
        let cond_span = condition.span;
        if env.ctx.phase == Phase::Runtime {
            cond_env.flags.static_boundary = Some(cond_span);
        }
        let mut yes_env = Box::new(env.clone());
        let mut no_env = Box::new(env.clone());
        if let Some(test) = condition.as_single_expr() {
            self.condition(&mut cond_env, condition);
            yes_env.flow.refinements = cond_env.flow.refinements.clone();
            no_env.flow.refinements = yes_env.flow.refinements.clone();
            let mut concrete = Box::new((*cond_env).clone());
            concrete.flags.require_concrete_types = true;
            match self.evaluate_static(&concrete, test) {
                Ok(Value::Bool(taken)) => {
                    self.staging.meta_if_decisions.insert(span, taken);
                    return if taken {
                        self.assumption(&mut yes_env, condition, true);
                        let ty = self.expr(&mut yes_env, yes, expected);
                        env.merge_effects_from(&yes_env);
                        env.flow.refinements = yes_env.flow.refinements;
                        ty
                    } else {
                        self.assumption(&mut no_env, condition, false);
                        let ty = no
                            .map(|no| self.expr(&mut no_env, no, expected))
                            .unwrap_or(Ty::Unit);
                        env.merge_effects_from(&no_env);
                        env.flow.refinements = no_env.flow.refinements;
                        ty
                    };
                }
                Ok(_) => {}
                Err(super::eval::Signal::Dependent(_)) => {
                    if let Some(cond_span) = self.stage_condition(&cond_env, test, true) {
                        use super::staging::StaticGate::Condition;
                        yes_env.frame.staging_gates.push(Condition {
                            span: cond_span,
                            expected: true,
                        });
                        no_env.frame.staging_gates.push(Condition {
                            span: cond_span,
                            expected: false,
                        });
                    }
                    self.narrow_meta_in_domain(&mut yes_env, test, true);
                    self.narrow_meta_in_domain(&mut no_env, test, false);
                }
                Err(failure) => {
                    let diag = failure.diagnostic(self.ast(env.ctx.file).expr(test).span);
                    self.diagnostics.push(diag);
                }
            }
            self.assumption(&mut yes_env, condition, true);
            self.assumption(&mut no_env, condition, false);
        } else {
            let cond_no = self.check_condition_chain(env, &mut cond_env, condition, false);
            yes_env.flow.refinements = cond_env.flow.refinements.clone();
            yes_env.generics = cond_env.generics.clone();
            no_env.flow.refinements = cond_no.flow.refinements;
            let mut concrete = Box::new((*env).clone());
            concrete.ctx.phase = if env.ctx.phase == Phase::Runtime {
                Phase::MetaValue
            } else {
                env.ctx.phase
            };
            concrete.flags.require_concrete_types = true;
            let mut bindings = Default::default();
            match self.evaluate_condition_with_bindings(&mut concrete, condition, &mut bindings) {
                Ok(taken) => {
                    if taken {
                        for item in &condition.items {
                            if let syntax::ConditionItem::Let { value, .. } = item
                                && let Ok(val) = self.evaluate_static(&concrete, *value)
                                && !matches!(val, Value::Type(_))
                            {
                                let val_span = self.ast(env.ctx.file).expr(*value).span;
                                self.staging.static_values.insert(val_span, val);
                            }
                        }
                        yes_env.generics_mut().values = concrete.generics.values.clone();
                    }
                    self.staging.meta_if_decisions.insert(span, taken);
                    return if taken {
                        let ty = self.expr(&mut yes_env, yes, expected);
                        env.merge_effects_from(&yes_env);
                        env.flow.refinements = yes_env.flow.refinements;
                        ty
                    } else {
                        let ty = no
                            .map(|no| self.expr(&mut no_env, no, expected))
                            .unwrap_or(Ty::Unit);
                        env.merge_effects_from(&no_env);
                        env.flow.refinements = no_env.flow.refinements;
                        ty
                    };
                }
                Err(super::eval::Signal::Dependent(_)) => {}
                Err(failure) => {
                    let diag = failure.diagnostic(cond_span);
                    self.diagnostics.push(diag);
                }
            }
        }
        self.record_drained_containers(
            &yes_env.flow.refinements.dbm,
            self.ast(env.ctx.file).expr(yes).span,
        );
        if let Some(no_id) = no {
            self.record_drained_containers(
                &no_env.flow.refinements.dbm,
                self.ast(env.ctx.file).expr(no_id).span,
            );
        } else {
            self.record_drained_containers(&no_env.flow.refinements.dbm, span);
        }
        if check_tail && no.is_some() {
            yes_env.flags.checking_fn_tail = true;
            no_env.flags.checking_fn_tail = true;
            *tail_checked_inside = true;
        }
        let yes = self.expr(&mut yes_env, yes, expected);
        let no = no
            .map(|no| self.expr(&mut no_env, no, expected))
            .unwrap_or(Ty::Unit);
        env.flow.refinements = self.merge_refinements(&yes_env, &no_env, &yes, &no);
        env.merge_effects_from(&yes_env);
        env.merge_effects_from(&no_env);
        self.join(env, span, yes, no)
    }

    #[allow(clippy::too_many_arguments)]
    fn check_guard_match(
        &mut self,
        env: &mut Env,
        is_meta: bool,
        arms: &[syntax::GuardArm],
        helpers: &[syntax::StmtId],
        expected: Option<&Ty>,
        span: Span,
        check_tail: bool,
    ) -> Ty {
        let mut inner = env.clone();
        for &helper in helpers {
            self.statement(&mut inner, helper, false);
        }
        if is_meta {
            let mut remaining = inner.clone();
            let mut dependent = false;
            for (idx, arm) in arms.iter().enumerate() {
                match arm {
                    syntax::GuardArm::Wildcard(body) => {
                        self.staging.meta_match_decisions.insert(span, idx);
                        let mut arm_env = remaining;
                        arm_env.flags.checking_fn_tail = check_tail;
                        let ty = self.expr(&mut arm_env, *body, expected);
                        env.merge_effects_from(&arm_env);
                        env.flow.refinements = arm_env.flow.refinements;
                        return ty;
                    }
                    syntax::GuardArm::Cond { condition, body } => {
                        let mut cond_env = remaining.clone();
                        cond_env.ctx.phase = if env.ctx.phase == Phase::Runtime {
                            Phase::MetaValue
                        } else {
                            env.ctx.phase
                        };
                        if env.ctx.phase == Phase::Runtime {
                            cond_env.flags.static_boundary = Some(condition.span);
                        }
                        let cond_no =
                            self.check_condition_chain(&remaining, &mut cond_env, condition, false);
                        let mut concrete = remaining.clone();
                        concrete.ctx.phase = if env.ctx.phase == Phase::Runtime {
                            Phase::MetaValue
                        } else {
                            env.ctx.phase
                        };
                        concrete.flags.require_concrete_types = true;
                        let mut bindings = Default::default();
                        match self.evaluate_condition_with_bindings(
                            &mut concrete,
                            condition,
                            &mut bindings,
                        ) {
                            Ok(true) => {
                                self.staging.meta_match_decisions.insert(span, idx);
                                let mut arm_env = remaining;
                                arm_env.generics_mut().values = concrete.generics.values.clone();
                                arm_env.flow.refinements = cond_env.flow.refinements;
                                arm_env.flags.checking_fn_tail = check_tail;
                                let ty = self.expr(&mut arm_env, *body, expected);
                                env.merge_effects_from(&arm_env);
                                env.flow.refinements = arm_env.flow.refinements;
                                return ty;
                            }
                            Ok(false) => {
                                remaining.flow.refinements = cond_no.flow.refinements;
                                continue;
                            }
                            Err(super::eval::Signal::Dependent(_)) => {
                                dependent = true;
                                break;
                            }
                            Err(failure) => {
                                let diag = failure.diagnostic(condition.span);
                                self.diagnostics.push(diag);
                                return Ty::Unknown;
                            }
                        }
                    }
                }
            }
            if !dependent {
                if !env.flags.shadow {
                    self.error(
                        Code::E0351,
                        span,
                        "non-exhaustive meta guard match; add a '_ -> ...' arm or cover all reachable cases",
                    );
                }
                return Ty::Unit;
            }
        }
        let mut remaining = inner.clone();
        let mut exhausted = false;
        let mut result_ty: Option<Ty> = None;
        let mut exit_refinements: Option<super::narrowing::Refinements> = None;
        for arm in arms {
            match arm {
                syntax::GuardArm::Wildcard(body) => {
                    let mut arm_env = remaining.clone();
                    arm_env.flags.checking_fn_tail = check_tail;
                    self.record_drained_containers(
                        &arm_env.flow.refinements.dbm,
                        self.ast(env.ctx.file).expr(*body).span,
                    );
                    let ty = self.expr(&mut arm_env, *body, expected);
                    if !arm_env.flow.refinements.dbm.unsat && self.normalize(&ty) != Ty::Never {
                        exit_refinements = Some(match exit_refinements {
                            None => arm_env.flow.refinements.clone(),
                            Some(cur) => {
                                self.merge_refinement_states(&cur, &arm_env.flow.refinements)
                            }
                        });
                    }
                    result_ty = Some(match result_ty {
                        None => ty,
                        Some(prev) => {
                            self.join(env, self.ast(env.ctx.file).expr(*body).span, prev, ty)
                        }
                    });
                    env.merge_effects_from(&arm_env);
                    exhausted = true;
                    remaining.flow.refinements.dbm.unsat = true;
                }
                syntax::GuardArm::Cond { condition, body } => {
                    let mut arm_env = remaining.clone();
                    let mut next_remaining =
                        self.check_condition_chain(&remaining, &mut arm_env, condition, true);
                    self.record_drained_containers(
                        &arm_env.flow.refinements.dbm,
                        self.ast(env.ctx.file).expr(*body).span,
                    );
                    arm_env.flags.checking_fn_tail = check_tail;
                    let ty = self.expr(&mut arm_env, *body, expected);
                    if !arm_env.flow.refinements.dbm.unsat && self.normalize(&ty) != Ty::Never {
                        exit_refinements = Some(match exit_refinements {
                            None => arm_env.flow.refinements.clone(),
                            Some(cur) => {
                                self.merge_refinement_states(&cur, &arm_env.flow.refinements)
                            }
                        });
                    }
                    result_ty = Some(match result_ty {
                        None => ty,
                        Some(prev) => {
                            self.join(env, self.ast(env.ctx.file).expr(*body).span, prev, ty)
                        }
                    });
                    env.merge_effects_from(&next_remaining);
                    env.merge_effects_from(&arm_env);
                    for &helper in helpers {
                        if let StmtKind::Binding(binding) =
                            &self.ast(env.ctx.file).stmt(helper).value.kind
                            && let Some(val_expr) = binding.value
                            && !binding.storage.variable
                            && binding.storage.mode == Mode::Plain
                            && let syntax::Pattern::Binding(_, name) =
                                &self.ast(env.ctx.file).pattern(binding.pattern).value
                            && let Some(def_id) = self.resolve(name.span)
                        {
                            let atom = super::dbm::Atom::Val(super::dbm::Place::local(def_id));
                            let mut d = next_remaining.flow.refinements.dbm.clone();
                            self.constrain_expr(&next_remaining, &mut d, &atom, val_expr);
                            next_remaining.flow.refinements.dbm = d;
                        }
                    }
                    remaining = next_remaining;
                }
            }
        }
        if !exhausted && !remaining.flow.refinements.dbm.unsat && !env.flags.shadow {
            self.error(
                Code::E0351,
                span,
                "non-exhaustive guard match; add a '_ -> ...' arm or cover all reachable cases",
            );
        }
        if let Some(refs) = exit_refinements {
            env.flow.refinements = refs;
        } else if exhausted || remaining.flow.refinements.dbm.unsat {
            env.flow.refinements.dbm.unsat = true;
        }
        result_ty.unwrap_or(Ty::Unit)
    }

    #[inline(never)]
    fn check_meta_block(
        &mut self,
        env: &mut Env,
        deps: &[syntax::Name],
        body: ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let allowed: HashSet<DefinitionId> = deps
            .iter()
            .filter_map(|dep| self.resolve(dep.span))
            .collect();
        let body_span = self.ast(env.ctx.file).expr(body).span;
        for (ref_span, target_id) in self.hir.references_within(body_span) {
            let def = self.hir.definition(target_id);
            let is_outer_static_param = (def.kind == DefinitionKind::Generic
                || self.staging.meta_parameters.contains(&target_id))
                && !(def.name.span.file == body_span.file
                    && def.name.span.start >= body_span.start
                    && def.name.span.end <= body_span.end);
            if is_outer_static_param && !allowed.contains(&target_id) {
                self.error(
                    Code::E0814,
                    ref_span,
                    format!(
                        "meta(...) block references outer static parameter '{}' not listed in its capture list",
                        def.name.value
                    ),
                );
            }
        }
        self.check_meta(env, body, expected, span)
    }
}
