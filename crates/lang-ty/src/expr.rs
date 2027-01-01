mod blocks;
mod builtins;
mod calls;
mod composites;
mod control;
mod ops;
mod recur;
mod sums;

pub(crate) use composites::{MappedRecordSpec, MappedSpec};

use std::sync::Arc;

use lang_source::{
    diag::Code,
    span::{FileId, Span},
};
use lang_syntax::syntax::{self, Argument, Expr, ExprId, Mode, Transfer};

use super::{
    Callable, LiteralError, Member, Parameter, Ty, Value,
    check::{Checker, Env, Phase, unknown_callable},
    literal,
};

#[derive(Clone, Copy)]
pub(crate) struct ExprCheckCtx<'a> {
    pub(crate) expected: Option<&'a Ty>,
    pub(crate) span: Span,
    pub(crate) check_tail: bool,
    pub(crate) tail_checked_inside: bool,
}

impl Checker<'_> {
    pub(super) fn expect(&mut self, env: &mut Env, expr: ExprId, expected: &Ty) -> Ty {
        let found = self.value_expr(env, expr, Some(expected));
        self.require(
            env,
            self.ast(env.ctx.file).expr(expr).span,
            &found,
            expected,
        );
        found
    }

    pub(crate) fn note_callable_expectation(
        &mut self,
        env: &Env,
        span: Span,
        actual: &Ty,
        expected: Option<&Ty>,
    ) {
        if !env.flags.shadow
            && env.ctx.phase == Phase::Runtime
            && let Some(expected) = expected
            && !matches!(actual, Ty::Never | Ty::Unknown)
            && expected != actual
            && (expected.any_nested_callable(&Callable::has_any_forbid)
                || actual.any_nested_callable(&Callable::has_any_forbid))
        {
            self.callable_expectations.insert(span, expected.clone());
        }
    }

    pub(super) fn expr(&mut self, env: &mut Env, id: ExprId, expected: Option<&Ty>) -> Ty {
        let check_tail = std::mem::replace(&mut env.flags.checking_fn_tail, false);
        let node = self.ast(env.ctx.file).expr(id);
        // A quotation is checked in a fork. It is never executed and cannot
        // donate effects, reachability changes or proofs to its caller.
        for check in self.hir.file(env.ctx.file).quoted_inputs(id) {
            let mut scope = env.clone();
            let expected_input = self.type_expr(&mut scope, check.declared);
            // Bounds and call-site refinements are proved on the path where
            // this input is inserted, after guards have established facts.
            scope.flags.observing_input = !check.is_static;
            if check.is_static {
                scope.ctx.phase = crate::check::Phase::MetaValue;
            }
            self.expect(&mut scope, check.expression, &expected_input);
        }
        let known = expected.map(|ty| self.normalize(ty));
        let array_hint = match (&node.value, &known) {
            (Expr::Array(_) | Expr::ArrayComp { .. }, Some(Ty::Infer(var))) => {
                self.infer.slice_hints.get(var).cloned()
            }
            _ => None,
        };
        let expected = array_hint.as_ref().or(known.as_ref());
        let span = node.span;
        self.record_execution(env, span);
        let mut ctx = ExprCheckCtx {
            expected,
            span,
            check_tail,
            tail_checked_inside: false,
        };
        if let Some((base, steps)) = self.ast(env.ctx.file).navigation_chain(id) {
            let ty = self.navigation(env, base, &steps);
            self.note_callable_expectation(env, span, &ty, expected);
            self.types.insert(span, ty.clone());
            if check_tail {
                self.verify_fn_return_proofs(env, Some(id), span);
            }
            return ty;
        }
        let ty = match &node.value {
            Expr::Path(path) => {
                let found = self.path_expr(env, path, expected, false);
                if let Some(exp) = expected
                    && let Some(local_id) = self.resolve(path.span)
                    && self.hir.definition(local_id).kind == lang_hir::DefinitionKind::Local
                    && let Some(promoted) =
                        self.try_promote_deferred_container(env, local_id, &found, exp)
                {
                    promoted
                } else {
                    found
                }
            }
            Expr::Unit => Ty::Unit,
            Expr::Literal(value) => self.literal_type(env, value, expected, span),
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let syntax::StringPart::Interpolation(value) = part {
                        let ty = self.expr(env, *value, None);
                        let base_ty = self.normalize(&ty).erased_base();
                        if !matches!(
                            base_ty,
                            Ty::Str
                                | Ty::Bool
                                | Ty::Int
                                | Ty::F32
                                | Ty::F64
                                | Ty::Unknown
                                | Ty::Never
                        ) && !matches!(base_ty, Ty::Infer(id) if self.is_float_infer(id))
                        {
                            self.error(
                                Code::E0301,
                                self.ast(env.ctx.file).expr(*value).span,
                                "interpolation requires str, bool, int, f32, or f64",
                            );
                        }
                    }
                }
                Ty::Str
            }
            Expr::Block {
                statements,
                helpers,
            } => self.check_block(env, statements, helpers, &mut ctx),
            Expr::Unary { op, value } => self.unary(env, op, *value, expected),
            Expr::Binary { op, left, right } => self.binary(env, id, op, *left, *right, expected),
            Expr::Cast { value, target } => {
                let target = self.type_expr(env, *target);
                let relied = self.expr_may_rely_on_expected(env, *value);
                // An ascription checks an existing sum. Let the operand
                // establish its own sum before checking a spread target,
                // including when the operand contains conditional branches.
                let hint = (!self.has_sum_spread(&target)).then_some(&target);
                let actual = self.expr(env, *value, hint);
                if relied && !env.flags.shadow {
                    self.proofs.cast_relied_on_expected.insert(span);
                }
                self.require(env, span, &actual, &target);
                if !env.flags.shadow
                    && matches!(self.normalize(&target), Ty::Refined(..) | Ty::Literal(_))
                {
                    self.verify_ty_refinements(
                        env,
                        *value,
                        &target,
                        span,
                        "cast value does not satisfy refined type",
                    );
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
                    self.call(env, id, *callee, &arguments, expected, None)
                } else if matches!(target_node.value, Expr::Wrap { .. }) {
                    self.expr(env, *value, None);
                    self.error(
                        Code::E0338,
                        target_node.span,
                        "nominal wrapper cannot be a direct pipeline target; use a closure",
                    );
                    Ty::Unknown
                } else {
                    self.call(env, id, *target, &[argument], expected, None)
                };
                if propagate.is_some() {
                    self.propagate(env, result, span)
                } else {
                    result
                }
            }
            Expr::Member { base, member, .. } => {
                let base_node = self.ast(env.ctx.file).expr(*base);
                let base_span = base_node.span;
                let raw_inner = match &base_node.value {
                    Expr::Raw {
                        base: raw_base,
                        safe: false,
                    } => Some(*raw_base),
                    _ => None,
                };
                let projected = if let Some(raw_base) = raw_inner {
                    let raw_receiver = self.expr(env, raw_base, None);
                    if raw_receiver.is_option(self.hir)
                        && let Some((code, cause_span)) = self
                            .proof_scratch
                            .narrow_errors
                            .get(&self.ast(env.ctx.file).expr(raw_base).span)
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
                    let (rep_ty, field_ty) = self.project_raw_nominal(
                        env,
                        &raw_receiver,
                        member,
                        base_span,
                        span,
                        false,
                    );
                    self.types.insert(base_span, rep_ty);
                    field_ty
                } else {
                    let receiver = self.expr(env, *base, None);
                    if receiver.is_option(self.hir)
                        && let Some((code, cause_span)) =
                            self.proof_scratch.narrow_errors.get(&base_span).copied()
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
                    self.project_with_base_end(
                        env,
                        member,
                        &receiver,
                        span,
                        Some(base_span.end),
                        false,
                    )
                };
                if projected.mentions_self_fields() {
                    if let Some(base_place) = self.resolve_place(env, *base) {
                        projected.instantiate_self_fields(&base_place)
                    } else {
                        projected.strip_self_fields()
                    }
                } else {
                    projected
                }
            }
            Expr::Raw { base, .. } => {
                let base_ty = self.expr(env, *base, None);
                let norm = self.normalize(&base_ty);
                if let Some(wrapped) = self.active_draft_ty(env, *base)
                    && let Ty::Adt(adt) = self.normalize(&wrapped)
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
                    && self.normalize(&ty).erased_base() == Ty::Int
                    && let Some(place) = self.resolve_place(env, id)
                {
                    env.flow.refinements.dbm.add_le(
                        crate::solver::Atom::Zero,
                        crate::solver::Atom::Val(place.clone()),
                        0,
                    );
                    env.flow.refinements.dbm.add_le(
                        crate::solver::Atom::Val(place),
                        crate::solver::Atom::Zero,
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
            Expr::Derive {
                base, draft, body, ..
            } => self.check_derive_expr(env, *base, draft, *body, expected, span),
            Expr::Call { callee, args } => self.call(env, id, *callee, args, expected, None),
            Expr::Wrap { path, args } => self.wrap(env, path, args, expected, span),
            Expr::DynamicMember { path, member, args } => {
                self.dynamic_member(env, path, *member, args.as_deref(), expected, id)
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => {
                let ty = self.record(env, name.as_ref(), fields, *spread, expected, span);
                self.verify_record_dependencies(env, id, &ty, span, Code::E0364);
                ty
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                key,
                value,
            } => self.mapped_record_expr(
                env,
                name.as_ref(),
                storage,
                composites::MappedRecordSpec {
                    pattern: *pattern,
                    iterable: *iterable,
                    key: *key,
                    value: *value,
                },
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
                if items.is_empty() && !env.flags.shadow && self.contains_infer(&member.ty) {
                    self.pending_infer_checks
                        .push(crate::check::PendingInferCheck::EmptyArray {
                            elem: member.ty.clone(),
                            span,
                        });
                }
                for (i, &item) in items.iter().enumerate() {
                    self.receive_literal_element(env, item, &mut member);
                    // A postcondition inferred from the first closure is not
                    // a requirement on all the other elements of an array.
                    if i == 0
                        && items.len() > 1
                        && expected_base.is_none()
                        && let Ty::Callable(mut cb) = self.normalize(&member.ty)
                        && !cb.postconditions.is_empty()
                    {
                        std::sync::Arc::make_mut(&mut cb).postconditions.clear();
                        member.ty = Ty::Callable(cb);
                    }
                }
                Ty::Array(Box::new(member))
            }
            Expr::ArrayComp {
                mode,
                mode_span,
                pattern,
                source,
                body,
            } => self.check_array_comp(
                env,
                (*mode, *mode_span, *pattern, *source, *body),
                expected,
                span,
            ),
            Expr::MapComp {
                mode,
                mode_span,
                pattern,
                source,
                key,
                value,
            } => self.check_map_comp(
                env,
                (*mode, *mode_span, *pattern, *source, *key, *value),
                expected,
                span,
            ),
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
                    let ty = self.value_expr(env, item, member.map(|m| &m.ty));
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
                        mode: member.map_or_else(
                            || self.literal_element_mode(env, Some(item)),
                            |m| self.literal_element(env, Some(item), m).mode,
                        ),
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
                if items.is_empty()
                    && !env.flags.shadow
                    && (self.contains_infer(&key) || self.contains_infer(&member.ty))
                {
                    self.pending_infer_checks
                        .push(crate::check::PendingInferCheck::EmptyMap {
                            key: key.clone(),
                            val: member.ty.clone(),
                            span,
                        });
                }
                for &(k, v) in items {
                    self.expect(env, k, &key);
                    self.receive_literal_element(env, v, &mut member);
                }
                let norm_key = self.normalize(&key);
                if self.contains_infer(&norm_key) {
                    if !env.flags.shadow {
                        self.pending_infer_checks
                            .push(crate::check::PendingInferCheck::MapKey {
                                env: Box::new(env.clone()),
                                key: key.clone(),
                                span,
                            });
                    }
                } else if !self.eligible_key(env, &norm_key) {
                    self.error(Code::E0328, span, "invalid map key type");
                }
                Ty::Map(Box::new(key), Box::new(member))
            }
            Expr::Quote(target) => self.check_quote_target(env, target, span),
            Expr::Meta(inner) => self.check_meta(env, *inner, expected, span),
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => self.check_if(env, *is_meta, condition, *yes, *no, &mut ctx),
            Expr::Per {
                is_meta,
                source,
                mode,
                mode_span,
                pattern,
                state,
                spec,
                body,
                exit,
            } => self.check_per_loop(
                env,
                id,
                (*is_meta, *source, *mode, *mode_span, *pattern),
                state.as_deref(),
                spec,
                (*body, *exit),
                &mut ctx,
            ),
            Expr::Loop {
                allow_diverge,
                inits,
                spec,
                body,
                exit,
            } => self.check_loop(
                env,
                id,
                inits,
                spec,
                (*allow_diverge, *body, *exit),
                &mut ctx,
            ),
            Expr::RecurJump { args } => {
                if check_tail {
                    ctx.tail_checked_inside = true;
                }
                self.check_recur_jump(env, args, span)
            }
            Expr::Match {
                is_meta,
                mode,
                value,
                arms,
                ..
            } => {
                let input = if *is_meta {
                    let mut scrut_env = env.clone();
                    scrut_env.ctx.phase = if env.ctx.phase == Phase::Runtime {
                        Phase::MetaValue
                    } else {
                        env.ctx.phase
                    };
                    if env.ctx.phase == Phase::Runtime {
                        scrut_env.flags.static_boundary =
                            Some(self.ast(env.ctx.file).expr(*value).span);
                    }
                    self.expr(&mut scrut_env, *value, None)
                } else {
                    self.expr(env, *value, None)
                };
                if check_tail {
                    ctx.tail_checked_inside = true;
                }
                self.check_match(env, *is_meta, *mode, arms, (*value, &input), ctx)
            }
            Expr::GuardMatch { is_meta, arms } => {
                if check_tail {
                    ctx.tail_checked_inside = true;
                }
                self.check_guard_match(env, *is_meta, arms, ctx)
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
                let exp_unwrapped = expected.map(|e| {
                    let mut cur = self.normalize(e);
                    while let Ty::Refined(base, _) = cur {
                        cur = self.normalize(&base);
                    }
                    cur
                });
                let (label, expected_param_mode) = match exp_unwrapped.as_ref() {
                    Some(Ty::Callable(call)) => (
                        call.parameters
                            .first()
                            .map_or(Ty::Unknown, |p| p.ty.clone()),
                        call.parameters.first().map(|p| p.mode),
                    ),
                    _ => (Ty::Unknown, None),
                };
                let mut base = self.normalize(&label);
                let param_mode = match expected_param_mode {
                    Some(Mode::Ref) if !self.is_non_writable_ty(env, &base) => Mode::Ref,
                    Some(Mode::Via) if !self.is_non_writable_ty(env, &base) => Mode::Via,
                    _ => Mode::Plain,
                };
                let mut optional = false;
                let mut flattens = Vec::with_capacity(segments.len());
                let mut idx = 0;
                while let Some((safe, step)) = segments.get(idx) {
                    if matches!(step, syntax::AccessorStep::Raw)
                        && let Some((false, syntax::AccessorStep::Member(coord))) =
                            segments.get(idx + 1)
                    {
                        optional |= *safe;
                        let mut raw_flattens = false;
                        base = if optional && let Some(inner) = base.as_option(self.hir).cloned() {
                            let (rep_ty, field_ty) =
                                self.project_raw_nominal(env, &inner, coord, span, span, false);
                            if *safe && self.normalize(&rep_ty).is_option(self.hir) {
                                raw_flattens = true;
                            }
                            let next_norm = self.normalize(&field_ty);
                            self.make_option(next_norm)
                        } else {
                            self.project_raw_nominal(env, &base, coord, span, span, false)
                                .1
                        };
                        flattens.push(raw_flattens);
                        flattens.push(false);
                        idx += 2;
                        continue;
                    }
                    optional |= *safe;
                    let mut step_flattens = false;
                    let search_start = (idx == 0).then_some(span.start + 1);
                    let apply_step = |this: &mut Self, env: &mut Env, ty: &Ty| match step {
                        syntax::AccessorStep::Member(coordinate) => this.project_with_base_end(
                            env,
                            coordinate,
                            ty,
                            span,
                            search_start,
                            false,
                        ),
                        syntax::AccessorStep::Raw => this.unwrap_raw_ty(env, ty, span),
                    };
                    base = if optional && let Some(inner) = base.as_option(self.hir).cloned() {
                        let next = apply_step(self, env, &inner);
                        let next_norm = self.normalize(&next);
                        if *safe && next_norm.is_option(self.hir) {
                            step_flattens = true;
                            next_norm
                        } else {
                            self.make_option(next_norm)
                        }
                    } else {
                        apply_step(self, env, &base)
                    };
                    flattens.push(step_flattens);
                    idx += 1;
                }
                self.accessor_flattens.insert(span, flattens);
                Ty::Callable(Arc::new(Callable {
                    parameters: vec![Parameter {
                        label: None,
                        mode: param_mode,
                        ty: label,
                        optional: false,
                        is_meta: false,
                    }],
                    result: base,
                    ..unknown_callable()
                }))
            }
            Expr::Transfer { kind, value } => {
                match kind {
                    Transfer::Return => self.check_return(env, *value, span),
                    Transfer::Leave => self.check_loop_break(env, *value, span),
                    Transfer::Onward => self.check_loop_continue(env, *value, span),
                }
                Ty::Never
            }
            Expr::TailJump { target, args } => {
                self.check_tail_jump(env, id, target, args, span);
                Ty::Never
            }
            Expr::Macro(_) => Ty::Unknown,
            Expr::Hole => {
                self.record_hole_probe(env, span, ctx.expected, ctx.check_tail);
                Ty::Never
            }
        };
        let ty = self.apply_refinement(env, id, ty);
        self.note_callable_expectation(env, span, &ty, expected);
        self.types.insert(span, ty.clone());
        if !env.flags.shadow
            && env.ctx.phase == Phase::Runtime
            && self.normalize(&ty).erased_base() == Ty::Int
            && let Some(bounds) = self.compute_expr_int_bounds(env, id, &ty)
        {
            self.proofs.expr_int_bounds.insert(span, bounds);
        }
        if ctx.check_tail && !ctx.tail_checked_inside {
            self.verify_fn_return_proofs(env, Some(id), span);
        }
        ty
    }

    fn compute_expr_int_bounds(&mut self, env: &Env, id: ExprId, ty: &Ty) -> Option<(i128, i128)> {
        const SMALL_INT_MIN: i128 = -(1i128 << 62);
        const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
        let mut lo = i128::MIN;
        let mut hi = i128::MAX;
        let mut has_lo = false;
        let mut has_hi = false;
        let mut tighten = |new_lo: Option<i128>, new_hi: Option<i128>| {
            if let Some(l) = new_lo {
                lo = if has_lo { lo.max(l) } else { l };
                has_lo = true;
            }
            if let Some(h) = new_hi {
                hi = if has_hi { hi.min(h) } else { h };
                has_hi = true;
            }
        };

        let dbm = &env.flow.refinements.dbm;
        let bound_expr_lb = |b: &crate::BoundExpr| -> Option<i128> {
            match b {
                crate::BoundExpr::Const(v) => Some(*v),
                crate::BoundExpr::Place(p, off) => dbm
                    .lb(&crate::solver::Atom::Val(p.clone()))?
                    .checked_add(*off),
                crate::BoundExpr::Len(p, off) => dbm
                    .lb(&crate::solver::Atom::Len(p.clone()))
                    .or(Some(0))?
                    .checked_add(*off),
                crate::BoundExpr::EntryVal(p, off) => dbm
                    .lb(&crate::solver::Atom::EntryVal(p.clone()))?
                    .checked_add(*off),
                crate::BoundExpr::EntryLen(p, off) => dbm
                    .lb(&crate::solver::Atom::EntryLen(p.clone()))
                    .or(Some(0))?
                    .checked_add(*off),
                _ => None,
            }
        };
        let bound_expr_ub = |b: &crate::BoundExpr| -> Option<i128> {
            match b {
                crate::BoundExpr::Const(v) => Some(*v),
                crate::BoundExpr::Place(p, off) => dbm
                    .ub(&crate::solver::Atom::Val(p.clone()))?
                    .checked_add(*off),
                crate::BoundExpr::Len(p, off) => dbm
                    .ub(&crate::solver::Atom::Len(p.clone()))
                    .or(Some(SMALL_INT_MAX))?
                    .checked_add(*off),
                crate::BoundExpr::EntryVal(p, off) => dbm
                    .ub(&crate::solver::Atom::EntryVal(p.clone()))?
                    .checked_add(*off),
                crate::BoundExpr::EntryLen(p, off) => dbm
                    .ub(&crate::solver::Atom::EntryLen(p.clone()))
                    .or(Some(SMALL_INT_MAX))?
                    .checked_add(*off),
                _ => None,
            }
        };

        // 1. Static type refinements on `ty` (including symbolic DBM-resolvable bounds)
        let norm = self.normalize(ty);
        if let Ty::Refined(_, refs) = &norm {
            for r in refs {
                if let crate::TypeRefinement::IntRange {
                    lo: rlo,
                    hi: rhi,
                    inclusive,
                } = r
                {
                    let l = rlo.as_ref().and_then(bound_expr_lb);
                    let h = rhi.as_ref().and_then(bound_expr_ub).and_then(|v| {
                        if *inclusive {
                            Some(v)
                        } else {
                            v.checked_sub(1)
                        }
                    });
                    tighten(l, h);
                }
            }
        } else if let Ty::Literal(crate::Value::Int(n)) = &norm
            && let Some(v) = num_traits::ToPrimitive::to_i128(n)
        {
            tighten(Some(v), Some(v));
        }

        // 2. Exact literal or compile-time `meta let` / DBM-exact constant
        if let Some(v) = self.const_int_in_dbm(env.dbm_ctx(), dbm, id) {
            tighten(Some(v), Some(v));
        }

        // 3. Direct DBM query for paths/places/len(...) + Tnum known-bits fallback
        if let Some(place) = self.place(env, id) {
            let atom = crate::solver::Atom::Val(place);
            tighten(dbm.lb(&atom), dbm.ub(&atom));
            if dbm.has_tnum() {
                let tn = dbm.tnum_of(&atom);
                tighten(tn.lb_i128(), tn.ub_i128());
            }
        }

        // 3b. Call return proofs for un-bound call expressions (e.g. `rotr_u64(a, 1) ^ rotr_u64(a, 8)`).
        if let Some(call_proofs) = env.flow.refinements.call_proofs.get(&id)
            && let Some((cl, ch)) = crate::proofs::call_proof_int_bounds(dbm, call_proofs)
        {
            tighten(cl, ch);
        }

        // 4. Sound interval arithmetic & control-flow branch hull on subexpressions
        let ast = self.ast(env.ctx.file);
        match &ast.expr(id).value {
            Expr::Unary { op, value } => {
                let vsp = ast.expr(*value).span;
                if let Some(&(vlo, vhi)) = self.proofs.expr_int_bounds.get(&vsp) {
                    if op.value == "-" {
                        if let (Some(nl), Some(nh)) = (vhi.checked_neg(), vlo.checked_neg()) {
                            tighten(Some(nl), Some(nh));
                        }
                    } else if op.value == "~"
                        && let (Some(nl), Some(nh)) = (
                            vhi.checked_neg().and_then(|x| x.checked_sub(1)),
                            vlo.checked_neg().and_then(|x| x.checked_sub(1)),
                        )
                    {
                        tighten(Some(nl), Some(nh));
                    }
                }
            }
            Expr::Binary { op, left, right } => {
                let lsp = ast.expr(*left).span;
                let rsp = ast.expr(*right).span;
                let lb_opt = self.proofs.expr_int_bounds.get(&lsp).copied();
                let rb_opt = self.proofs.expr_int_bounds.get(&rsp).copied();
                // One-sided sound rules that hold even when the other operand is unbounded:
                match op.value.as_str() {
                    "*" | "*=" => {
                        if lb_opt == Some((0, 0)) || rb_opt == Some((0, 0)) {
                            tighten(Some(0), Some(0));
                        } else if dbm.has_mul_le()
                            && let (Some(lp), Some(rp)) = (
                                self.resolve_place(env, *left),
                                self.resolve_place(env, *right),
                            )
                        {
                            let la = crate::solver::Atom::Val(lp);
                            let ra = crate::solver::Atom::Val(rp);
                            if let Some(cap_ub) = dbm.mul_le_ub(&la, &ra) {
                                tighten(Some(0), Some(cap_ub));
                            }
                        }
                    }
                    "&" => {
                        if let Some((ll, lh)) = lb_opt
                            && ll >= 0
                        {
                            tighten(Some(0), Some(lh));
                        }
                        if let Some((rl, rh)) = rb_opt
                            && rl >= 0
                        {
                            tighten(Some(0), Some(rh));
                        }
                    }
                    "%" | "%=" => {
                        if let Some((rl, rh)) = rb_opt
                            && let Some(abs_l) = rl.checked_abs()
                            && let Some(abs_r) = rh.checked_abs()
                            && let Some(m) = abs_l.max(abs_r).checked_sub(1)
                            && m >= 0
                        {
                            let r_lo = if lb_opt.is_some_and(|(ll, _)| ll >= 0) {
                                0
                            } else {
                                -m
                            };
                            let r_hi = if lb_opt.is_some_and(|(_, lh)| lh <= 0) {
                                0
                            } else {
                                m
                            };
                            tighten(Some(r_lo), Some(r_hi));
                        }
                    }
                    _ => {}
                }
                if let (Some((ll, lh)), Some((rl, rh))) = (lb_opt, rb_opt) {
                    match op.value.as_str() {
                        "+" | "+=" => {
                            if let (Some(a), Some(b)) = (ll.checked_add(rl), lh.checked_add(rh)) {
                                tighten(Some(a), Some(b));
                            }
                        }
                        "-" | "-=" => {
                            if let (Some(a), Some(b)) = (ll.checked_sub(rh), lh.checked_sub(rl)) {
                                tighten(Some(a), Some(b));
                            }
                        }
                        "*" | "*=" => {
                            let prods = [
                                ll.checked_mul(rl),
                                ll.checked_mul(rh),
                                lh.checked_mul(rl),
                                lh.checked_mul(rh),
                            ];
                            if let [Some(p0), Some(p1), Some(p2), Some(p3)] = prods {
                                tighten(
                                    Some(p0.min(p1).min(p2).min(p3)),
                                    Some(p0.max(p1).max(p2).max(p3)),
                                );
                            }
                        }
                        "/" | "/=" if rl > 0 || rh < 0 => {
                            let quots = [
                                ll.checked_div(rl),
                                ll.checked_div(rh),
                                lh.checked_div(rl),
                                lh.checked_div(rh),
                            ];
                            if let [Some(q0), Some(q1), Some(q2), Some(q3)] = quots {
                                tighten(
                                    Some(q0.min(q1).min(q2).min(q3)),
                                    Some(q0.max(q1).max(q2).max(q3)),
                                );
                            }
                        }
                        "|" | "^" if ll >= 0 && rl >= 0 => {
                            let max_v = lh.max(rh);
                            let mask = if max_v == 0 {
                                0
                            } else {
                                let bits = 128 - (max_v as u128).leading_zeros();
                                if bits < 127 {
                                    (1i128 << bits) - 1
                                } else {
                                    i128::MAX
                                }
                            };
                            tighten(Some(0), Some(mask));
                        }
                        "<<" if rl >= 0 && rh <= 63 => {
                            if let (Some(a), Some(b)) = (
                                ll.checked_shl(if ll >= 0 { rl as u32 } else { rh as u32 }),
                                lh.checked_shl(if lh >= 0 { rh as u32 } else { rl as u32 }),
                            ) {
                                // Only trust non-overflowing shifts
                                if (ll >= 0 && lh <= (i128::MAX >> (rh as u32)))
                                    || (ll >= (i128::MIN >> (rh as u32))
                                        && lh <= (i128::MAX >> (rh as u32)))
                                {
                                    tighten(Some(a.min(b)), Some(a.max(b)));
                                }
                            }
                        }
                        ">>" if rl >= 0 && rh <= 126 => {
                            let a = ll >> (if ll >= 0 { rh as u32 } else { rl as u32 });
                            let b = lh >> (if lh >= 0 { rl as u32 } else { rh as u32 });
                            tighten(Some(a.min(b)), Some(a.max(b)));
                        }
                        _ => {}
                    }
                }
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                if let Some(base_place) = self.resolve_place(env, *base)
                    && dbm.has_forall_for(&base_place)
                {
                    let mut scratch = dbm.clone();
                    let idx_atom = self.expr_to_atom(env.dbm_ctx(), &mut scratch, *index);
                    let tmp = scratch.fresh_temp();
                    scratch.instantiate_foralls_at(&base_place, &idx_atom, &tmp);
                    tighten(scratch.lb(&tmp), scratch.ub(&tmp));
                }
            }
            Expr::Call { .. }
            | Expr::Pipeline {
                propagate: None, ..
            } => {
                // `len(xs)` / `xs |> len` always satisfies `0 <= len(xs) <= (1 << 62) - 1` (U62)
                if let Some((callee, args, false)) = self.desugar_call_like(env.ctx.file, id)
                    && let Expr::Path(p) = &ast.expr(callee).value
                    && let Some(def) = self.resolve(p.span)
                    && self.hir.intrinsic(def) == Some(lang_hir::Intrinsic::Len)
                {
                    tighten(Some(0), Some(SMALL_INT_MAX));
                    if let Some(&arg) = args.first()
                        && let Some(arg_place) = self.place(env, arg)
                    {
                        let len_atom = crate::solver::Atom::Len(arg_place);
                        tighten(dbm.lb(&len_atom), dbm.ub(&len_atom));
                    }
                }
            }
            Expr::Block { statements, .. } => {
                if let Some(tail) = Self::block_tail_expr_if_direct(ast, statements)
                    && let Some(&(tl, th)) = self.proofs.expr_int_bounds.get(&ast.expr(tail).span)
                {
                    tighten(Some(tl), Some(th));
                }
            }
            Expr::If {
                yes, no: Some(no), ..
            } => {
                let mut hull: Option<(i128, i128)> = None;
                let mut complete = true;
                for &branch_id in &[*yes, *no] {
                    let bsp = ast.expr(branch_id).span;
                    if self.types.get(&bsp).is_some_and(|t| matches!(t, Ty::Never)) {
                        continue;
                    }
                    if let Some(&(bl, bh)) = self.proofs.expr_int_bounds.get(&bsp) {
                        hull = Some(match hull {
                            Some((hl, hh)) => (hl.min(bl), hh.max(bh)),
                            None => (bl, bh),
                        });
                    } else {
                        complete = false;
                        break;
                    }
                }
                if complete && let Some((hl, hh)) = hull {
                    tighten(Some(hl), Some(hh));
                }
            }
            Expr::Match { arms, .. } => {
                let mut hull: Option<(i128, i128)> = None;
                let mut complete = true;
                for arm in arms {
                    arm.for_each_case(&mut |_, _, body| {
                        if !complete {
                            return;
                        }
                        let bsp = ast.expr(body).span;
                        if self.types.get(&bsp).is_some_and(|t| matches!(t, Ty::Never)) {
                            return;
                        }
                        if let Some(&(bl, bh)) = self.proofs.expr_int_bounds.get(&bsp) {
                            hull = Some(match hull {
                                Some((hl, hh)) => (hl.min(bl), hh.max(bh)),
                                None => (bl, bh),
                            });
                        } else {
                            complete = false;
                        }
                    });
                    if !complete {
                        break;
                    }
                }
                if complete && let Some((hl, hh)) = hull {
                    tighten(Some(hl), Some(hh));
                }
            }
            Expr::GuardMatch { arms, .. } => {
                let mut hull: Option<(i128, i128)> = None;
                let mut complete = true;
                for arm in arms {
                    let body = match arm {
                        syntax::GuardArm::Wildcard(b) | syntax::GuardArm::Cond { body: b, .. } => {
                            *b
                        }
                    };
                    let bsp = ast.expr(body).span;
                    if self.types.get(&bsp).is_some_and(|t| matches!(t, Ty::Never)) {
                        continue;
                    }
                    if let Some(&(bl, bh)) = self.proofs.expr_int_bounds.get(&bsp) {
                        hull = Some(match hull {
                            Some((hl, hh)) => (hl.min(bl), hh.max(bh)),
                            None => (bl, bh),
                        });
                    } else {
                        complete = false;
                        break;
                    }
                }
                if complete && let Some((hl, hh)) = hull {
                    tighten(Some(hl), Some(hh));
                }
            }
            // Loop result proofs above already join the body, range exit,
            // and every leave value. An AST hull of body and exit would
            // incorrectly discard the values carried by leave.
            _ => {}
        }

        // 5. Relational DBM/Simplex query for linear arithmetic expressions (e.g. `j + 1` where
        //    `j <= n - (slen - i)` and `n <= U62`), bridging relational facts into `expr_int_bounds`.
        if matches!(ast.expr(id).value, Expr::Binary { .. } | Expr::Unary { .. })
            && let Some(lin) = self.lower_expr_to_lin(env.dbm_ctx(), dbm, id)
        {
            match &lin {
                crate::proofs::LinExpr::Const(c) => tighten(Some(*c), Some(*c)),
                crate::proofs::LinExpr::Pos { atom, offset } => {
                    tighten(
                        dbm.lb(atom).and_then(|v| v.checked_add(*offset)),
                        dbm.ub(atom).and_then(|v| v.checked_add(*offset)),
                    );
                }
                crate::proofs::LinExpr::Neg { atom, offset } => {
                    tighten(
                        dbm.ub(atom).and_then(|v| offset.checked_sub(v)),
                        dbm.lb(atom).and_then(|v| offset.checked_sub(v)),
                    );
                }
                crate::proofs::LinExpr::Diff { pos, neg, offset } => {
                    tighten(
                        dbm.diff_ub(neg, pos).and_then(|v| offset.checked_sub(v)),
                        dbm.diff_ub(pos, neg).and_then(|v| offset.checked_add(v)),
                    );
                }
                crate::proofs::LinExpr::General { .. } => {}
            }
            let entails_fast_lin = |pred: &crate::solver::ProofPred<crate::solver::Atom>| -> bool {
                match pred {
                    crate::solver::ProofPred::LinLe { terms, bound } => {
                        dbm.entails_lin_le_lp_capped(terms, *bound, 64)
                    }
                    _ => dbm.entails_direct(pred),
                }
            };
            if (!has_lo || lo < SMALL_INT_MIN)
                && let Some(pred) = crate::proofs::LinExpr::compare(
                    ">=",
                    lin.clone(),
                    crate::proofs::LinExpr::Const(SMALL_INT_MIN),
                )
                && entails_fast_lin(&pred)
            {
                lo = if has_lo {
                    lo.max(SMALL_INT_MIN)
                } else {
                    SMALL_INT_MIN
                };
                has_lo = true;
            } else if (!has_lo || lo < i128::from(i64::MIN))
                && let Some(pred) = crate::proofs::LinExpr::compare(
                    ">=",
                    lin.clone(),
                    crate::proofs::LinExpr::Const(i128::from(i64::MIN)),
                )
                && entails_fast_lin(&pred)
            {
                lo = if has_lo {
                    lo.max(i128::from(i64::MIN))
                } else {
                    i128::from(i64::MIN)
                };
                has_lo = true;
            }
            if (!has_hi || hi > SMALL_INT_MAX)
                && let Some(pred) = crate::proofs::LinExpr::compare(
                    "<=",
                    lin.clone(),
                    crate::proofs::LinExpr::Const(SMALL_INT_MAX),
                )
                && entails_fast_lin(&pred)
            {
                hi = if has_hi {
                    hi.min(SMALL_INT_MAX)
                } else {
                    SMALL_INT_MAX
                };
                has_hi = true;
            } else if (!has_hi || hi > i128::from(i64::MAX))
                && let Some(pred) = crate::proofs::LinExpr::compare(
                    "<=",
                    lin.clone(),
                    crate::proofs::LinExpr::Const(i128::from(i64::MAX)),
                )
                && entails_fast_lin(&pred)
            {
                hi = if has_hi {
                    hi.min(i128::from(i64::MAX))
                } else {
                    i128::from(i64::MAX)
                };
                has_hi = true;
            } else if (!has_hi || hi > i128::from(u64::MAX))
                && let Some(pred) = crate::proofs::LinExpr::compare(
                    "<=",
                    lin,
                    crate::proofs::LinExpr::Const(i128::from(u64::MAX)),
                )
                && entails_fast_lin(&pred)
            {
                hi = if has_hi {
                    hi.min(i128::from(u64::MAX))
                } else {
                    i128::from(u64::MAX)
                };
                has_hi = true;
            }
        }

        (has_lo && has_hi && lo <= hi).then_some((lo, hi))
    }

    pub(super) fn strip_live_modes(ty: &Ty) -> Ty {
        match ty {
            Ty::Array(member) => {
                Ty::Array(Box::new(Member::plain(Self::strip_live_modes(&member.ty))))
            }
            Ty::Map(key, member) => Ty::Map(
                Box::new(Self::strip_live_modes(key)),
                Box::new(Member::plain(Self::strip_live_modes(&member.ty))),
            ),
            Ty::Set(elem) => Ty::Set(Box::new(Self::strip_live_modes(elem))),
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

    pub(super) fn literal_type(
        &mut self,
        env: &Env,
        syntax: &syntax::Literal,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if syntax.kind == syntax::LiteralKind::F64 {
            if let Some(exp) = expected {
                let exp_base = self.normalize(exp).erased_base();
                if exp_base == Ty::F32 {
                    return match crate::value::literal_f32(syntax) {
                        Ok(Value::F32(_)) => Ty::F32,
                        Err(LiteralError::Overflow) => {
                            self.error(
                                Code::E0326,
                                span,
                                "floating literal is outside the finite f32 range",
                            );
                            Ty::Unknown
                        }
                        _ => Ty::Unknown,
                    };
                }
                if exp_base == Ty::F64 {
                    return match literal(syntax) {
                        Ok(Value::F64(_)) => Ty::F64,
                        Err(LiteralError::Overflow) => {
                            self.error(
                                Code::E0326,
                                span,
                                "floating literal is outside the finite f64 range",
                            );
                            Ty::Unknown
                        }
                        _ => Ty::Unknown,
                    };
                }
                if matches!(exp_base, Ty::Param(_))
                    && self.is_float_scalar_in(&env.generics, &exp_base)
                {
                    let check = if self.float_scalar_includes_f32_in(&env.generics, &exp_base) {
                        crate::value::literal_f32(syntax).map(|_| ())
                    } else {
                        literal(syntax).map(|_| ())
                    };
                    return match check {
                        Ok(()) => exp_base,
                        Err(LiteralError::Overflow) => {
                            self.error(
                                Code::E0326,
                                span,
                                "floating literal is outside the finite f32 range",
                            );
                            Ty::Unknown
                        }
                        _ => Ty::Unknown,
                    };
                }
            }
            return match literal(syntax) {
                Ok(Value::F64(_)) => {
                    let tv = self.fresh_float();
                    if !env.flags.shadow {
                        self.pending_infer_checks.push(
                            crate::check::PendingInferCheck::FloatLiteral {
                                ty: tv.clone(),
                                literal: syntax.clone(),
                                generics: Arc::clone(&env.generics),
                                span,
                            },
                        );
                    }
                    tv
                }
                Err(LiteralError::Overflow) => {
                    self.error(
                        Code::E0326,
                        span,
                        "floating literal is outside the finite f64 range",
                    );
                    Ty::Unknown
                }
                _ => Ty::Unknown,
            };
        }
        match literal(syntax) {
            Ok(Value::Int(_)) => Ty::Int,
            Ok(Value::F32(_)) => Ty::F32,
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

    fn def_has_generics(&self, def_id: lang_hir::DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        match &self.ast(def.name.span.file).stmt(stmt).value.kind {
            syntax::StmtKind::Function(f) => !f.generics.is_empty(),
            syntax::StmtKind::Type(t) => !t.generics.is_empty(),
            _ => false,
        }
    }

    pub(super) fn expr_may_rely_on_expected(&self, env: &Env, id: ExprId) -> bool {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(id).value {
            Expr::Literal(lit) => lit.kind == syntax::LiteralKind::F64,
            Expr::Path(path) => self.resolve(path.span).is_some_and(|def_id| {
                matches!(
                    self.hir.definition(def_id).kind,
                    lang_hir::DefinitionKind::Variant(_)
                ) || self.def_has_generics(def_id)
            }),
            Expr::Closure { .. }
            | Expr::Accessor(_)
            | Expr::Record { .. }
            | Expr::Wrap { .. }
            | Expr::If { .. }
            | Expr::Match { .. }
            | Expr::GuardMatch { .. }
            | Expr::Per { .. }
            | Expr::Loop { .. }
            | Expr::Block { .. }
            | Expr::Meta(_) => true,
            Expr::Array(items) => {
                items.is_empty()
                    || items
                        .iter()
                        .any(|&it| self.expr_may_rely_on_expected(env, it))
            }
            Expr::Map(items) => {
                items.is_empty()
                    || items.iter().any(|&(k, v)| {
                        self.expr_may_rely_on_expected(env, k)
                            || self.expr_may_rely_on_expected(env, v)
                    })
            }
            Expr::Tuple(items) => items
                .iter()
                .any(|&it| self.expr_may_rely_on_expected(env, it)),
            Expr::Call { callee, .. } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(def_id) = self.resolve(path.span)
                {
                    matches!(
                        self.hir.definition(def_id).kind,
                        lang_hir::DefinitionKind::Variant(_)
                    ) || self.def_has_generics(def_id)
                } else {
                    true
                }
            }
            Expr::Pipeline { .. } => true,
            Expr::Unary { op, value }
                if matches!(op.value.as_str(), "-" | "ref" | "^mut" | "new") =>
            {
                self.expr_may_rely_on_expected(env, *value)
            }
            Expr::Binary { op, left, right } => {
                op.value == "??"
                    || (matches!(op.value.as_str(), "+" | "-" | "*" | "/" | "%")
                        && (self.expr_may_rely_on_expected(env, *left)
                            || self.expr_may_rely_on_expected(env, *right)))
            }
            _ => false,
        }
    }

    pub(crate) fn is_none_in(&self, file: FileId, id: ExprId) -> bool {
        let Expr::Path(path) = &self.ast(file).expr(id).value else {
            return false;
        };
        if !path
            .segments
            .last()
            .is_some_and(|part| part.name.value == "None")
        {
            return false;
        }
        self.resolve(path.span).is_some_and(|def_id| {
            matches!(
                self.hir.definition(def_id).kind,
                lang_hir::DefinitionKind::Variant(parent)
                    if self.hir.std_type(parent) == Some(lang_hir::StdType::Option)
            )
        })
    }

    pub(super) fn is_none(&self, env: &Env, id: ExprId) -> bool {
        self.is_none_in(env.ctx.file, id)
    }

    pub(crate) fn literal_integer_in(
        &self,
        file: FileId,
        id: ExprId,
    ) -> Option<num_bigint::BigInt> {
        let ast = self.ast(file);
        match &ast.expr(id).value {
            Expr::Literal(number) => match literal(number).ok()? {
                Value::Int(number) => Some(number),
                _ => None,
            },
            Expr::Unary { op, value } if op.value == "-" => {
                self.literal_integer_in(file, *value).map(|i| -i)
            }
            _ => None,
        }
    }

    pub(super) fn literal_integer(&self, env: &Env, id: ExprId) -> Option<num_bigint::BigInt> {
        self.literal_integer_in(env.ctx.file, id)
    }

    pub(super) fn record_drained_containers(
        &mut self,
        dbm: &super::solver::Dbm,
        branch_span: Span,
    ) {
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
}
