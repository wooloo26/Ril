//! Shape-directed checking for the structured concurrency combinators.
//! The container is a single source argument. Only the scheduling boundary
//! looks through a literal, so an inline callback retains its capture modes.
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Argument, Expr, ExprId, Mode, StmtKind};

use super::BoundCallArgs;
use crate::{
    Callable, EffectRow, GenericValue, JoinCall, JoinShape, Member, Parameter, StateClause, Ty,
    check::{Checker, Env, Phase, unknown_callable},
    narrowing::invalidate::{LoopMutations, OpenMutation},
    solver::{Atom, Place},
};

fn literal_shape(expr: &Expr) -> Option<(JoinShape, Vec<ExprId>)> {
    match expr {
        Expr::Unit => Some((JoinShape::Unit, Vec::new())),
        Expr::Tuple(items) => Some((JoinShape::Tuple, items.clone())),
        Expr::Array(items) => Some((JoinShape::Array, items.clone())),
        Expr::Record {
            name: None,
            fields,
            spread: None,
        } if fields.iter().all(|f| f.storage.is_plain()) => {
            let names = fields.iter().map(|f| f.name.value.clone()).collect();
            let exprs = fields.iter().map(|f| f.expression).collect();
            Some((JoinShape::Record(names), exprs))
        }
        _ => None,
    }
}

fn member_hint<'a>(shape: &JoinShape, idx: usize, output: Option<&'a Ty>) -> Option<&'a Ty> {
    match (shape, output?.base_ty()) {
        (JoinShape::Tuple, Ty::Tuple(items)) => items.get(idx).map(|m| &m.ty),
        (JoinShape::Array, Ty::Array(item)) => Some(&item.ty),
        (JoinShape::Record(keys), Ty::Record(fields, _)) => {
            fields.get(keys.get(idx)?).map(|m| &m.ty)
        }
        _ => None,
    }
}

struct Inputs {
    shape: JoinShape,
    literal: Option<Vec<Argument>>,
    container: Ty,
    slots: Vec<Ty>,
}

#[derive(Clone, Copy)]
struct JoinContract<'a> {
    call: &'a Callable,
    parallel: bool,
}

impl JoinContract<'_> {
    fn branch(self, result: Ty) -> Callable {
        let Self { call, parallel } = self;
        let mut state = vec![StateClause::Detach];
        if parallel {
            state.insert(0, StateClause::UpMut);
        }
        Callable {
            is_linear: true,
            result,
            effects: call.effects.clone(),
            result_mode: if parallel { Mode::Via } else { Mode::Plain },
            forbid_behaviors: call.forbid_behaviors.clone(),
            state,
            ..unknown_callable()
        }
    }
}

impl Checker<'_> {
    /// An immutable local can carry the evidence established by its
    /// initializer. Never use this for a callback parameter or a factory
    /// with unknown captures.
    fn is_job_binding(&self, file: lang_source::span::FileId, expr: ExprId) -> bool {
        self.resolve_local_in(file, expr)
            .is_some_and(|id| self.proof_scratch.detachable_bindings.contains(&id))
    }

    pub(crate) fn detachable_initializer(&mut self, env: &Env, expr: ExprId) -> bool {
        let node = self.ast(env.ctx.file).expr(expr);
        if !matches!(node.value, Expr::Closure { .. }) {
            return self.direct_job(&node.value);
        }
        let span = node.span;
        self.hir.references_within(span).all(|(_, id)| {
            let def = self.hir.definition(id);
            let decl = def.name.span;
            if decl.file == span.file && decl.start >= span.start && decl.end <= span.end {
                return true;
            }
            match def.kind {
                lang_hir::DefinitionKind::Local => {
                    !self.locals.live.contains(&id)
                        && self.bindings.get(&id).cloned().is_some_and(|ty| {
                            self.is_thread_local_ty(env, &ty, &mut Vec::new()) == Some(false)
                        })
                }
                lang_hir::DefinitionKind::Function => self.is_zero_capture_fn(id),
                _ => true,
            }
        })
    }

    fn direct_job(&self, expr: &Expr) -> bool {
        match expr {
            Expr::Closure { .. } => true,
            Expr::Path(path) => self.resolve(path.span).is_some_and(|id| {
                self.proof_scratch.detachable_bindings.contains(&id)
                    || self.hir.definition(id).kind == lang_hir::DefinitionKind::Function
                        && self.is_zero_capture_fn(id)
            }),
            _ => false,
        }
    }

    /// Ordinary mutation scans stop at closure creation. A fork activates
    /// the closures here, including forks nested in a loop or another fork.
    pub(crate) fn parallel_mutations(
        &self,
        file: lang_source::span::FileId,
        input: ExprId,
        out: &mut LoopMutations,
    ) {
        let ast = self.ast(file);
        let node = ast.expr(input);
        if let Some((_, items)) = literal_shape(&node.value)
            && items
                .iter()
                .all(|&job| self.direct_job(&ast.expr(job).value))
        {
            for job in items {
                if let Expr::Closure { body, .. } = ast.expr(job).value {
                    self.collect_loop_mutations_detailed_in(file, body, out);
                }
            }
        } else {
            // A producer or stored callback can hide its capture list.
            out.open_mut.merge(OpenMutation::AnyLive);
            out.resized_places.extend(
                self.hir
                    .references_within(node.span)
                    .map(|(_, id)| Place::local(id)),
            );
        }
    }

    fn exclusive_join_array(&self, env: &Env, id: DefinitionId) -> bool {
        (self.locals.exclusive_mut_locals.contains(&id)
            || env.fn_ctx.current_mut_params.contains(&id))
            && !self.locals.shared_live.contains(&id)
            && !self.locals.shared_escaped_locals.contains(&id)
            && self
                .bindings
                .get(&id)
                .is_some_and(|ty| matches!(ty.base_ty(), Ty::Array(_)))
    }

    /// An inline fork joins all branches before returning to the caller.
    /// Preserve only the outer length of an exclusive array, never its old
    /// elements. Factories and stored closures have a separate evaluation
    /// phase and may hide additional mutations.
    pub(super) fn preserve_join_lengths(
        &self,
        env: &Env,
        span: Span,
        preserved: &mut HashSet<Place>,
    ) {
        let Some(join) = self.effects.joins.get(&span) else {
            return;
        };
        let mut writes = LoopMutations::default();
        self.parallel_mutations(env.ctx.file, join.input, &mut writes);
        if writes.open_mut != OpenMutation::None {
            return;
        }
        for (_, id) in self.hir.references_within(span) {
            let place = Place::local(id);
            if self.exclusive_join_array(env, id)
                && !writes.atom_invalidated(&Atom::Len(place.clone()))
            {
                preserved.insert(place);
            }
        }
    }

    fn join_inputs(
        &mut self,
        env: &mut Env,
        policy: JoinContract<'_>,
        input: ExprId,
        expected: Option<&Ty>,
        explicit: Option<&Ty>,
    ) -> Option<Inputs> {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(input);
        let span = node.span;
        if let Some((shape, items)) = literal_shape(&node.value)
            && (shape != JoinShape::Array || !items.is_empty())
        {
            // Without factories there is no code between construction and
            // activation. The access checker rejects competing captures.
            let immediate = policy.parallel
                && items
                    .iter()
                    .all(|&expr| self.direct_job(&ast.expr(expr).value));
            let mut slots = Vec::with_capacity(items.len());
            let mut arguments = Vec::with_capacity(items.len());
            for (idx, &item) in items.iter().enumerate() {
                let declared =
                    member_hint(&shape, idx, explicit).and_then(|ty| match ty.base_ty() {
                        Ty::Callable(cb) => Some(cb),
                        _ => None,
                    });
                let hint =
                    member_hint(&shape, idx, expected).or_else(|| declared.map(|cb| &cb.result));
                let result = hint.cloned().unwrap_or_else(|| self.fresh());
                let mut contract = policy.branch(result);
                contract.effect_infers.push(self.fresh_effect());
                // A literal checked against an explicit Jobs argument must
                // retain that callable's result mode. The scheduling contract
                // is still checked separately for every callback.
                let context = if let Some(cb) = declared {
                    let mut actual = (**cb).clone();
                    actual.result.clone_from(&contract.result);
                    actual
                } else {
                    contract.clone()
                };
                let old_sct = self.proof_scratch.pending_closure_sct_safe;
                self.proof_scratch.pending_closure_sct_safe =
                    policy.parallel && matches!(ast.expr(item).value, Expr::Closure { .. });
                let prev_roots =
                    std::mem::take(&mut self.proof_scratch.pending_closure_preserve_len_roots);
                if immediate {
                    self.proof_scratch.pending_closure_preserve_len_roots = self
                        .hir
                        .references_within(ast.expr(item).span)
                        .filter_map(|(_, id)| self.exclusive_join_array(env, id).then_some(id))
                        .collect();
                }
                let actual = self.expr(env, item, Some(&Ty::Callable(Arc::new(context))));
                self.proof_scratch.pending_closure_preserve_len_roots = prev_roots;
                self.proof_scratch.pending_closure_sct_safe = old_sct;
                let mut actual = self.normalize(&actual);
                if self.is_job_binding(env.ctx.file, item) {
                    contract.state.retain(|s| *s != StateClause::Detach);
                }
                let contract = Ty::Callable(Arc::new(contract));
                if matches!(actual.base_ty(), Ty::Callable(cb) if cb.parameters.is_empty() && !cb.is_with)
                    && self.require(env, ast.expr(item).span, &actual, &contract)
                    && let Some(expected @ (Ty::Refined(..) | Ty::Literal(_))) = hint
                    && matches!(ast.expr(item).value, Expr::Closure { .. })
                    && let Ty::Callable(cb) = &mut actual
                {
                    // The closure checker proved the contextual return bound
                    // on every exit. Keep it for invariant array elements.
                    Arc::make_mut(cb).result = expected.clone();
                }
                slots.push(actual);
                arguments.push(Argument {
                    value: item,
                    mode: Mode::Plain,
                    mode_span: None,
                    name: None,
                    pipe_span: None,
                });
            }
            let members = slots.iter().cloned().map(Member::plain);
            let container = match &shape {
                JoinShape::Unit => Ty::Unit,
                JoinShape::Tuple => Ty::Tuple(members.collect()),
                JoinShape::Record(fields) => {
                    let entries: std::collections::BTreeMap<_, _> =
                        fields.iter().cloned().zip(members).collect();
                    if entries.len() != fields.len() {
                        self.error(
                            Code::E0336,
                            span,
                            "join record requires distinct field names",
                        );
                    }
                    Ty::Record(entries, false)
                }
                JoinShape::Array => {
                    let mut iter = slots.iter();
                    let ty = if let Ty::Callable(first) = iter.next()?.base_ty() {
                        let mut element = (**first).clone();
                        element.postconditions.clear();
                        for (item, other) in items.iter().skip(1).zip(iter) {
                            let Ty::Callable(cb) = other.base_ty() else {
                                continue;
                            };
                            element.result = self.join(
                                env,
                                ast.expr(*item).span,
                                element.result,
                                cb.result.clone(),
                            );
                            element.is_linear |= cb.is_linear;
                            for label in &cb.effects {
                                if !element.effects.contains(label) {
                                    element.effects.push(label.clone());
                                }
                            }
                            for id in &cb.effect_vars {
                                if !element.effect_vars.contains(id) {
                                    element.effect_vars.push(*id);
                                }
                            }
                        }
                        Ty::Callable(Arc::new(element))
                    } else {
                        Ty::Unknown
                    };
                    Ty::Array(Box::new(Member::plain(ty)))
                }
            };
            self.types.insert(span, container.clone());
            return Some(Inputs {
                shape,
                literal: Some(arguments),
                container,
                slots,
            });
        }
        // Stored jobs and non-literal producers are ordinary expressions.
        // Inspect the type once. Do not duplicate the producer per projection.
        let actual = self.expr(env, input, explicit);
        let container = self.normalize(&actual);
        let (shape, slots) = match container.base_ty() {
            Ty::Unit => (JoinShape::Unit, Vec::new()),
            Ty::Tuple(members) => (
                JoinShape::Tuple,
                members.iter().map(|m| m.ty.clone()).collect(),
            ),
            Ty::Record(fields, false) => (
                JoinShape::Record(fields.keys().cloned().collect()),
                fields.values().map(|m| m.ty.clone()).collect(),
            ),
            Ty::Array(elem) => (JoinShape::Array, vec![elem.ty.clone()]),
            Ty::Unknown | Ty::Never => return None,
            _ => {
                self.error(
                    Code::E0301,
                    span,
                    "join expects one tuple, record or array of zero-argument functions",
                );
                return None;
            }
        };
        Some(Inputs {
            shape,
            literal: None,
            container,
            slots,
        })
    }

    fn job_origins(
        &self,
        env: &Env,
        input: ExprId,
        shape: &JoinShape,
        literal: Option<&[Argument]>,
    ) -> Option<Vec<ExprId>> {
        let ast = self.ast(env.ctx.file);
        let empty = if *shape == JoinShape::Array {
            let mut dbm = env.flow.refinements.dbm.clone();
            let len = dbm.fresh_temp();
            self.constrain_len_expr(env.dbm_ctx(), &mut dbm, &len, input);
            dbm.exact(&len) == Some(0)
        } else {
            false
        };
        if empty {
            Some(Vec::new())
        } else if let Some(args) = literal {
            Some(args.iter().map(|a| a.value).collect())
        } else {
            let source = self
                .resolve_local_in(env.ctx.file, input)
                .filter(|id| !self.locals.live.contains(id))
                .and_then(|id| self.proof_scratch.structural_literals.get(&id))
                .copied()
                .unwrap_or(input);
            literal_shape(&ast.expr(source).value).map(|(form, items)| {
                if let JoinShape::Record(names) = form {
                    let mut ordered = names.into_iter().zip(items).collect::<Vec<_>>();
                    ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                    ordered.into_iter().map(|(_, item)| item).collect()
                } else {
                    items
                }
            })
        }
    }

    /// The original closure, or a statically known function with no
    /// captures, is sufficient to inspect detachment at invocation time.
    fn known_job_origin(
        &self,
        env: &Env,
        shape: &JoinShape,
        origins: Option<&[ExprId]>,
        index: usize,
    ) -> bool {
        let ast = self.ast(env.ctx.file);
        let known = |&expr: &ExprId| self.direct_job(&ast.expr(expr).value);
        origins.is_some_and(|sources| {
            if *shape == JoinShape::Array {
                sources.iter().all(known)
            } else {
                sources.get(index).is_some_and(known)
            }
        })
    }

    fn join_callbacks(
        &mut self,
        env: &Env,
        input: ExprId,
        policy: JoinContract<'_>,
        inputs: &Inputs,
        origins: Option<&[ExprId]>,
    ) -> Option<(Callable, EffectRow)> {
        let ast = self.ast(env.ctx.file);
        let input_span = ast.expr(input).span;
        let Inputs {
            literal,
            shape,
            slots,
            ..
        } = inputs;
        let literal = literal.as_deref();
        let empty = origins.is_some_and(<[_]>::is_empty);
        let mut row = EffectRow::default();
        let mut branches = policy.call.clone();
        branches.parameters.clear();
        let mut valid = true;
        for (idx, ty) in slots.iter().enumerate() {
            let site = literal
                .and_then(|args| args.get(idx))
                .map_or(input_span, |a| ast.expr(a.value).span);
            let describe = || match shape {
                JoinShape::Record(names) => {
                    format!("field '{}'", names.get(idx).map_or("", String::as_str))
                }
                JoinShape::Array if literal.is_none() => "array element".to_owned(),
                _ => format!("branch {idx}"),
            };
            let Ty::Callable(callback) = ty.base_ty() else {
                if matches!(ty, Ty::Infer(_)) {
                    self.error(
                        Code::E0344,
                        site,
                        "join needs an array element type with a known function signature",
                    );
                } else if *ty != Ty::Unknown {
                    self.error(
                        Code::E0301,
                        site,
                        format!("join {} must be a function", describe()),
                    );
                }
                valid = false;
                continue;
            };
            if !callback.parameters.is_empty() || callback.is_with {
                self.error(
                    Code::E0314,
                    site,
                    format!("join {} requires a zero-argument function", describe()),
                );
                valid = false;
                continue;
            }
            if self.is_thread_local_ty(env, &callback.result, &mut Vec::new()) != Some(false)
                && !matches!(callback.result.base_ty(), Ty::Unknown | Ty::Infer(_))
            {
                self.error(
                    Code::E0534,
                    site,
                    format!("join {} must return a portable value", describe()),
                );
            }
            let branch_effects = self.normalize_effect_row(&EffectRow {
                concrete: callback.effects.clone(),
                vars: callback.effect_vars.clone(),
                infers: callback.effect_infers.clone(),
                open: callback.open_effects,
            });
            if !empty {
                row.merge(&branch_effects);
            }
            let mut contract = policy.branch(callback.result.clone());
            if literal.is_none() && !empty {
                let mut stored = contract.clone();
                stored.effect_infers.push(self.fresh_effect());
                let checked_origin = self.known_job_origin(env, shape, origins, idx);
                if policy.parallel
                    && origins.is_none()
                    && !callback.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Block)
                {
                    self.error(
                        Code::E0534,
                        site,
                        format!("join {} must exclude blocking", describe()),
                    );
                }
                if checked_origin && !callback.is_detach() {
                    // The capture graph is available at this call site. Keep
                    // the full detachment requirement in the access contract.
                    stored.state.retain(|clause| *clause != StateClause::Detach);
                }
                self.require(env, site, ty, &Ty::Callable(Arc::new(stored)));
            }
            contract.effect_vars = branch_effects.vars;
            contract.open_effects = branch_effects.open;
            branches.parameters.push(Parameter {
                ty: Ty::Callable(Arc::new(contract)),
                mode: Mode::Plain,
                is_meta: false,
                optional: false,
                label: None,
            });
        }
        valid.then_some((branches, row))
    }

    fn specialize_join_worker(
        &self,
        id: DefinitionId,
        inputs: &Inputs,
        result: &Ty,
        generics: &mut HashMap<DefinitionId, GenericValue>,
    ) -> Option<DefinitionId> {
        let Inputs {
            shape,
            slots,
            container,
            ..
        } = inputs;
        let input_kind = if *shape != JoinShape::Array {
            lang_hir::JoinInput::Fields
        } else if slots
            .iter()
            .any(|ty| matches!(ty.base_ty(), Ty::Callable(c) if c.is_linear))
        {
            lang_hir::JoinInput::LinearArray
        } else {
            lang_hir::JoinInput::Array
        };
        let worker = self.hir.join_worker(id, input_kind);
        if let Some(worker) = worker {
            let worker_def = self.hir.definition(worker);
            if let Some(StmtKind::Function(helper)) = worker_def
                .stmt
                .map(|s| &self.ast(worker_def.name.span.file).stmt(s).value.kind)
                && let Some(key) = helper
                    .generics
                    .first()
                    .and_then(|g| self.resolve(g.name.span))
            {
                let item = match result.base_ty() {
                    Ty::Array(item) => item.ty.clone(),
                    _ => container.clone(),
                };
                generics.insert(key, GenericValue::Type(item));
            }
        }

        worker
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_structured_join(
        &mut self,
        env: &mut Env,
        id: DefinitionId,
        call: &Callable,
        generics: &mut HashMap<DefinitionId, GenericValue>,
        args: &[Argument],
        expected: Option<&Ty>,
        span: Span,
    ) -> (BoundCallArgs, Ty) {
        let bound = BoundCallArgs {
            used: vec![!args.is_empty()],
            arg_by_formal: vec![args.first().map(|arg| arg.value)],
            metadata: Default::default(),
        };
        let [arg] = args else {
            self.error(
                Code::E0314,
                span,
                "join expects exactly one tuple, record or array of functions",
            );
            return (bound, Ty::Unknown);
        };
        let ast = self.ast(env.ctx.file);
        let input_span = ast.expr(arg.value).span;
        if let Some(name) = &arg.name
            && name.value != "jobs"
        {
            self.error(
                Code::E0339,
                name.span,
                "join has one parameter named 'jobs'",
            );
        }
        if arg.mode != Mode::Plain {
            self.error(
                Code::E0406,
                input_span,
                "join takes a plain structure of functions",
            );
        }
        let def = self.hir.definition(id);
        let Some(StmtKind::Function(fun)) = def
            .stmt
            .map(|s| &self.ast(def.name.span.file).stmt(s).value.kind)
        else {
            lang_source::ice!("missing structured join declaration")
        };
        let [input, effects] = fun.generics.as_slice() else {
            lang_source::ice!("join requires a shape and an effect row")
        };
        let (Some(input_key), Some(row_key), Some(out)) = (
            self.resolve(input.name.span),
            self.resolve(effects.name.span),
            fun.signature.result,
        ) else {
            return (bound, Ty::Unknown);
        };
        let explicit = match generics.get(&input_key) {
            Some(GenericValue::Type(ty)) if !matches!(ty, Ty::Infer(_)) => Some(ty),
            _ => None,
        };
        let parallel = self.hir.intrinsic(id) == Some(lang_hir::Intrinsic::ParJoin);
        let policy = JoinContract { call, parallel };
        let Some(inputs) = self.join_inputs(env, policy, arg.value, expected, explicit) else {
            return (bound, Ty::Unknown);
        };
        if let Some(ty) = explicit {
            self.require(env, input_span, &inputs.container, ty);
        }
        let origins = self.job_origins(env, arg.value, &inputs.shape, inputs.literal.as_deref());
        let Some((mut branches, row)) =
            self.join_callbacks(env, arg.value, policy, &inputs, origins.as_deref())
        else {
            return (bound, Ty::Unknown);
        };
        // Each branch contributes its own effects. The outward row is a
        // union and does not constrain the branches to the same signature.
        generics.insert(input_key, GenericValue::Type(inputs.container.clone()));
        if let Some(GenericValue::Effects(declared)) = generics.get(&row_key)
            && declared.infers.is_empty()
            && !declared.open
            && (row.open
                || row.vars.iter().any(|v| !declared.vars.contains(v))
                || row.concrete.iter().any(|actual| {
                    !call
                        .effects
                        .iter()
                        .chain(&declared.concrete)
                        .any(|label| self.effect_covers(label, actual))
                }))
        {
            self.error(
                Code::E0616,
                input_span,
                "join branch effects exceed the supplied effect row",
            );
        }
        generics.insert(row_key, GenericValue::Effects(row));
        let mut local = Env::new(def.name.span.file, def.scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.caller_scope = Some(env.effective_scope());
        local.ctx.error_span = Some(input_span);
        local.generics_mut().values.clone_from(generics);
        // The public Ril type function is the source of the output shape.
        let result = self.type_expr(&mut local, out);
        branches.result = result.clone();
        if origins.is_none() && self.is_must_consume_ty(env, &result) {
            use lang_syntax::syntax::ForbiddenBehavior;
            for ty in &inputs.slots {
                if let Ty::Callable(cb) = ty.base_ty()
                    && !(cb.forbids_behavior(ForbiddenBehavior::Panic)
                        && cb.forbids_behavior(ForbiddenBehavior::Ctl))
                {
                    self.error(Code::E0534, input_span, "stored callbacks yielding linear results must exclude panic and suspension");
                }
            }
        }
        let worker = if parallel
            && (inputs.literal.is_some() || inputs.shape != JoinShape::Array || origins.is_some())
        {
            None
        } else {
            self.specialize_join_worker(id, &inputs, &result, generics)
        };
        if !env.flags.shadow {
            self.record_argument(env, span, 0, arg.value, Mode::Plain);
            self.effects.joins.insert(
                span,
                JoinCall {
                    input: arg.value,
                    literal: inputs.literal,
                    origins,
                    branches: Arc::new(branches),
                    shape: inputs.shape,
                    worker,
                },
            );
        }
        (bound, result)
    }
}
