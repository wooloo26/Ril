//! Separate the immediate evaluation of job expressions from activation
//! of the returned callbacks inside a structured concurrency scope.
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::Span;
use lang_syntax::{
    syntax::{Ast, Expr, ExprId, ForbiddenBehavior, Function},
    visit::{AstVisitor, walk_expr},
};
use lang_ty::{JoinCall, JoinShape, Ty};

use super::{
    BFact, BKind, Collector, ForbidCheck, ForbidTarget, RuleOrigin, WalkCtx, WitnessCause,
    latent::Action,
};

#[derive(Default)]
struct FactoryCalls(Vec<(Span, ExprId)>);

impl<'a> AstVisitor<'a> for FactoryCalls {
    fn visit_function(&mut self, _: &'a Ast, _: &'a Function) {}

    fn visit_expr(&mut self, ast: &'a Ast, id: ExprId) {
        let node = ast.expr(id);
        match &node.value {
            Expr::Closure { .. } | Expr::Quote(_) | Expr::Meta(_) => return,
            Expr::Call { callee, .. } => self.0.push((node.span, *callee)),
            Expr::Pipeline { target, .. }
                if !matches!(
                    ast.expr(*target).value,
                    Expr::Call { .. } | Expr::Wrap { .. }
                ) =>
            {
                self.0.push((node.span, *target));
            }
            _ => {}
        }
        walk_expr(self, ast, id);
    }
}

impl Collector<'_> {
    /// Check construction at the original site and in source order, even
    /// if a later join sees the record's fields in canonical order.
    pub(in crate::behavior) fn check_job_initializers(
        &mut self,
        ctx: &WalkCtx,
        items: impl IntoIterator<Item = ExprId>,
    ) {
        let mut waiting = false;
        for expr in items {
            let node = self.ast(ctx.file).expr(expr);
            if waiting {
                self.check_join_factory(ctx, expr);
            }
            waiting |= matches!(self.program.types.get(&node.span).map(Ty::base_ty),
                Some(Ty::Callable(cb)) if cb.is_linear);
        }
    }

    /// A one-shot job has acquired its captures but has not yet entered
    /// the scheduler. No subsequent factory may unwind past that job.
    fn check_join_factory(&mut self, ctx: &WalkCtx, expr: ExprId) {
        let ast = self.ast(ctx.file);
        let mut calls = FactoryCalls::default();
        calls.visit_expr(ast, expr);
        for (site, callee) in calls.0 {
            if crate::guard::Guard::at(self.program, site).impossible() {
                continue;
            }
            if let Expr::Path(path) = &ast.expr(callee).value
                && let Some(id) = self.resolve_def(path.span)
                && matches!(
                    self.program.hir.definition(id).kind,
                    DefinitionKind::Variant(_)
                )
            {
                continue;
            }
            self.check_join_exits(ctx, callee, site,
                "a later job factory must exclude panic and suspension while a linear job awaits startup");
        }
    }

    fn check_join_exits(&mut self, ctx: &WalkCtx, expr: ExprId, site: Span, message: &str) {
        let owner = self.callable_owner(ctx, expr);
        let ty = self.program.types.get(&self.ast(ctx.file).expr(expr).span);
        for behavior in [ForbiddenBehavior::Panic, ForbiddenBehavior::Ctl] {
            let target = if let Some(owner) = owner {
                ForbidTarget::Owner(owner)
            } else if matches!(ty, Some(Ty::Callable(cb)) if cb.forbids_behavior(behavior)) {
                continue;
            } else {
                ForbidTarget::Value(ctx.file, expr)
            };
            self.forbid_checks.push(ForbidCheck {
                span: site,
                behavior,
                target,
                message: message.into(),
                is_coercion: true,
            });
        }
    }

    fn parallel_storage(&mut self, ctx: &mut WalkCtx, span: Span, plan: &JoinCall) {
        let Some(ty) = self.program.types.get(&span) else {
            return;
        };
        if plan.worker.is_some() {
            self.seed_gc(
                ctx,
                span,
                WitnessCause::GcAlloc,
                "a dynamically sized parallel join needs managed storage",
            );
            return;
        }
        if plan.shape == JoinShape::Array {
            if self.stack_arrays.init_len.contains_key(&span) {
                return;
            }
            if matches!(ty.base_ty(), Ty::Array(element) if self.program.is_flat_arena_layout(&element.ty) == Some(true))
            {
                self.seed_gc_alloc(
                    ctx,
                    span,
                    WitnessCause::GcAlloc,
                    "parallel array result needs allocation outside an arena",
                );
            } else {
                self.seed_gc(
                    ctx,
                    span,
                    WitnessCause::GcAlloc,
                    "parallel array result requires managed storage",
                );
            }
            return;
        }
        if self.program.flat_sret_bytes(ty).is_some()
            || self.par_join_flat_sret_bytes(ctx.file, span).is_some()
        {
            return;
        }
        match self.program.is_flat_nogc_layout(ty) {
            Some(true) => self.seed_gc_alloc(
                ctx,
                span,
                WitnessCause::GcAlloc,
                "Parallel::join result exceeds the stack return layout",
            ),
            Some(false) => self.seed_gc(
                ctx,
                span,
                WitnessCause::GcAlloc,
                "Parallel::join result allocates on the GC heap",
            ),
            None => {}
        }
    }

    pub(super) fn walk_structured_join(
        &mut self,
        ctx: &mut WalkCtx,
        call_span: Span,
        plan: &JoinCall,
        all_fns: &mut Vec<DefinitionId>,
        parallel: bool,
    ) {
        if let Some(items) = &plan.literal {
            self.check_job_initializers(ctx, items.iter().map(|arg| arg.value));
        } else {
            self.walk_expr(ctx, plan.input, all_fns);
        }
        if plan.origins.is_none() {
            // Stored functions may come from a parameter or a factory.
            // Keep their projections through exports and later instantiation.
            use super::Payload;
            for i in 0..plan.branches.parameters.len() {
                let key = match &plan.shape {
                    JoinShape::Tuple => Some(Payload::Tuple(i)),
                    JoinShape::Record(names) => names.get(i).cloned().map(Payload::Field),
                    JoinShape::Array | JoinShape::Unit => None,
                };
                self.latent
                    .invoke_slot(ctx, call_span, plan.input, Action::Indirect, key);
            }
        }
        if parallel {
            ctx.may_produce_stack_composite = true;
            self.parallel_storage(ctx, call_span, plan);
        }
        let linear_output = self
            .program
            .types
            .get(&call_span)
            .is_some_and(|ty| self.program.is_must_consume(ty));
        for &expr in plan.origins.iter().flatten() {
            let site = self.ast(ctx.file).expr(expr).span;
            let node = self.ast(ctx.file).expr(expr);
            if plan.literal.is_some() {
                if let Expr::Closure {
                    params,
                    obligations,
                    body,
                } = &node.value
                {
                    self.walk_closure_expr(ctx, node.span, params, obligations, *body, 0, all_fns);
                } else {
                    self.walk_expr(ctx, expr, all_fns);
                }
            }
            // A scheduler activates zero-argument callbacks. Treating one as
            // the receiver of the outer call would erase the Task effect.
            self.latent
                .invocation(ctx, call_span, expr, Action::Indirect);
            let owner = self.callable_owner(ctx, expr);
            let ty = self.program.types.get(&site);
            if let Some(owner) = owner {
                let origin = RuleOrigin {
                    at: Some(call_span),
                    call: Some(
                        if parallel {
                            "Parallel::join"
                        } else {
                            "Task::join"
                        }
                        .into(),
                    ),
                    cause: None,
                    detail: None,
                    follow_premise: Some(0),
                };
                self.link_all_in_ctx(owner, ctx, origin.clone());
                if parallel && ctx.arena_depth > 0 {
                    // The caller's thread-local arena is never the allocation
                    // region of a branch, including when the backend runs it inline.
                    self.push_rule(
                        crate::horn::Rule {
                            premises: vec![BFact {
                                owner,
                                kind: BKind::GcAlloc,
                            }],
                            conclusion: BFact {
                                owner: ctx.owner,
                                kind: BKind::Gc,
                            },
                        },
                        origin,
                    );
                }
            }
            let mut check = |behavior: ForbiddenBehavior, message: &str| {
                let target = if let Some(owner) = owner {
                    ForbidTarget::Owner(owner)
                } else if matches!(ty, Some(Ty::Callable(c)) if c.forbids_behavior(behavior)) {
                    return;
                } else {
                    ForbidTarget::Value(ctx.file, expr)
                };
                self.forbid_checks.push(ForbidCheck {
                    span: site,
                    behavior,
                    target,
                    message: message.into(),
                    is_coercion: true,
                });
            };
            if parallel {
                check(
                    ForbiddenBehavior::Block,
                    "callable argument does not satisfy `@no(block)` required by `Parallel::join`",
                );
            }
            if linear_output {
                for behavior in [ForbiddenBehavior::Panic, ForbiddenBehavior::Ctl] {
                    check(
                        behavior,
                        "joining linear results requires every branch to finish without panic or suspension",
                    );
                }
            }
        }
    }
}
