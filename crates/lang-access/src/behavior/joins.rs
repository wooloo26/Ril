//! Separate the immediate evaluation of job expressions from activation
//! of the returned callbacks inside a structured concurrency scope.
use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::span::Span;
use lang_syntax::{
    syntax::{Ast, Expr, ExprId, ForbiddenBehavior, Function},
    visit::{AstVisitor, walk_expr},
};
use lang_ty::{JoinCall, JoinShape, Ty};

use super::{Collector, ForbidCheck, ForbidTarget, RuleOrigin, WalkCtx, latent::Action};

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

    pub(super) fn walk_structured_join(
        &mut self,
        ctx: &mut WalkCtx,
        call_span: Span,
        plan: &JoinCall,
        all_fns: &mut Vec<DefinitionId>,
    ) {
        if plan.literal.is_none() {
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
        let linear_output = self
            .program
            .types
            .get(&call_span)
            .is_some_and(|ty| self.program.is_must_consume(ty));
        let mut waiting = false;
        for &expr in plan.origins.iter().flatten() {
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
                    if waiting {
                        self.check_join_factory(ctx, expr);
                    }
                    self.walk_expr(ctx, expr, all_fns);
                }
                waiting |= self
                    .program
                    .types
                    .get(&node.span)
                    .is_some_and(|ty| self.program.is_must_consume(ty));
            }
            // A scheduler activates zero-argument callbacks. Treating one as
            // the receiver of the outer call would erase the Task effect.
            self.latent
                .invocation(ctx, call_span, expr, Action::Indirect);
            if let Some(owner) = self.callable_owner(ctx, expr) {
                self.link_all_in_ctx(
                    owner,
                    ctx,
                    RuleOrigin {
                        at: Some(call_span),
                        call: Some("Task::join".into()),
                        cause: None,
                        detail: None,
                        follow_premise: Some(0),
                    },
                );
            }
            if linear_output {
                self.check_join_exits(ctx, expr, node.span,
                    "joining linear results requires every task to finish without panic or suspension");
            }
        }
    }
}
