use std::collections::HashSet;

use lang_hir::DefinitionId;
use lang_source::{
    diag::Code,
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    self, Expr, ExprId, Mode, Pattern, PatternId, StmtId, StmtKind, Storage,
};

use crate::{
    Ty,
    check::{Checker, Env},
    expr::ExprCheckCtx,
};

impl Checker<'_> {
    /// Returns the syntactic tail expression of a block only when no statement in the block
    /// (`with @ctl`) can intercept or replace the block's exit value.
    pub(crate) fn block_tail_expr_if_direct(
        ast: &syntax::Ast,
        statements: &[syntax::StmtId],
    ) -> Option<syntax::ExprId> {
        let intercepts_exit = statements.iter().any(|&s| {
            matches!(
                &ast.stmt(s).value.kind,
                StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
            )
        });
        if intercepts_exit {
            return None;
        }
        let &last = statements.last()?;
        match ast.stmt(last).value.kind {
            StmtKind::Expr(tail) => Some(tail),
            _ => None,
        }
    }

    pub(crate) fn check_with_fn_acyclic(&mut self, root_id: DefinitionId, span: Span) {
        fn visit_stmts(
            checker: &Checker<'_>,
            file: FileId,
            stmts: &[StmtId],
            out: &mut Vec<DefinitionId>,
        ) {
            let ast = checker.ast(file);
            for &sid in stmts {
                match &ast.stmt(sid).value.kind {
                    StmtKind::WithCall { call, .. } => {
                        let target = match &ast.expr(*call).value {
                            Expr::Unary { op, value } if op.value == "?" => *value,
                            _ => *call,
                        };
                        if let Expr::Call { callee, .. } = &ast.expr(target).value
                            && let Expr::Path(p) = &ast.expr(*callee).value
                            && let Some(id) = checker.resolve(p.span)
                            && checker.hir.is_with_fn(id)
                        {
                            out.push(id);
                        }
                        visit_expr(checker, file, *call, out);
                    }
                    StmtKind::Binding(b) => {
                        if let Some(v) = b.value {
                            visit_expr(checker, file, v, out);
                        }
                        if let Some(fb) = b.fallback {
                            visit_expr(checker, file, fb, out);
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                        visit_expr(checker, file, *e, out);
                    }
                    StmtKind::With(handlers) => {
                        for h in handlers {
                            visit_expr(checker, file, h.value, out);
                        }
                    }
                    _ => {}
                }
            }
        }

        fn visit_expr(
            checker: &Checker<'_>,
            file: FileId,
            expr_id: ExprId,
            out: &mut Vec<DefinitionId>,
        ) {
            let ast = checker.ast(file);
            match &ast.expr(expr_id).value {
                Expr::Block {
                    statements,
                    helpers,
                } => {
                    visit_stmts(checker, file, statements, out);
                    visit_stmts(checker, file, helpers, out);
                }
                Expr::If { yes, no, .. } => {
                    visit_expr(checker, file, *yes, out);
                    if let Some(n) = no {
                        visit_expr(checker, file, *n, out);
                    }
                }
                Expr::Match { value, arms, .. } => {
                    visit_expr(checker, file, *value, out);
                    for arm in arms {
                        visit_match_arm(checker, file, arm, out);
                    }
                }
                Expr::GuardMatch { arms, .. } => {
                    for arm in arms {
                        match arm {
                            syntax::GuardArm::Wildcard(body)
                            | syntax::GuardArm::Cond { body, .. } => {
                                visit_expr(checker, file, *body, out);
                            }
                        }
                    }
                }
                Expr::RecurLoop { body, exit, .. } => {
                    visit_expr(checker, file, *body, out);
                    if let Some(e) = exit {
                        visit_expr(checker, file, *e, out);
                    }
                }
                Expr::Closure { body, .. } | Expr::Derive { body, .. } => {
                    visit_expr(checker, file, *body, out);
                }
                _ => {}
            }
        }

        fn visit_match_arm(
            checker: &Checker<'_>,
            file: FileId,
            arm: &syntax::MatchArm,
            out: &mut Vec<DefinitionId>,
        ) {
            match arm {
                syntax::MatchArm::Case { body, .. } => visit_expr(checker, file, *body, out),
                syntax::MatchArm::MetaRecur { arms, .. } => {
                    for a in arms {
                        visit_match_arm(checker, file, a, out);
                    }
                }
                syntax::MatchArm::MetaIf { yes, no, .. } => {
                    for a in yes.iter().chain(no) {
                        visit_match_arm(checker, file, a, out);
                    }
                }
            }
        }

        fn has_cycle(
            checker: &Checker<'_>,
            target: DefinitionId,
            cur: DefinitionId,
            visited: &mut HashSet<DefinitionId>,
        ) -> bool {
            let def = checker.hir.definition(cur);
            let Some(stmt_id) = def.stmt else {
                return false;
            };
            let file = def.name.span.file;
            let StmtKind::Function(fun) = &checker.ast(file).stmt(stmt_id).value.kind else {
                return false;
            };
            let Some(body) = fun.body else {
                return false;
            };
            let mut next = Vec::new();
            visit_expr(checker, file, body, &mut next);
            for callee in next {
                if callee == target {
                    return true;
                }
                if visited.insert(callee) && has_cycle(checker, target, callee, visited) {
                    return true;
                }
            }
            false
        }

        if has_cycle(self, root_id, root_id, &mut HashSet::new()) {
            self.error(
                Code::E0534,
                span,
                format!(
                    "recursive 'with fn {}' is prohibited",
                    self.hir.definition(root_id).name.value
                ),
            );
        }
    }

    fn is_strictly_tail_resumptive_ctl_arm_ast(
        &self,
        file: FileId,
        handler: &syntax::Handler,
    ) -> bool {
        if let Some(op_id) = self.resolve(handler.operation.span)
            && self.hir.is_abort_only_ctl_operation(op_id)
        {
            return false;
        }
        let ast = self.ast(file);
        let mut cur = handler.value;
        loop {
            match &ast.expr(cur).value {
                Expr::Unary { op, value }
                    if matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new") =>
                {
                    cur = *value;
                }
                _ => break,
            }
        }
        let Expr::Closure { params, body, .. } = &ast.expr(cur).value else {
            return false;
        };
        let Some(last_param) = params.last() else {
            return false;
        };
        let k_id = if let Some(pat) = last_param.pattern {
            match &ast.pattern(pat).value {
                Pattern::Binding(_, name) if name.value != "_" => self.resolve(name.span),
                _ => None,
            }
        } else if let Some(name) = &last_param.name
            && name.value != "_"
        {
            self.resolve(name.span)
        } else {
            None
        };
        let Some(k_id) = k_id else {
            return false;
        };
        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
    }

    fn span_free_of_def(&self, span: Span, target: DefinitionId) -> bool {
        self.hir
            .references_within(span)
            .all(|(_, def)| def != target)
    }

    fn expr_is_strictly_tail_resumptive_ast(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.expr(expr_id).value {
            Expr::Unary { op, value }
                if matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new") =>
            {
                self.expr_is_strictly_tail_resumptive_ast(file, *value, k_id)
            }
            Expr::Cast { value, .. } => {
                self.expr_is_strictly_tail_resumptive_ast(file, *value, k_id)
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(def) = self.resolve(p.span)
                    && self.hir.intrinsic(def) == Some(lang_hir::Intrinsic::ResumeCtl)
                    && let Some(first_arg) = args.first()
                    && let Expr::Path(ap) = &ast.expr(first_arg.value).value
                    && self.resolve(ap.span) == Some(k_id)
                {
                    return args
                        .iter()
                        .skip(1)
                        .all(|a| self.span_free_of_def(ast.expr(a.value).span, k_id));
                }
                false
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                if helpers
                    .iter()
                    .any(|&h| !self.span_free_of_def(ast.stmt(h).span, k_id))
                {
                    return false;
                }
                let Some((&last, init)) = statements.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = ast.stmt(stmt_id);
                    if matches!(
                        &stmt.value.kind,
                        StmtKind::Defer { .. } | StmtKind::With(_) | StmtKind::WithCall { .. }
                    ) || matches!(
                        &stmt.value.kind,
                        StmtKind::Binding(b) if b.fallback.is_some()
                    ) {
                        return false;
                    }
                    if !self.span_free_of_def(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive_ast(file, tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                self.span_free_of_def(condition.span, k_id)
                    && self.expr_is_strictly_tail_resumptive_ast(file, *yes, k_id)
                    && self.expr_is_strictly_tail_resumptive_ast(file, *no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                if !self.span_free_of_def(ast.expr(*value).span, k_id) || arms.is_empty() {
                    return false;
                }
                self.match_arms_strictly_tail_resumptive_ast(file, arms, k_id)
            }
            Expr::GuardMatch { arms, .. } => {
                if arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| match arm {
                    syntax::GuardArm::Wildcard(body) => {
                        self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                    syntax::GuardArm::Cond { condition, body } => {
                        self.span_free_of_def(condition.span, k_id)
                            && self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                    }
                })
            }
            _ => false,
        }
    }

    fn match_arms_strictly_tail_resumptive_ast(
        &self,
        file: FileId,
        arms: &[syntax::MatchArm],
        k_id: DefinitionId,
    ) -> bool {
        !arms.is_empty()
            && arms.iter().all(|arm| match arm {
                syntax::MatchArm::Case { guard, body, .. } => {
                    guard
                        .as_ref()
                        .is_none_or(|g| self.span_free_of_def(g.span, k_id))
                        && self.expr_is_strictly_tail_resumptive_ast(file, *body, k_id)
                }
                syntax::MatchArm::MetaRecur { arms, .. } => {
                    self.match_arms_strictly_tail_resumptive_ast(file, arms, k_id)
                }
                syntax::MatchArm::MetaIf {
                    condition, yes, no, ..
                } => {
                    self.span_free_of_def(condition.span, k_id)
                        && (yes.is_empty()
                            || self.match_arms_strictly_tail_resumptive_ast(file, yes, k_id))
                        && (no.is_empty()
                            || self.match_arms_strictly_tail_resumptive_ast(file, no, k_id))
                }
            })
    }

    fn collect_pattern_storage_defs(
        &self,
        file: FileId,
        pat: PatternId,
        out: &mut Vec<(DefinitionId, Storage)>,
    ) {
        let ast = self.ast(file);
        match &ast.pattern(pat).value {
            Pattern::Binding(storage, name) => {
                if let Some(id) = self.resolve(name.span) {
                    out.push((id, storage.clone()));
                }
            }
            Pattern::Typed { pattern: inner, .. } => {
                self.collect_pattern_storage_defs(file, *inner, out);
            }
            Pattern::Tuple(items)
            | Pattern::Or(items)
            | Pattern::Slice {
                elements: items, ..
            }
            | Pattern::Wrap(_, items) => {
                for &item in items {
                    self.collect_pattern_storage_defs(file, item, out);
                }
            }
            Pattern::Constructor(_, payload) => {
                if let Some(items) = payload {
                    for &item in items {
                        self.collect_pattern_storage_defs(file, item, out);
                    }
                }
            }
            Pattern::DynamicConstructor { payload, .. } => {
                if let Some(item) = payload {
                    self.collect_pattern_storage_defs(file, *item, out);
                }
            }
            Pattern::Record { fields, rest, .. } => {
                for field in fields {
                    if let Some(sub) = field.pattern {
                        self.collect_pattern_storage_defs(file, sub, out);
                    } else if let Some(id) = self.resolve(field.name.span) {
                        out.push((id, Storage::default()));
                    }
                }
                if let Some(name) = rest.binding()
                    && let Some(id) = self.resolve(name.span)
                {
                    out.push((id, Storage::default()));
                }
            }
            Pattern::Rest(Some(name)) => {
                if let Some(id) = self.resolve(name.span) {
                    out.push((id, Storage::default()));
                }
            }
            Pattern::RangeBind { lo, hi, .. } => {
                if let Some(id) = self.resolve(lo.span) {
                    out.push((id, Storage::default()));
                }
                if let Some(id) = self.resolve(hi.span) {
                    out.push((id, Storage::default()));
                }
            }
            Pattern::Subset { binding, .. } => {
                self.collect_pattern_storage_defs(file, *binding, out);
            }
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Rest(None)
            | Pattern::Type(_)
            | Pattern::TypeBinding(_) => {}
        }
    }

    pub(crate) fn check_with_call_stmt(
        &mut self,
        env: &mut Env,
        stmt_span: Span,
        call: ExprId,
        binding: Option<PatternId>,
    ) -> (Vec<String>, Vec<DefinitionId>, Ty) {
        let (target_call, _has_try) = match &self.ast(env.ctx.file).expr(call).value {
            Expr::Unary { op, value } if op.value == "?" => (*value, true),
            _ => (call, false),
        };
        let target_span = self.ast(env.ctx.file).expr(target_call).span;
        let callee_is_with_fn = match &self.ast(env.ctx.file).expr(target_call).value {
            Expr::Call { callee, .. } => match &self.ast(env.ctx.file).expr(*callee).value {
                Expr::Path(p) => self
                    .resolve(p.span)
                    .is_some_and(|id| self.hir.is_with_fn(id)),
                _ => false,
            },
            _ => false,
        };
        let prev_allowed = self.allowed_with_call_expr;
        self.allowed_with_call_expr = Some((env.ctx.file, target_call));
        let ret_ty = self.expr(env, call, None);
        self.allowed_with_call_expr = prev_allowed;
        if !callee_is_with_fn && !env.flags.shadow {
            self.error(
                Code::E0534,
                target_span,
                "'with' statement only accepts effect handlers or 'with fn' calls; use a trailing closure '\\... -> { ... }' for closure-taking functions",
            );
        }
        let installed_effs = self
            .effects
            .with_call_effects
            .get(&target_span)
            .cloned()
            .unwrap_or_default();
        let installed_vars = self
            .effects
            .with_call_effect_vars
            .get(&target_span)
            .cloned()
            .unwrap_or_default();
        if let Some(pat) = binding {
            if !matches!(self.ast(env.ctx.file).pattern(pat).value, Pattern::Wildcard)
                && !matches!(ret_ty, Ty::Unknown | Ty::Never)
            {
                let shape = self.pattern_shape(env, pat, &ret_ty);
                if self.useful(env, &[shape], crate::coverage::Shape::Any, &ret_ty) {
                    self.error(
                        Code::E0345,
                        self.ast(env.ctx.file).pattern(pat).span,
                        "binding pattern can fail",
                    );
                }
            }
            self.pattern(env, pat, &ret_ty);
            self.seed_binding_proofs(env, pat, Some(call), false);
            let mut bound = Vec::new();
            self.collect_pattern_storage_defs(env.ctx.file, pat, &mut bound);
            for (id, storage) in bound {
                if let Some(bound_ty) = self.bindings.get(&id).cloned() {
                    self.seed_type_invariants(env, &crate::solver::Place::local(id), &bound_ty);
                    let norm_ty = self.normalize(&bound_ty);
                    let live_callable = self.carries_live_callable_ty(env, &norm_ty);
                    let bound_live = storage.variable
                        || storage.mode != Mode::Plain
                        || norm_ty.contains_live_member_schema()
                        || live_callable;
                    if bound_live {
                        self.locals.live.insert(id);
                        if storage.mode != Mode::Plain || live_callable {
                            self.locals.live_mode_defs.insert(id);
                        }
                        let shared_escaped = self.locals.shared_escaped_locals.contains(&id);
                        if storage.mode == Mode::Shared || shared_escaped {
                            self.locals.shared_live.insert(id);
                        } else if storage.mode == Mode::Mut && !storage.variable {
                            self.locals.exclusive_mut_locals.insert(id);
                        }
                    }
                }
            }
        } else if !env.flags.shadow && self.is_must_consume_ty(env, &ret_ty) {
            self.error(
                Code::E0625,
                stmt_span,
                "with statement omits 'as' binding for must-consume return value",
            );
        }
        (installed_effs, installed_vars, ret_ty)
    }

    fn flush_effects_minus(
        &self,
        env: &mut Env,
        handled_effs: &HashSet<String>,
        handled_vars: &HashSet<DefinitionId>,
        out_effs: &mut HashSet<String>,
        out_vars: &mut HashSet<DefinitionId>,
    ) {
        let seen_effs = std::mem::take(&mut env.flow.effects.effects_seen);
        let seen_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
        for eff in seen_effs {
            if !handled_effs.contains(&eff) {
                out_effs.insert(eff);
            }
        }
        for var in seen_vars {
            if !handled_vars.contains(&var) {
                out_vars.insert(var);
            }
        }
    }

    pub(super) fn check_ctl_block_tail(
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
        let mut active_with_effs: HashSet<String> = HashSet::new();
        let mut active_with_vars: HashSet<DefinitionId> = HashSet::new();
        let mut pre_effects: HashSet<String> = HashSet::new();
        let mut pre_effect_vars: HashSet<DefinitionId> = HashSet::new();
        let mut tracked_lexical = false;
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            let stmt_span = self.ast(env.ctx.file).stmt(item).span;
            if let StmtKind::WithCall { call, binding } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
                cur_handled.extend(active_with_effs.iter().cloned());
                self.flush_effects_minus(
                    env,
                    &cur_handled,
                    &active_with_vars,
                    &mut pre_effects,
                    &mut pre_effect_vars,
                );
                tracked_lexical = true;
                let (new_effs, new_vars, ret_ty) =
                    self.check_with_call_stmt(env, stmt_span, call, binding);
                self.flush_effects_minus(
                    env,
                    &cur_handled,
                    &active_with_vars,
                    &mut pre_effects,
                    &mut pre_effect_vars,
                );
                active_with_effs.extend(new_effs);
                active_with_vars.extend(new_vars);
                if ret_ty == Ty::Never {
                    result = Ty::Never;
                    env.flow.refinements.dbm.unsat = true;
                } else if result != Ty::Never && last {
                    result = Ty::Unit;
                }
                continue;
            }
            if let StmtKind::With(handlers) = &self.ast(env.ctx.file).stmt(item).value.kind {
                let handlers = handlers.clone();
                let has_ctl = handlers.iter().any(|h| h.is_ctl);
                if !has_ctl {
                    let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
                    cur_handled.extend(active_with_effs.iter().cloned());
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    tracked_lexical = true;
                    let _ = self.statement(env, item, last);
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    direct_handlers.extend(handlers);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                for handler in &handlers {
                    if !handler.is_ctl {
                        self.check_handler_arm(env, handler, None, &[], (false, false));
                    }
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let saved_recur = env.frame.recur_frame.take();
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    expected,
                    check_tail,
                    tail_checked_inside,
                    ctl_arm_results,
                );
                env.frame.recur_frame = saved_recur;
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
                let handled = self.handled_effect_labels(env, &handlers);
                let residual = self.subtract_handled_effects(body_effects, &handled);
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
                for handler in &handlers {
                    if handler.is_ctl {
                        arm_env.flow.refinements = pre_refinements.clone();
                        if let Some(arm_res) = self.check_handler_arm(
                            &mut arm_env,
                            handler,
                            expected,
                            &residual,
                            (body_open, body_direct),
                        ) {
                            ctl_arm_results.push(arm_res);
                        }
                    }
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
            } else if last
                && right != Ty::Never
                && let Some(exp) = expected
            {
                let tail_span = self.ast(env.ctx.file).stmt(item).span;
                self.require(env, tail_span, &right, exp);
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if tracked_lexical {
            let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
            cur_handled.extend(active_with_effs.iter().cloned());
            self.flush_effects_minus(
                env,
                &cur_handled,
                &active_with_vars,
                &mut pre_effects,
                &mut pre_effect_vars,
            );
            env.flow.effects.effects_seen = pre_effects;
            env.flow.effects.effect_vars_seen = pre_effect_vars;
        }
        result
    }

    fn subtract_handled_effects(
        &self,
        body_effects: HashSet<String>,
        handled: &HashSet<String>,
    ) -> Vec<String> {
        let mut residual: Vec<String> = body_effects
            .into_iter()
            .filter(|e| !handled.contains(e))
            .collect();
        residual.sort();
        residual.dedup();
        residual
    }

    pub(super) fn handled_effect_labels(
        &mut self,
        env: &mut Env,
        handlers: &[syntax::Handler],
    ) -> HashSet<String> {
        let mut handled_ops: HashSet<(lang_hir::DefinitionId, String)> = HashSet::new();
        let mut candidates: Vec<(lang_hir::DefinitionId, String)> = Vec::new();
        let mut handled = HashSet::new();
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
            } else if let Some(eff_def) = self.resolve(handler.operation.span)
                && matches!(
                    self.hir.definition(eff_def).kind,
                    lang_hir::DefinitionKind::Effect(_) | lang_hir::DefinitionKind::EffectAlias
                )
            {
                if let Some(labels) = self
                    .effects
                    .effect_handler_labels
                    .get(&handler.operation.span)
                {
                    handled.extend(labels.iter().cloned());
                } else if matches!(
                    self.hir.definition(eff_def).kind,
                    lang_hir::DefinitionKind::Effect(_)
                ) {
                    let eff_label = self
                        .effects
                        .operation_effects
                        .get(&handler.operation.span)
                        .cloned()
                        .unwrap_or_else(|| self.hir.effect_label(eff_def));
                    handled.insert(eff_label);
                }
                if let Some(ops) = self
                    .effects
                    .effect_handler_ops
                    .get(&handler.operation.span)
                    .cloned()
                {
                    for op in ops {
                        handled_ops.insert((op.operation, op.effect_label.clone()));
                        if let Some(owner) = self.hir.operation_effect(op.operation) {
                            candidates.push((owner, op.effect_label));
                        }
                    }
                }
            }
        }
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

    pub(super) fn check_block(
        &mut self,
        env: &mut Env,
        statements: &[syntax::StmtId],
        helpers: &[syntax::StmtId],
        ctx: &mut ExprCheckCtx<'_>,
    ) -> Ty {
        let with_fn_ctx = self.with_fn_body_check.take();
        let ExprCheckCtx {
            expected,
            span,
            check_tail,
            ref mut tail_checked_inside,
        } = *ctx;
        let saved_defers = env.frame.active_defers.len();
        let saved_generics = env.generics.clone();
        for &helper in helpers {
            if !matches!(
                &self.ast(env.ctx.file).stmt(helper).value.kind,
                StmtKind::Function(_)
            ) {
                self.statement(env, helper, false);
            }
        }
        let has_ctl_stmt = with_fn_ctx.is_none()
            && statements.iter().any(|&item| {
                matches!(
                    &self.ast(env.ctx.file).stmt(item).value.kind,
                    StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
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
        let mut active_with_effs: HashSet<String> = HashSet::new();
        let mut active_with_vars: HashSet<DefinitionId> = HashSet::new();
        let mut pre_effects: HashSet<String> = HashSet::new();
        let mut pre_effect_vars: HashSet<DefinitionId> = HashSet::new();
        let mut tracked_lexical = false;
        for (idx, &item) in statements.iter().enumerate() {
            let last = idx + 1 == statements.len();
            let stmt_span = self.ast(env.ctx.file).stmt(item).span;
            if let StmtKind::WithCall { call, binding } =
                self.ast(env.ctx.file).stmt(item).value.kind
            {
                let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
                cur_handled.extend(active_with_effs.iter().cloned());
                self.flush_effects_minus(
                    env,
                    &cur_handled,
                    &active_with_vars,
                    &mut pre_effects,
                    &mut pre_effect_vars,
                );
                tracked_lexical = true;
                let (new_effs, new_vars, ret_ty) =
                    self.check_with_call_stmt(env, stmt_span, call, binding);
                self.flush_effects_minus(
                    env,
                    &cur_handled,
                    &active_with_vars,
                    &mut pre_effects,
                    &mut pre_effect_vars,
                );
                if with_fn_ctx.is_some() {
                    env.fn_ctx_mut()
                        .remaining_with_effects
                        .retain(|e| !new_effs.contains(e));
                    env.fn_ctx_mut()
                        .remaining_with_effect_vars
                        .retain(|v| !new_vars.contains(v));
                }
                active_with_effs.extend(new_effs);
                active_with_vars.extend(new_vars);
                if ret_ty == Ty::Never {
                    result = Ty::Never;
                    env.flow.refinements.dbm.unsat = true;
                } else if result != Ty::Never && last {
                    result = Ty::Unit;
                }
                continue;
            }
            if let StmtKind::With(handlers) = &self.ast(env.ctx.file).stmt(item).value.kind {
                let handlers = handlers.clone();
                if with_fn_ctx.is_some() {
                    let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
                    cur_handled.extend(active_with_effs.iter().cloned());
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    tracked_lexical = true;
                    for handler in &handlers {
                        if handler.is_ctl {
                            if !env.flags.shadow
                                && !self
                                    .is_strictly_tail_resumptive_ctl_arm_ast(env.ctx.file, handler)
                            {
                                self.error(
                                    Code::E0616,
                                    handler.operation.span,
                                    "'with fn' only allows strictly tail-resumptive '@ctl' handlers; use a regular trailing-closure 'fn' for aborting or coroutine handlers",
                                );
                            }
                            let _ = self.check_handler_arm(
                                env,
                                handler,
                                Some(&Ty::Unit),
                                &[],
                                (false, false),
                            );
                        } else {
                            let _ = self.check_handler_arm(env, handler, None, &[], (false, false));
                        }
                    }
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    direct_handlers.extend(handlers);
                    let now_handled = self.handled_effect_labels(env, &direct_handlers);
                    env.fn_ctx_mut()
                        .remaining_with_effects
                        .retain(|e| !now_handled.contains(e));
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                let has_ctl = handlers.iter().any(|h| h.is_ctl);
                if !has_ctl {
                    let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
                    cur_handled.extend(active_with_effs.iter().cloned());
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    tracked_lexical = true;
                    let _ = self.statement(env, item, last);
                    self.flush_effects_minus(
                        env,
                        &cur_handled,
                        &active_with_vars,
                        &mut pre_effects,
                        &mut pre_effect_vars,
                    );
                    direct_handlers.extend(handlers);
                    if result != Ty::Never && last {
                        result = Ty::Unit;
                    }
                    continue;
                }
                for handler in &handlers {
                    if !handler.is_ctl {
                        self.check_handler_arm(env, handler, None, &[], (false, false));
                    }
                }
                let pre_refinements = env.flow.refinements.clone();
                let saved_effects = std::mem::take(&mut env.flow.effects.effects_seen);
                let saved_effect_vars = std::mem::take(&mut env.flow.effects.effect_vars_seen);
                let saved_open = std::mem::take(&mut env.flow.effects.open_effects_seen);
                let saved_direct = std::mem::take(&mut env.flow.effects.direct_open_effects_seen);
                let saved_recur = env.frame.recur_frame.take();
                let rest = statements.get(idx + 1..).unwrap_or_default();
                let body_res = self.check_ctl_block_tail(
                    env,
                    rest,
                    ctl_answer.as_ref().or(expected),
                    check_tail,
                    tail_checked_inside,
                    &mut ctl_arm_results,
                );
                env.frame.recur_frame = saved_recur;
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
                let handled = self.handled_effect_labels(env, &handlers);
                let residual = self.subtract_handled_effects(body_effects, &handled);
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
                for handler in &handlers {
                    if handler.is_ctl {
                        arm_env.flow.refinements = pre_refinements.clone();
                        if let Some(arm_res) = self.check_handler_arm(
                            &mut arm_env,
                            handler,
                            ctl_answer.as_ref(),
                            &residual,
                            (body_open, body_direct),
                        ) {
                            ctl_arm_results.push(arm_res);
                        }
                    }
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
                let base_expected = ctl_answer.as_ref().or(expected);
                let block_gadt_narrowed = env.generics.values != saved_generics.values;
                let tail_expected_owned = if block_gadt_narrowed {
                    base_expected.map(|e| crate::subst::substitute(e, &env.generics.values))
                } else {
                    None
                };
                let mut found =
                    self.expr(env, expr, tail_expected_owned.as_ref().or(base_expected));
                if block_gadt_narrowed && let Some(exp) = base_expected {
                    let mut outer_env = env.clone();
                    outer_env.generics = saved_generics.clone();
                    found = self.reabstract_refined_ty(&outer_env, env, &found, exp);
                }
                found
            } else {
                self.statement(env, item, last)
            };
            if result != Ty::Never {
                result = right;
            } else if last
                && right != Ty::Never
                && let Some(exp) = ctl_answer.as_ref().or(expected)
            {
                let tail_span = self.ast(env.ctx.file).stmt(item).span;
                self.require(env, tail_span, &right, exp);
            }
            if result == Ty::Never {
                env.flow.refinements.dbm.unsat = true;
            }
        }
        if tracked_lexical {
            let mut cur_handled = self.handled_effect_labels(env, &direct_handlers);
            cur_handled.extend(active_with_effs.iter().cloned());
            self.flush_effects_minus(
                env,
                &cur_handled,
                &active_with_vars,
                &mut pre_effects,
                &mut pre_effect_vars,
            );
            env.flow.effects.effects_seen = pre_effects;
            env.flow.effects.effect_vars_seen = pre_effect_vars;
        }
        if let Some((_, with_fn_span, decl_effs, decl_vars)) = with_fn_ctx {
            let mut installed_concrete = self.handled_effect_labels(env, &direct_handlers);
            installed_concrete.extend(active_with_effs);
            let installed_vars = active_with_vars;
            env.fn_ctx_mut().remaining_with_effects.clear();
            env.fn_ctx_mut().remaining_with_effect_vars.clear();
            if !env.flags.shadow {
                for eff in &decl_effs {
                    if !installed_concrete.contains(eff) {
                        self.error(
                            Code::E0626,
                            with_fn_span,
                            format!(
                                "with fn declares '@with({eff})' but does not install a handler for it"
                            ),
                        );
                    }
                }
                for &var in &decl_vars {
                    if !installed_vars.contains(&var) {
                        let vname = &self.hir.definition(var).name.value;
                        self.error(
                            Code::E0626,
                            with_fn_span,
                            format!(
                                "with fn declares '@with({vname})' but does not install a handler for it"
                            ),
                        );
                    }
                }
                for eff in &installed_concrete {
                    if !decl_effs.contains(eff) {
                        self.error(
                            Code::E0612,
                            with_fn_span,
                            format!(
                                "with fn installs handler for '@{eff}' which is not declared in '@with(...)'"
                            ),
                        );
                    }
                }
                for &var in &installed_vars {
                    if !decl_vars.contains(&var) {
                        let vname = &self.hir.definition(var).name.value;
                        self.error(
                            Code::E0612,
                            with_fn_span,
                            format!(
                                "with fn installs handler for '@{vname}' which is not declared in '@with(...)'"
                            ),
                        );
                    }
                }
                let mut reported_partial = HashSet::new();
                for handler in &direct_handlers {
                    if let Some(op_id) = self.resolve(handler.operation.span)
                        && let Some(eff_def) = self.hir.operation_effect(op_id)
                    {
                        let lbl = self
                            .effects
                            .operation_effects
                            .get(&handler.operation.span)
                            .cloned()
                            .unwrap_or_else(|| self.hir.effect_label(eff_def));
                        if !installed_concrete.contains(&lbl)
                            && reported_partial.insert(lbl.clone())
                        {
                            self.error(
                                Code::E0612,
                                handler.operation.span,
                                format!(
                                    "with fn installs partial handler for '@{lbl}'; handle all operations of '@{lbl}' and declare '@with({lbl})'"
                                ),
                            );
                        }
                    }
                }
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
        env.generics = saved_generics;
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
}
