use std::collections::{BTreeMap, BTreeSet, HashMap};

use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, Span},
};

use lang_syntax::syntax::{Expr, ExprId, GuardArm, MatchArm, Pattern, StmtKind};

use super::{DefinitionId, DefinitionKind, Intrinsic, Program, Resolution};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StackfulCtlReason {
    NonTailResume,
    PostResumeDefer,
    InnerWithHandler,
}

impl StackfulCtlReason {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::NonTailResume => "non_tail_resume",
            Self::PostResumeDefer => "post_resume_defer",
            Self::InnerWithHandler => "inner_with_handler",
        }
    }
}

struct ResumeScan<'a> {
    defer_targets: &'a HashMap<Span, DefinitionId>,
    reasons: Vec<(Span, StackfulCtlReason)>,
}

impl Program {
    /// Extracts the continuation parameter `DefinitionId` of a `@ctl` handler closure
    /// (`\..., k -> ...`), returning `None` if the handler is not a closure or ignores `k` (`_`).
    pub fn ctl_handler_k_param(
        &self,
        file: FileId,
        expr_id: ExprId,
    ) -> Option<(DefinitionId, ExprId)> {
        let ast = &self.file(file).ast;
        let mut cur = expr_id;
        while let Expr::Unary { op, value } = &ast.expr(cur).value
            && matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new")
        {
            cur = *value;
        }
        let Expr::Closure { params, body, .. } = &ast.expr(cur).value else {
            return None;
        };
        let last_param = params.last()?;
        let k_span = if let Some(pat) = last_param.pattern {
            match &ast.pattern(pat).value {
                Pattern::Binding(_, name) if name.value != "_" => name.span,
                _ => return None,
            }
        } else if let Some(name) = &last_param.name
            && name.value != "_"
        {
            name.span
        } else {
            return None;
        };
        let Resolution::Definition(k_id) = self.resolve(k_span)? else {
            return None;
        };
        Some((k_id, *body))
    }

    /// Returns the continuation parameter `DefinitionId` iff `expr_id` in `file`
    /// is a strictly tail-resumptive `@ctl` handler closure (every control path ends
    /// in a direct `Ctl::resume(k, ...)` with no intervening `defer`/`with`/`let..else`
    /// or other references to `k`).
    pub fn tail_resumptive_ctl_k(&self, file: FileId, expr_id: ExprId) -> Option<DefinitionId> {
        let (k_id, body) = self.ctl_handler_k_param(file, expr_id)?;
        self.expr_is_strictly_tail_resumptive(file, body, k_id)
            .then_some(k_id)
    }

    /// Finds direct `Ctl::resume(k, ...)` / `k |> Ctl::resume(...)` calls inside a `@ctl`
    /// handler closure that prevent tail-resumptive lowering (non-tail position, preceding
    /// unguarded `defer`, or preceding inner `with`).
    ///
    /// Conditional cleanups of `k` are explicitly exempt because they are auto-disarmed
    /// before `Ctl::resume(k)` executes. Handlers that store `k` in a queue/scheduler without
    /// directly invoking `Ctl::resume(k)` return an empty vector.
    pub fn find_accidental_stackful_ctl_resumes(
        &self,
        file: FileId,
        expr_id: ExprId,
        defer_targets: &HashMap<Span, DefinitionId>,
    ) -> Vec<(Span, StackfulCtlReason)> {
        if self.tail_resumptive_ctl_k(file, expr_id).is_some() {
            return Vec::new();
        }
        let Some((k_id, body)) = self.ctl_handler_k_param(file, expr_id) else {
            return Vec::new();
        };
        let mut out = ResumeScan {
            defer_targets,
            reasons: Vec::new(),
        };
        self.scan_stackful_resumes(file, body, k_id, true, false, false, &mut out);
        out.reasons
    }

    fn is_direct_resume_of_k(&self, file: FileId, expr_id: ExprId, k_id: DefinitionId) -> bool {
        let ast = &self.file(file).ast;
        match &ast.expr(expr_id).value {
            Expr::Call { callee, args } => {
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(Resolution::Definition(def)) = self.resolve(p.span)
                    && self.intrinsic(def) == Some(Intrinsic::ResumeCtl)
                    && let Some(first_arg) = args.first()
                    && let Expr::Path(ap) = &ast.expr(first_arg.value).value
                    && self.resolve(ap.span) == Some(Resolution::Definition(k_id))
                {
                    return true;
                }
                false
            }
            Expr::Pipeline { value, target, .. } => {
                let lhs_is_k = matches!(
                    &ast.expr(*value).value,
                    Expr::Path(ap) if self.resolve(ap.span) == Some(Resolution::Definition(k_id))
                );
                if !lhs_is_k {
                    return false;
                }
                match &ast.expr(*target).value {
                    Expr::Path(p) => self
                        .resolve(p.span)
                        .and_then(Resolution::definition)
                        .is_some_and(|def| self.intrinsic(def) == Some(Intrinsic::ResumeCtl)),
                    Expr::Call { callee, .. } => matches!(
                        &ast.expr(*callee).value,
                        Expr::Path(p)
                            if self
                                .resolve(p.span)
                                .and_then(Resolution::definition)
                                .is_some_and(|def| self.intrinsic(def) == Some(Intrinsic::ResumeCtl))
                    ),
                    _ => false,
                }
            }
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn scan_stackful_resumes(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
        in_tail: bool,
        has_unguarded_defer: bool,
        has_inner_with: bool,
        out: &mut ResumeScan<'_>,
    ) {
        let ast = &self.file(file).ast;
        let node = ast.expr(expr_id);
        if self.is_direct_resume_of_k(file, expr_id, k_id) {
            if !in_tail {
                out.reasons
                    .push((node.span, StackfulCtlReason::NonTailResume));
            } else if has_unguarded_defer {
                out.reasons
                    .push((node.span, StackfulCtlReason::PostResumeDefer));
            } else if has_inner_with {
                out.reasons
                    .push((node.span, StackfulCtlReason::InnerWithHandler));
            }
            return;
        }
        match &node.value {
            Expr::Unary { op, value }
                if matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new") =>
            {
                self.scan_stackful_resumes(
                    file,
                    *value,
                    k_id,
                    in_tail,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Cast { value, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *value,
                    k_id,
                    in_tail,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                let mut blk_defer = has_unguarded_defer;
                let mut blk_with = has_inner_with;
                if let Some((&last, init)) = statements.split_last() {
                    for &stmt_id in init {
                        match &ast.stmt(stmt_id).value.kind {
                            StmtKind::Defer { body, .. } => {
                                let guards_k =
                                    out.defer_targets.get(&ast.stmt(stmt_id).span) == Some(&k_id);
                                self.scan_stackful_resumes(
                                    file, *body, k_id, false, blk_defer, blk_with, out,
                                );
                                if !guards_k {
                                    blk_defer = true;
                                }
                            }
                            StmtKind::With(handlers) => {
                                for h in handlers {
                                    self.scan_stackful_resumes(
                                        file, h.value, k_id, false, blk_defer, blk_with, out,
                                    );
                                }
                                blk_with = true;
                            }
                            StmtKind::WithCall { call, .. } => {
                                self.scan_stackful_resumes(
                                    file, *call, k_id, false, blk_defer, blk_with, out,
                                );
                                blk_with = true;
                            }
                            StmtKind::Binding(b) => {
                                if let Some(v) = b.value {
                                    self.scan_stackful_resumes(
                                        file, v, k_id, false, blk_defer, blk_with, out,
                                    );
                                }
                                if let Some(fb) = b.fallback {
                                    self.scan_stackful_resumes(
                                        file, fb, k_id, false, blk_defer, blk_with, out,
                                    );
                                }
                            }
                            StmtKind::Expr(e) => {
                                self.scan_stackful_resumes(
                                    file, *e, k_id, false, blk_defer, blk_with, out,
                                );
                            }
                            StmtKind::Function(fun) => {
                                if let Some(b) = fun.body {
                                    self.scan_stackful_resumes(
                                        file, b, k_id, false, blk_defer, blk_with, out,
                                    );
                                }
                            }
                            _ => {}
                        }
                    }
                    match &ast.stmt(last).value.kind {
                        StmtKind::Expr(tail) => {
                            self.scan_stackful_resumes(
                                file, *tail, k_id, in_tail, blk_defer, blk_with, out,
                            );
                        }
                        StmtKind::Binding(b) => {
                            if let Some(v) = b.value {
                                self.scan_stackful_resumes(
                                    file, v, k_id, false, blk_defer, blk_with, out,
                                );
                            }
                            if let Some(fb) = b.fallback {
                                self.scan_stackful_resumes(
                                    file, fb, k_id, false, blk_defer, blk_with, out,
                                );
                            }
                        }
                        StmtKind::Defer { body, .. } => {
                            self.scan_stackful_resumes(
                                file, *body, k_id, false, blk_defer, blk_with, out,
                            );
                        }
                        StmtKind::With(handlers) => {
                            for h in handlers {
                                self.scan_stackful_resumes(
                                    file, h.value, k_id, false, blk_defer, blk_with, out,
                                );
                            }
                        }
                        StmtKind::WithCall { call, .. } => {
                            self.scan_stackful_resumes(
                                file, *call, k_id, false, blk_defer, blk_with, out,
                            );
                        }
                        _ => {}
                    }
                }
                for &h in helpers {
                    if let StmtKind::Function(fun) = &ast.stmt(h).value.kind
                        && let Some(b) = fun.body
                    {
                        self.scan_stackful_resumes(file, b, k_id, false, blk_defer, blk_with, out);
                    }
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    let e = match item {
                        lang_syntax::syntax::ConditionItem::Expr(e)
                        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => *e,
                    };
                    self.scan_stackful_resumes(
                        file,
                        e,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
                self.scan_stackful_resumes(
                    file,
                    *yes,
                    k_id,
                    in_tail && no.is_some(),
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                if let Some(n) = no {
                    self.scan_stackful_resumes(
                        file,
                        *n,
                        k_id,
                        in_tail,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Match { value, arms, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *value,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                for arm in arms {
                    arm.for_each_case(&mut |_, guard, body| {
                        if let Some(g) = guard {
                            for item in &g.items {
                                let e = match item {
                                    lang_syntax::syntax::ConditionItem::Expr(e)
                                    | lang_syntax::syntax::ConditionItem::Let {
                                        value: e, ..
                                    } => *e,
                                };
                                self.scan_stackful_resumes(
                                    file,
                                    e,
                                    k_id,
                                    false,
                                    has_unguarded_defer,
                                    has_inner_with,
                                    out,
                                );
                            }
                        }
                        self.scan_stackful_resumes(
                            file,
                            body,
                            k_id,
                            in_tail,
                            has_unguarded_defer,
                            has_inner_with,
                            out,
                        );
                    });
                }
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Wildcard(b) => self.scan_stackful_resumes(
                            file,
                            *b,
                            k_id,
                            in_tail,
                            has_unguarded_defer,
                            has_inner_with,
                            out,
                        ),
                        GuardArm::Cond { condition, body } => {
                            for item in &condition.items {
                                let e = match item {
                                    lang_syntax::syntax::ConditionItem::Expr(e)
                                    | lang_syntax::syntax::ConditionItem::Let {
                                        value: e, ..
                                    } => *e,
                                };
                                self.scan_stackful_resumes(
                                    file,
                                    e,
                                    k_id,
                                    false,
                                    has_unguarded_defer,
                                    has_inner_with,
                                    out,
                                );
                            }
                            self.scan_stackful_resumes(
                                file,
                                *body,
                                k_id,
                                in_tail,
                                has_unguarded_defer,
                                has_inner_with,
                                out,
                            );
                        }
                    }
                }
            }
            Expr::Call { callee, args } => {
                self.scan_stackful_resumes(
                    file,
                    *callee,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                for a in args {
                    self.scan_stackful_resumes(
                        file,
                        a.value,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Pipeline { value, target, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *value,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                self.scan_stackful_resumes(
                    file,
                    *target,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Binary { left, right, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *left,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                self.scan_stackful_resumes(
                    file,
                    *right,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Unary { value, .. }
            | Expr::Meta(value)
            | Expr::Member { base: value, .. }
            | Expr::Raw { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => {
                self.scan_stackful_resumes(
                    file,
                    *value,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Index { base, index, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *base,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                self.scan_stackful_resumes(
                    file,
                    *index,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &it in items {
                    self.scan_stackful_resumes(
                        file,
                        it,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.explicit_value() {
                        self.scan_stackful_resumes(
                            file,
                            v,
                            k_id,
                            false,
                            has_unguarded_defer,
                            has_inner_with,
                            out,
                        );
                    }
                }
                if let Some(s) = spread {
                    self.scan_stackful_resumes(
                        file,
                        *s,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.scan_stackful_resumes(
                        file,
                        k,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                    self.scan_stackful_resumes(
                        file,
                        v,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Wrap { args, .. } | Expr::TailJump { args, .. } => {
                for a in args {
                    self.scan_stackful_resumes(
                        file,
                        a.value,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                self.scan_stackful_resumes(
                    file,
                    *source,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                if let Some(st) = state {
                    self.scan_stackful_resumes(
                        file,
                        st.value,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
                self.scan_stackful_resumes(
                    file,
                    *body,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                if let Some(e) = exit {
                    self.scan_stackful_resumes(
                        file,
                        *e,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    self.scan_stackful_resumes(
                        file,
                        init.value,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
                self.scan_stackful_resumes(
                    file,
                    *body,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                if let Some(e) = exit {
                    self.scan_stackful_resumes(
                        file,
                        *e,
                        k_id,
                        false,
                        has_unguarded_defer,
                        has_inner_with,
                        out,
                    );
                }
            }
            Expr::Derive { base, body, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *base,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
                self.scan_stackful_resumes(
                    file,
                    *body,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            Expr::Closure { body, .. } => {
                self.scan_stackful_resumes(
                    file,
                    *body,
                    k_id,
                    false,
                    has_unguarded_defer,
                    has_inner_with,
                    out,
                );
            }
            _ => {}
        }
    }

    fn span_free_of_def(&self, span: Span, target: DefinitionId) -> bool {
        self.references_within(span).all(|(_, def)| def != target)
    }

    fn expr_is_strictly_tail_resumptive(
        &self,
        file: FileId,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = &self.file(file).ast;
        match &ast.expr(expr_id).value {
            Expr::Unary { op, value }
                if matches!(op.value.as_str(), "ref" | "mut" | "^mut" | "new") =>
            {
                self.expr_is_strictly_tail_resumptive(file, *value, k_id)
            }
            Expr::Cast { value, .. } => self.expr_is_strictly_tail_resumptive(file, *value, k_id),
            Expr::Call { callee, args } => {
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(Resolution::Definition(def)) = self.resolve(p.span)
                    && self.intrinsic(def) == Some(Intrinsic::ResumeCtl)
                    && let Some(first_arg) = args.first()
                    && let Expr::Path(ap) = &ast.expr(first_arg.value).value
                    && self.resolve(ap.span) == Some(Resolution::Definition(k_id))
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
                    ) || matches!(&stmt.value.kind, StmtKind::Binding(b) if b.fallback.is_some())
                    {
                        return false;
                    }
                    if !self.span_free_of_def(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive(file, tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                self.span_free_of_def(condition.span, k_id)
                    && self.expr_is_strictly_tail_resumptive(file, *yes, k_id)
                    && self.expr_is_strictly_tail_resumptive(file, *no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                self.span_free_of_def(ast.expr(*value).span, k_id)
                    && self.match_arms_strictly_tail_resumptive(file, arms, k_id)
            }
            Expr::GuardMatch { arms, .. } => {
                !arms.is_empty()
                    && arms.iter().all(|arm| match arm {
                        GuardArm::Wildcard(body) => {
                            self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                        }
                        GuardArm::Cond { condition, body } => {
                            self.span_free_of_def(condition.span, k_id)
                                && self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                        }
                    })
            }
            _ => false,
        }
    }

    fn match_arms_strictly_tail_resumptive(
        &self,
        file: FileId,
        arms: &[MatchArm],
        k_id: DefinitionId,
    ) -> bool {
        !arms.is_empty()
            && arms.iter().all(|arm| match arm {
                MatchArm::Case { guard, body, .. } => {
                    guard
                        .as_ref()
                        .is_none_or(|g| self.span_free_of_def(g.span, k_id))
                        && self.expr_is_strictly_tail_resumptive(file, *body, k_id)
                }
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                    items: arms,
                    ..
                }) => self.match_arms_strictly_tail_resumptive(file, arms, k_id),
                MatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                    condition,
                    yes,
                    no,
                    ..
                }) => {
                    self.span_free_of_def(condition.span, k_id)
                        && (yes.is_empty()
                            || self.match_arms_strictly_tail_resumptive(file, yes, k_id))
                        && (no.is_empty()
                            || self.match_arms_strictly_tail_resumptive(file, no, k_id))
                }
            })
    }

    pub(super) fn check_effect_alias_cycles(&self, errors: &mut Vec<Diagnostic>) {
        let mut alias_edges: BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>> = BTreeMap::new();
        for (id, def) in self.definitions() {
            if def.kind != DefinitionKind::EffectAlias {
                continue;
            }
            let file = self.file(def.name.span.file);
            if let Some(stmt) = def.stmt
                && let StmtKind::EffectAlias { items, .. } = &file.ast.stmt(stmt).value.kind
            {
                let mut targets = Vec::new();
                for item in items {
                    if let Some(Resolution::Definition(target)) = self.resolve(item.span)
                        && self.definition(target).kind == DefinitionKind::EffectAlias
                    {
                        targets.push((target, item.span));
                    }
                }
                alias_edges.insert(id, targets);
            }
        }
        fn visit(
            id: DefinitionId,
            edges: &BTreeMap<DefinitionId, Vec<(DefinitionId, Span)>>,
            active: &mut BTreeSet<DefinitionId>,
            done: &mut BTreeSet<DefinitionId>,
            errors: &mut Vec<Diagnostic>,
        ) {
            if done.contains(&id) {
                return;
            }
            active.insert(id);
            for &(next, span) in edges.get(&id).into_iter().flatten() {
                if active.contains(&next) {
                    errors.push(Diagnostic::error(Code::E0313, span, "cyclic effect alias"));
                    continue;
                }
                visit(next, edges, active, done, errors);
            }
            active.remove(&id);
            done.insert(id);
        }
        let mut active = BTreeSet::new();
        let mut done = BTreeSet::new();
        for &id in alias_edges.keys() {
            visit(id, &alias_edges, &mut active, &mut done, errors);
        }
    }
}
