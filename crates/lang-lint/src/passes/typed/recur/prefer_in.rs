use std::collections::HashSet;

use lang_hir::{DefinitionId, Intrinsic};
use lang_syntax::syntax::{
    Ast, ConditionItem, Expr, ExprId, GuardArm, InTarget, Mode, Pattern, StmtId, StmtKind,
    StringPart,
};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::super::util::{is_zero_int, unwrap_refined_ty};
use super::{RecurLoopCtx, is_path_to_def, is_var_plus_one};

pub(super) fn check_prefer_recur_in(
    ctx: &mut LintContext<'_>,
    loop_ctx: &RecurLoopCtx<'_>,
    allow_diverge: bool,
) {
    let RecurLoopCtx {
        env: TypedEnv {
            typed, ast, src, ..
        },
        loop_span,
        inits,
        spec,
        body,
        exit,
        jumps,
        ..
    } = *loop_ctx;

    if allow_diverge
        || exit.is_some()
        || inits.len() != 1
        || !spec.invariants.is_empty()
        || !spec.helpers.is_empty()
        || jumps.len() != 1
    {
        return;
    }

    if typed.types.get(&loop_span).map(unwrap_refined_ty) != Some(&Ty::Unit) {
        return;
    }

    let Some(init) = inits.first() else {
        return;
    };
    if init.is_iter {
        return;
    }
    let Expr::Range {
        start: Some(lo_expr),
        end: Some(hi_expr),
        inclusive,
    } = &ast.expr(init.value).value
    else {
        return;
    };

    let pat_id = match &ast.pattern(init.pattern).value {
        Pattern::Typed { pattern, .. } => *pattern,
        _ => init.pattern,
    };
    let Pattern::Binding(storage, cursor_name) = &ast.pattern(pat_id).value else {
        return;
    };
    if storage.mode != Mode::Plain {
        return;
    }
    let Some(cursor_def) = typed
        .hir
        .resolve(cursor_name.span)
        .and_then(|r| r.definition())
    else {
        return;
    };

    // Require the single `recur(...)` jump to be the unconditional final statement of the loop body.
    let Expr::Block {
        statements,
        helpers,
    } = &ast.expr(body).value
    else {
        return;
    };
    if !helpers.is_empty() || statements.is_empty() {
        return;
    }
    let Some((&jump_span, jump_args)) = jumps.first().map(|(s, a)| (s, *a)) else {
        return;
    };
    let Some(&last_stmt) = statements.last() else {
        return;
    };
    let StmtKind::Expr(last_expr) = ast.stmt(last_stmt).value.kind else {
        return;
    };
    if ast.expr(last_expr).span != jump_span || jump_args.len() != 1 {
        return;
    }
    let Some(jarg) = jump_args.first() else {
        return;
    };
    if jarg.mode != Mode::Plain
        || (jarg.name.is_some()
            && jarg
                .name
                .as_ref()
                .is_none_or(|n| n.value != cursor_name.value))
        || !is_var_plus_one(typed, ast, jarg.value, cursor_def)
    {
        return;
    }

    let body_stmts = statements
        .get(..statements.len().saturating_sub(1))
        .unwrap_or(&[]);

    // Check whether the loop is iterating `0..len([ref] src)` over a plain array or bytes.
    let container = if !*inclusive && is_zero_int(ast, *lo_expr) {
        extract_len_container(typed, ast, *hi_expr)
    } else {
        None
    };

    let mut usage = UsageScan {
        cursor_def,
        src_def: container.as_ref().map(|c| c.def),
        cursor_uses: 0,
        cursor_non_plain_index: false,
        src_maybe_mutated: false,
    };
    for &stmt_id in body_stmts {
        usage.visit_stmt(typed, ast, stmt_id);
    }

    let range_span = ast.expr(init.value).span;
    let range_txt = src
        .get(range_span.start..range_span.end)
        .unwrap_or("lo..hi");

    if let Some(c) = container
        && usage.cursor_uses > 0
        && !usage.cursor_non_plain_index
        && !usage.src_maybe_mutated
    {
        let src_txt = src.get(c.span.start..c.span.end).unwrap_or("xs");
        let src_arg = match c.mode.as_str() {
            Some(m) => format!("{m} {src_txt}"),
            None => src_txt.to_owned(),
        };
        ctx.report(
            &registry::PREFER_RECUR_IN,
            loop_span,
            format!(
                "range `recur` indexing `{src_txt}` with `+1` step can use `recur in({src_arg}) as elem`"
            ),
        )
        .with_help(format!("rewrite to `recur in({src_arg}) as elem {{ ... }}`"));
        return;
    }

    let pat_txt = if usage.cursor_uses == 0 {
        "_"
    } else {
        cursor_name.value.as_str()
    };
    ctx.report(
        &registry::PREFER_RECUR_IN,
        loop_span,
        format!("simple range `recur` with `+1` step can use `recur in({range_txt}) as {pat_txt}`"),
    )
    .with_help(format!(
        "rewrite to `recur in({range_txt}) as {pat_txt} {{ ... }}`"
    ));
}

struct ContainerTarget {
    def: DefinitionId,
    span: lang_source::span::Span,
    mode: Mode,
}

fn extract_len_container(
    typed: &TypedProgram,
    ast: &Ast,
    hi_expr: ExprId,
) -> Option<ContainerTarget> {
    let Expr::Call { callee, args } = &ast.expr(hi_expr).value else {
        return None;
    };
    if args.len() != 1 {
        return None;
    }
    let arg0 = args.first()?;
    if arg0.name.is_some() || !matches!(arg0.mode, Mode::Plain | Mode::Ref) {
        return None;
    }
    let Expr::Path(callee_p) = &ast.expr(*callee).value else {
        return None;
    };
    let is_len = typed
        .hir
        .resolve(callee_p.span)
        .and_then(|r| r.definition())
        .is_some_and(|d| typed.hir.intrinsic(d) == Some(Intrinsic::Len));
    if !is_len {
        return None;
    }
    let Expr::Path(src_p) = &ast.expr(arg0.value).value else {
        return None;
    };
    let src_def = typed.hir.resolve(src_p.span).and_then(|r| r.definition())?;
    let src_span = ast.expr(arg0.value).span;
    let src_ty = typed.types.get(&src_span).map(unwrap_refined_ty)?;
    let valid_container = match src_ty {
        Ty::Bytes => true,
        Ty::Array(elem) => {
            elem.mode.mode == Mode::Plain
                && !elem.mode.variable
                && !may_contain_linear(typed, &elem.ty, &mut HashSet::new())
        }
        _ => false,
    };
    valid_container.then_some(ContainerTarget {
        def: src_def,
        span: src_span,
        mode: arg0.mode,
    })
}

fn may_contain_linear(typed: &TypedProgram, ty: &Ty, seen: &mut HashSet<DefinitionId>) -> bool {
    let ty = unwrap_refined_ty(ty);
    if typed.is_linear_root(ty) {
        return true;
    }
    match ty {
        Ty::Array(item) => may_contain_linear(typed, &item.ty, seen),
        Ty::Map(k, v) => {
            may_contain_linear(typed, k, seen) || may_contain_linear(typed, &v.ty, seen)
        }
        Ty::Set(e) => may_contain_linear(typed, e, seen),
        Ty::Tuple(items) => items
            .iter()
            .any(|item| may_contain_linear(typed, &item.ty, seen)),
        Ty::Record(fields, _) => fields
            .values()
            .any(|f| may_contain_linear(typed, &f.ty, seen)),
        Ty::Adt(adt) => {
            if !seen.insert(adt.definition) {
                return false;
            }
            adt.arguments.iter().any(|arg| match arg {
                lang_ty::GenericValue::Type(inner) => may_contain_linear(typed, inner, seen),
                _ => false,
            })
        }
        _ => false,
    }
}

struct UsageScan {
    cursor_def: DefinitionId,
    src_def: Option<DefinitionId>,
    cursor_uses: usize,
    cursor_non_plain_index: bool,
    src_maybe_mutated: bool,
}

impl UsageScan {
    fn is_src(&self, typed: &TypedProgram, ast: &Ast, id: ExprId) -> bool {
        self.src_def
            .is_some_and(|sd| is_path_to_def(typed, ast, id, sd))
    }

    fn references_src_root(&self, typed: &TypedProgram, ast: &Ast, id: ExprId) -> bool {
        if self.is_src(typed, ast, id) {
            return true;
        }
        match &ast.expr(id).value {
            Expr::Member { base, .. }
            | Expr::Raw { base, .. }
            | Expr::Index { base, .. }
            | Expr::Unary { value: base, .. } => self.references_src_root(typed, ast, *base),
            _ => false,
        }
    }

    fn visit_stmt(&mut self, typed: &TypedProgram, ast: &Ast, stmt_id: StmtId) {
        match &ast.stmt(stmt_id).value.kind {
            StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                self.visit_expr(typed, ast, *e, false);
            }
            StmtKind::Binding(b) => {
                let non_plain_pat = pattern_binds_non_plain(ast, b.pattern);
                if let Some(v) = b.value {
                    self.visit_expr(typed, ast, v, non_plain_pat);
                }
                if let Some(fb) = b.fallback {
                    self.visit_expr(typed, ast, fb, false);
                }
            }
            StmtKind::With(handlers) => {
                for h in handlers {
                    self.visit_expr(typed, ast, h.value, false);
                }
            }
            StmtKind::WithCall { call, .. } => self.visit_expr(typed, ast, *call, false),
            StmtKind::Function(f) => {
                if let Some(b) = f.body {
                    self.visit_expr(typed, ast, b, false);
                }
                for &h in &f.helpers {
                    self.visit_stmt(typed, ast, h);
                }
            }
            _ => {}
        }
    }

    fn visit_expr(
        &mut self,
        typed: &TypedProgram,
        ast: &Ast,
        expr_id: ExprId,
        non_plain_ctx: bool,
    ) {
        match &ast.expr(expr_id).value {
            Expr::Path(p) => {
                let def = typed.hir.resolve(p.span).and_then(|r| r.definition());
                if def == Some(self.cursor_def) {
                    self.cursor_uses += 1;
                    self.cursor_non_plain_index = true;
                }
            }
            Expr::Index { base, index, safe } => {
                if !*safe
                    && !non_plain_ctx
                    && self.is_src(typed, ast, *base)
                    && is_path_to_def(typed, ast, *index, self.cursor_def)
                {
                    self.cursor_uses += 1;
                    return;
                }
                self.visit_expr(typed, ast, *base, non_plain_ctx);
                self.visit_expr(typed, ast, *index, false);
            }
            Expr::Unary { op, value } => {
                let is_mode_op = matches!(op.value.as_str(), "ref" | "mut" | "^mut");
                if matches!(op.value.as_str(), "mut" | "^mut")
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, non_plain_ctx || is_mode_op);
            }
            Expr::Binary { op, left, right } => {
                if op.value == "=" {
                    if self.references_src_root(typed, ast, *left) {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, *left, true);
                    self.visit_expr(typed, ast, *right, false);
                } else {
                    self.visit_expr(typed, ast, *left, false);
                    self.visit_expr(typed, ast, *right, false);
                }
            }
            Expr::Call { callee, args } => {
                // Be conservative if a local `where` helper is called (it might capture `mut src`).
                if let Expr::Path(p) = &ast.expr(*callee).value
                    && let Some(def) = typed.hir.resolve(p.span).and_then(|r| r.definition())
                    && typed
                        .hir
                        .scope_parent(typed.hir.definition(def).scope)
                        .is_some()
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *callee, false);
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    let arg_non_plain = !matches!(arg.mode, Mode::Plain);
                    self.visit_expr(typed, ast, arg.value, arg_non_plain);
                }
            }
            Expr::Pipeline {
                value,
                mode,
                target,
                ..
            } => {
                if matches!(mode, Mode::Mut | Mode::Shared)
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, !matches!(mode, Mode::Plain));
                self.visit_expr(typed, ast, *target, false);
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                for &s in statements {
                    self.visit_stmt(typed, ast, s);
                }
                for &h in helpers {
                    self.visit_stmt(typed, ast, h);
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                for item in &condition.items {
                    match item {
                        ConditionItem::Expr(c) => self.visit_expr(typed, ast, *c, false),
                        ConditionItem::Let { pattern, value, .. } => {
                            self.visit_expr(
                                typed,
                                ast,
                                *value,
                                pattern_binds_non_plain(ast, *pattern),
                            );
                        }
                    }
                }
                self.visit_expr(typed, ast, *yes, false);
                if let Some(n) = no {
                    self.visit_expr(typed, ast, *n, false);
                }
            }
            Expr::Match {
                mode, value, arms, ..
            } => {
                if matches!(mode, Mode::Mut | Mode::Shared)
                    && self.references_src_root(typed, ast, *value)
                {
                    self.src_maybe_mutated = true;
                }
                self.visit_expr(typed, ast, *value, !matches!(mode, Mode::Plain));
                fn visit_arms(
                    v: &mut UsageScan,
                    typed: &TypedProgram,
                    ast: &Ast,
                    arms: &[lang_syntax::syntax::MatchArm],
                ) {
                    for arm in arms {
                        match arm {
                            lang_syntax::syntax::MatchArm::Case { guard, body, .. } => {
                                if let Some(g) = guard {
                                    for item in &g.items {
                                        match item {
                                            ConditionItem::Expr(c) => {
                                                v.visit_expr(typed, ast, *c, false);
                                            }
                                            ConditionItem::Let { pattern, value, .. } => {
                                                v.visit_expr(
                                                    typed,
                                                    ast,
                                                    *value,
                                                    pattern_binds_non_plain(ast, *pattern),
                                                );
                                            }
                                        }
                                    }
                                }
                                v.visit_expr(typed, ast, *body, false);
                            }
                            lang_syntax::syntax::MatchArm::MetaRecur { source, arms, .. } => {
                                v.visit_expr(typed, ast, *source, false);
                                visit_arms(v, typed, ast, arms);
                            }
                            lang_syntax::syntax::MatchArm::MetaIf {
                                condition, yes, no, ..
                            } => {
                                for item in &condition.items {
                                    match item {
                                        ConditionItem::Expr(c) => {
                                            v.visit_expr(typed, ast, *c, false);
                                        }
                                        ConditionItem::Let { pattern, value, .. } => {
                                            v.visit_expr(
                                                typed,
                                                ast,
                                                *value,
                                                pattern_binds_non_plain(ast, *pattern),
                                            );
                                        }
                                    }
                                }
                                visit_arms(v, typed, ast, yes);
                                visit_arms(v, typed, ast, no);
                            }
                        }
                    }
                }
                visit_arms(self, typed, ast, arms);
            }
            Expr::GuardMatch { arms, .. } => {
                for arm in arms {
                    match arm {
                        GuardArm::Cond { condition, body } => {
                            for item in &condition.items {
                                match item {
                                    ConditionItem::Expr(c) => {
                                        self.visit_expr(typed, ast, *c, false);
                                    }
                                    ConditionItem::Let { pattern, value, .. } => {
                                        self.visit_expr(
                                            typed,
                                            ast,
                                            *value,
                                            pattern_binds_non_plain(ast, *pattern),
                                        );
                                    }
                                }
                            }
                            self.visit_expr(typed, ast, *body, false);
                        }
                        GuardArm::Wildcard(body) => self.visit_expr(typed, ast, *body, false),
                    }
                }
            }
            Expr::RecurLoop {
                inits, body, exit, ..
            } => {
                for init in inits {
                    if matches!(init.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, init.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, init.value, !matches!(init.mode, Mode::Plain));
                }
                self.visit_expr(typed, ast, *body, false);
                if let Some(e) = exit {
                    self.visit_expr(typed, ast, *e, false);
                }
            }
            Expr::RecurJump { args } => {
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                }
            }
            Expr::Closure { body, .. } => self.visit_expr(typed, ast, *body, false),
            Expr::Derive { base, body, .. } => {
                self.visit_expr(typed, ast, *base, false);
                self.visit_expr(typed, ast, *body, false);
            }
            Expr::Member { base, .. } | Expr::Raw { base, .. } => {
                self.visit_expr(typed, ast, *base, non_plain_ctx);
            }
            Expr::Cast { value, .. } | Expr::Meta(value) => {
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.visit_expr(typed, ast, *s, false);
                }
                if let Some(e) = end {
                    self.visit_expr(typed, ast, *e, false);
                }
            }
            Expr::In { value, target, .. } => {
                self.visit_expr(typed, ast, *value, false);
                match target {
                    InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.visit_expr(typed, ast, *s, false);
                        }
                        if let Some(e) = end {
                            self.visit_expr(typed, ast, *e, false);
                        }
                    }
                    InTarget::Expr(e) => self.visit_expr(typed, ast, *e, false),
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    if matches!(arg.mode, Mode::Mut | Mode::Shared)
                        && self.references_src_root(typed, ast, arg.value)
                    {
                        self.src_maybe_mutated = true;
                    }
                    self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                }
            }
            Expr::DynamicMember { member, args, .. } => {
                self.visit_expr(typed, ast, *member, false);
                if let Some(args) = args {
                    for arg in args {
                        self.visit_expr(typed, ast, arg.value, !matches!(arg.mode, Mode::Plain));
                    }
                }
            }
            Expr::Record { fields, spread, .. } => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.visit_expr(typed, ast, v, false);
                    }
                }
                if let Some(sp) = spread {
                    self.visit_expr(typed, ast, *sp, false);
                }
            }
            Expr::MappedRecord {
                iterable,
                key,
                value,
                ..
            } => {
                self.visit_expr(typed, ast, *iterable, false);
                self.visit_expr(typed, ast, *key, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &item in items {
                    self.visit_expr(typed, ast, item, false);
                }
            }
            Expr::ArrayComp { source, body, .. } => {
                self.visit_expr(typed, ast, *source, false);
                self.visit_expr(typed, ast, *body, false);
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.visit_expr(typed, ast, k, false);
                    self.visit_expr(typed, ast, v, false);
                }
            }
            Expr::MapComp {
                source, key, value, ..
            } => {
                self.visit_expr(typed, ast, *source, false);
                self.visit_expr(typed, ast, *key, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.visit_expr(typed, ast, *iterable, false);
                self.visit_expr(typed, ast, *value, false);
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(e) = part {
                        self.visit_expr(typed, ast, *e, false);
                    }
                }
            }
            Expr::Transfer { value: Some(v), .. } => self.visit_expr(typed, ast, *v, false),
            _ => {}
        }
    }
}

fn pattern_binds_non_plain(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(storage, _) => storage.mode != Mode::Plain,
        Pattern::Typed { pattern, .. } => pattern_binds_non_plain(ast, *pattern),
        Pattern::Tuple(items) | Pattern::Or(items) => {
            items.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Slice { elements, .. } => {
            elements.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|f| f.pattern.is_some_and(|p| pattern_binds_non_plain(ast, p))),
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => pattern_binds_non_plain(ast, *p),
        Pattern::Constructor(_, Some(args)) | Pattern::Wrap(_, args) => {
            args.iter().any(|&p| pattern_binds_non_plain(ast, p))
        }
        Pattern::Subset { binding, .. } => pattern_binds_non_plain(ast, *binding),
        _ => false,
    }
}
