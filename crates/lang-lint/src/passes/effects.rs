//! Algebraic-effects lint pass (4 default Warn + 4 opt-in Allow rules).

use std::collections::HashMap;

use lang_hir::{DefinitionId, Resolution};
use lang_sema::ty::TypedProgram;
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, Function, GuardArm, Mode, Pattern, StmtId, StmtKind, Type, Visibility,
};

use crate::{LintContext, registry};

pub fn run(ctx: &mut LintContext<'_>) {
    let Some(typed) = ctx.typed else {
        return;
    };
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = ctx.source_text(file_id).to_owned();

        let mut ctl_handlers: HashMap<DefinitionId, Vec<ExprId>> = HashMap::new();
        if ctx.may_fire(&registry::UNNECESSARY_CTL_OP) {
            for &item in &ast.items {
                collect_ctl_handlers_stmt(typed, &ast, item, &mut ctl_handlers);
            }
        }

        for &stmt_id in &ast.items {
            walk_stmt(
                ctx,
                typed,
                file_id,
                &ast,
                &src,
                stmt_id,
                false,
                false,
                &ctl_handlers,
            );
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_stmt(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    stmt_id: StmtId,
    in_effect: bool,
    inherited_tag: bool,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            if !in_effect {
                check_function_effects(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    spanned.value.visibility,
                    &spanned.value.attrs,
                    fun,
                    inherited_tag,
                );
            }
            for &h in &fun.helpers {
                walk_stmt(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    h,
                    false,
                    inherited_tag,
                    ctl_handlers,
                );
            }
            if let Some(body) = fun.body {
                walk_expr_for_nested_decls(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    body,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        StmtKind::Effect { operations, .. } => {
            if spanned.value.visibility == Visibility::Private
                && ctx.may_fire(&registry::UNNECESSARY_CTL_OP)
            {
                for &op_stmt in operations {
                    if let StmtKind::Function(op_fn) = &ast.stmt(op_stmt).value.kind
                        && op_fn.signature.is_ctl
                        && let Some(op_id) = typed
                            .hir
                            .definitions()
                            .find(|(_, d)| d.name.span == op_fn.name.span)
                            .map(|(id, _)| id)
                        && !typed.hir.is_abort_only_ctl_operation(op_id)
                        && let Some(arms) = ctl_handlers.get(&op_id)
                        && !arms.is_empty()
                        && arms
                            .iter()
                            .all(|&arm| is_strictly_tail_resumptive_ctl_arm(typed, ast, arm))
                    {
                        let op_stmt_span = ast.stmt(op_stmt).span;
                        let ctl_fix = src
                            .get(op_stmt_span.start..op_fn.name.span.start)
                            .and_then(|prefix| prefix.find("ctl"))
                            .map(|offset| {
                                let kw_start = op_stmt_span.start + offset;
                                Fix {
                                    id: format!("unnecessary_ctl_op:{}:{}", file_id.0, kw_start),
                                    title: format!(
                                        "Change `ctl {}` to `fn {}`",
                                        op_fn.name.value, op_fn.name.value
                                    ),
                                    safety: FixSafety::Assist,
                                    kind: FixKind::Lint,
                                    is_preferred: false,
                                    is_organize_imports: false,
                                    edits: vec![TextEdit::new(
                                        Span::new(file_id, kw_start, kw_start + 3),
                                        "fn",
                                    )],
                                    delta: None,
                                }
                            });
                        let builder = ctx
                            .report(
                                &registry::UNNECESSARY_CTL_OP,
                                op_fn.name.span,
                                format!(
                                    "private `ctl` operation `{}` is strictly tail-resumptive at every handler site",
                                    op_fn.name.value
                                ),
                            )
                            .with_help(
                                "declare this operation with `fn` instead of `ctl` to avoid fiber capture overhead (and update `with ctl` handlers to `with`)",
                            );
                        if let Some(fix) = ctl_fix {
                            let _ = builder.with_fix(fix);
                        }
                    }
                }
            }
            for &op in operations {
                walk_stmt(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    op,
                    true,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        StmtKind::Sub { items, .. } => {
            let sub_tagged =
                inherited_tag || attrs_have_testing_tag(typed, ast, &spanned.value.attrs);
            for &item in items {
                walk_stmt(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    item,
                    false,
                    sub_tagged,
                    ctl_handlers,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_expr_for_nested_decls(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    inherited_tag: bool,
    ctl_handlers: &HashMap<DefinitionId, Vec<ExprId>>,
) {
    match &ast.expr(expr_id).value {
        Expr::Block {
            statements,
            helpers,
        }
        | Expr::With {
            statements,
            helpers,
            ..
        } => {
            for &s in statements.iter().chain(helpers) {
                match &ast.stmt(s).value.kind {
                    StmtKind::Function(_) | StmtKind::Effect { .. } | StmtKind::Sub { .. } => {
                        walk_stmt(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            s,
                            false,
                            inherited_tag,
                            ctl_handlers,
                        );
                    }
                    StmtKind::Expr(e) | StmtKind::Defer(e) => {
                        walk_expr_for_nested_decls(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *e,
                            inherited_tag,
                            ctl_handlers,
                        );
                    }
                    StmtKind::Binding {
                        value, fallback, ..
                    } => {
                        if let Some(v) = value {
                            walk_expr_for_nested_decls(
                                ctx,
                                typed,
                                file_id,
                                ast,
                                src,
                                *v,
                                inherited_tag,
                                ctl_handlers,
                            );
                        }
                        if let Some(f) = fallback {
                            walk_expr_for_nested_decls(
                                ctx,
                                typed,
                                file_id,
                                ast,
                                src,
                                *f,
                                inherited_tag,
                                ctl_handlers,
                            );
                        }
                    }
                    StmtKind::With(h) => {
                        walk_expr_for_nested_decls(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            h.value,
                            inherited_tag,
                            ctl_handlers,
                        );
                    }
                    StmtKind::WithExpr { expr, .. } => {
                        walk_expr_for_nested_decls(
                            ctx,
                            typed,
                            file_id,
                            ast,
                            src,
                            *expr,
                            inherited_tag,
                            ctl_handlers,
                        );
                    }
                    _ => {}
                }
            }
        }
        Expr::If { yes, no, .. } => {
            walk_expr_for_nested_decls(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *yes,
                inherited_tag,
                ctl_handlers,
            );
            if let Some(n) = no {
                walk_expr_for_nested_decls(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    *n,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        Expr::Match { arms, .. } => {
            for arm in arms {
                walk_expr_for_nested_decls(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    arm.body,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for &h in helpers {
                walk_stmt(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    h,
                    false,
                    inherited_tag,
                    ctl_handlers,
                );
            }
            for arm in arms {
                let body = match arm {
                    GuardArm::Wildcard(b) | GuardArm::Cond { body: b, .. } => *b,
                };
                walk_expr_for_nested_decls(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    body,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        Expr::RecurLoop { body, exit, .. } => {
            walk_expr_for_nested_decls(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *body,
                inherited_tag,
                ctl_handlers,
            );
            if let Some(e) = exit {
                walk_expr_for_nested_decls(
                    ctx,
                    typed,
                    file_id,
                    ast,
                    src,
                    *e,
                    inherited_tag,
                    ctl_handlers,
                );
            }
        }
        Expr::Closure { body, .. } => {
            walk_expr_for_nested_decls(
                ctx,
                typed,
                file_id,
                ast,
                src,
                *body,
                inherited_tag,
                ctl_handlers,
            );
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn check_function_effects(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    visibility: Visibility,
    attrs: &[ExprId],
    fun: &Function,
    inherited_tag: bool,
) {
    let fn_def = typed
        .hir
        .definitions()
        .find(|(_, d)| d.name.span == fun.name.span)
        .map(|(id, _)| id);
    let fn_callable = fn_def.and_then(|id| typed.callables.get(&id));
    let effects: &[String] = fn_callable.map_or(&[], |c| c.effects.as_slice());

    let has_ambient_io = effects.iter().any(|e| e == "io");
    let has_stdlib_capability = effects.iter().any(|e| {
        e != "io"
            && typed.effect_definition(e).is_some_and(|def_id| {
                typed
                    .hir
                    .is_stdlib_file(typed.hir.definition(def_id).name.span.file)
            })
    });
    let is_host_bridge = fun.name.value == "main"
        || (fun.name.value.starts_with("with_") && fun.name.value.ends_with("_host"));

    // 1. mixed_ambient_io_and_capability (default Warn)
    if has_ambient_io
        && has_stdlib_capability
        && !is_host_bridge
        && ctx.may_fire(&registry::MIXED_AMBIENT_IO_AND_CAPABILITY)
    {
        ctx.report(
            &registry::MIXED_AMBIENT_IO_AND_CAPABILITY,
            fun.name.span,
            format!(
                "function `{}` mixes ambient `@io` with stdlib capability effects",
                fun.name.value
            ),
        )
        .with_help(
            "either declare only capability effects or bridge them inside this `@io` boundary with `with ...::with_host`",
        );
    }

    // 2. io_in_untagged_test (default Warn)
    if has_ambient_io
        && ctx.may_fire(&registry::IO_IN_UNTAGGED_TEST)
        && attrs_have_test_attr(typed, ast, attrs)
        && !inherited_tag
        && !attrs_have_testing_tag(typed, ast, attrs)
    {
        ctx.report(
            &registry::IO_IN_UNTAGGED_TEST,
            fun.name.span,
            format!(
                "test `{}` declares `@io` without a `Testing::tag(...)` attribute",
                fun.name.value
            ),
        )
        .with_help(
            "prefer pure capability mocks (`Io::with_capture`, `Fs::with_memory`, `Env::with_fake`) or tag real I/O tests with `meta(Test, tag(\"...\"))`",
        );
    }

    // 3. missing_open_effect_on_callback (default Warn)
    if visibility == Visibility::Public && ctx.may_fire(&registry::MISSING_OPEN_EFFECT_ON_CALLBACK)
    {
        for param in &fun.signature.params {
            if param.mode == Mode::Via
                && let Some(ty_id) = param.ty
                && let Type::Callable(cb_sig) = &ast.ty(ty_id).value
                && !cb_sig.is_ctl
                && !cb_sig.obligations.open_effects
                && !cb_sig.obligations.direct_open_effects
                && cb_sig.obligations.effects.is_empty()
            {
                let param_name = param.name.as_ref().map_or("_", |n| n.value.as_str());
                let param_span = param
                    .name
                    .as_ref()
                    .map_or_else(|| ast.ty(ty_id).span, |n| n.span);
                let ty_span = ast.ty(ty_id).span;
                let open_eff_fix = src
                    .get(ty_span.start..ty_span.end)
                    .and_then(|ty_txt| ty_txt.find("->"))
                    .map(|arrow_offset| {
                        let insert_pos = ty_span.start + arrow_offset;
                        Fix {
                            id: format!(
                                "missing_open_effect_on_callback:{}:{}",
                                file_id.0, insert_pos
                            ),
                            title: "Add open effect `@` to callback type".to_owned(),
                            safety: FixSafety::Assist,
                            kind: FixKind::Lint,
                            is_preferred: false,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(
                                Span::new(file_id, insert_pos, insert_pos),
                                "@ ",
                            )],
                            delta: None,
                        }
                    });
                let builder = ctx
                    .report(
                        &registry::MISSING_OPEN_EFFECT_ON_CALLBACK,
                        param_span,
                        format!(
                            "public `via` callback parameter `{param_name}` omits `@`, `@fn`, or an effect parameter"
                        ),
                    )
                    .with_help(
                        "add `@` (or `@fn` for direct-only callbacks) so callers can pass effectful closures",
                    );
                if let Some(fix) = open_eff_fix {
                    let _ = builder.with_fix(fix);
                }
            }
        }
    }

    // 4. ambient_io_in_pub_fn (opt-in Allow)
    if visibility == Visibility::Public
        && has_ambient_io
        && !is_host_bridge
        && ctx.may_fire(&registry::AMBIENT_IO_IN_PUB_FN)
    {
        ctx.report(
            &registry::AMBIENT_IO_IN_PUB_FN,
            fun.name.span,
            format!(
                "public function `{}` declares ambient `@io`",
                fun.name.value
            ),
        )
        .with_help(
            "prefer capability effects (`@Io::Ops`, `@Fs::Read`, `@Env::Ops`, etc.) so callers can mock and compose without host `@io`",
        );
    }

    // 5. mixed_io_and_computation (opt-in Allow)
    if has_ambient_io
        && fun.name.value != "main"
        && let Some(body) = fun.body
        && ctx.may_fire(&registry::MIXED_IO_AND_COMPUTATION)
    {
        let body_span = ast.expr(body).span;
        let line_count = src
            .get(body_span.start..body_span.end)
            .map_or(0, |s| s.lines().count());
        let mut has_recur = false;
        let mut branches = 0usize;
        count_computation_nodes(ast, body, &mut has_recur, &mut branches);
        if line_count >= 20 && (has_recur || branches >= 3) {
            ctx.report(
                &registry::MIXED_IO_AND_COMPUTATION,
                fun.name.span,
                format!(
                    "`@io` function `{}` mixes host I/O with substantial computation ({line_count} lines)",
                    fun.name.value
                ),
            )
            .with_help("extract the core computation into a pure or capability-polymorphic helper");
        }
    }

    // 6. too_many_effects (opt-in Allow)
    let eff_count = fun.signature.obligations.effects.len();
    if eff_count > ctx.config.options.max_effects && ctx.may_fire(&registry::TOO_MANY_EFFECTS) {
        ctx.report(
            &registry::TOO_MANY_EFFECTS,
            fun.name.span,
            format!(
                "function `{}` declares {eff_count} effects (maximum {})",
                fun.name.value, ctx.config.options.max_effects
            ),
        )
        .with_help(
            "bundle related capabilities into a composite `eff` spread (e.g. `Os::Ops`) or split responsibilities",
        );
    }

    // 7. pub_unhandled_ctl_effect (opt-in Allow)
    if visibility == Visibility::Public && ctx.may_fire(&registry::PUB_UNHANDLED_CTL_EFFECT) {
        for eff in effects {
            if typed.effect_has_ctl(eff) {
                let short = eff.rsplit("::").next().unwrap_or(eff);
                ctx.report(
                    &registry::PUB_UNHANDLED_CTL_EFFECT,
                    fun.name.span,
                    format!(
                        "public function `{}` exposes unhandled `ctl` effect `@{short}`",
                        fun.name.value
                    ),
                )
                .with_help(
                    "handle `ctl` effects internally or confirm callers expect non-local control transfer",
                );
                break;
            }
        }
    }

    let _ = file_id;
}

fn attrs_have_test_attr(typed: &TypedProgram, ast: &Ast, attrs: &[ExprId]) -> bool {
    attrs.iter().any(|&attr_id| {
        let Expr::Path(path) = &ast.expr(attr_id).value else {
            return false;
        };
        let Some(Resolution::Definition(def_id)) = typed.hir.resolve(path.span) else {
            return false;
        };
        let def = typed.hir.definition(def_id);
        def.name.value == "Test" && typed.hir.is_testing_stdlib_file(def.name.span.file)
    })
}

fn attrs_have_testing_tag(typed: &TypedProgram, ast: &Ast, attrs: &[ExprId]) -> bool {
    attrs.iter().any(|&attr_id| {
        let Expr::Call { callee, .. } = &ast.expr(attr_id).value else {
            return false;
        };
        let Expr::Path(path) = &ast.expr(*callee).value else {
            return false;
        };
        let Some(Resolution::Definition(def_id)) = typed.hir.resolve(path.span) else {
            return false;
        };
        let def = typed.hir.definition(def_id);
        def.name.value == "tag" && typed.hir.is_testing_stdlib_file(def.name.span.file)
    })
}

fn count_computation_nodes(ast: &Ast, expr_id: ExprId, has_recur: &mut bool, branches: &mut usize) {
    match &ast.expr(expr_id).value {
        Expr::RecurLoop { body, exit, .. } => {
            *has_recur = true;
            count_computation_nodes(ast, *body, has_recur, branches);
            if let Some(e) = exit {
                count_computation_nodes(ast, *e, has_recur, branches);
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            *branches += 1;
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        count_computation_nodes(ast, *e, has_recur, branches);
                    }
                }
            }
            count_computation_nodes(ast, *yes, has_recur, branches);
            if let Some(n) = no {
                count_computation_nodes(ast, *n, has_recur, branches);
            }
        }
        Expr::Match { value, arms, .. } => {
            *branches += 1;
            count_computation_nodes(ast, *value, has_recur, branches);
            for arm in arms {
                count_computation_nodes(ast, arm.body, has_recur, branches);
            }
        }
        Expr::GuardMatch { arms, .. } => {
            *branches += 1;
            for arm in arms {
                match arm {
                    GuardArm::Wildcard(b) => count_computation_nodes(ast, *b, has_recur, branches),
                    GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    count_computation_nodes(ast, *e, has_recur, branches);
                                }
                            }
                        }
                        count_computation_nodes(ast, *body, has_recur, branches);
                    }
                }
            }
        }
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Expr(e) | StmtKind::Defer(e) => {
                        count_computation_nodes(ast, *e, has_recur, branches);
                    }
                    StmtKind::Binding {
                        value, fallback, ..
                    } => {
                        if let Some(v) = value {
                            count_computation_nodes(ast, *v, has_recur, branches);
                        }
                        if let Some(f) = fallback {
                            count_computation_nodes(ast, *f, has_recur, branches);
                        }
                    }
                    StmtKind::With(h) => count_computation_nodes(ast, h.value, has_recur, branches),
                    StmtKind::WithExpr { expr, .. } => {
                        count_computation_nodes(ast, *expr, has_recur, branches);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => count_computation_nodes(ast, *body, has_recur, branches),
        Expr::Call { callee, args } => {
            count_computation_nodes(ast, *callee, has_recur, branches);
            for a in args {
                count_computation_nodes(ast, a.value, has_recur, branches);
            }
        }
        _ => {}
    }
}

fn collect_ctl_handlers_stmt(
    typed: &TypedProgram,
    ast: &Ast,
    stmt_id: StmtId,
    out: &mut HashMap<DefinitionId, Vec<ExprId>>,
) {
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(fun) => {
            for &h in &fun.helpers {
                collect_ctl_handlers_stmt(typed, ast, h, out);
            }
            if let Some(body) = fun.body {
                collect_ctl_handlers_expr(typed, ast, body, out);
            }
        }
        StmtKind::Sub { items, .. } => {
            for &item in items {
                collect_ctl_handlers_stmt(typed, ast, item, out);
            }
        }
        StmtKind::With(h) => {
            if h.is_ctl
                && let Some(Resolution::Definition(op_id)) = typed.hir.resolve(h.operation.span)
            {
                out.entry(op_id).or_default().push(h.value);
            }
            collect_ctl_handlers_expr(typed, ast, h.value, out);
        }
        StmtKind::WithExpr { expr, .. } => collect_ctl_handlers_expr(typed, ast, *expr, out),
        StmtKind::Binding {
            value, fallback, ..
        } => {
            if let Some(v) = value {
                collect_ctl_handlers_expr(typed, ast, *v, out);
            }
            if let Some(f) = fallback {
                collect_ctl_handlers_expr(typed, ast, *f, out);
            }
        }
        StmtKind::Defer(e) | StmtKind::Expr(e) => collect_ctl_handlers_expr(typed, ast, *e, out),
        _ => {}
    }
}

fn collect_ctl_handlers_expr(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    out: &mut HashMap<DefinitionId, Vec<ExprId>>,
) {
    match &ast.expr(expr_id).value {
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            for h in handlers {
                if h.is_ctl
                    && let Some(Resolution::Definition(op_id)) = typed.hir.resolve(h.operation.span)
                {
                    out.entry(op_id).or_default().push(h.value);
                }
                collect_ctl_handlers_expr(typed, ast, h.value, out);
            }
            for &s in statements.iter().chain(helpers) {
                collect_ctl_handlers_stmt(typed, ast, s, out);
            }
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements.iter().chain(helpers) {
                collect_ctl_handlers_stmt(typed, ast, s, out);
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        collect_ctl_handlers_expr(typed, ast, *e, out);
                    }
                }
            }
            collect_ctl_handlers_expr(typed, ast, *yes, out);
            if let Some(n) = no {
                collect_ctl_handlers_expr(typed, ast, *n, out);
            }
        }
        Expr::Match { value, arms, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    for item in &g.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                collect_ctl_handlers_expr(typed, ast, *e, out);
                            }
                        }
                    }
                }
                collect_ctl_handlers_expr(typed, ast, arm.body, out);
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for &h in helpers {
                collect_ctl_handlers_stmt(typed, ast, h, out);
            }
            for arm in arms {
                match arm {
                    GuardArm::Wildcard(b) => collect_ctl_handlers_expr(typed, ast, *b, out),
                    GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    collect_ctl_handlers_expr(typed, ast, *e, out);
                                }
                            }
                        }
                        collect_ctl_handlers_expr(typed, ast, *body, out);
                    }
                }
            }
        }
        Expr::RecurLoop {
            inits, body, exit, ..
        } => {
            for init in inits {
                collect_ctl_handlers_expr(typed, ast, init.value, out);
            }
            collect_ctl_handlers_expr(typed, ast, *body, out);
            if let Some(e) = exit {
                collect_ctl_handlers_expr(typed, ast, *e, out);
            }
        }
        Expr::Closure { body, .. } => collect_ctl_handlers_expr(typed, ast, *body, out),
        Expr::Call { callee, args } => {
            collect_ctl_handlers_expr(typed, ast, *callee, out);
            for a in args {
                collect_ctl_handlers_expr(typed, ast, a.value, out);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            collect_ctl_handlers_expr(typed, ast, *target, out);
        }
        Expr::Binary { left, right, .. } => {
            collect_ctl_handlers_expr(typed, ast, *left, out);
            collect_ctl_handlers_expr(typed, ast, *right, out);
        }
        Expr::In { value, target, .. } => {
            collect_ctl_handlers_expr(typed, ast, *value, out);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        collect_ctl_handlers_expr(typed, ast, b, out);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    collect_ctl_handlers_expr(typed, ast, *t, out);
                }
            }
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Raw(value)
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. }
        | Expr::Member { base: value, .. } => collect_ctl_handlers_expr(typed, ast, *value, out),
        Expr::Index { base, index, .. } => {
            collect_ctl_handlers_expr(typed, ast, *base, out);
            collect_ctl_handlers_expr(typed, ast, *index, out);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                collect_ctl_handlers_expr(typed, ast, it, out);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    collect_ctl_handlers_expr(typed, ast, v, out);
                }
            }
        }
        Expr::Map(entries) => {
            for (k, v) in entries {
                collect_ctl_handlers_expr(typed, ast, *k, out);
                collect_ctl_handlers_expr(typed, ast, *v, out);
            }
        }
        Expr::Transfer { value: Some(v), .. } => collect_ctl_handlers_expr(typed, ast, *v, out),
        _ => {}
    }
}

fn span_free_of(typed: &TypedProgram, span: Span, target: DefinitionId) -> bool {
    typed
        .hir
        .references_within(span)
        .all(|(_, def)| def != target)
}

fn is_strictly_tail_resumptive_ctl_arm(typed: &TypedProgram, ast: &Ast, expr_id: ExprId) -> bool {
    let Expr::Closure { params, body, .. } = &ast.expr(expr_id).value else {
        return false;
    };
    let Some(last_param) = params.last() else {
        return false;
    };
    let k_span = if let Some(pat) = last_param.pattern {
        match &ast.pattern(pat).value {
            Pattern::Binding(_, name) if name.value != "_" => name.span,
            _ => return false,
        }
    } else if let Some(name) = &last_param.name
        && name.value != "_"
    {
        name.span
    } else {
        return false;
    };
    let Some(Resolution::Definition(k_id)) = typed.hir.resolve(k_span) else {
        return false;
    };
    expr_is_strictly_tail_resumptive(typed, ast, *body, k_id)
}

fn expr_is_strictly_tail_resumptive(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    k_id: DefinitionId,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Call { callee, args } => {
            if let Expr::Path(path) = &ast.expr(*callee).value
                && typed.hir.resolve(path.span) == Some(Resolution::Definition(k_id))
            {
                return args
                    .iter()
                    .all(|a| span_free_of(typed, ast.expr(a.value).span, k_id));
            }
            false
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            if !helpers.is_empty() {
                return false;
            }
            let Some((&last, init)) = statements.split_last() else {
                return false;
            };
            for &stmt_id in init {
                let stmt = ast.stmt(stmt_id);
                if matches!(
                    stmt.value.kind,
                    StmtKind::Defer(_)
                        | StmtKind::With(_)
                        | StmtKind::WithExpr { .. }
                        | StmtKind::Binding {
                            fallback: Some(_),
                            ..
                        }
                ) {
                    return false;
                }
                if !span_free_of(typed, stmt.span, k_id) {
                    return false;
                }
            }
            let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                return false;
            };
            expr_is_strictly_tail_resumptive(typed, ast, tail, k_id)
        }
        Expr::If {
            condition,
            yes,
            no: Some(no),
            ..
        } => {
            span_free_of(typed, condition.span, k_id)
                && expr_is_strictly_tail_resumptive(typed, ast, *yes, k_id)
                && expr_is_strictly_tail_resumptive(typed, ast, *no, k_id)
        }
        Expr::Match { value, arms, .. } => {
            span_free_of(typed, ast.expr(*value).span, k_id)
                && !arms.is_empty()
                && arms.iter().all(|arm| {
                    arm.guard
                        .as_ref()
                        .is_none_or(|g| span_free_of(typed, g.span, k_id))
                        && expr_is_strictly_tail_resumptive(typed, ast, arm.body, k_id)
                })
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            helpers.is_empty()
                && !arms.is_empty()
                && arms.iter().all(|arm| match arm {
                    GuardArm::Wildcard(b) => expr_is_strictly_tail_resumptive(typed, ast, *b, k_id),
                    GuardArm::Cond { condition, body } => {
                        span_free_of(typed, condition.span, k_id)
                            && expr_is_strictly_tail_resumptive(typed, ast, *body, k_id)
                    }
                })
        }
        _ => false,
    }
}
