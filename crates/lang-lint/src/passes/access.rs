//! Access & Behavior lint pass: Ril-specific snapshot/mode/effect-handler/totality rules.

use lang_access::{
    Analysis,
    behavior::{self, WitnessStep},
};
use lang_hir::{DefinitionKind, Intrinsic};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, ForbiddenBehavior, Function, Mode, StmtId, StmtKind, Visibility,
};
use lang_ty::{Ty, TypedProgram};

use crate::{LintContext, passes::util::AccessEnv, registry};

pub fn run(ctx: &mut LintContext<'_>) {
    let (Some(typed), Some(analysis)) = (ctx.typed, ctx.analysis) else {
        return;
    };

    // 1. `unexpected_behavior_in_pub`: audit `pub fn` for implicit panic/abort/diverge.
    if ctx.may_fire(&registry::UNEXPECTED_BEHAVIOR_IN_PUB) {
        for (def_id, def) in typed.hir.definitions() {
            if def.kind != DefinitionKind::Function
                || def.visibility != Visibility::Public
                || !ctx.is_target_file(def.name.span.file)
                || analysis.tainted_defs.contains(&def_id)
            {
                continue;
            }
            let Some(beh) = analysis.behavior.summaries.get(&def_id) else {
                continue;
            };
            let mut tags = Vec::new();
            if beh.may_panic {
                tags.push("@panic");
            }
            if beh.may_abort {
                tags.push("@abort");
            }
            if beh.may_diverge {
                tags.push("@diverge");
            }
            if !tags.is_empty() {
                let mut builder = ctx.report(
                    &registry::UNEXPECTED_BEHAVIOR_IN_PUB,
                    def.name.span,
                    format!(
                        "public function `{}` has implicit behavior: {}",
                        def.name.value,
                        tags.join(", ")
                    ),
                );
                if let Some(w) = analysis.behavior.witnesses.get(&def_id) {
                    if let Some(chain) = format_witness(&w.may_panic) {
                        builder = builder.with_note(format!("panic path: {chain}"));
                    }
                    if let Some(chain) = format_witness(&w.may_abort) {
                        builder = builder.with_note(format!("abort path: {chain}"));
                    }
                    if let Some(chain) = format_witness(&w.may_diverge) {
                        builder = builder.with_note(format!("diverge path: {chain}"));
                    }
                }
                let _ = builder;
            }
        }
    }

    // 1b. `may_abort` (default Deny): direct unrecoverable abort origins.
    if ctx.may_fire(&registry::MAY_ABORT) {
        let mut seen = std::collections::HashSet::new();
        for site in &analysis.behavior.direct_aborts {
            if !ctx.is_target_file(site.span.file) || !seen.insert((site.span, site.cause)) {
                continue;
            }
            let (msg, help) = match site.cause {
                behavior::WitnessCause::StackOverflow => (
                    "recursive call cycle may abort on stack overflow (`@abort`)".to_owned(),
                    "rewrite as constant-stack `recur`, or justify with `-- lint: allow(may_abort) -- <reason>`",
                ),
                behavior::WitnessCause::DeferDoublePanic => (
                    "panicking cleanup during unwind may abort the process (`@abort`)".to_owned(),
                    "make cleanup non-panicking, or justify with `-- lint: allow(may_abort) -- <reason>`",
                ),
                _ => (
                    "operation may trigger an unrecoverable process abort (`@abort`)".to_owned(),
                    "avoid abortable operations, or justify with `-- lint: allow(may_abort) -- <reason>`",
                ),
            };
            let builder = ctx
                .report(&registry::MAY_ABORT, site.span, msg)
                .with_help(help);
            if let Some(detail) = &site.detail {
                let _ = builder.with_note(detail.clone());
            }
        }
    }

    // 1c. `may_diverge` (default Warn): direct unproved non-termination origins.
    if ctx.may_fire(&registry::MAY_DIVERGE) {
        let mut seen = std::collections::HashSet::new();
        for site in &analysis.behavior.direct_diverges {
            if site.explicit
                || !ctx.is_target_file(site.span.file)
                || !seen.insert((site.span, site.cause))
            {
                continue;
            }
            let (msg, help) = match site.cause {
                behavior::WitnessCause::Loop => (
                    "`recur` loop is not statically proved terminating (`@diverge`)".to_owned(),
                    "use a bounded range/structural `recur` or `where recur(...)`, or justify with `-- lint: allow(may_diverge) -- <reason>`",
                ),
                behavior::WitnessCause::Recursion => (
                    "recursive call cycle is not statically proved terminating (`@diverge`)"
                        .to_owned(),
                    "add a `where recur(...)` measure or rewrite as bounded `recur`, or justify with `-- lint: allow(may_diverge) -- <reason>`",
                ),
                behavior::WitnessCause::IndirectCall => (
                    "opaque indirect call may not terminate (`@diverge`)".to_owned(),
                    "pass the callback as a direct parameter, or justify with `-- lint: allow(may_diverge) -- <reason>`",
                ),
                _ => (
                    "expression may not terminate (`@diverge`)".to_owned(),
                    "justify with `-- lint: allow(may_diverge) -- <reason>`",
                ),
            };
            let builder = ctx
                .report(&registry::MAY_DIVERGE, site.span, msg)
                .with_help(help);
            if let Some(detail) = &site.detail {
                let _ = builder.with_note(detail.clone());
            }
        }
    }

    // 1d. `unhandled_panic_in_main` (default Warn): executable root `fn main` with unhandled `@panic`.
    if ctx.may_fire(&registry::UNHANDLED_PANIC_IN_MAIN) {
        for (def_id, def) in typed.hir.definitions() {
            let file_id = def.name.span.file;
            if def.kind != DefinitionKind::Function
                || def.name.value != "main"
                || !ctx.is_target_file(file_id)
                || typed.hir.file(file_id).kind != lang_syntax::parser::FileKind::Executable
                || def.scope != typed.hir.module_scope(file_id)
            {
                continue;
            }
            let Some(beh) = analysis.behavior.summaries.get(&def_id) else {
                continue;
            };
            if !beh.may_panic {
                continue;
            }
            let mut builder = ctx
                .report(
                    &registry::UNHANDLED_PANIC_IN_MAIN,
                    def.name.span,
                    "executable `main` has an unhandled `@panic` path",
                )
                .with_help(
                    "prove panicking operations safe, isolate pure fallible work with `Panic::recover`, or justify with `-- lint: allow(unhandled_panic_in_main) -- <reason>`",
                );
            if let Some(w) = analysis.behavior.witnesses.get(&def_id)
                && let Some(chain) = format_witness(&w.may_panic)
            {
                builder = builder.with_note(format!("panic path: {chain}"));
            }
            let _ = builder;
        }
    }

    // 2. `unused_effect_handler`: check `analysis.behavior.with_sites` against `effect_calls`.
    if ctx.may_fire(&registry::UNUSED_EFFECT_HANDLER) {
        for site in &analysis.behavior.with_sites {
            if !ctx.is_target_file(site.span.file) {
                continue;
            }
            let bound = analysis
                .behavior
                .effect_calls
                .iter()
                .any(|call| call.bound_by == Some(site.span));
            if bound {
                continue;
            }
            // Conservative exclusion: suppress if governed scope calls any open-`@..` callback,
            // `unwind`, or references the handler effect in a pruned `meta if` branch.
            let file = typed.hir.file(site.scope.file);
            if scope_may_dispatch_dynamically(typed, &file.ast, site.scope) {
                continue;
            }
            ctx.report(
                &registry::UNUSED_EFFECT_HANDLER,
                site.span,
                format!(
                    "`with {}` handler is never exercised in its governed scope",
                    site.op
                ),
            );
        }
    }

    // 3. Per-file AST walks for `redundant_clone`, `noop_derive`, `clone_in_loop`, `unused_pure_expr`.
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = file.source_text();
        let env = AccessEnv {
            typed,
            analysis,
            file_id,
            ast: &ast,
            src,
        };
        for &stmt_id in &ast.items {
            walk_stmt(ctx, env, stmt_id, false, false);
        }
    }

    // 4. `explicit_alloc_gc` (opt-in, default Allow; Deny in `std/ril.toml`): enforce positive
    // `@gc` / `@alloc` annotations on all named non-meta functions whose own body allocates.
    if ctx.may_fire(&registry::EXPLICIT_ALLOC_GC) {
        check_explicit_alloc_gc(ctx, typed, analysis);
    }
}

fn behavior_effect_span(fun: &Function, target: ForbiddenBehavior) -> Option<(Span, Span)> {
    for (idx, path) in fun.signature.obligations.effects.iter().enumerate() {
        if let [seg] = path.segments.as_slice()
            && seg.arguments.is_empty()
            && ForbiddenBehavior::from_name(&seg.name.value) == Some(target)
        {
            let full_span = fun
                .signature
                .obligations
                .effect_spans
                .get(idx)
                .copied()
                .unwrap_or(path.span);
            return Some((full_span, path.span));
        }
    }
    None
}

fn remove_effect_span_with_leading_space(src: &str, full_span: Span) -> Span {
    if full_span.start > 0 && src.as_bytes().get(full_span.start - 1) == Some(&b' ') {
        Span::new(full_span.file, full_span.start - 1, full_span.end)
    } else {
        full_span
    }
}

fn alloc_gc_insert_offset(fun: &Function) -> usize {
    if let Some(last) = fun.signature.obligations.effect_spans.last() {
        last.end
    } else {
        fun.signature.params_close_span.end
    }
}

fn collect_direct_nested_fns(ast: &Ast, expr_id: ExprId, out: &mut Vec<StmtId>) {
    struct Collector<'a> {
        out: &'a mut Vec<StmtId>,
    }

    impl<'ast> lang_syntax::visit::AstVisitor<'ast> for Collector<'_> {
        fn visit_ty(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::TypeId) {}
        fn visit_pattern(&mut self, _ast: &'ast Ast, _id: lang_syntax::syntax::PatternId) {}

        fn visit_stmt(&mut self, ast: &'ast Ast, id: StmtId) {
            if matches!(ast.stmt(id).value.kind, StmtKind::Function(_)) {
                self.out.push(id);
            } else {
                lang_syntax::visit::walk_stmt(self, ast, id);
            }
        }
    }

    let mut collector = Collector { out };
    lang_syntax::visit::walk_expr(&mut collector, ast, expr_id);
}

fn check_explicit_alloc_gc_items(ctx: &mut LintContext<'_>, env: AccessEnv<'_>, items: &[StmtId]) {
    let AccessEnv {
        typed,
        analysis,
        file_id,
        ast,
        src,
    } = env;
    for &stmt_id in items {
        let spanned = ast.stmt(stmt_id);
        if ctx.is_in_pruned_meta_branch(spanned.span) {
            continue;
        }
        let stmt = &spanned.value;
        match &stmt.kind {
            StmtKind::Sub { items, .. } => {
                check_explicit_alloc_gc_items(ctx, env, items);
            }
            StmtKind::Function(fun) if !fun.is_meta => {
                if !fun.helpers.is_empty() {
                    check_explicit_alloc_gc_items(ctx, env, &fun.helpers);
                }
                if let Some(body_id) = fun.body {
                    let mut nested = Vec::new();
                    collect_direct_nested_fns(ast, body_id, &mut nested);
                    if !nested.is_empty() {
                        check_explicit_alloc_gc_items(ctx, env, &nested);
                    }
                }
                let Some(def_id) = typed.hir.def_by_name_span(fun.name.span) else {
                    continue;
                };
                if analysis.tainted_defs.contains(&def_id)
                    || typed.hir.operation_effect(def_id).is_some()
                    || typed.hir.is_decl_fn(def_id)
                {
                    continue;
                }
                let Some(callable) = typed.callables.get(&def_id) else {
                    continue;
                };
                let Some(beh) = analysis.behavior.summaries.get(&def_id) else {
                    continue;
                };
                let need_gc = beh.own_may_gc && !callable.forbids_behavior(ForbiddenBehavior::Gc);
                let need_alloc = !need_gc
                    && beh.own_may_alloc
                    && !callable.forbids_behavior(ForbiddenBehavior::Alloc);
                let has_gc = callable.explicit_behaviors.contains(&ForbiddenBehavior::Gc);
                let has_alloc = callable
                    .explicit_behaviors
                    .contains(&ForbiddenBehavior::Alloc);

                if need_gc {
                    if !has_gc {
                        let edit = if let Some((_, path_span)) =
                            behavior_effect_span(fun, ForbiddenBehavior::Alloc)
                        {
                            TextEdit::new(path_span, "gc")
                        } else {
                            let pos = alloc_gc_insert_offset(fun);
                            TextEdit::new(Span::new(file_id, pos, pos), " @gc")
                        };
                        ctx.report(
                            &registry::EXPLICIT_ALLOC_GC,
                            fun.name.span,
                            format!(
                                "function `{}` allocates on the GC heap and must declare `@gc`",
                                fun.name.value
                            ),
                        )
                        .with_help("add `@gc` to this function's signature (or run `ril fix`)")
                        .with_fix(Fix {
                            id: format!(
                                "explicit_alloc_gc_add_gc:{}:{}",
                                file_id.0, fun.name.span.start
                            ),
                            title: "Add `@gc` annotation".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![edit],
                            delta: None,
                        });
                    } else if has_alloc
                        && let Some((full_span, _)) =
                            behavior_effect_span(fun, ForbiddenBehavior::Alloc)
                    {
                        let rm_span = remove_effect_span_with_leading_space(src, full_span);
                        ctx.report(
                            &registry::EXPLICIT_ALLOC_GC,
                            full_span,
                            format!(
                                "redundant `@alloc` on `{}` (already implied by `@gc`)",
                                fun.name.value
                            ),
                        )
                        .with_help("remove redundant `@alloc`")
                        .with_fix(Fix {
                            id: format!(
                                "explicit_alloc_gc_rm_alloc:{}:{}",
                                file_id.0, full_span.start
                            ),
                            title: "Remove redundant `@alloc`".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(rm_span, "")],
                            delta: None,
                        });
                    }
                } else if need_alloc {
                    if !has_alloc {
                        let edit = if let Some((_, path_span)) =
                            behavior_effect_span(fun, ForbiddenBehavior::Gc)
                        {
                            TextEdit::new(path_span, "alloc")
                        } else {
                            let pos = alloc_gc_insert_offset(fun);
                            TextEdit::new(Span::new(file_id, pos, pos), " @alloc")
                        };
                        ctx.report(
                            &registry::EXPLICIT_ALLOC_GC,
                            fun.name.span,
                            format!(
                                "function `{}` allocates on the OS heap and must declare `@alloc`",
                                fun.name.value
                            ),
                        )
                        .with_help("add `@alloc` to this function's signature (or run `ril fix`)")
                        .with_fix(Fix {
                            id: format!(
                                "explicit_alloc_gc_add_alloc:{}:{}",
                                file_id.0, fun.name.span.start
                            ),
                            title: "Add `@alloc` annotation".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![edit],
                            delta: None,
                        });
                    } else if has_gc
                        && let Some((full_span, _)) =
                            behavior_effect_span(fun, ForbiddenBehavior::Gc)
                    {
                        let rm_span = remove_effect_span_with_leading_space(src, full_span);
                        ctx.report(
                            &registry::EXPLICIT_ALLOC_GC,
                            full_span,
                            format!(
                                "unnecessary `@gc` on `{}` (own body does not allocate on the GC heap)",
                                fun.name.value
                            ),
                        )
                        .with_help("remove `@gc`")
                        .with_fix(Fix {
                            id: format!("explicit_alloc_gc_rm_gc:{}:{}", file_id.0, full_span.start),
                            title: "Remove unnecessary `@gc`".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(rm_span, "")],
                            delta: None,
                        });
                    }
                } else {
                    for (flag, beh_kind, label) in [
                        (has_gc, ForbiddenBehavior::Gc, "@gc"),
                        (has_alloc, ForbiddenBehavior::Alloc, "@alloc"),
                    ] {
                        if flag && let Some((full_span, _)) = behavior_effect_span(fun, beh_kind) {
                            let rm_span = remove_effect_span_with_leading_space(src, full_span);
                            ctx.report(
                                &registry::EXPLICIT_ALLOC_GC,
                                full_span,
                                format!(
                                    "unnecessary `{label}` on `{}` (own body performs no heap allocation)",
                                    fun.name.value
                                ),
                            )
                            .with_help(format!("remove `{label}`"))
                            .with_fix(Fix {
                                id: format!("explicit_alloc_gc_rm:{}:{}", file_id.0, full_span.start),
                                title: format!("Remove `{label}`"),
                                safety: FixSafety::Safe,
                                kind: FixKind::Lint,
                                is_preferred: true,
                                is_organize_imports: false,
                                edits: vec![TextEdit::new(rm_span, "")],
                                delta: None,
                            });
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

fn check_explicit_alloc_gc(ctx: &mut LintContext<'_>, typed: &TypedProgram, analysis: &Analysis) {
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        if file.kind == lang_syntax::parser::FileKind::Executable
            || file
                .path
                .file_stem()
                .is_some_and(|s| s.to_string_lossy().ends_with("_test"))
        {
            continue;
        }
        let ast = file.ast.clone();
        let src = file.source_text();
        let env = AccessEnv {
            typed,
            analysis,
            file_id,
            ast: &ast,
            src,
        };
        check_explicit_alloc_gc_items(ctx, env, &ast.items);
    }
}

fn walk_stmt(
    ctx: &mut LintContext<'_>,
    env: AccessEnv<'_>,
    stmt_id: StmtId,
    in_loop: bool,
    in_new_fn: bool,
) {
    let AccessEnv {
        typed,
        analysis,
        file_id,
        ast,
        src,
    } = env;
    let spanned = ast.stmt(stmt_id);
    if ctx.is_in_pruned_meta_branch(spanned.span) {
        return;
    }
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            if typed
                .hir
                .def_by_name_span(fun.name.span)
                .is_some_and(|id| analysis.tainted_defs.contains(&id))
            {
                return;
            }
            let fn_new = matches!(fun.signature.result_mode, Mode::New | Mode::Via);
            for &h in &fun.helpers {
                walk_stmt(ctx, env, h, false, false);
            }
            if let Some(body) = fun.body {
                walk_expr(ctx, env, body, false, fn_new);
            }
        }
        StmtKind::Sub { items, .. } => {
            for &item in items {
                walk_stmt(ctx, env, item, false, false);
            }
        }
        StmtKind::Binding(binding) if let Some(val_id) = binding.value => {
            let storage = &binding.storage;
            let fallback = &binding.fallback;
            // `redundant_clone`: `let x = clone(snap)` where binding is plain immutable
            // AND `snap` is already a deeply immutable snapshot (not `ref`/`mut`/`^mut`).
            let needs_new = storage.mode == Mode::Mut || storage.mode == Mode::Shared;
            if !needs_new && ctx.may_fire(&registry::REDUNDANT_CLONE) {
                check_redundant_clone(ctx, typed, analysis, file_id, ast, src, val_id);
            }
            walk_expr(ctx, env, val_id, in_loop, in_new_fn || needs_new);
            if let Some(fb) = fallback {
                walk_expr(ctx, env, *fb, in_loop, in_new_fn);
            }
        }
        StmtKind::Defer { body: e, .. } => {
            walk_expr(ctx, env, *e, in_loop, in_new_fn);
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                walk_expr(ctx, env, h.value, in_loop, in_new_fn);
            }
        }
        StmtKind::WithCall { call, .. } => {
            walk_expr(ctx, env, *call, in_loop, in_new_fn);
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, env, *e, in_loop, in_new_fn);
        }
        _ => {}
    }
}

fn walk_expr(
    ctx: &mut LintContext<'_>,
    env: AccessEnv<'_>,
    expr_id: ExprId,
    in_loop: bool,
    in_new_fn: bool,
) {
    let AccessEnv {
        typed,
        analysis,
        file_id,
        ast,
        src,
    } = env;
    let spanned = ast.expr(expr_id);
    let span = spanned.span;
    if ctx.is_in_pruned_meta_branch(span) {
        return;
    }

    match &spanned.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            check_unused_pure_stmts(ctx, typed, analysis, ast, statements);
            check_redundant_non_unit_let_discards(ctx, env, statements);
            for &s in statements {
                walk_stmt(ctx, env, s, in_loop, in_new_fn);
            }
            for &h in helpers {
                walk_stmt(ctx, env, h, false, false);
            }
        }
        Expr::Derive { base, body, .. } => {
            if ctx.may_fire(&registry::NOOP_DERIVE) && is_noop_derive_body(ast, *body) {
                let base_span = ast.expr(*base).span;
                let mut builder = ctx.report(
                    &registry::NOOP_DERIVE,
                    span,
                    "`derive` block performs no writes on its draft",
                );
                if let Some(base_txt) = src.get(base_span.start..base_span.end) {
                    let fix = Fix {
                        id: format!("noop_derive:{}:{}", file_id.0, span.start),
                        title: format!("Replace no-op `derive` with `{base_txt}`"),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(span, base_txt.to_owned())],
                        delta: None,
                    };
                    builder = builder.with_fix(fix);
                }
                let _ = builder;
            }
            walk_expr(ctx, env, *base, in_loop, false);
            walk_expr(ctx, env, *body, in_loop, false);
        }
        Expr::Per {
            source,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            walk_expr(ctx, env, *source, in_loop, false);
            if let Some(st) = state {
                walk_expr(ctx, env, st.value, in_loop, false);
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, true, false);
            }
            walk_expr(ctx, env, *body, true, in_new_fn);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, in_loop, in_new_fn);
            }
        }
        Expr::Loop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            for init in inits {
                walk_expr(ctx, env, init.value, in_loop, false);
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, true, false);
            }
            walk_expr(ctx, env, *body, true, in_new_fn);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, in_loop, in_new_fn);
            }
        }
        Expr::ArrayComp { source, body, .. } => {
            walk_expr(ctx, env, *source, in_loop, false);
            walk_expr(ctx, env, *body, true, false);
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            walk_expr(ctx, env, *source, in_loop, false);
            walk_expr(ctx, env, *key, true, false);
            walk_expr(ctx, env, *value, true, false);
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, in_loop, false);
            }
        }
        Expr::Call { callee, args } => {
            // `clone_in_loop`
            if in_loop
                && ctx.may_fire(&registry::CLONE_IN_LOOP)
                && is_intrinsic_call(typed, ast, *callee, Intrinsic::Clone)
            {
                ctx.report(
                    &registry::CLONE_IN_LOOP,
                    span,
                    "`clone(...)` inside a loop deep-copies the entire `Writable` graph every iteration",
                )
                .with_help("hoist invariant clones outside the loop or share immutable snapshots");
            }

            walk_expr(ctx, env, *callee, in_loop, false);
            for a in args {
                walk_expr(ctx, env, a.value, in_loop, false);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, env, *value, in_loop, false);
            walk_expr(ctx, env, *target, in_loop, false);
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(c)
                    | lang_syntax::syntax::ConditionItem::Let { value: c, .. } => {
                        walk_expr(ctx, env, *c, in_loop, false);
                    }
                }
            }
            walk_expr(ctx, env, *yes, in_loop, in_new_fn);
            if let Some(n) = no {
                walk_expr(ctx, env, *n, in_loop, in_new_fn);
            }
        }
        Expr::Match {
            is_meta,
            mode,
            value,
            arms,
        } => {
            if !*is_meta
                && *mode == Mode::Plain
                && !in_new_fn
                && ctx.may_fire(&registry::IDENTITY_MATCH)
            {
                check_identity_match(ctx, typed, ast, span, *value, arms);
            }
            walk_expr(ctx, env, *value, in_loop, false);
            fn walk_match_arms(
                ctx: &mut LintContext<'_>,
                env: AccessEnv<'_>,
                arms: &[lang_syntax::syntax::MatchArm],
                in_loop: bool,
                in_new_fn: bool,
            ) {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case { guard, body, .. } => {
                            if let Some(g) = guard {
                                for item in &g.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(c)
                                        | lang_syntax::syntax::ConditionItem::Let {
                                            value: c,
                                            ..
                                        } => {
                                            walk_expr(ctx, env, *c, in_loop, false);
                                        }
                                    }
                                }
                            }
                            walk_expr(ctx, env, *body, in_loop, in_new_fn);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Each {
                                source,
                                items: arms,
                                ..
                            },
                        ) => {
                            walk_expr(ctx, env, *source, in_loop, false);
                            walk_match_arms(ctx, env, arms, in_loop, in_new_fn);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Select {
                                condition,
                                yes,
                                no,
                                ..
                            },
                        ) => {
                            for item in &condition.items {
                                match item {
                                    lang_syntax::syntax::ConditionItem::Expr(c)
                                    | lang_syntax::syntax::ConditionItem::Let {
                                        value: c, ..
                                    } => {
                                        walk_expr(ctx, env, *c, in_loop, false);
                                    }
                                }
                            }
                            walk_match_arms(ctx, env, yes, in_loop, in_new_fn);
                            walk_match_arms(ctx, env, no, in_loop, in_new_fn);
                        }
                    }
                }
            }
            walk_match_arms(ctx, env, arms, in_loop, in_new_fn);
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(c)
                                | lang_syntax::syntax::ConditionItem::Let { value: c, .. } => {
                                    walk_expr(ctx, env, *c, in_loop, false);
                                }
                            }
                        }
                        walk_expr(ctx, env, *body, in_loop, in_new_fn);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, env, *body, in_loop, in_new_fn);
                    }
                }
            }
        }
        Expr::Closure { body, .. } => {
            walk_expr(ctx, env, *body, in_loop, false);
        }
        Expr::Binary { left, right, .. } => {
            walk_expr(ctx, env, *left, in_loop, false);
            walk_expr(ctx, env, *right, in_loop, false);
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, env, *value, in_loop, false);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, env, b, in_loop, false);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, env, *t, in_loop, false);
                }
            }
        }
        Expr::Unary { value, .. }
        | Expr::Meta(value)
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            walk_expr(ctx, env, *value, in_loop, in_new_fn);
        }
        Expr::TailJump { args, .. } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, in_loop, false);
            }
        }
        Expr::Index { base, index, .. } => {
            walk_expr(ctx, env, *base, in_loop, false);
            walk_expr(ctx, env, *index, in_loop, false);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, env, e, in_loop, false);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, env, k, in_loop, false);
                walk_expr(ctx, env, v, in_loop, false);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    walk_expr(ctx, env, v, in_loop, false);
                }
            }
        }
        Expr::Wrap { args, .. } => {
            for a in args {
                walk_expr(ctx, env, a.value, in_loop, false);
            }
        }
        _ => {}
    }
}

fn check_identity_match(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    match_span: Span,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
) {
    use lang_syntax::syntax::Pattern;
    if arms.len() != 2 {
        return;
    }
    let (Some((a0_pat, None, a0_body)), Some((a1_pat, None, a1_body))) = (
        arms.first().and_then(|a| a.as_case()),
        arms.get(1).and_then(|a| a.as_case()),
    ) else {
        return;
    };
    let scr_ty = typed.types.get(&ast.expr(scrutinee).span);
    let is_ctor_unit = |pat_id: lang_syntax::syntax::PatternId, ctor: &str| {
        matches!(
            &ast.pattern(pat_id).value,
            Pattern::Constructor(p, None)
                if p.segments.last().is_some_and(|s| s.name.value == ctor)
        )
    };
    let is_path = |eid: ExprId, name: &str| {
        matches!(
            &ast.expr(eid).value,
            Expr::Path(p) if p.segments.len() == 1 && p.segments.first().is_some_and(|s| s.name.value == name)
        )
    };
    let is_ctor_rebind = |pat_id: lang_syntax::syntax::PatternId, body_id: ExprId, ctor: &str| {
        let Pattern::Constructor(p, Some(items)) = &ast.pattern(pat_id).value else {
            return false;
        };
        if !p.segments.last().is_some_and(|s| s.name.value == ctor) || items.len() != 1 {
            return false;
        }
        let Some(&p0) = items.first() else {
            return false;
        };
        let Pattern::Binding(_, bname) = &ast.pattern(p0).value else {
            return false;
        };
        let Expr::Call { callee, args } = &ast.expr(body_id).value else {
            return false;
        };
        is_path(*callee, ctor)
            && args.len() == 1
            && args.first().is_some_and(|a| {
                a.name.is_none() && a.mode == Mode::Plain && is_path(a.value, &bname.value)
            })
    };
    let is_opt_id = scr_ty.is_some_and(|t| t.is_option(&typed.hir))
        && ((is_ctor_rebind(a0_pat, a0_body, "Some")
            && is_ctor_unit(a1_pat, "None")
            && is_path(a1_body, "None"))
            || (is_ctor_unit(a0_pat, "None")
                && is_path(a0_body, "None")
                && is_ctor_rebind(a1_pat, a1_body, "Some")));
    let is_res_id = scr_ty.is_some_and(|t| t.is_result(&typed.hir))
        && ((is_ctor_rebind(a0_pat, a0_body, "Ok") && is_ctor_rebind(a1_pat, a1_body, "Err"))
            || (is_ctor_rebind(a0_pat, a0_body, "Err") && is_ctor_rebind(a1_pat, a1_body, "Ok")));
    if is_opt_id || is_res_id {
        ctx.report(
            &registry::IDENTITY_MATCH,
            match_span,
            "identity `match` simply reconstructs its input unchanged",
        )
        .with_help("replace the `match` with the scrutinee expression directly");
    }
}

fn check_redundant_clone(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    analysis: &Analysis,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
) {
    let span = ast.expr(expr_id).span;
    let Expr::Call { callee, args } = &ast.expr(expr_id).value else {
        return;
    };
    if !is_intrinsic_call(typed, ast, *callee, Intrinsic::Clone) || args.len() != 1 {
        return;
    }
    let Some(arg0) = args.first() else {
        return;
    };
    // If arg carries explicit `ref`/`mut`/`^mut`/`new` mode, cloning a live writer is meaningful!
    if arg0.mode != Mode::Plain {
        return;
    }
    // Check `via` call resolution: `clone` takes `via value: T`, so `clone(live_x)` can resolve
    // to `Input::Mut`/`Input::Ref`/`Input::Shared`/`Input::New` even without an explicit arg mode.
    if analysis.via_calls.iter().any(|vc| {
        vc.span == span
            && vc
                .choices
                .iter()
                .any(|&(idx, inp)| idx == 0 && inp != lang_access::Input::Plain)
    }) {
        return;
    }
    let arg_span = ast.expr(arg0.value).span;
    if typed
        .types
        .get(&arg_span)
        .is_some_and(|ty| ty.contains_writable_member_schema())
    {
        return;
    }
    if let Some(arg_txt) = src.get(arg_span.start..arg_span.end) {
        let fix = Fix {
            id: format!("redundant_clone:{}:{}", file_id.0, span.start),
            title: format!("Replace `clone({arg_txt})` with `{arg_txt}`"),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(span, arg_txt.to_owned())],
            delta: None,
        };
        ctx.report(
            &registry::REDUNDANT_CLONE,
            span,
            "redundant `clone` on deeply immutable snapshot",
        )
        .with_note("plain bindings in Ril already share deeply immutable snapshots in O(1)")
        .with_fix(fix);
    }
}

fn check_unused_pure_stmts(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    statements: &[StmtId],
) {
    if !ctx.may_fire(&registry::UNUSED_PURE_EXPR) || statements.len() < 2 {
        return;
    }
    let last_idx = statements.len() - 1;
    for &stmt_id in statements.get(..last_idx).unwrap_or(&[]) {
        let StmtKind::Expr(e_id) = ast.stmt(stmt_id).value.kind else {
            continue;
        };
        let e_span = ast.expr(e_id).span;
        let Some(ty) = typed.types.get(&e_span) else {
            continue;
        };
        if matches!(ty, Ty::Unit | Ty::Never | Ty::Unknown)
            || typed.is_must_inspect(ty)
            || ty.is_option(&typed.hir)
        {
            continue;
        }
        if is_observationally_pure_expr(typed, analysis, ast, e_id) {
            ctx.report(
                &registry::UNUSED_PURE_EXPR,
                e_span,
                "pure expression value is unused",
            )
            .with_help("bind the value with `let` or remove the unused expression");
        }
    }
}

fn check_redundant_non_unit_let_discards(
    ctx: &mut LintContext<'_>,
    env: AccessEnv<'_>,
    statements: &[StmtId],
) {
    if !ctx.may_fire(&registry::REDUNDANT_LET_DISCARD) || statements.len() < 2 {
        return;
    }
    let AccessEnv {
        typed,
        analysis,
        file_id,
        ast,
        src,
    } = env;
    let last_idx = statements.len() - 1;
    for &stmt_id in statements.get(..last_idx).unwrap_or(&[]) {
        let spanned = ast.stmt(stmt_id);
        if ctx.is_in_pruned_meta_branch(spanned.span) {
            continue;
        }
        let StmtKind::Binding(binding) = &spanned.value.kind else {
            continue;
        };
        if binding.is_meta
            || binding.storage.variable
            || binding.storage.mode != Mode::Plain
            || binding.ty.is_some()
            || binding.fallback.is_some()
        {
            continue;
        }
        if !matches!(
            ast.pattern(binding.pattern).value,
            lang_syntax::syntax::Pattern::Wildcard
        ) {
            continue;
        }
        let Some(val_id) = binding.value else {
            continue;
        };
        let val_span = ast.expr(val_id).span;
        let Some(ty) = typed.types.get(&val_span) else {
            continue;
        };
        if matches!(ty, Ty::Unit | Ty::Never | Ty::Unknown)
            || ty.is_option(&typed.hir)
            || typed.is_must_inspect(ty)
            || typed.is_must_consume(ty)
        {
            continue;
        }
        if is_observationally_pure_expr(typed, analysis, ast, val_id) {
            continue;
        }
        if !expr_has_runtime_action(typed, analysis, ast, val_id) {
            continue;
        }
        let mut builder = ctx.report(
            &registry::REDUNDANT_LET_DISCARD,
            spanned.span,
            "redundant `let _ =` on an effectful non-tail expression",
        );
        builder = builder.with_help("evaluate the expression directly without `let _ =`");
        if src
            .get(spanned.span.start..val_span.start)
            .is_some_and(|prefix| !prefix.contains("--"))
        {
            let rm_span = Span::new(file_id, spanned.span.start, val_span.start);
            builder = builder.with_fix(Fix {
                id: format!("redundant_let_discard:{}:{}", file_id.0, spanned.span.start),
                title: "Remove redundant `let _ =`".to_owned(),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(rm_span, "")],
                delta: None,
            });
        }
        let _ = builder;
    }
}

fn callee_has_runtime_action(
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    callee_id: ExprId,
) -> bool {
    if let Expr::Path(p) = &ast.expr(callee_id).value
        && let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition())
    {
        if typed.hir.intrinsic(def_id) == Some(Intrinsic::Len) {
            return false;
        }
        if typed.hir.operation_effect(def_id).is_some() {
            return true;
        }
        if let (Some(callable), Some(summary)) = (
            typed.callables.get(&def_id),
            analysis.summaries.get(&def_id),
        ) {
            let beh = analysis.behavior.summaries.get(&def_id);
            return !behavior::is_pure(callable, summary)
                || beh.is_some_and(|b| b.may_panic || b.may_abort);
        }
    }
    if let Some(Ty::Callable(c)) = typed.types.get(&ast.expr(callee_id).span) {
        return !c.effects.is_empty()
            || c.open_effects
            || !c.effect_vars.is_empty()
            || c.has_open_effect_param()
            || c.capture_level() >= 2
            || c.open_state;
    }
    false
}

fn condition_has_runtime_action(
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    cond: &lang_syntax::syntax::Condition,
) -> bool {
    cond.items.iter().any(|item| match item {
        lang_syntax::syntax::ConditionItem::Expr(e)
        | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
            expr_has_runtime_action(typed, analysis, ast, *e)
        }
    })
}

fn stmt_has_runtime_action(
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    stmt_id: StmtId,
) -> bool {
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Expr(e) => expr_has_runtime_action(typed, analysis, ast, *e),
        StmtKind::Binding(b) => {
            b.value
                .is_some_and(|v| expr_has_runtime_action(typed, analysis, ast, v))
                || b.fallback
                    .is_some_and(|fb| expr_has_runtime_action(typed, analysis, ast, fb))
        }
        StmtKind::Defer { body, .. } => expr_has_runtime_action(typed, analysis, ast, *body),
        StmtKind::With(handlers) => handlers
            .iter()
            .any(|h| expr_has_runtime_action(typed, analysis, ast, h.value)),
        StmtKind::WithCall { call, .. } => expr_has_runtime_action(typed, analysis, ast, *call),
        _ => false,
    }
}

fn expr_has_runtime_action(
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    expr_id: ExprId,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Unary { op, value } => {
            op.value == "^" || expr_has_runtime_action(typed, analysis, ast, *value)
        }
        Expr::Binary { op, left, right } => {
            matches!(
                op.value.as_str(),
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
            ) || expr_has_runtime_action(typed, analysis, ast, *left)
                || expr_has_runtime_action(typed, analysis, ast, *right)
        }
        Expr::Call { callee, args } => {
            args.iter().any(|a| {
                matches!(a.mode, Mode::Mut | Mode::Shared)
                    || expr_has_runtime_action(typed, analysis, ast, a.value)
            }) || expr_has_runtime_action(typed, analysis, ast, *callee)
                || callee_has_runtime_action(typed, analysis, ast, *callee)
        }
        Expr::Pipeline {
            value,
            mode,
            target,
            propagate,
            ..
        } => {
            propagate.is_some()
                || matches!(mode, Mode::Mut | Mode::Shared)
                || expr_has_runtime_action(typed, analysis, ast, *value)
                || expr_has_runtime_action(typed, analysis, ast, *target)
                || callee_has_runtime_action(typed, analysis, ast, *target)
        }
        Expr::Per {
            source,
            state,
            body,
            exit,
            ..
        } => {
            expr_has_runtime_action(typed, analysis, ast, *source)
                || state
                    .as_ref()
                    .is_some_and(|st| expr_has_runtime_action(typed, analysis, ast, st.value))
                || expr_has_runtime_action(typed, analysis, ast, *body)
                || exit.is_some_and(|ex| expr_has_runtime_action(typed, analysis, ast, ex))
        }
        Expr::Loop {
            inits, body, exit, ..
        } => {
            inits
                .iter()
                .any(|init| expr_has_runtime_action(typed, analysis, ast, init.value))
                || expr_has_runtime_action(typed, analysis, ast, *body)
                || exit.is_some_and(|ex| expr_has_runtime_action(typed, analysis, ast, ex))
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            condition_has_runtime_action(typed, analysis, ast, condition)
                || expr_has_runtime_action(typed, analysis, ast, *yes)
                || no.is_some_and(|n| expr_has_runtime_action(typed, analysis, ast, n))
        }
        Expr::Match { value, arms, .. } => {
            expr_has_runtime_action(typed, analysis, ast, *value)
                || arms.iter().any(|arm| {
                    arm.any_expr(&mut |e| expr_has_runtime_action(typed, analysis, ast, e))
                })
        }
        Expr::GuardMatch { arms, .. } => arms.iter().any(|arm| match arm {
            lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                condition_has_runtime_action(typed, analysis, ast, condition)
                    || expr_has_runtime_action(typed, analysis, ast, *body)
            }
            lang_syntax::syntax::GuardArm::Wildcard(body) => {
                expr_has_runtime_action(typed, analysis, ast, *body)
            }
        }),
        Expr::Block { statements, .. } => statements
            .iter()
            .any(|&s| stmt_has_runtime_action(typed, analysis, ast, s)),
        Expr::Transfer { .. } | Expr::TailJump { .. } | Expr::RecurJump { .. } => true,
        Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Raw { base: value, .. } => expr_has_runtime_action(typed, analysis, ast, *value),
        Expr::Index { base, index, .. } => {
            expr_has_runtime_action(typed, analysis, ast, *base)
                || expr_has_runtime_action(typed, analysis, ast, *index)
        }
        Expr::DynamicMember { member, args, .. } => {
            expr_has_runtime_action(typed, analysis, ast, *member)
                || args.as_ref().is_some_and(|args| {
                    args.iter().any(|a| {
                        matches!(a.mode, Mode::Mut | Mode::Shared)
                            || expr_has_runtime_action(typed, analysis, ast, a.value)
                    })
                })
        }
        Expr::Interpolated(parts) => parts.iter().any(|p| match p {
            lang_syntax::syntax::StringPart::Interpolation(e) => {
                expr_has_runtime_action(typed, analysis, ast, *e)
            }
            lang_syntax::syntax::StringPart::Text(_) => false,
        }),
        _ => false,
    }
}

fn is_observationally_pure_expr(
    typed: &TypedProgram,
    analysis: &Analysis,
    ast: &Ast,
    expr_id: ExprId,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(_) | Expr::Literal(_) | Expr::Unit => true,
        Expr::Binary { op, left, right } => {
            !matches!(
                op.value.as_str(),
                "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | "<<=" | ">>="
            ) && !matches!(op.value.as_str(), "/" | "%" | "<<" | ">>")
                && is_observationally_pure_expr(typed, analysis, ast, *left)
                && is_observationally_pure_expr(typed, analysis, ast, *right)
        }
        Expr::Call { callee, args } => {
            let Expr::Path(p) = &ast.expr(*callee).value else {
                return false;
            };
            let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
                return false;
            };
            let pure_fn = if typed.hir.intrinsic(def_id) == Some(Intrinsic::Len) {
                true
            } else if let (Some(callable), Some(summary)) = (
                typed.callables.get(&def_id),
                analysis.summaries.get(&def_id),
            ) {
                let beh = analysis.behavior.summaries.get(&def_id);
                behavior::is_pure(callable, summary)
                    && beh.is_none_or(|b| !b.may_panic && !b.may_abort)
            } else {
                false
            };
            pure_fn
                && args.iter().all(|a| {
                    a.mode == Mode::Plain
                        && is_observationally_pure_expr(typed, analysis, ast, a.value)
                })
        }
        _ => false,
    }
}

fn is_intrinsic_call(typed: &TypedProgram, ast: &Ast, callee: ExprId, want: Intrinsic) -> bool {
    let Expr::Path(p) = &ast.expr(callee).value else {
        return false;
    };
    typed
        .hir
        .resolve(p.span)
        .and_then(|r| r.definition())
        .is_some_and(|id| typed.hir.intrinsic(id) == Some(want))
}

fn is_noop_derive_body(ast: &Ast, body: ExprId) -> bool {
    match &ast.expr(body).value {
        Expr::Unit => true,
        Expr::Block {
            statements,
            helpers,
        } => statements.is_empty() && helpers.is_empty(),
        _ => false,
    }
}

fn scope_may_dispatch_dynamically(typed: &TypedProgram, ast: &Ast, scope: Span) -> bool {
    for node in ast.expressions() {
        if node.span.start < scope.start || node.span.end > scope.end {
            continue;
        }
        if let Expr::Call { callee, .. } = &node.value {
            if let Some(Ty::Callable(c)) = typed.types.get(&ast.expr(*callee).span)
                && (c.open_effects
                    || !c.effect_vars.is_empty()
                    || c.has_open_effect_param()
                    || !c.effects.is_empty())
            {
                return true;
            }
            if is_intrinsic_call(typed, ast, *callee, Intrinsic::UnwindCtl)
                || is_intrinsic_call(typed, ast, *callee, Intrinsic::ResumeCtl)
            {
                return true;
            }
        }
        if matches!(
            node.value,
            Expr::If { is_meta: true, .. } | Expr::Match { is_meta: true, .. }
        ) {
            return true;
        }
    }
    false
}

fn format_witness(steps: &[WitnessStep]) -> Option<String> {
    if steps.is_empty() {
        return None;
    }
    let parts: Vec<String> = steps
        .iter()
        .filter_map(|s| {
            if let Some(call) = &s.call {
                Some(call.clone())
            } else if let Some(cause) = s.cause {
                Some(cause.as_str().to_owned())
            } else {
                s.detail.clone()
            }
        })
        .collect();
    (!parts.is_empty()).then(|| parts.join(" -> "))
}
