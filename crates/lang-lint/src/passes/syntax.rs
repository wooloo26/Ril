//! Syntax/CST/AST lint pass: runs even when later HIR/type stages fail.

use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::{
    directive::is_lint_directive_comment,
    lexer::{Kind, Word, is_canonical_word, word_kind},
    syntax::{
        Ast, Expr, ExprId, GenericArg, Import, ImportTarget, Name, Pattern, StmtId, StmtKind, Type,
        TypeId, Visibility,
    },
};

use crate::{LintContext, registry};

pub fn run(ctx: &mut LintContext<'_>) {
    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(data) = ctx.syntax_files.get(&file_id) else {
            continue;
        };
        let ast = data.ast.clone();
        let tokens = &data.lexed.tokens;
        let src = ctx.source_text(file_id);

        check_import_order(ctx, file_id, &ast, src);
        for &item in &ast.items {
            walk_stmt(ctx, file_id, &ast, tokens, src, item, true, 0);
        }
    }
}

fn check_import_order(ctx: &mut LintContext<'_>, file_id: FileId, ast: &Ast, src: &str) {
    if !ctx.may_fire(&registry::IMPORT_ORDER) {
        return;
    }
    // Check contiguous runs of top-level `use` statements of identical visibility that have no
    // intervening blank lines or section comments.
    let mut run: Vec<(StmtId, Span, Import, Visibility)> = Vec::new();
    let flush_run = |ctx: &mut LintContext<'_>,
                     run: &mut Vec<(StmtId, Span, Import, Visibility)>| {
        if run.len() < 2 {
            run.clear();
            return;
        }
        let keys: Vec<(u8, String)> = run
            .iter()
            .map(|(_, _, imp, _)| import_sort_key(imp))
            .collect();
        let mut sorted_indices: Vec<usize> = (0..run.len()).collect();
        sorted_indices.sort_by(|&a, &b| keys.get(a).cmp(&keys.get(b)));
        if sorted_indices.iter().enumerate().any(|(i, &idx)| i != idx)
            && let (Some(first), Some(last)) = (run.first(), run.last())
        {
            let full_span = first.1.join(last.1);
            let mut reordered = String::new();
            for (pos, &idx) in sorted_indices.iter().enumerate() {
                if pos > 0 {
                    reordered.push('\n');
                }
                if let Some((_, sp, _, _)) = run.get(idx)
                    && let Some(line) = src.get(sp.start..sp.end)
                {
                    reordered.push_str(line);
                }
            }
            let fix = Fix {
                id: format!("import_order:{}:{}", file_id.0, full_span.start),
                title: "Sort `use` imports canonically".to_owned(),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: true,
                edits: vec![TextEdit::new(full_span, reordered)],
                delta: None,
            };
            ctx.report(
                &registry::IMPORT_ORDER,
                full_span,
                "top-level `use` imports are not canonically ordered (`std/` → deps → `pkg/`)",
            )
            .with_fix(fix);
        }
        run.clear();
    };

    for &stmt_id in &ast.items {
        let spanned = ast.stmt(stmt_id);
        if let StmtKind::Import(imp) = &spanned.value.kind
            && spanned.value.attrs.is_empty()
        {
            let can_continue = run.last().is_some_and(|(_, prev_span, _, prev_vis)| {
                *prev_vis == spanned.value.visibility
                    && !has_blank_or_comment(src, prev_span.end, spanned.span.start)
            });
            if !can_continue {
                flush_run(ctx, &mut run);
            }
            run.push((stmt_id, spanned.span, imp.clone(), spanned.value.visibility));
        } else {
            flush_run(ctx, &mut run);
        }
    }
    flush_run(ctx, &mut run);
}

fn import_sort_key(imp: &Import) -> (u8, String) {
    let mut path = String::new();
    let group = if let Some(file) = &imp.file {
        for (i, seg) in file.iter().enumerate() {
            if i > 0 {
                path.push('/');
            }
            path.push_str(&seg.value);
        }
        match file.first().map(|s| s.value.as_str()) {
            Some("std") => 0,
            Some("pkg") => 2,
            _ => 1,
        }
    } else {
        3
    };
    for m in &imp.modules {
        if !path.is_empty() {
            path.push_str("::");
        }
        path.push_str(&m.value);
    }
    (group, path)
}

fn has_blank_or_comment(src: &str, start: usize, end: usize) -> bool {
    let Some(between) = src.get(start..end) else {
        return true;
    };
    if between.contains("--") {
        return true;
    }
    between.bytes().filter(|&b| b == b'\n').count() >= 2
}

#[allow(clippy::too_many_arguments)]
fn walk_stmt(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    tokens: &[lang_syntax::lexer::Token],
    src: &str,
    stmt_id: StmtId,
    is_module_level: bool,
    nesting: usize,
) {
    let spanned = ast.stmt(stmt_id);
    let span = spanned.span;
    let stmt = &spanned.value;

    // `missing_doc_comment` on pub declarations (ignoring `-- lint:` and `meta(...)`).
    if stmt.visibility == Visibility::Public
        && matches!(
            stmt.kind,
            StmtKind::Function(_)
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::Sub { .. }
        )
        && ctx.may_fire(&registry::MISSING_DOC_COMMENT)
        && !has_doc_comment_above(src, span.start)
    {
        ctx.report(
            &registry::MISSING_DOC_COMMENT,
            span,
            "public declaration is missing a leading `--` documentation comment",
        );
    }

    match &stmt.kind {
        StmtKind::Function(fun) => {
            check_decl_name(ctx, &fun.name, Word::Value);
            for g in &fun.generics {
                if !g.is_effect && g.name.value != "_" {
                    let expected = if word_kind(&g.name.value) == Some(Word::Value) {
                        Word::Value
                    } else {
                        Word::Pascal
                    };
                    check_decl_name(ctx, &g.name, expected);
                }
                for &b in &g.bound {
                    walk_type(ctx, file_id, ast, src, b);
                }
                check_guard_paths(ctx, file_id, ast, src, g.name.span, &g.guards);
            }
            for p in &fun.signature.params {
                if let Some(name) = &p.name
                    && name.value != "_"
                {
                    check_decl_name(ctx, name, Word::Value);
                }
                if let Some(ty) = p.ty {
                    walk_type(ctx, file_id, ast, src, ty);
                }
                let guard_span =
                    p.ty.map(|t| ast.ty(t).span)
                        .or_else(|| p.name.as_ref().map(|n| n.span))
                        .unwrap_or(span);
                check_guard_paths(ctx, file_id, ast, src, guard_span, &p.guards);
                if let Some(def) = p.default {
                    walk_expr(ctx, file_id, ast, tokens, src, def, nesting);
                }
            }
            if let Some(res) = fun.signature.result {
                walk_type(ctx, file_id, ast, src, res);
            }
            let res_guard_span = fun
                .signature
                .result
                .map(|r| ast.ty(r).span)
                .unwrap_or(fun.signature.arrow_span);
            check_guard_paths(
                ctx,
                file_id,
                ast,
                src,
                res_guard_span,
                &fun.signature.guards,
            );
            for &h in &fun.helpers {
                walk_stmt(ctx, file_id, ast, tokens, src, h, false, nesting);
            }
            if let Some(body_id) = fun.body {
                let body_span = ast.expr(body_id).span;
                let lines = src
                    .get(body_span.start..body_span.end)
                    .map_or(0, |s| s.lines().count());
                if lines > ctx.config.options.max_lines && ctx.may_fire(&registry::LARGE_FUNCTION) {
                    ctx.report(
                        &registry::LARGE_FUNCTION,
                        fun.name.span,
                        format!(
                            "function `{}` spans {lines} lines (max configured: {})",
                            fun.name.value, ctx.config.options.max_lines
                        ),
                    )
                    .with_help("consider extracting `where` helper functions");
                }
                if ctx.may_fire(&registry::DEEP_NESTING) {
                    let mut stack = Vec::new();
                    check_deep_nesting_expr(ctx, ast, body_id, 0, &mut stack);
                }
                if ctx.may_fire(&registry::COGNITIVE_COMPLEXITY) {
                    check_fn_cognitive_complexity(
                        ctx,
                        ast,
                        src,
                        fun.name.span,
                        &fun.name.value,
                        body_id,
                    );
                }
                walk_expr(ctx, file_id, ast, tokens, src, body_id, 0);
            }
        }
        StmtKind::Type(decl) => {
            check_decl_name(ctx, &decl.name, Word::Pascal);
            for g in &decl.generics {
                if !g.is_effect && g.name.value != "_" {
                    let expected = if word_kind(&g.name.value) == Some(Word::Value) {
                        Word::Value
                    } else {
                        Word::Pascal
                    };
                    check_decl_name(ctx, &g.name, expected);
                }
                for &b in &g.bound {
                    walk_type(ctx, file_id, ast, src, b);
                }
                check_guard_paths(ctx, file_id, ast, src, g.name.span, &g.guards);
            }
            check_guard_paths(ctx, file_id, ast, src, decl.name.span, &decl.guards);
            match &decl.definition {
                lang_syntax::syntax::TypeDefinition::Data(t) => {
                    if decl.kind != lang_syntax::syntax::TypeKind::Alias
                        && ctx.may_fire(&registry::REDUNDANT_NOMINAL_INVARIANT_SYNTAX)
                    {
                        check_redundant_nominal_invariant_syntax(ctx, file_id, ast, src, *t, span);
                    }
                    walk_type(ctx, file_id, ast, src, *t);
                }
                lang_syntax::syntax::TypeDefinition::Function(params, e) => {
                    for g in params {
                        if g.name.value != "_" {
                            let expected = if word_kind(&g.name.value) == Some(Word::Value) {
                                Word::Value
                            } else {
                                Word::Pascal
                            };
                            check_decl_name(ctx, &g.name, expected);
                        }
                        for &b in &g.bound {
                            walk_type(ctx, file_id, ast, src, b);
                        }
                        check_guard_paths(ctx, file_id, ast, src, g.name.span, &g.guards);
                    }
                    walk_expr(ctx, file_id, ast, tokens, src, *e, 0);
                }
                lang_syntax::syntax::TypeDefinition::Sum(variants) => {
                    for v in variants {
                        if let lang_syntax::syntax::Variant::Constructor { name, payload, .. } = v {
                            check_decl_name(ctx, name, Word::Pascal);
                            if let Some(tys) = payload {
                                for &t in tys {
                                    walk_type(ctx, file_id, ast, src, t);
                                }
                            }
                        }
                    }
                }
                lang_syntax::syntax::TypeDefinition::BuiltinFunction(_, ret) => {
                    walk_type(ctx, file_id, ast, src, *ret);
                }
                lang_syntax::syntax::TypeDefinition::Opaque => {}
            }
        }
        StmtKind::Effect {
            name, operations, ..
        } => {
            check_decl_name(ctx, name, Word::Pascal);
            for &op in operations {
                walk_stmt(ctx, file_id, ast, tokens, src, op, false, 0);
            }
        }
        StmtKind::Sub { name, items } => {
            check_decl_name(ctx, name, Word::Pascal);
            for &item in items {
                walk_stmt(ctx, file_id, ast, tokens, src, item, true, 0);
            }
        }
        StmtKind::Import(imp) => {
            if is_module_level
                && matches!(imp.target, ImportTarget::Glob)
                && ctx.may_fire(&registry::GLOB_IMPORT)
            {
                ctx.report(
                    &registry::GLOB_IMPORT,
                    span,
                    "module-level wildcard `use ...::*` risks name collisions",
                )
                .with_help("prefer explicit `use M::(a, b)` imports");
            }
        }
        StmtKind::Resource(_) => {}
        StmtKind::Binding(binding) => {
            let lang_syntax::syntax::Binding {
                pattern,
                ty,
                guards,
                value,
                fallback,
                is_meta,
                ..
            } = binding.as_ref();
            if *is_meta {
                if let Pattern::Binding(_, name) = &ast.pattern(*pattern).value {
                    check_decl_name(ctx, name, Word::Constant);
                }
            } else {
                walk_pattern(ctx, file_id, ast, src, *pattern);
            }
            if let Some(t) = ty {
                walk_type(ctx, file_id, ast, src, *t);
            }
            check_guard_paths(ctx, file_id, ast, src, span, guards);
            if let Some(v) = value {
                walk_expr(ctx, file_id, ast, tokens, src, *v, nesting);
            }
            if let Some(fb) = fallback {
                walk_expr(ctx, file_id, ast, tokens, src, *fb, nesting + 1);
            }
        }
        StmtKind::Defer(e) => {
            let expr = &ast.expr(*e).value;
            let is_empty = match expr {
                Expr::Unit => true,
                Expr::Block {
                    statements,
                    helpers,
                } => statements.is_empty() && helpers.is_empty(),
                _ => false,
            };
            if is_empty && ctx.may_fire(&registry::SUSPICIOUS_EMPTY_DEFER) {
                let fix = Fix {
                    id: format!("suspicious_empty_defer:{}:{}", file_id.0, span.start),
                    title: "Remove empty `defer` statement".to_owned(),
                    safety: FixSafety::Unsafe,
                    kind: FixKind::Lint,
                    is_preferred: false,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(span, "")],
                    delta: None,
                };
                ctx.report(
                    &registry::SUSPICIOUS_EMPTY_DEFER,
                    span,
                    "empty `defer` statement performs no cleanup",
                )
                .with_fix(fix);
            }
            walk_expr(ctx, file_id, ast, tokens, src, *e, nesting);
        }
        StmtKind::With(h) => {
            walk_expr(ctx, file_id, ast, tokens, src, h.value, nesting);
        }
        StmtKind::WithExpr { expr, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *expr, nesting);
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, file_id, ast, tokens, src, *e, nesting);
        }
        StmtKind::Error => {}
    }
}

fn walk_type(ctx: &mut LintContext<'_>, file_id: FileId, ast: &Ast, src: &str, ty_id: TypeId) {
    let spanned = ast.ty(ty_id);
    let span = spanned.span;
    match &spanned.value {
        Type::Named(path) => {
            if path.segments.len() == 1
                && let Some(seg) = path.segments.first()
                && ctx.may_fire(&registry::NON_CANONICAL_FALLIBLE_TYPE)
            {
                let is_prelude_std = |expected: lang_hir::StdType| {
                    ctx.hir.is_none_or(|hir| {
                        hir.resolve(path.span)
                            .and_then(lang_hir::Resolution::definition)
                            .is_some_and(|id| hir.std_type(id) == Some(expected))
                    })
                };
                if seg.name.value == "Option"
                    && seg.arguments.len() == 1
                    && is_prelude_std(lang_hir::StdType::Option)
                    && let Some(GenericArg::Type(inner)) = seg.arguments.first()
                {
                    let inner_txt = src
                        .get(ast.ty(*inner).span.start..ast.ty(*inner).span.end)
                        .unwrap_or("");
                    if !inner_txt.is_empty() {
                        let fix = Fix {
                            id: format!("non_canonical_fallible_type:{}:{}", file_id.0, span.start),
                            title: format!("Replace with `?{inner_txt}`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(span, format!("?{inner_txt}"))],
                            delta: None,
                        };
                        ctx.report(
                            &registry::NON_CANONICAL_FALLIBLE_TYPE,
                            span,
                            "prefer idiomatic `?T` shorthand over `Option<T>`",
                        )
                        .with_fix(fix);
                    }
                } else if seg.name.value == "Result"
                    && seg.arguments.len() == 2
                    && is_prelude_std(lang_hir::StdType::Result)
                    && let (Some(GenericArg::Type(ok)), Some(GenericArg::Type(err))) =
                        (seg.arguments.first(), seg.arguments.get(1))
                {
                    let ok_txt = src
                        .get(ast.ty(*ok).span.start..ast.ty(*ok).span.end)
                        .unwrap_or("");
                    let err_txt = src
                        .get(ast.ty(*err).span.start..ast.ty(*err).span.end)
                        .unwrap_or("");
                    if !ok_txt.is_empty() && !err_txt.is_empty() {
                        let fix = Fix {
                            id: format!("non_canonical_fallible_type:{}:{}", file_id.0, span.start),
                            title: format!("Replace with `!<{ok_txt}, {err_txt}>`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(span, format!("!<{ok_txt}, {err_txt}>"))],
                            delta: None,
                        };
                        ctx.report(
                            &registry::NON_CANONICAL_FALLIBLE_TYPE,
                            span,
                            "prefer idiomatic `!<T, E>` shorthand over `Result<T, E>`",
                        )
                        .with_fix(fix);
                    }
                }
            }
            for seg in &path.segments {
                for arg in &seg.arguments {
                    if let GenericArg::Type(t) = arg {
                        walk_type(ctx, file_id, ast, src, *t);
                    }
                }
            }
        }
        Type::Tuple(elems) => {
            for (_, t) in elems {
                walk_type(ctx, file_id, ast, src, *t);
            }
        }
        Type::Array(_, t) | Type::Option(t) => walk_type(ctx, file_id, ast, src, *t),
        Type::Map(k, _, v) | Type::Result(k, v) => {
            walk_type(ctx, file_id, ast, src, *k);
            walk_type(ctx, file_id, ast, src, *v);
        }
        Type::Record { fields, .. } => {
            for f in fields {
                check_decl_name(ctx, &f.name, Word::Value);
                walk_type(ctx, file_id, ast, src, f.ty);
            }
        }
        Type::Mapped { field, .. } => walk_type(ctx, file_id, ast, src, *field),
        Type::Callable(sig) => {
            for p in &sig.params {
                if let Some(t) = p.ty {
                    walk_type(ctx, file_id, ast, src, t);
                }
                check_guard_paths(ctx, file_id, ast, src, span, &p.guards);
            }
            if let Some(res) = sig.result {
                walk_type(ctx, file_id, ast, src, res);
            }
            check_guard_paths(ctx, file_id, ast, src, span, &sig.guards);
        }
        Type::TypeFn { params, result, .. } => {
            if ctx.may_fire(&registry::EXCESSIVE_HIGHER_ORDER_TYPE_FN)
                && type_fn_order(ast, ty_id) >= 3
            {
                ctx.report(
                    &registry::EXCESSIVE_HIGHER_ORDER_TYPE_FN,
                    span,
                    "higher-order `type(...) -> ...` signature nests beyond 2nd order",
                )
                .with_help("flatten the static abstraction or extract named `type` aliases");
                // Do not emit duplicate warnings on nested sub-TypeFn nodes.
                return;
            }
            for &p in params {
                walk_type(ctx, file_id, ast, src, p);
            }
            walk_type(ctx, file_id, ast, src, *result);
        }
        Type::Refined(base, preds) => {
            if preds.len() > 3 && ctx.may_fire(&registry::COMPLEX_REFINEMENT_CHAIN) {
                ctx.report(
                    &registry::COMPLEX_REFINEMENT_CHAIN,
                    span,
                    format!(
                        "refinement chain stacks {} `|>` predicates on a single slot",
                        preds.len()
                    ),
                )
                .with_help("extract a named semantic `type` alias or predicate for readability");
            }
            if let Some(b) = base {
                walk_type(ctx, file_id, ast, src, *b);
            }
            for pred in preds {
                if let lang_syntax::syntax::RefinementPred::Named(path) = pred {
                    check_predicate_path_args(ctx, file_id, ast, src, path);
                }
            }
        }
        Type::SizedArray { elem, .. } => walk_type(ctx, file_id, ast, src, *elem),
        Type::Project { base, .. } => walk_type(ctx, file_id, ast, src, *base),
        Type::TypeSet(members) => {
            for &m in members {
                walk_type(ctx, file_id, ast, src, m);
            }
        }
        _ => {}
    }
}

fn check_predicate_path_args(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    path: &lang_syntax::syntax::Path,
) {
    for seg in &path.segments {
        for arg in &seg.arguments {
            match arg {
                GenericArg::Type(t) => walk_type(ctx, file_id, ast, src, *t),
                GenericArg::Value(expr_id) => {
                    if matches!(ast.expr(*expr_id).value, Expr::Closure { .. })
                        && ctx.may_fire(&registry::REDUNDANT_INLINE_PREDICATE)
                    {
                        ctx.report(
                            &registry::REDUNDANT_INLINE_PREDICATE,
                            ast.expr(*expr_id).span,
                            "inline anonymous lambda predicate inside static proof reduces readability and reuse",
                        )
                        .with_help("extract a named `type Pred = \\... -> ...` predicate or use a direct range");
                    }
                }
                GenericArg::Effect(..) | GenericArg::Mode(_) => {}
            }
        }
    }
}

fn check_guard_paths(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    fallback_span: Span,
    guards: &[lang_syntax::syntax::Path],
) {
    if guards.len() > 3 && ctx.may_fire(&registry::COMPLEX_REFINEMENT_CHAIN) {
        let chain_span = guards
            .first()
            .zip(guards.last())
            .map_or(fallback_span, |(first, last)| first.span.join(last.span));
        ctx.report(
            &registry::COMPLEX_REFINEMENT_CHAIN,
            chain_span,
            format!(
                "refinement chain stacks {} `|>` predicates on a single slot",
                guards.len()
            ),
        )
        .with_help("extract a named semantic `type` alias or predicate for readability");
    }
    for path in guards {
        check_predicate_path_args(ctx, file_id, ast, src, path);
    }
}

fn type_fn_order(ast: &Ast, ty_id: TypeId) -> usize {
    match &ast.ty(ty_id).value {
        Type::TypeFn { params, result, .. } => {
            let max_param = params
                .iter()
                .map(|&p| type_fn_order(ast, p))
                .max()
                .unwrap_or(0);
            let res_order = type_fn_order(ast, *result);
            1 + max_param.max(res_order)
        }
        Type::Refined(Some(base), _) => type_fn_order(ast, *base),
        _ => 0,
    }
}

fn check_redundant_nominal_invariant_syntax(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    data_ty: TypeId,
    decl_span: Span,
) {
    let Type::Refined(Some(base_id), preds) = &ast.ty(data_ty).value else {
        return;
    };
    let [
        lang_syntax::syntax::RefinementPred::Range {
            span: range_span, ..
        },
    ] = preds.as_slice()
    else {
        return;
    };
    let base_node = ast.ty(*base_id);
    let Type::Named(base_path) = &base_node.value else {
        return;
    };
    let is_prim_num = base_path.segments.len() == 1
        && base_path.segments.first().is_some_and(|s| {
            matches!(s.name.value.as_str(), "int" | "f64") && s.arguments.is_empty()
        });
    if !is_prim_num {
        return;
    }
    let Some(range_txt) = src.get(range_span.start..range_span.end) else {
        return;
    };
    let Some(between) = src.get(base_node.span.end..range_span.start) else {
        return;
    };
    if !between.contains(')') {
        return;
    }
    let replace_span = Span::new(file_id, base_node.span.start, range_span.end);
    let fix = Fix {
        id: format!(
            "redundant_nominal_invariant_syntax:{}:{}",
            file_id.0, decl_span.start
        ),
        title: format!("Simplify payload to `({range_txt})`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(replace_span, format!("{range_txt})"))],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_NOMINAL_INVARIANT_SYNTAX,
        replace_span,
        format!("redundant base type before `|> {range_txt}`; write the range directly inside the payload"),
    )
    .with_help(format!("replace `(...) |> {range_txt}` with `({range_txt})`"))
    .with_fix(fix);
}

fn walk_pattern(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    _src: &str,
    pat_id: lang_syntax::syntax::PatternId,
) {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) => {
            check_decl_name(ctx, name, Word::Value);
        }
        Pattern::RangeBind { lo, hi, .. } => {
            check_decl_name(ctx, lo, Word::Value);
            check_decl_name(ctx, hi, Word::Value);
        }
        Pattern::Rest(Some(name)) => {
            check_decl_name(ctx, name, Word::Value);
        }
        Pattern::TypeBinding(name) => {
            check_decl_name(ctx, name, Word::Pascal);
        }
        Pattern::Record { fields, .. } => {
            for f in fields {
                if let Some(inner_pat) = f.pattern
                    && let Pattern::Binding(st, inner_name) = &ast.pattern(inner_pat).value
                    && !st.variable
                    && st.mode == lang_syntax::syntax::Mode::Plain
                    && inner_name.value == f.name.value
                    && ctx.may_fire(&registry::PREFER_SHORTHAND_RECORD)
                {
                    let field_span = f.name.span.join(inner_name.span);
                    let fix = Fix {
                        id: format!("prefer_shorthand_record:{}:{}", file_id.0, field_span.start),
                        title: format!("Use shorthand record pattern `{}`", f.name.value),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(field_span, f.name.value.clone())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::PREFER_SHORTHAND_RECORD,
                        field_span,
                        format!(
                            "record pattern `{0}: {0}` can be shortened to `{0}`",
                            f.name.value
                        ),
                    )
                    .with_fix(fix);
                }
                if let Some(p) = f.pattern {
                    walk_pattern(ctx, file_id, ast, _src, p);
                }
            }
        }
        Pattern::Or(ps) | Pattern::Tuple(ps) | Pattern::Wrap(_, ps) => {
            for &p in ps {
                walk_pattern(ctx, file_id, ast, _src, p);
            }
        }
        Pattern::Slice { elements, .. } => {
            for &p in elements {
                walk_pattern(ctx, file_id, ast, _src, p);
            }
        }
        Pattern::Constructor(_, Some(ps)) => {
            for &p in ps {
                walk_pattern(ctx, file_id, ast, _src, p);
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            walk_pattern(ctx, file_id, ast, _src, *binding);
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn walk_expr(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    tokens: &[lang_syntax::lexer::Token],
    src: &str,
    expr_id: ExprId,
    nesting: usize,
) {
    let spanned = ast.expr(expr_id);
    let span = spanned.span;

    match &spanned.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements {
                walk_stmt(ctx, file_id, ast, tokens, src, s, false, nesting);
            }
            for &h in helpers {
                walk_stmt(ctx, file_id, ast, tokens, src, h, false, nesting);
            }
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            for h in handlers {
                walk_expr(ctx, file_id, ast, tokens, src, h.value, nesting);
            }
            for &s in statements {
                walk_stmt(ctx, file_id, ast, tokens, src, s, false, nesting + 1);
            }
            for &h in helpers {
                walk_stmt(ctx, file_id, ast, tokens, src, h, false, nesting);
            }
        }
        Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } => {
            let next_nesting = nesting + 1;
            if !*is_meta
                && let Some(no_id) = no
                && ctx.may_fire(&registry::PREFER_MATCH_OVER_IF_CHAIN)
                && let Expr::Block {
                    statements,
                    helpers,
                } = &ast.expr(*no_id).value
                && helpers.is_empty()
                && statements.len() == 1
                && let Some(&only) = statements.first()
                && let StmtKind::Expr(inner) = ast.stmt(only).value.kind
                && matches!(ast.expr(inner).value, Expr::If { is_meta: false, .. })
            {
                ctx.report(
                    &registry::PREFER_MATCH_OVER_IF_CHAIN,
                    span,
                    "nested `if ... else { if ... }` chain can be flattened into `match { ... }`",
                )
                .with_help("use `match { cond1 -> ...; cond2 -> ...; _ -> ... }`");
            }
            if let Some(c) = condition.as_single_expr() {
                check_redundant_parens_on(ctx, file_id, ast, src, c, "if condition");
                walk_expr(ctx, file_id, ast, tokens, src, c, nesting);
            } else {
                for item in &condition.items {
                    match item {
                        lang_syntax::syntax::ConditionItem::Expr(c) => {
                            walk_expr(ctx, file_id, ast, tokens, src, *c, nesting);
                        }
                        lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
                            walk_pattern(ctx, file_id, ast, src, *pattern);
                        }
                    }
                }
            }
            walk_expr(ctx, file_id, ast, tokens, src, *yes, next_nesting);
            if let Some(n) = no {
                walk_expr(ctx, file_id, ast, tokens, src, *n, next_nesting);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
        } => {
            let next_nesting = nesting + 1;
            for init in inits {
                walk_expr(ctx, file_id, ast, tokens, src, init.value, nesting);
                walk_pattern(ctx, file_id, ast, src, init.pattern);
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, file_id, ast, tokens, src, h, false, next_nesting);
            }
            walk_expr(ctx, file_id, ast, tokens, src, *body, next_nesting);
            if let Some(exit) = exit {
                walk_expr(ctx, file_id, ast, tokens, src, *exit, next_nesting);
            }
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, file_id, ast, tokens, src, arg.value, nesting);
            }
        }
        Expr::Match { value, arms, .. } => {
            let next_nesting = nesting + 1;
            check_redundant_parens_on(ctx, file_id, ast, src, *value, "match scrutinee");
            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
            for arm in arms {
                walk_pattern(ctx, file_id, ast, src, arm.pattern);
                if ctx.may_fire(&registry::LARGE_MATCH_ARM) {
                    let body_span = ast.expr(arm.body).span;
                    let arm_lines = src
                        .get(body_span.start..body_span.end)
                        .map_or(0, |s| s.lines().count());
                    if arm_lines > ctx.config.options.max_match_arm_lines {
                        ctx.report(
                            &registry::LARGE_MATCH_ARM,
                            ast.pattern(arm.pattern).span.join(body_span),
                            format!(
                                "match arm spans {arm_lines} lines (max configured: {})",
                                ctx.config.options.max_match_arm_lines
                            ),
                        )
                        .with_help(
                            "extract arm body into a `where` helper: `Pat(x) -> handle_pat(x)`",
                        );
                    }
                }
                if let Some(g) = &arm.guard {
                    for item in &g.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(c) => {
                                walk_expr(ctx, file_id, ast, tokens, src, *c, next_nesting);
                            }
                            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                                walk_expr(ctx, file_id, ast, tokens, src, *value, next_nesting);
                                walk_pattern(ctx, file_id, ast, src, *pattern);
                            }
                        }
                    }
                }
                walk_expr(ctx, file_id, ast, tokens, src, arm.body, next_nesting);
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            let next_nesting = nesting + 1;
            for &h in helpers {
                walk_stmt(ctx, file_id, ast, tokens, src, h, false, next_nesting);
            }
            for arm in arms {
                if ctx.may_fire(&registry::LARGE_MATCH_ARM) {
                    let body_id = match arm {
                        lang_syntax::syntax::GuardArm::Cond { body, .. }
                        | lang_syntax::syntax::GuardArm::Wildcard(body) => *body,
                    };
                    let body_span = ast.expr(body_id).span;
                    let arm_lines = src
                        .get(body_span.start..body_span.end)
                        .map_or(0, |s| s.lines().count());
                    if arm_lines > ctx.config.options.max_match_arm_lines {
                        ctx.report(
                            &registry::LARGE_MATCH_ARM,
                            body_span,
                            format!(
                                "match arm spans {arm_lines} lines (max configured: {})",
                                ctx.config.options.max_match_arm_lines
                            ),
                        )
                        .with_help(
                            "extract arm body into a `where` helper: `cond -> handle_case(...)`",
                        );
                    }
                }
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(c) => {
                                    walk_expr(ctx, file_id, ast, tokens, src, *c, next_nesting);
                                }
                                lang_syntax::syntax::ConditionItem::Let {
                                    pattern, value, ..
                                } => {
                                    walk_expr(ctx, file_id, ast, tokens, src, *value, next_nesting);
                                    walk_pattern(ctx, file_id, ast, src, *pattern);
                                }
                            }
                        }
                        walk_expr(ctx, file_id, ast, tokens, src, *body, next_nesting);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, file_id, ast, tokens, src, *body, next_nesting);
                    }
                }
            }
        }
        Expr::Transfer {
            kind: lang_syntax::syntax::Transfer::Return,
            value: Some(v),
        } => {
            check_redundant_parens_on(ctx, file_id, ast, src, *v, "return expression");
            walk_expr(ctx, file_id, ast, tokens, src, *v, nesting);
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(val_id) = f.value {
                    if let Expr::Path(path) = &ast.expr(val_id).value
                        && path.segments.len() == 1
                        && let Some(seg) = path.segments.first()
                        && seg.arguments.is_empty()
                        && seg.name.value == f.name.value
                        && ctx.may_fire(&registry::PREFER_SHORTHAND_RECORD)
                    {
                        let field_span = f.name.span.join(ast.expr(val_id).span);
                        let fix = Fix {
                            id: format!(
                                "prefer_shorthand_record:{}:{}",
                                file_id.0, field_span.start
                            ),
                            title: format!("Use shorthand field `{}`", f.name.value),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(field_span, f.name.value.clone())],
                            delta: None,
                        };
                        ctx.report(
                            &registry::PREFER_SHORTHAND_RECORD,
                            field_span,
                            format!(
                                "record field `{0}: {0}` can be shortened to `{0}`",
                                f.name.value
                            ),
                        )
                        .with_fix(fix);
                    }
                    walk_expr(ctx, file_id, ast, tokens, src, val_id, nesting);
                }
            }
        }
        Expr::Call { callee, args } => {
            // `redundant_trailing_parens`: `f() \x -> ...` → `f \x -> ...`
            if args.len() == 1
                && let Some(only) = args.first()
                && only.name.is_none()
                && matches!(
                    ast.expr(only.value).value,
                    Expr::Closure { .. } | Expr::Accessor(_)
                )
                && ctx.may_fire(&registry::REDUNDANT_TRAILING_PARENS)
            {
                let callee_end = ast.expr(*callee).span.end;
                let closure_start = ast.expr(only.value).span.start;
                if let Some(between) = src.get(callee_end..closure_start)
                    && between.trim() == "()"
                {
                    let parens_span = Span::new(file_id, callee_end, callee_end + 2);
                    if src.get(parens_span.start..parens_span.end) == Some("()") {
                        let fix = Fix {
                            id: format!(
                                "redundant_trailing_parens:{}:{}",
                                file_id.0, parens_span.start
                            ),
                            title: "Remove empty `()` before trailing closure".to_owned(),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(parens_span, "")],
                            delta: None,
                        };
                        ctx.report(
                            &registry::REDUNDANT_TRAILING_PARENS,
                            parens_span,
                            "empty `()` before trailing closure is unnecessary",
                        )
                        .with_fix(fix);
                    }
                }
            }
            walk_expr(ctx, file_id, ast, tokens, src, *callee, nesting);
            for arg in args {
                walk_expr(ctx, file_id, ast, tokens, src, arg.value, nesting);
            }
        }
        Expr::Closure { params, body, .. } => {
            for p in params {
                if let Some(ty) = p.ty {
                    walk_type(ctx, file_id, ast, src, ty);
                }
            }
            // `unnecessary_closure_braces`: `\x -> { e }` → `\x -> e`
            // CRITICAL Ril grammar guard: NEVER fire when next token is `|>` or `?`!
            if ctx.may_fire(&registry::UNNECESSARY_CLOSURE_BRACES)
                && let Expr::Block {
                    statements,
                    helpers,
                } = &ast.expr(*body).value
                && helpers.is_empty()
                && statements.len() == 1
                && let Some(&only_stmt) = statements.first()
                && let StmtKind::Expr(inner_expr) = ast.stmt(only_stmt).value.kind
                && ast.stmt(only_stmt).value.attrs.is_empty()
            {
                let body_span = ast.expr(*body).span;
                let next_tok = next_non_newline_token_text(src, tokens, span.end);
                let followed_by_pipe_or_q = matches!(next_tok, Some("|>" | "?"));
                let body_src = src.get(body_span.start..body_span.end).unwrap_or("");
                if !followed_by_pipe_or_q
                    && !body_src.contains('\n')
                    && !body_src.contains("--")
                    && let Some(inner_src) =
                        src.get(ast.expr(inner_expr).span.start..ast.expr(inner_expr).span.end)
                {
                    let fix = Fix {
                        id: format!(
                            "unnecessary_closure_braces:{}:{}",
                            file_id.0, body_span.start
                        ),
                        title: "Remove unnecessary braces around closure body".to_owned(),
                        safety: FixSafety::Safe,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(body_span, inner_src.to_owned())],
                        delta: None,
                    };
                    ctx.report(
                        &registry::UNNECESSARY_CLOSURE_BRACES,
                        body_span,
                        "single-expression closure body does not need `{ ... }`",
                    )
                    .with_fix(fix);
                }
            }
            walk_expr(ctx, file_id, ast, tokens, src, *body, nesting);
        }
        Expr::Cast { value, target } => {
            walk_type(ctx, file_id, ast, src, *target);
            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
        }
        Expr::Unary { value, .. } | Expr::Meta(value) | Expr::MetaBlock { body: value, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
        }
        Expr::Binary { left, right, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *left, nesting);
            walk_expr(ctx, file_id, ast, tokens, src, *right, nesting);
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
            walk_expr(ctx, file_id, ast, tokens, src, *target, nesting);
        }
        Expr::Member { base, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *base, nesting);
        }
        Expr::Index { base, index, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *base, nesting);
            walk_expr(ctx, file_id, ast, tokens, src, *index, nesting);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                walk_expr(ctx, file_id, ast, tokens, src, *s, nesting);
            }
            if let Some(e) = end {
                walk_expr(ctx, file_id, ast, tokens, src, *e, nesting);
            }
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, file_id, ast, tokens, src, *value, nesting);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, file_id, ast, tokens, src, b, nesting);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, file_id, ast, tokens, src, *t, nesting);
                }
            }
        }
        Expr::Wrap { args, .. } => {
            for arg in args {
                walk_expr(ctx, file_id, ast, tokens, src, arg.value, nesting);
            }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &item in items {
                walk_expr(ctx, file_id, ast, tokens, src, item, nesting);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, file_id, ast, tokens, src, k, nesting);
                walk_expr(ctx, file_id, ast, tokens, src, v, nesting);
            }
        }
        Expr::Interpolated(parts) => {
            for part in parts {
                if let lang_syntax::syntax::StringPart::Interpolation(e) = part {
                    walk_expr(ctx, file_id, ast, tokens, src, *e, nesting);
                }
            }
        }
        _ => {}
    }
}

fn check_redundant_parens_on(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    where_label: &str,
) {
    if !ast.is_grouped(expr_id) || !ctx.may_fire(&registry::REDUNDANT_PARENS) {
        return;
    }
    let span = ast.expr(expr_id).span;
    let Some(raw) = src.get(span.start..span.end) else {
        return;
    };
    // Exclusion 4: never strip multi-line parens (needed for newline continuation).
    if raw.contains('\n') {
        return;
    }
    let Some(inner) = raw.strip_prefix('(').and_then(|s| s.strip_suffix(')')) else {
        return;
    };
    let trimmed = inner.trim();
    if trimmed.is_empty() {
        return;
    }
    let fix = Fix {
        id: format!("redundant_parens:{}:{}", file_id.0, span.start),
        title: "Remove unnecessary parentheses".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(span, trimmed.to_owned())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_PARENS,
        span,
        format!("unnecessary parentheses around {where_label}"),
    )
    .with_fix(fix);
}

fn next_non_newline_token_text<'a>(
    src: &'a str,
    tokens: &[lang_syntax::lexer::Token],
    after_byte: usize,
) -> Option<&'a str> {
    tokens
        .iter()
        .find(|t| t.span.start >= after_byte && !matches!(t.kind, Kind::Newline | Kind::Eof))
        .and_then(|t| src.get(t.span.start..t.span.end))
}

fn has_doc_comment_above(src: &str, decl_start: usize) -> bool {
    let prefix = src.get(..decl_start).unwrap_or("");
    let lines: Vec<&str> = prefix.lines().collect();
    // If decl_start is not at col 0, drop the partial line it sits on.
    let mut idx = if prefix.ends_with('\n') {
        lines.len()
    } else {
        lines.len().saturating_sub(1)
    };
    while idx > 0 {
        idx -= 1;
        let trimmed = lines.get(idx).map_or("", |l| l.trim());
        if trimmed.is_empty() {
            return false;
        }
        if is_lint_directive_comment(trimmed) || trimmed.starts_with("meta(") {
            continue;
        }
        return trimmed.starts_with("--");
    }
    false
}

fn check_decl_name(ctx: &mut LintContext<'_>, name: &Name, expected: Word) {
    if !ctx.may_fire(&registry::NAMING_CONVENTION) {
        return;
    }
    if name.value == "_" || is_canonical_word(&name.value, expected) {
        return;
    }
    let expected_style = match expected {
        Word::Value => "`snake_case`",
        Word::Pascal => "`PascalCase`",
        Word::Constant => "`SCREAMING_SNAKE_CASE`",
        _ => return,
    };
    ctx.report(
        &registry::NAMING_CONVENTION,
        name.span,
        format!(
            "identifier `{}` does not follow canonical {expected_style} naming",
            name.value
        ),
    );
}

fn check_deep_nesting_expr(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    expr_id: ExprId,
    depth: usize,
    stack: &mut Vec<&'static str>,
) {
    let node = ast.expr(expr_id);
    let span = node.span;
    let max_nesting = ctx.config.options.max_nesting;
    match &node.value {
        Expr::If {
            condition, yes, no, ..
        } => {
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        check_deep_nesting_expr(ctx, ast, *e, depth, stack);
                    }
                }
            }
            let next = depth + 1;
            stack.push(if condition.has_let() { "if let" } else { "if" });
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            check_deep_nesting_expr(ctx, ast, *yes, next, stack);
            if let Some(n) = no {
                check_deep_nesting_expr(ctx, ast, *n, next, stack);
            }
            stack.pop();
        }
        Expr::RecurLoop {
            inits, body, exit, ..
        } => {
            for init in inits {
                check_deep_nesting_expr(ctx, ast, init.value, depth, stack);
            }
            let next = depth + 1;
            stack.push("recur");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            check_deep_nesting_expr(ctx, ast, *body, next, stack);
            if let Some(e) = exit {
                check_deep_nesting_expr(ctx, ast, *e, next, stack);
            }
            stack.pop();
        }
        Expr::Match { value, arms, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            let next = depth + 1;
            stack.push("match");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            for arm in arms {
                if let Some(g) = &arm.guard {
                    for item in &g.items {
                        match item {
                            lang_syntax::syntax::ConditionItem::Expr(e)
                            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                check_deep_nesting_expr(ctx, ast, *e, next, stack);
                            }
                        }
                    }
                }
                check_deep_nesting_expr(ctx, ast, arm.body, next, stack);
            }
            stack.pop();
        }
        Expr::GuardMatch { arms, .. } => {
            let next = depth + 1;
            stack.push("match");
            if next > max_nesting {
                report_deep_nesting(ctx, ast, expr_id, next, stack);
                stack.pop();
                return;
            }
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            match item {
                                lang_syntax::syntax::ConditionItem::Expr(e)
                                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                                    check_deep_nesting_expr(ctx, ast, *e, next, stack);
                                }
                            }
                        }
                        check_deep_nesting_expr(ctx, ast, *body, next, stack);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        check_deep_nesting_expr(ctx, ast, *body, next, stack);
                    }
                }
            }
            stack.pop();
        }
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            check_deep_nesting_expr(ctx, ast, v, depth, stack);
                        }
                        if let Some(fb) = binding.fallback {
                            check_deep_nesting_expr(ctx, ast, fb, depth + 1, stack);
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer(e) => {
                        check_deep_nesting_expr(ctx, ast, *e, depth, stack);
                    }
                    StmtKind::With(h) => check_deep_nesting_expr(ctx, ast, h.value, depth, stack),
                    StmtKind::WithExpr { expr, .. } => {
                        check_deep_nesting_expr(ctx, ast, *expr, depth, stack);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => {
            check_deep_nesting_expr(ctx, ast, *body, depth, stack);
        }
        Expr::Call { callee, args } => {
            check_deep_nesting_expr(ctx, ast, *callee, depth, stack);
            for a in args {
                check_deep_nesting_expr(ctx, ast, a.value, depth, stack);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            check_deep_nesting_expr(ctx, ast, *target, depth, stack);
        }
        Expr::Binary { left, right, .. } => {
            check_deep_nesting_expr(ctx, ast, *left, depth, stack);
            check_deep_nesting_expr(ctx, ast, *right, depth, stack);
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. }
        | Expr::Raw(value)
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
        }
        Expr::Index { base, index, .. } => {
            check_deep_nesting_expr(ctx, ast, *base, depth, stack);
            check_deep_nesting_expr(ctx, ast, *index, depth, stack);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                check_deep_nesting_expr(ctx, ast, it, depth, stack);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    check_deep_nesting_expr(ctx, ast, v, depth, stack);
                }
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                check_deep_nesting_expr(ctx, ast, k, depth, stack);
                check_deep_nesting_expr(ctx, ast, v, depth, stack);
            }
        }
        Expr::In { value, target, .. } => {
            check_deep_nesting_expr(ctx, ast, *value, depth, stack);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        check_deep_nesting_expr(ctx, ast, b, depth, stack);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    check_deep_nesting_expr(ctx, ast, *t, depth, stack);
                }
            }
        }
        _ => {
            let _ = span;
        }
    }
}

fn peak_nesting_depth(ast: &Ast, expr_id: ExprId, current: usize) -> usize {
    match &ast.expr(expr_id).value {
        Expr::If { yes, no, .. } => {
            let y = peak_nesting_depth(ast, *yes, current + 1);
            let n = no.map_or(current + 1, |e| peak_nesting_depth(ast, e, current + 1));
            y.max(n)
        }
        Expr::RecurLoop { body, exit, .. } => {
            let b = peak_nesting_depth(ast, *body, current + 1);
            let ex = exit.map_or(current + 1, |e| peak_nesting_depth(ast, e, current + 1));
            b.max(ex)
        }
        Expr::Match { arms, .. } => arms
            .iter()
            .map(|a| peak_nesting_depth(ast, a.body, current + 1))
            .max()
            .unwrap_or(current + 1),
        Expr::GuardMatch { arms, .. } => arms
            .iter()
            .map(|a| match a {
                lang_syntax::syntax::GuardArm::Cond { body, .. }
                | lang_syntax::syntax::GuardArm::Wildcard(body) => {
                    peak_nesting_depth(ast, *body, current + 1)
                }
            })
            .max()
            .unwrap_or(current + 1),
        Expr::Block { statements, .. } | Expr::With { statements, .. } => statements
            .iter()
            .map(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Binding(binding) => {
                    let v = binding
                        .value
                        .map_or(current, |e| peak_nesting_depth(ast, e, current));
                    let f = binding
                        .fallback
                        .map_or(current, |e| peak_nesting_depth(ast, e, current + 1));
                    v.max(f)
                }
                StmtKind::Expr(e) | StmtKind::Defer(e) => peak_nesting_depth(ast, *e, current),
                StmtKind::WithExpr { expr, .. } => peak_nesting_depth(ast, *expr, current),
                _ => current,
            })
            .max()
            .unwrap_or(current),
        Expr::Closure { body, .. } => peak_nesting_depth(ast, *body, current),
        _ => current,
    }
}

fn report_deep_nesting(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    expr_id: ExprId,
    depth: usize,
    stack: &[&'static str],
) {
    let span = ast.expr(expr_id).span;
    let peak = peak_nesting_depth(ast, expr_id, depth.saturating_sub(1));
    let max_nesting = ctx.config.options.max_nesting;
    let chain = stack.join(" > ");
    let peak_note = if peak > depth {
        format!(" (peak depth {peak} in this subtree)")
    } else {
        String::new()
    };
    let help = if stack.contains(&"if let") {
        "flatten with `let ... else` early exits or `if let P = e && cond`: `let Some(x) = opt else { return ... }`"
    } else if stack.iter().filter(|&&k| k == "if").count() >= 2 {
        "flatten with early-exit guards (`if !cond { return ... }`), `&&` `let`-chains, or a guard `match { ... }`"
    } else if stack.contains(&"match") {
        "flatten nested `match` arms using `let ... else`, guard `match { ... }`, or extract a `where` helper function"
    } else {
        "flatten control flow with early exits (`return` / `recur`) or extract a `where` helper function"
    };
    ctx.report(
        &registry::DEEP_NESTING,
        span,
        format!(
            "control-flow nesting depth {depth} exceeds max {max_nesting}{peak_note} [{chain}]"
        ),
    )
    .with_help(help);
}

fn check_fn_cognitive_complexity(
    ctx: &mut LintContext<'_>,
    ast: &Ast,
    src: &str,
    fn_name_span: Span,
    fn_name: &str,
    body_id: ExprId,
) {
    let mut total = 0usize;
    let mut hotspots: Vec<(usize, usize, &'static str)> = Vec::new();
    collect_cognitive(ast, src, body_id, 0, &mut total, &mut hotspots);
    let max_cc = ctx.config.options.max_cognitive_complexity;
    if total > max_cc {
        hotspots.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut builder = ctx.report(
            &registry::COGNITIVE_COMPLEXITY,
            fn_name_span,
            format!(
                "function `{fn_name}` has cognitive complexity {total} (max configured: {max_cc})"
            ),
        );
        for (line, cost, kind) in hotspots.into_iter().take(3) {
            builder = builder.with_note(format!("hotspot at line {line}: +{cost} ({kind})"));
        }
        let _ = builder.with_help(
            "reduce nesting with early exits (`let ... else`, `if !cond { return ... }`) or extract `where` helper functions",
        );
    }
}

fn line_number_at(src: &str, byte_offset: usize) -> usize {
    src.get(..byte_offset).map_or(1, |prefix| {
        prefix.bytes().filter(|&b| b == b'\n').count() + 1
    })
}

fn collect_logical_transitions(
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    parent_op: Option<&str>,
    total: &mut usize,
    hotspots: &mut Vec<(usize, usize, &'static str)>,
) {
    let node = ast.expr(expr_id);
    if let Expr::Binary { op, left, right } = &node.value
        && matches!(op.value.as_str(), "&&" | "||")
    {
        let cur = op.value.as_str();
        if parent_op != Some(cur) {
            *total += 1;
            hotspots.push((line_number_at(src, node.span.start), 1, "boolean operator"));
        }
        collect_logical_transitions(ast, src, *left, Some(cur), total, hotspots);
        collect_logical_transitions(ast, src, *right, Some(cur), total, hotspots);
    }
}

fn collect_cognitive(
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    nesting: usize,
    total: &mut usize,
    hotspots: &mut Vec<(usize, usize, &'static str)>,
) {
    let node = ast.expr(expr_id);
    match &node.value {
        Expr::If {
            condition, yes, no, ..
        } => {
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "if"));
            for item in &condition.items {
                match item {
                    lang_syntax::syntax::ConditionItem::Expr(e) => {
                        collect_logical_transitions(ast, src, *e, None, total, hotspots);
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                    lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                }
            }
            if condition.items.len() > 1 {
                *total += 1;
            }
            collect_cognitive(ast, src, *yes, nesting + 1, total, hotspots);
            if let Some(n) = no {
                *total += 1;
                collect_cognitive(ast, src, *n, nesting + 1, total, hotspots);
            }
        }
        Expr::RecurLoop {
            inits, body, exit, ..
        } => {
            for init in inits {
                collect_cognitive(ast, src, init.value, nesting, total, hotspots);
            }
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "recur"));
            collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
            if let Some(e) = exit {
                collect_cognitive(ast, src, *e, nesting + 1, total, hotspots);
            }
        }
        Expr::Match { value, arms, .. } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
            let cost = 1 + nesting;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "match"));
            for arm in arms {
                if let Some(g) = &arm.guard {
                    *total += 1;
                    for item in &g.items {
                        if let lang_syntax::syntax::ConditionItem::Expr(e) = item {
                            collect_logical_transitions(ast, src, *e, None, total, hotspots);
                        }
                    }
                }
                collect_cognitive(ast, src, arm.body, nesting + 1, total, hotspots);
            }
        }
        Expr::GuardMatch { arms, .. } => {
            // SonarSource-fair GuardMatch scoring: +1+nesting once + +1 per extra conditional arm.
            let extra_arms = arms
                .iter()
                .filter(|a| matches!(a, lang_syntax::syntax::GuardArm::Cond { .. }))
                .count()
                .saturating_sub(1);
            let cost = 1 + nesting + extra_arms;
            *total += cost;
            hotspots.push((line_number_at(src, node.span.start), cost, "guard match"));
            for arm in arms {
                match arm {
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        for item in &condition.items {
                            if let lang_syntax::syntax::ConditionItem::Expr(e) = item {
                                collect_logical_transitions(ast, src, *e, None, total, hotspots);
                            }
                        }
                        collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
                    }
                }
            }
        }
        Expr::Block { statements, .. } | Expr::With { statements, .. } => {
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Binding(binding) => {
                        if let Some(v) = binding.value {
                            collect_cognitive(ast, src, v, nesting, total, hotspots);
                        }
                        if let Some(fb) = binding.fallback {
                            *total += 1;
                            collect_cognitive(ast, src, fb, nesting + 1, total, hotspots);
                        }
                    }
                    StmtKind::Expr(e) | StmtKind::Defer(e) => {
                        collect_cognitive(ast, src, *e, nesting, total, hotspots);
                    }
                    StmtKind::WithExpr { expr, .. } => {
                        collect_cognitive(ast, src, *expr, nesting, total, hotspots);
                    }
                    _ => {}
                }
            }
        }
        Expr::Closure { body, .. } => {
            collect_cognitive(ast, src, *body, nesting + 1, total, hotspots);
        }
        Expr::Call { callee, args } => {
            collect_cognitive(ast, src, *callee, nesting, total, hotspots);
            for a in args {
                collect_cognitive(ast, src, a.value, nesting, total, hotspots);
            }
        }
        Expr::Pipeline { value, target, .. } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
            collect_cognitive(ast, src, *target, nesting, total, hotspots);
        }
        Expr::Binary { left, right, .. } => {
            collect_cognitive(ast, src, *left, nesting, total, hotspots);
            collect_cognitive(ast, src, *right, nesting, total, hotspots);
        }
        Expr::Unary { value, .. }
        | Expr::Cast { value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. }
        | Expr::Raw(value)
        | Expr::Member { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => {
            collect_cognitive(ast, src, *value, nesting, total, hotspots);
        }
        Expr::Index { base, index, .. } => {
            collect_cognitive(ast, src, *base, nesting, total, hotspots);
            collect_cognitive(ast, src, *index, nesting, total, hotspots);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &it in items {
                collect_cognitive(ast, src, it, nesting, total, hotspots);
            }
        }
        _ => {}
    }
}
