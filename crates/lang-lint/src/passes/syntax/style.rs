use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::{
    directive::is_lint_directive_comment,
    lexer::{Kind, Word, is_canonical_constant, is_canonical_word, word_kind},
    syntax::{
        Ast, Expr, ExprId, GenericArg, ImportTarget, Name, Pattern, StmtId, StmtKind, Type, TypeId,
        Visibility,
    },
};

use crate::{LintContext, passes::util::SyntaxEnv, registry};

pub(super) fn walk_stmt(
    ctx: &mut LintContext<'_>,
    env: SyntaxEnv<'_>,
    stmt_id: StmtId,
    is_module_level: bool,
    nesting: usize,
) {
    let SyntaxEnv {
        file_id, ast, src, ..
    } = env;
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
                    walk_type(ctx, file_id, ast, src, b, true);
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
                    walk_type(ctx, file_id, ast, src, ty, false);
                }
                let guard_span =
                    p.ty.map(|t| ast.ty(t).span)
                        .or_else(|| p.name.as_ref().map(|n| n.span))
                        .unwrap_or(span);
                check_guard_paths(ctx, file_id, ast, src, guard_span, &p.guards);
                if let Some(def) = p.default {
                    walk_expr(ctx, env, def, nesting);
                }
            }
            if let Some(res) = fun.signature.result {
                walk_type(ctx, file_id, ast, src, res, false);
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
            check_where_proof_parens(ctx, file_id, ast, src, &fun.signature.where_proofs);
            for &h in &fun.helpers {
                walk_stmt(ctx, env, h, false, nesting);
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
                    super::complexity::check_deep_nesting_expr(ctx, ast, body_id, 0, &mut stack);
                }
                if ctx.may_fire(&registry::COGNITIVE_COMPLEXITY) {
                    super::complexity::check_fn_cognitive_complexity(
                        ctx,
                        ast,
                        src,
                        fun.name.span,
                        &fun.name.value,
                        body_id,
                    );
                }
                walk_expr(ctx, env, body_id, 0);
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
                    walk_type(ctx, file_id, ast, src, b, true);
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
                    walk_type(ctx, file_id, ast, src, *t, false);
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
                            walk_type(ctx, file_id, ast, src, b, false);
                        }
                        check_guard_paths(ctx, file_id, ast, src, g.name.span, &g.guards);
                    }
                    walk_expr(ctx, env, *e, 0);
                }
                lang_syntax::syntax::TypeDefinition::Sum(variants) => {
                    for v in variants {
                        if let lang_syntax::syntax::Variant::Constructor { name, payload, .. } = v {
                            check_decl_name(ctx, name, Word::Pascal);
                            if let Some(tys) = payload {
                                for &t in tys {
                                    walk_type(ctx, file_id, ast, src, t, false);
                                }
                            }
                        }
                    }
                }
                lang_syntax::syntax::TypeDefinition::BuiltinFunction(params, ret) => {
                    for g in params {
                        for &b in &g.bound {
                            walk_type(ctx, file_id, ast, src, b, true);
                        }
                    }
                    walk_type(ctx, file_id, ast, src, *ret, false);
                }
                lang_syntax::syntax::TypeDefinition::Unit
                | lang_syntax::syntax::TypeDefinition::Sealed => {}
            }
        }
        StmtKind::Effect {
            name,
            generics,
            operations,
            ..
        } => {
            check_decl_name(ctx, name, Word::Pascal);
            for g in generics {
                for &b in &g.bound {
                    walk_type(ctx, file_id, ast, src, b, true);
                }
            }
            for &op in operations {
                walk_stmt(ctx, env, op, false, 0);
            }
        }
        StmtKind::EffectAlias { name, generics, .. } => {
            check_decl_name(ctx, name, Word::Pascal);
            for g in generics {
                for &b in &g.bound {
                    walk_type(ctx, file_id, ast, src, b, true);
                }
            }
        }
        StmtKind::Sub { name, items, .. } => {
            check_decl_name(ctx, name, Word::Pascal);
            for &item in items {
                walk_stmt(ctx, env, item, true, 0);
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
                    if is_module_level {
                        check_constant_name(ctx, name);
                    } else {
                        check_decl_name(ctx, name, Word::Value);
                    }
                }
            } else {
                walk_pattern(ctx, file_id, ast, src, *pattern);
            }
            if let Some(t) = ty {
                walk_type(ctx, file_id, ast, src, *t, false);
            }
            check_guard_paths(ctx, file_id, ast, src, span, guards);
            if let Some(v) = value {
                walk_expr(ctx, env, *v, nesting);
            }
            if let Some(fb) = fallback {
                walk_expr(ctx, env, *fb, nesting + 1);
            }
        }
        StmtKind::Defer { body: e, .. } => {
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
            walk_expr(ctx, env, *e, nesting);
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                walk_expr(ctx, env, h.value, nesting);
            }
        }
        StmtKind::WithExpr { expr, .. } => {
            walk_expr(ctx, env, *expr, nesting);
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, env, *e, nesting);
        }
        StmtKind::ForeignUse { items, .. } => {
            for &item in items {
                walk_stmt(ctx, env, item, is_module_level, nesting);
            }
        }
        StmtKind::ModuleForbids(_) | StmtKind::Error => {}
    }
}

fn walk_type(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    ty_id: TypeId,
    in_angle: bool,
) {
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
                    match arg {
                        GenericArg::Type(t) => walk_type(ctx, file_id, ast, src, *t, true),
                        GenericArg::Value(e) => {
                            check_quote_expr_in_type_pos(ctx, file_id, ast, src, *e);
                        }
                        GenericArg::Angled { unquote, .. } => {
                            walk_type(ctx, file_id, ast, src, *unquote, true);
                        }
                        GenericArg::Effect(..) | GenericArg::Mode(_) => {}
                    }
                }
            }
        }
        Type::Tuple(elems) => {
            for (_, t) in elems {
                walk_type(ctx, file_id, ast, src, *t, false);
            }
        }
        Type::Array(_, t) | Type::Option(t) => walk_type(ctx, file_id, ast, src, *t, in_angle),
        Type::Map(k, _, v) => {
            walk_type(ctx, file_id, ast, src, *k, false);
            walk_type(ctx, file_id, ast, src, *v, false);
        }
        Type::Result(k, v) => {
            walk_type(ctx, file_id, ast, src, *k, true);
            walk_type(ctx, file_id, ast, src, *v, true);
        }
        Type::Record { fields, .. } => {
            for f in fields {
                check_decl_name(ctx, &f.name, Word::Value);
                walk_type(ctx, file_id, ast, src, f.ty, false);
            }
        }
        Type::Mapped { field, .. } => walk_type(ctx, file_id, ast, src, *field, false),
        Type::Callable(sig) => {
            for p in &sig.params {
                if let Some(t) = p.ty {
                    walk_type(ctx, file_id, ast, src, t, false);
                }
                check_guard_paths(ctx, file_id, ast, src, span, &p.guards);
            }
            if let Some(res) = sig.result {
                walk_type(ctx, file_id, ast, src, res, in_angle);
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
                walk_type(ctx, file_id, ast, src, p, false);
            }
            walk_type(ctx, file_id, ast, src, *result, in_angle);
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
                walk_type(ctx, file_id, ast, src, *b, in_angle);
            }
            for pred in preds {
                match pred {
                    lang_syntax::syntax::RefinementPred::Named(path) => {
                        check_predicate_path_args(ctx, file_id, ast, src, path);
                    }
                    _ => {
                        check_refinement_pred_parens(
                            ctx,
                            file_id,
                            ast,
                            src,
                            pred,
                            in_angle,
                            "refinement predicate",
                        );
                    }
                }
            }
        }
        Type::SizedArray { elem, .. } => walk_type(ctx, file_id, ast, src, *elem, in_angle),
        Type::Project { base, .. } => walk_type(ctx, file_id, ast, src, *base, in_angle),
        Type::TypeSet(members) => {
            for &m in members {
                walk_type(ctx, file_id, ast, src, m, in_angle);
            }
        }
        Type::Unquote(expr_id) => {
            if let Expr::Quote(inner_ty) = ast.expr(*expr_id).value {
                report_type_quote_roundtrip(ctx, file_id, src, span, ast.ty(inner_ty).span);
                walk_type(ctx, file_id, ast, src, inner_ty, true);
            }
        }
        _ => {}
    }
}

fn report_type_quote_roundtrip(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    src: &str,
    outer_span: Span,
    inner_span: Span,
) {
    if !ctx.may_fire(&registry::REDUNDANT_TYPE_QUOTE_ROUNDTRIP) {
        return;
    }
    let Some(inner_src) = src.get(inner_span.start..inner_span.end) else {
        return;
    };
    let fix = Fix {
        id: format!(
            "redundant_type_quote_roundtrip:{}:{}",
            file_id.0, outer_span.start
        ),
        title: format!("Simplify `<<...>>` round-trip to `{inner_src}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(outer_span, inner_src.to_owned())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_TYPE_QUOTE_ROUNDTRIP,
        outer_span,
        format!("redundant type quote/unquote round-trip `<<{inner_src}>>`"),
    )
    .with_fix(fix);
}

fn check_quote_expr_in_type_pos(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
) {
    let spanned = ast.expr(expr_id);
    if let Expr::Quote(ty_id) = spanned.value {
        if let Type::Unquote(inner_expr) = ast.ty(ty_id).value {
            report_type_quote_roundtrip(ctx, file_id, src, spanned.span, ast.expr(inner_expr).span);
        } else {
            walk_type(ctx, file_id, ast, src, ty_id, true);
        }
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
                GenericArg::Type(t) => walk_type(ctx, file_id, ast, src, *t, true),
                GenericArg::Value(expr_id) => {
                    check_quote_expr_in_type_pos(ctx, file_id, ast, src, *expr_id);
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
                GenericArg::Angled { unquote, .. } => {
                    walk_type(ctx, file_id, ast, src, *unquote, true);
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
            matches!(s.name.value.as_str(), "int" | "f32" | "f64") && s.arguments.is_empty()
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
    let has_close_paren = between.contains(')');
    let replace_span = Span::new(file_id, base_node.span.start, range_span.end);
    let replacement = if has_close_paren {
        format!("{range_txt})")
    } else {
        range_txt.to_owned()
    };
    let fix = Fix {
        id: format!(
            "redundant_nominal_invariant_syntax:{}:{}",
            file_id.0, decl_span.start
        ),
        title: format!("Simplify payload to `{range_txt}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(replace_span, replacement)],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_NOMINAL_INVARIANT_SYNTAX,
        replace_span,
        format!("redundant base type before `|> {range_txt}`; write the range directly inside the payload"),
    )
    .with_help(format!("replace with `({range_txt})`"))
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
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            walk_pattern(ctx, file_id, ast, _src, *p);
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

fn walk_expr(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, expr_id: ExprId, nesting: usize) {
    let SyntaxEnv {
        file_id,
        ast,
        tokens,
        src,
    } = env;
    let spanned = ast.expr(expr_id);
    let span = spanned.span;

    match &spanned.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements {
                walk_stmt(ctx, env, s, false, nesting);
            }
            for &h in helpers {
                walk_stmt(ctx, env, h, false, nesting);
            }
        }
        Expr::Derive { base, body, .. } => {
            walk_expr(ctx, env, *base, nesting);
            walk_expr(ctx, env, *body, nesting + 1);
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
                walk_expr(ctx, env, c, nesting);
            } else {
                for item in &condition.items {
                    match item {
                        lang_syntax::syntax::ConditionItem::Expr(c) => {
                            walk_expr(ctx, env, *c, nesting);
                        }
                        lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                            walk_expr(ctx, env, *value, nesting);
                            walk_pattern(ctx, file_id, ast, src, *pattern);
                        }
                    }
                }
            }
            walk_expr(ctx, env, *yes, next_nesting);
            if let Some(n) = no {
                walk_expr(ctx, env, *n, next_nesting);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            let next_nesting = nesting + 1;
            for init in inits {
                walk_expr(ctx, env, init.value, nesting);
                walk_pattern(ctx, file_id, ast, src, init.pattern);
            }
            check_where_proof_parens(ctx, file_id, ast, src, &spec.invariants);
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false, next_nesting);
            }
            walk_expr(ctx, env, *body, next_nesting);
            if let Some(exit) = exit {
                walk_expr(ctx, env, *exit, next_nesting);
            }
        }
        Expr::RecurIn {
            pattern,
            source,
            spec,
            body,
            ..
        } => {
            let next_nesting = nesting + 1;
            walk_expr(ctx, env, *source, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            check_where_proof_parens(ctx, file_id, ast, src, &spec.invariants);
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false, next_nesting);
            }
            walk_expr(ctx, env, *body, next_nesting);
        }
        Expr::ArrayComp {
            pattern,
            source,
            body,
            ..
        } => {
            walk_expr(ctx, env, *source, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            walk_expr(ctx, env, *body, nesting + 1);
        }
        Expr::MapComp {
            pattern,
            source,
            key,
            value,
            ..
        } => {
            walk_expr(ctx, env, *source, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            walk_expr(ctx, env, *key, nesting + 1);
            walk_expr(ctx, env, *value, nesting + 1);
        }
        Expr::RecurJump { args } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, nesting);
            }
        }
        Expr::Match { value, arms, .. } => {
            let next_nesting = nesting + 1;
            check_redundant_parens_on(ctx, file_id, ast, src, *value, "match scrutinee");
            walk_expr(ctx, env, *value, nesting);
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
                                walk_expr(ctx, env, *c, next_nesting);
                            }
                            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                                walk_expr(ctx, env, *value, next_nesting);
                                walk_pattern(ctx, file_id, ast, src, *pattern);
                            }
                        }
                    }
                }
                walk_expr(ctx, env, arm.body, next_nesting);
            }
        }
        Expr::GuardMatch { arms, .. } => {
            let next_nesting = nesting + 1;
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
                                    walk_expr(ctx, env, *c, next_nesting);
                                }
                                lang_syntax::syntax::ConditionItem::Let {
                                    pattern, value, ..
                                } => {
                                    walk_expr(ctx, env, *value, next_nesting);
                                    walk_pattern(ctx, file_id, ast, src, *pattern);
                                }
                            }
                        }
                        walk_expr(ctx, env, *body, next_nesting);
                    }
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        walk_expr(ctx, env, *body, next_nesting);
                    }
                }
            }
        }
        Expr::Transfer {
            kind: lang_syntax::syntax::Transfer::Return,
            value: Some(v),
        } => {
            check_redundant_parens_on(ctx, file_id, ast, src, *v, "return expression");
            walk_expr(ctx, env, *v, nesting);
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
                    walk_expr(ctx, env, val_id, nesting);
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
            walk_expr(ctx, env, *callee, nesting);
            for arg in args {
                walk_expr(ctx, env, arg.value, nesting);
            }
        }
        Expr::Closure { params, body, .. } => {
            for p in params {
                if let Some(ty) = p.ty {
                    walk_type(ctx, file_id, ast, src, ty, false);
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
            walk_expr(ctx, env, *body, nesting);
        }
        Expr::Cast { value, target } => {
            walk_type(ctx, file_id, ast, src, *target, false);
            walk_expr(ctx, env, *value, nesting);
        }
        Expr::Unary { value, .. } | Expr::Meta(value) | Expr::MetaBlock { body: value, .. } => {
            walk_expr(ctx, env, *value, nesting);
        }
        Expr::Binary { left, right, .. } => {
            walk_expr(ctx, env, *left, nesting);
            walk_expr(ctx, env, *right, nesting);
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, env, *value, nesting);
            walk_expr(ctx, env, *target, nesting);
        }
        Expr::Member { base, .. } => {
            walk_expr(ctx, env, *base, nesting);
        }
        Expr::Index { base, index, .. } => {
            walk_expr(ctx, env, *base, nesting);
            walk_expr(ctx, env, *index, nesting);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                walk_expr(ctx, env, *s, nesting);
            }
            if let Some(e) = end {
                walk_expr(ctx, env, *e, nesting);
            }
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, env, *value, nesting);
            match target {
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    for &b in start.iter().chain(end) {
                        walk_expr(ctx, env, b, nesting);
                    }
                }
                lang_syntax::syntax::InTarget::Expr(t) => {
                    walk_expr(ctx, env, *t, nesting);
                }
            }
        }
        Expr::Wrap { args, .. } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, nesting);
            }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &item in items {
                walk_expr(ctx, env, item, nesting);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, env, k, nesting);
                walk_expr(ctx, env, v, nesting);
            }
        }
        Expr::Interpolated(parts) => {
            for part in parts {
                if let lang_syntax::syntax::StringPart::Interpolation(e) = part {
                    walk_expr(ctx, env, *e, nesting);
                }
            }
        }
        Expr::Quote(ty_id) => {
            if let Type::Unquote(inner_expr) = ast.ty(*ty_id).value {
                report_type_quote_roundtrip(ctx, file_id, src, span, ast.expr(inner_expr).span);
                walk_expr(ctx, env, inner_expr, nesting);
            } else {
                walk_type(ctx, file_id, ast, src, *ty_id, true);
            }
        }
        _ => {}
    }
}

fn expr_has_top_level_gt(ast: &Ast, expr_id: ExprId, ignore_outer_group: bool) -> bool {
    if !ignore_outer_group && ast.is_grouped(expr_id) {
        return false;
    }
    match &ast.expr(expr_id).value {
        Expr::Binary { op, left, right } => {
            matches!(op.value.as_str(), ">" | ">=" | ">>" | ">>=")
                || expr_has_top_level_gt(ast, *left, false)
                || expr_has_top_level_gt(ast, *right, false)
        }
        Expr::Unary { value, .. } => expr_has_top_level_gt(ast, *value, false),
        _ => false,
    }
}

fn check_where_proof_parens(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    proofs: &[lang_syntax::syntax::WhereProof],
) {
    if !ctx.may_fire(&registry::REDUNDANT_PARENS) {
        return;
    }
    for wp in proofs {
        match &wp.kind {
            lang_syntax::syntax::WhereProofKind::Entry(pred)
            | lang_syntax::syntax::WhereProofKind::Exit(pred) => {
                check_refinement_pred_parens(ctx, file_id, ast, src, pred, false, "where clause");
            }
            lang_syntax::syntax::WhereProofKind::Recur(_) => {}
        }
    }
}

fn check_refinement_pred_parens(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    pred: &lang_syntax::syntax::RefinementPred,
    in_angle: bool,
    where_label: &str,
) {
    if !ctx.may_fire(&registry::REDUNDANT_PARENS) {
        return;
    }
    match pred {
        lang_syntax::syntax::RefinementPred::Expr(expr_id) => {
            if !ast.is_grouped(*expr_id) {
                return;
            }
            if in_angle && expr_has_top_level_gt(ast, *expr_id, true) {
                return;
            }
            if let Expr::Path(path) = &ast.expr(*expr_id).value
                && path
                    .segments
                    .last()
                    .is_some_and(|s| word_kind(&s.name.value) == Some(Word::Pascal))
            {
                return;
            }
            check_redundant_parens_on(ctx, file_id, ast, src, *expr_id, where_label);
        }
        lang_syntax::syntax::RefinementPred::Lambda { body, span, .. } => {
            if in_angle && expr_has_top_level_gt(ast, *body, false) {
                return;
            }
            let Some(raw) = src.get(span.start..span.end) else {
                return;
            };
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
                edits: vec![TextEdit::new(*span, trimmed.to_owned())],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_PARENS,
                *span,
                format!("unnecessary parentheses around {where_label}"),
            )
            .with_fix(fix);
        }
        lang_syntax::syntax::RefinementPred::Named(_)
        | lang_syntax::syntax::RefinementPred::Range { .. } => {}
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

fn check_constant_name(ctx: &mut LintContext<'_>, name: &Name) {
    if !ctx.may_fire(&registry::NAMING_CONVENTION) {
        return;
    }
    if name.value == "_" || is_canonical_constant(&name.value) {
        return;
    }
    ctx.report(
        &registry::NAMING_CONVENTION,
        name.span,
        format!(
            "identifier `{}` does not follow canonical `SCREAMING_SNAKE_CASE` naming",
            name.value
        ),
    );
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
