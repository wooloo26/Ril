use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::{
    directive::is_lint_directive_comment,
    lexer::{Kind, Word, is_canonical_constant, is_canonical_word, word_kind},
    syntax::{
        Ast, Expr, ExprId, GenericArg, ImportTarget, Mode, Name, Pattern, StmtId, StmtKind, Type,
        TypeId, Visibility,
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
            }
            check_prefer_open_both(
                ctx,
                file_id,
                src,
                &fun.signature.obligations,
                Span::new(
                    file_id,
                    fun.signature.params_close_span.end,
                    fun.signature.arrow_span.start,
                ),
            );
            for p in &fun.signature.params {
                if let Some(name) = &p.name
                    && name.value != "_"
                {
                    check_decl_name(ctx, name, Word::Value);
                }
                if let Some(ty) = p.ty {
                    walk_type(ctx, file_id, ast, src, ty, false);
                }
                if let Some(def) = p.default {
                    walk_expr(ctx, env, def, nesting);
                }
            }
            if let Some(res) = fun.signature.result {
                walk_type(ctx, file_id, ast, src, res, false);
            }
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
            }
            match &decl.definition {
                lang_syntax::syntax::TypeDefinition::Data(t) => {
                    if decl.kind != lang_syntax::syntax::TypeKind::Alias
                        && ctx.may_fire(&registry::REDUNDANT_NOMINAL_INVARIANT_SYNTAX)
                    {
                        check_redundant_nominal_invariant_syntax(ctx, file_id, ast, src, *t, span);
                    }
                    walk_type(ctx, file_id, ast, src, *t, false);
                }
                lang_syntax::syntax::TypeDefinition::Function(params, ret, e) => {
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
                    }
                    if let lang_syntax::syntax::TypeFnReturn::Type(ret_ty) = ret {
                        walk_type(ctx, file_id, ast, src, *ret_ty, false);
                    }
                    walk_expr(ctx, env, *e, 0);
                }
                lang_syntax::syntax::TypeDefinition::Sum(variants) => {
                    for v in variants {
                        if let lang_syntax::syntax::Variant::Constructor { name, payload, .. } = v {
                            check_decl_name(ctx, name, Word::Pascal);
                            if let Some(tys) = payload {
                                for &(_, t) in tys {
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
                    if let lang_syntax::syntax::TypeFnReturn::Type(ret_ty) = ret {
                        walk_type(ctx, file_id, ast, src, *ret_ty, false);
                    }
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
            let is_local_reexport =
                imp.file.is_none() && stmt.visibility != lang_syntax::syntax::Visibility::Private;
            if is_module_level
                && !is_local_reexport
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
        StmtKind::Binding(binding) => {
            let lang_syntax::syntax::Binding {
                storage,
                pattern,
                ty,
                value,
                fallback,
                is_meta,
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
            if let Some(v) = value {
                let effective_mode = if storage.mode != Mode::Plain {
                    storage.mode
                } else if let Pattern::Binding(pat_storage, _) = &ast.pattern(*pattern).value {
                    pat_storage.mode
                } else {
                    Mode::Plain
                };
                check_redundant_binding_mode(ctx, file_id, ast, src, effective_mode, *v, "binding");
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
            check_redundant_parens_on(ctx, file_id, ast, src, *e, "defer body");
            walk_expr(ctx, env, *e, nesting);
        }
        StmtKind::With(handlers) => {
            for h in handlers {
                walk_expr(ctx, env, h.value, nesting);
            }
        }
        StmtKind::WithCall { call, binding } => {
            walk_expr(ctx, env, *call, nesting);
            if let Some(pat) = binding {
                walk_pattern(ctx, file_id, ast, src, *pat);
            }
        }
        StmtKind::Expr(e) => {
            walk_expr(ctx, env, *e, nesting);
        }
        StmtKind::ForeignUse { items, .. } => {
            for &item in items {
                walk_stmt(ctx, env, item, is_module_level, nesting);
            }
        }
        StmtKind::ModuleForbids(_) | StmtKind::Macro(_) | StmtKind::Error => {}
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
                        let Some(file) = hir.files().find(|file| file.id == file_id) else {
                            return false;
                        };
                        let (Some(start), Some(end)) = (
                            file.expanded_offset(path.span.start),
                            file.expanded_offset(path.span.end),
                        ) else {
                            return false;
                        };
                        hir.resolve(Span::new(file_id, start, end))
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
                        GenericArg::Effect(..) | GenericArg::Mode(_) => {}
                    }
                }
            }
        }
        Type::TypeValue(Some(inner)) => walk_type(ctx, file_id, ast, src, *inner, true),
        Type::TypeValue(None) => {}
        Type::SumLiteral(items) => {
            for item in items {
                match item {
                    lang_syntax::syntax::SumLiteralItem::Static(v) => {
                        if let lang_syntax::syntax::Variant::Constructor { name, payload, .. } = v {
                            check_decl_name(ctx, name, Word::Pascal);
                            if let Some(tys) = payload {
                                for &(_, t) in tys {
                                    walk_type(ctx, file_id, ast, src, t, false);
                                }
                            }
                        } else if let lang_syntax::syntax::Variant::Spread(t) = v {
                            walk_type(ctx, file_id, ast, src, *t, false);
                        }
                    }
                    lang_syntax::syntax::SumLiteralItem::Mapped {
                        pattern,
                        iterable,
                        payload,
                        ..
                    } => {
                        check_redundant_per_wildcard(
                            ctx,
                            file_id,
                            ast,
                            src,
                            Mode::Plain,
                            *iterable,
                            *pattern,
                        );
                        if let Some(tys) = payload {
                            for &(_, t) in tys {
                                walk_type(ctx, file_id, ast, src, t, false);
                            }
                        }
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
        Type::Mapped {
            pattern,
            iterable,
            field,
            ..
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, Mode::Plain, *iterable, *pattern);
            walk_type(ctx, file_id, ast, src, *field, false);
        }
        Type::MappedTuple {
            pattern,
            iterable,
            elem,
            ..
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, Mode::Plain, *iterable, *pattern);
            walk_type(ctx, file_id, ast, src, *elem, false);
        }
        Type::Callable(sig) => {
            check_prefer_open_both(
                ctx,
                file_id,
                src,
                &sig.obligations,
                Span::new(file_id, sig.params_close_span.end, sig.arrow_span.start),
            );
            for p in &sig.params {
                if let Some(t) = p.ty {
                    walk_type(ctx, file_id, ast, src, t, false);
                }
            }
            if let Some(res) = sig.result {
                walk_type(ctx, file_id, ast, src, res, in_angle);
            }
        }
        Type::TypeFn { params, result, .. } => {
            if ctx.may_fire(&registry::EXCESSIVE_HIGHER_ORDER_TYPE_FN)
                && type_fn_order(ast, ty_id) >= 3
            {
                ctx.report(
                    &registry::EXCESSIVE_HIGHER_ORDER_TYPE_FN,
                    span,
                    "higher-order `type fn(...) -> ...` signature nests beyond 2nd order",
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
                    lang_syntax::syntax::RefinementPred::In {
                        target: lang_syntax::syntax::InTarget::Expr(expr_id),
                        ..
                    } => {
                        check_quote_expr_in_type_pos(ctx, file_id, ast, src, *expr_id);
                        if matches!(ast.expr(*expr_id).value, Expr::Closure { .. })
                            && ctx.may_fire(&registry::REDUNDANT_INLINE_PREDICATE)
                        {
                            ctx.report(
                                &registry::REDUNDANT_INLINE_PREDICATE,
                                ast.expr(*expr_id).span,
                                "inline anonymous lambda predicate inside static proof reduces readability and reuse",
                            )
                            .with_help("extract a named `type fn Pred<...> -> bool { ... }` predicate or use a direct range");
                        }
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
        _ => {}
    }
}

fn check_quote_expr_in_type_pos(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
) {
    if let Expr::Quote(lang_syntax::syntax::QuoteTarget::Type(ty_id)) = ast.expr(expr_id).value {
        walk_type(ctx, file_id, ast, src, ty_id, true);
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
                        .with_help("extract a named `type fn Pred<...> -> bool { ... }` predicate or use a direct range");
                    }
                }
                GenericArg::Effect(..) | GenericArg::Mode(_) => {}
            }
        }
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
                    if matches!(f.storage.mode, Mode::Ref | Mode::Shared)
                        && let Pattern::Binding(inner_st, inner_name) = &ast.pattern(p).value
                        && inner_st.mode == f.storage.mode
                        && ctx.may_fire(&registry::REDUNDANT_BINDING_MODE)
                        && let Some(mode_kw) = f.storage.mode.as_str()
                    {
                        let pat_span = ast.pattern(p).span;
                        let fix = Fix {
                            id: format!("redundant_binding_mode:{}:{}", file_id.0, pat_span.start),
                            title: format!("Remove redundant `{mode_kw}`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(pat_span, inner_name.value.clone())],
                            delta: None,
                        };
                        ctx.report(
                            &registry::REDUNDANT_BINDING_MODE,
                            pat_span,
                            format!(
                                "redundant `{mode_kw}` on right-hand side of `{mode_kw}` record pattern field"
                            ),
                        )
                        .with_help(format!(
                            "the record pattern field already declares `{mode_kw}`; omit `{mode_kw}` on the binding"
                        ))
                        .with_fix(fix);
                    }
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

fn is_bare_pipeline(ast: &Ast, id: ExprId) -> bool {
    !ast.is_grouped(id)
        && matches!(
            ast.expr(id).value,
            Expr::Pipeline { .. }
                | Expr::In {
                    pipe_span: Some(_),
                    ..
                }
                | Expr::Derive {
                    pipe_span: Some(_),
                    ..
                }
        )
}

// An unbraced trailing closure extends to the end of the expression. Preserve
// that scope in the fix, even when the next line looks like an outer step.
fn check_trailing_pipeline(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, id: ExprId) {
    let SyntaxEnv {
        ast, src, file_id, ..
    } = env;
    let Expr::Closure { body, .. } = ast.expr(id).value else {
        return;
    };
    if !ctx.may_fire(&registry::TRAILING_CLOSURE_PIPELINE)
        || ast.is_grouped(id)
        || !is_bare_pipeline(ast, body)
    {
        return;
    }
    let span = ast.expr(body).span;
    let Some(text) = src.get(span.start..span.end) else {
        return;
    };
    ctx.report(
        &registry::TRAILING_CLOSURE_PIPELINE,
        span,
        "the pipeline runs inside the trailing closure",
    )
    .with_help("use braces around the whole body, or end the block before the first outer step")
    .with_fix(Fix {
        id: format!("trailing_closure_pipeline:{}:{}", file_id.0, span.start),
        title: "Keep the pipeline inside the closure".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(span, format!("{{ {text} }}"))],
        delta: None,
    });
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
                        lang_syntax::syntax::ConditionItem::Let {
                            mode,
                            pattern,
                            value,
                            ..
                        } => {
                            check_redundant_binding_mode(
                                ctx, file_id, ast, src, *mode, *value, "binding",
                            );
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
        Expr::Per {
            source,
            mode,
            pattern,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            let next_nesting = nesting + 1;
            check_redundant_per_wildcard(ctx, file_id, ast, src, *mode, *source, *pattern);
            walk_expr(ctx, env, *source, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            if let Some(st) = state {
                check_loop_init_style(ctx, file_id, ast, src, st, "per");
                walk_expr(ctx, env, st.value, nesting);
                walk_pattern(ctx, file_id, ast, src, st.pattern);
            }
            check_where_proof_parens(ctx, file_id, ast, src, &spec.invariants);
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false, next_nesting);
            }
            walk_expr(ctx, env, *body, next_nesting);
            if let Some(exit) = exit {
                if state.is_none() {
                    check_redundant_loop_unit_else(ctx, file_id, ast, src, *body, *exit);
                }
                walk_expr(ctx, env, *exit, next_nesting);
            }
        }
        Expr::Loop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            let next_nesting = nesting + 1;
            for init in inits {
                check_loop_init_style(ctx, file_id, ast, src, init, "loop");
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
        Expr::ArrayComp {
            mode,
            pattern,
            source,
            body,
            ..
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, *mode, *source, *pattern);
            walk_expr(ctx, env, *source, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            walk_expr(ctx, env, *body, nesting + 1);
        }
        Expr::MapComp {
            mode,
            pattern,
            source,
            key,
            value,
            ..
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, *mode, *source, *pattern);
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
            fn walk_match_arms(
                ctx: &mut LintContext<'_>,
                env: SyntaxEnv<'_>,
                arms: &[lang_syntax::syntax::MatchArm],
                next_nesting: usize,
            ) {
                let SyntaxEnv {
                    file_id, ast, src, ..
                } = env;
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case {
                            pattern,
                            guard,
                            body,
                        } => {
                            walk_pattern(ctx, file_id, ast, src, *pattern);
                            if ctx.may_fire(&registry::LARGE_MATCH_ARM) {
                                let body_span = ast.expr(*body).span;
                                let arm_lines = src
                                    .get(body_span.start..body_span.end)
                                    .map_or(0, |s| s.lines().count());
                                if arm_lines > ctx.config.options.max_match_arm_lines {
                                    ctx.report(
                                        &registry::LARGE_MATCH_ARM,
                                        ast.pattern(*pattern).span.join(body_span),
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
                            if let Some(g) = guard {
                                for item in &g.items {
                                    match item {
                                        lang_syntax::syntax::ConditionItem::Expr(c) => {
                                            walk_expr(ctx, env, *c, next_nesting);
                                        }
                                        lang_syntax::syntax::ConditionItem::Let {
                                            mode,
                                            pattern,
                                            value,
                                            ..
                                        } => {
                                            check_redundant_binding_mode(
                                                ctx, file_id, ast, src, *mode, *value, "binding",
                                            );
                                            walk_expr(ctx, env, *value, next_nesting);
                                            walk_pattern(ctx, file_id, ast, src, *pattern);
                                        }
                                    }
                                }
                            }
                            walk_expr(ctx, env, *body, next_nesting);
                        }
                        lang_syntax::syntax::MatchArm::MetaPer {
                            pattern,
                            source,
                            arms,
                            ..
                        } => {
                            check_redundant_per_wildcard(
                                ctx,
                                file_id,
                                ast,
                                src,
                                Mode::Plain,
                                *source,
                                *pattern,
                            );
                            walk_expr(ctx, env, *source, next_nesting);
                            walk_pattern(ctx, file_id, ast, src, *pattern);
                            walk_match_arms(ctx, env, arms, next_nesting);
                        }
                        lang_syntax::syntax::MatchArm::MetaIf {
                            condition, yes, no, ..
                        } => {
                            for item in &condition.items {
                                match item {
                                    lang_syntax::syntax::ConditionItem::Expr(c) => {
                                        walk_expr(ctx, env, *c, next_nesting);
                                    }
                                    lang_syntax::syntax::ConditionItem::Let {
                                        mode,
                                        pattern,
                                        value,
                                        ..
                                    } => {
                                        check_redundant_binding_mode(
                                            ctx, file_id, ast, src, *mode, *value, "binding",
                                        );
                                        walk_expr(ctx, env, *value, next_nesting);
                                        walk_pattern(ctx, file_id, ast, src, *pattern);
                                    }
                                }
                            }
                            walk_match_arms(ctx, env, yes, next_nesting);
                            walk_match_arms(ctx, env, no, next_nesting);
                        }
                    }
                }
            }
            let next_nesting = nesting + 1;
            check_redundant_parens_on(ctx, file_id, ast, src, *value, "match scrutinee");
            walk_expr(ctx, env, *value, nesting);
            walk_match_arms(ctx, env, arms, next_nesting);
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
                                    mode,
                                    pattern,
                                    value,
                                    ..
                                } => {
                                    check_redundant_binding_mode(
                                        ctx, file_id, ast, src, *mode, *value, "binding",
                                    );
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
            kind,
            value: Some(v),
        } => {
            if *kind == lang_syntax::syntax::Transfer::Return {
                check_redundant_unit_return(ctx, file_id, ast, src, ast.expr(expr_id).span, *v);
            }
            let ctx_label = match kind {
                lang_syntax::syntax::Transfer::Return => "return expression",
                lang_syntax::syntax::Transfer::Leave => "leave expression",
                lang_syntax::syntax::Transfer::Onward => "onward expression",
            };
            check_redundant_parens_on(ctx, file_id, ast, src, *v, ctx_label);
            walk_expr(ctx, env, *v, nesting);
        }
        Expr::TailJump { args, .. } => {
            for arg in args {
                walk_expr(ctx, env, arg.value, nesting);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(val_id) = f.explicit_value() {
                    check_redundant_binding_mode(
                        ctx,
                        file_id,
                        ast,
                        src,
                        f.storage.mode,
                        val_id,
                        "record field",
                    );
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
            if let Some(last) = args.last()
                && matches!(ast.expr(last.value).value, Expr::Closure { .. })
            {
                let start = ast.expr(last.value).span.start;
                // Parenthesized arguments start after '(', ',' or a label,
                // whereas a trailing closure follows the callee or its ')'.
                let end = ast.expr(*callee).span.end;
                let i = tokens.partition_point(|t| t.span.start < start);
                if let Some(previous) = tokens
                    .get(..i)
                    .and_then(|prefix| prefix.iter().rev().find(|t| t.kind != Kind::Newline))
                    && (previous.span.end == end || previous.kind == Kind::RParen)
                {
                    check_trailing_pipeline(ctx, env, last.value);
                }
            }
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
        Expr::Closure {
            params,
            obligations,
            body,
        } => {
            let ob_start = params.last().map_or(span.start, |p| {
                p.ty.map_or_else(
                    || p.name.as_ref().map_or(span.start, |n| n.span.end),
                    |t| ast.ty(t).span.end,
                )
            });
            let body_start = ast.expr(*body).span.start;
            if ob_start < body_start {
                let ob_end = src
                    .get(ob_start..body_start)
                    .and_then(|s| s.find("->"))
                    .map_or(body_start, |off| ob_start + off);
                if ob_start < ob_end {
                    check_prefer_open_both(
                        ctx,
                        file_id,
                        src,
                        obligations,
                        Span::new(file_id, ob_start, ob_end),
                    );
                }
            }
            for p in params {
                if let Some(ty) = p.ty {
                    walk_type(ctx, file_id, ast, src, ty, false);
                }
            }
            // `unnecessary_closure_braces`: `\x -> { e }` → `\x -> e`
            // Removing braces before a pipeline can put the next step inside the closure.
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
                let followed_by_pipe = next_tok == Some("|>");
                let body_src = src.get(body_span.start..body_span.end).unwrap_or("");
                if !followed_by_pipe
                    && !is_bare_pipeline(ast, inner_expr)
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
        Expr::Unary { value, .. } | Expr::Meta(value) => {
            walk_expr(ctx, env, *value, nesting);
        }
        Expr::Binary { left, right, .. } => {
            walk_expr(ctx, env, *left, nesting);
            walk_expr(ctx, env, *right, nesting);
        }
        Expr::Pipeline { value, target, .. } => {
            walk_expr(ctx, env, *value, nesting);
            check_trailing_pipeline(ctx, env, *target);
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
        Expr::Quote(target) => match target {
            lang_syntax::syntax::QuoteTarget::Type(ty_id) => {
                walk_type(ctx, file_id, ast, src, *ty_id, true);
            }
            lang_syntax::syntax::QuoteTarget::Effect(_) => {}
            lang_syntax::syntax::QuoteTarget::DynamicMember { member, .. } => {
                walk_expr(ctx, env, *member, nesting);
            }
        },
        Expr::MappedTuple {
            pattern,
            iterable,
            value,
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, Mode::Plain, *iterable, *pattern);
            walk_expr(ctx, env, *iterable, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            walk_expr(ctx, env, *value, nesting + 1);
        }
        Expr::MappedRecord {
            pattern,
            iterable,
            key,
            value,
            ..
        } => {
            check_redundant_per_wildcard(ctx, file_id, ast, src, Mode::Plain, *iterable, *pattern);
            walk_expr(ctx, env, *iterable, nesting);
            walk_pattern(ctx, file_id, ast, src, *pattern);
            walk_expr(ctx, env, *key, nesting + 1);
            walk_expr(ctx, env, *value, nesting + 1);
        }
        _ => {}
    }
}

fn check_loop_init_style(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    init: &lang_syntax::syntax::LoopInit,
    loop_kw: &str,
) {
    if matches!(init.mode, Mode::Ref | Mode::Shared)
        && let Some(mode_span) = init.mode_span
        && let Some(mode_kw) = init.mode.as_str()
    {
        let inner_pat = match &ast.pattern(init.pattern).value {
            Pattern::Typed { pattern, .. } => *pattern,
            _ => init.pattern,
        };
        if let Pattern::Binding(st, _) = &ast.pattern(inner_pat).value
            && st.mode == init.mode
            && ctx.may_fire(&registry::REDUNDANT_BINDING_MODE)
        {
            let val_span = ast.expr(init.value).span;
            let remove_span = Span::new(file_id, mode_span.start, val_span.start);
            let fix = Fix {
                id: format!("redundant_binding_mode:{}:{}", file_id.0, mode_span.start),
                title: format!("Remove redundant `{mode_kw}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(remove_span, String::new())],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_BINDING_MODE,
                mode_span,
                format!(
                    "redundant `{mode_kw}` on initializer of `{mode_kw}` {loop_kw} state binding"
                ),
            )
            .with_help(format!(
                "the {loop_kw} binding already declares `{mode_kw}`; omit `{mode_kw}` on the initializer"
            ))
            .with_fix(fix);
        }
    }
    if !expr_has_top_level_as(ast, init.value, true) {
        check_redundant_parens_on(
            ctx,
            file_id,
            ast,
            src,
            init.value,
            &format!("{loop_kw} initializer"),
        );
    }
}

fn check_redundant_per_wildcard(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    mode: Mode,
    source: ExprId,
    pattern: lang_syntax::syntax::PatternId,
) {
    if mode != Mode::Plain || !ctx.may_fire(&registry::REDUNDANT_PER_WILDCARD) {
        return;
    }
    let pat_node = ast.pattern(pattern);
    if !matches!(pat_node.value, Pattern::Wildcard) || pat_node.span.start >= pat_node.span.end {
        return;
    }
    let src_end = ast.expr(source).span.end;
    let del_span = Span::new(file_id, src_end, pat_node.span.end);
    let Some(del_txt) = src.get(del_span.start..del_span.end) else {
        return;
    };
    if !del_txt.contains("as") || del_txt.contains("--") {
        return;
    }
    let fix = Fix {
        id: format!("redundant_per_wildcard:{}:{}", file_id.0, del_span.start),
        title: "Omit redundant `as _`".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(del_span, String::new())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_PER_WILDCARD,
        del_span,
        "redundant `as _` on `per` clause; omit `as _` directly",
    )
    .with_fix(fix);
}

fn check_redundant_unit_return(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    ret_span: Span,
    val_id: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_UNIT_RETURN) {
        return;
    }
    let val_node = ast.expr(val_id);
    if !matches!(val_node.value, Expr::Unit) {
        return;
    }
    let Some(val_txt) = src.get(val_node.span.start..val_node.span.end) else {
        return;
    };
    if val_txt != "()" {
        return;
    }
    let Some(ret_txt) = src.get(ret_span.start..ret_span.end) else {
        return;
    };
    if ret_txt.contains("--") {
        return;
    }
    let after = src
        .get(val_node.span.end..)
        .unwrap_or("")
        .trim_start_matches([' ', '\t']);
    let bare_safe = after.is_empty()
        || after.starts_with("--")
        || matches!(
            after.as_bytes().first(),
            Some(b'\n' | b'\r' | b';' | b',' | b')' | b']' | b'}')
        );
    if !bare_safe {
        return;
    }
    let fix = Fix {
        id: format!("redundant_unit_return:{}:{}", file_id.0, ret_span.start),
        title: "Write bare `return` instead of `return ()`".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(ret_span, "return".to_owned())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_UNIT_RETURN,
        ret_span,
        "redundant `()` in `return ()`; write `return` directly",
    )
    .with_fix(fix);
}

fn check_redundant_loop_unit_else(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    body: ExprId,
    exit: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_LOOP_UNIT_ELSE) {
        return;
    }
    let Expr::Block {
        statements,
        helpers,
    } = &ast.expr(exit).value
    else {
        return;
    };
    if !helpers.is_empty() {
        return;
    }
    let is_unit_block = statements.is_empty()
        || (statements.len() == 1
            && statements.first().is_some_and(|&s| {
                matches!(
                    ast.stmt(s).value.kind,
                    StmtKind::Expr(e) if matches!(ast.expr(e).value, Expr::Unit)
                )
            }));
    if !is_unit_block {
        return;
    }
    let body_end = ast.expr(body).span.end;
    let exit_end = ast.expr(exit).span.end;
    let del_span = Span::new(file_id, body_end, exit_end);
    let Some(del_txt) = src.get(del_span.start..del_span.end) else {
        return;
    };
    if !del_txt.contains("else") || del_txt.contains("--") {
        return;
    }
    let fix = Fix {
        id: format!("redundant_loop_unit_else:{}:{}", file_id.0, del_span.start),
        title: "Remove redundant `else { () }`".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(del_span, String::new())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_LOOP_UNIT_ELSE,
        del_span,
        "redundant `else { () }` on `per` loop",
    )
    .with_fix(fix);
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

fn expr_has_top_level_as(ast: &Ast, expr_id: ExprId, ignore_outer_group: bool) -> bool {
    if !ignore_outer_group && ast.is_grouped(expr_id) {
        return false;
    }
    match &ast.expr(expr_id).value {
        Expr::Cast { .. } => true,
        Expr::Binary { left, right, .. } => {
            expr_has_top_level_as(ast, *left, false) || expr_has_top_level_as(ast, *right, false)
        }
        Expr::Unary { value, .. } | Expr::Meta(value) => expr_has_top_level_as(ast, *value, false),
        Expr::Pipeline { value, target, .. } => {
            expr_has_top_level_as(ast, *value, false) || expr_has_top_level_as(ast, *target, false)
        }
        Expr::In { value, .. } => expr_has_top_level_as(ast, *value, false),
        Expr::Derive { base, .. }
        | Expr::Member { base, .. }
        | Expr::Raw { base, .. }
        | Expr::Index { base, .. } => expr_has_top_level_as(ast, *base, false),
        Expr::Range { start, end, .. } => {
            start.is_some_and(|e| expr_has_top_level_as(ast, e, false))
                || end.is_some_and(|e| expr_has_top_level_as(ast, e, false))
        }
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
        | lang_syntax::syntax::RefinementPred::Range { .. }
        | lang_syntax::syntax::RefinementPred::In { .. } => {}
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
        if is_lint_directive_comment(trimmed) || trimmed.starts_with("meta[") {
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

fn check_prefer_open_both(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    src: &str,
    obligations: &lang_syntax::syntax::Obligations,
    window: Span,
) {
    if !obligations.open_effects
        || !obligations.open_state
        || !ctx.may_fire(&registry::PREFER_OPEN_BOTH)
    {
        return;
    }
    let Some(raw) = src.get(window.start..window.end) else {
        return;
    };
    let (Some(at_off), Some(amp_off)) = (raw.find("@.."), raw.find("&..")) else {
        return;
    };
    let at_span = Span::new(file_id, window.start + at_off, window.start + at_off + 3);
    let amp_span = Span::new(file_id, window.start + amp_off, window.start + amp_off + 3);
    let report_span = at_span.join(amp_span);
    let edits = if at_off < amp_off {
        let remove_start = if raw.as_bytes().get(amp_off.saturating_sub(1)) == Some(&b' ') {
            window.start + amp_off - 1
        } else {
            window.start + amp_off
        };
        if remove_start == at_span.end {
            vec![TextEdit::new(report_span, "@&")]
        } else {
            vec![
                TextEdit::new(at_span, "@&"),
                TextEdit::new(Span::new(file_id, remove_start, amp_span.end), ""),
            ]
        }
    } else {
        let remove_start = if raw.as_bytes().get(at_off.saturating_sub(1)) == Some(&b' ') {
            window.start + at_off - 1
        } else {
            window.start + at_off
        };
        if remove_start == amp_span.end {
            vec![TextEdit::new(report_span, "@&")]
        } else {
            vec![
                TextEdit::new(amp_span, "@&"),
                TextEdit::new(Span::new(file_id, remove_start, at_span.end), ""),
            ]
        }
    };
    let fix = Fix {
        id: format!("prefer_open_both:{}:{}", file_id.0, report_span.start),
        title: "Use `@&` shorthand for open effects and state".to_owned(),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits,
        delta: None,
    };
    ctx.report(
        &registry::PREFER_OPEN_BOTH,
        report_span,
        "prefer `@&` shorthand when both `@..` and `&..` are present",
    )
    .with_help("replace `@..` and `&..` with `@&`")
    .with_fix(fix);
}

fn check_redundant_binding_mode(
    ctx: &mut LintContext<'_>,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    lhs_mode: Mode,
    rhs_id: ExprId,
    context_label: &str,
) {
    if !ctx.may_fire(&registry::REDUNDANT_BINDING_MODE) {
        return;
    }
    let Expr::Unary { op, value } = &ast.expr(rhs_id).value else {
        return;
    };
    let mode_kw = match (lhs_mode, op.value.as_str()) {
        (Mode::Ref, "ref") => "ref",
        (Mode::Shared, "^mut") => "^mut",
        _ => return,
    };
    let outer_span = ast.expr(rhs_id).span;
    let inner_span = ast.expr(*value).span;
    let Some(inner_txt) = src.get(inner_span.start..inner_span.end) else {
        return;
    };
    let fix = Fix {
        id: format!("redundant_binding_mode:{}:{}", file_id.0, outer_span.start),
        title: format!("Remove redundant `{mode_kw}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(outer_span, inner_txt.to_owned())],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_BINDING_MODE,
        outer_span,
        format!("redundant `{mode_kw}` on right-hand side of `{mode_kw}` {context_label}"),
    )
    .with_help(format!(
        "the {context_label} already declares `{mode_kw}`; omit `{mode_kw}` on the right-hand side"
    ))
    .with_fix(fix);
}
