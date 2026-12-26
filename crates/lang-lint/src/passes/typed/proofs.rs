use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Resolution};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, Function, GenericParam, InTarget, LiteralKind, Pattern, RefinementPred,
    Signature, StmtKind, Type, TypeDefinition, TypeId, Visibility, WhereProof, WhereProofKind,
};
use lang_ty::{Ty, TypedProgram};

use super::util::{unwrap_refined_ty, unwrap_single_block_expr};
use crate::{LintContext, ProofPlacement, passes::util::TypedEnv, registry};

fn static_proof_uniquely_determines_subject(typed: &TypedProgram, tf_id: DefinitionId) -> bool {
    let def = typed.hir.definition(tf_id);
    let Some(stmt) = def.stmt else {
        return false;
    };
    let def_file = def.name.span.file;
    let Some(file) = typed.hir.files().find(|f| f.id == def_file) else {
        return false;
    };
    let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind else {
        return false;
    };
    if let TypeDefinition::Data(ty_id) = &decl.definition
        && decl.kind == lang_syntax::syntax::TypeKind::Alias
        && matches!(
            file.ast.ty(*ty_id).value,
            lang_syntax::syntax::Type::Range { .. }
        )
    {
        return true;
    }
    let TypeDefinition::Function(params, _) = &decl.definition else {
        return false;
    };
    let v = params
        .iter()
        .take_while(|p| {
            p.name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        })
        .count();
    if v == 0 {
        return false;
    }
    let (value_params, type_params) = params.split_at(v);
    let Some((subject, trailing)) = value_params.split_first() else {
        return false;
    };
    if subject.bound.is_empty() {
        return subject
            .guards
            .first()
            .and_then(|g| typed.hir.resolve_static_proof_guard(g))
            .is_some_and(|inner| {
                inner != tf_id && static_proof_uniquely_determines_subject(typed, inner)
            });
    }
    if subject.bound.len() > 1
        || subject.bound.first().is_some_and(|&first_b| {
            is_closed_type_set_ast_type(
                typed,
                &file.ast,
                first_b,
                &mut std::collections::HashSet::new(),
            )
        })
    {
        return false;
    }
    if type_params.is_empty() {
        return true;
    }
    let type_param_ids: std::collections::HashSet<DefinitionId> = type_params
        .iter()
        .filter_map(|tp| typed.hir.def_by_name_span(tp.name.span))
        .collect();
    let mut bound_by_trailing: std::collections::HashSet<DefinitionId> =
        std::collections::HashSet::new();
    for tp in trailing {
        for &b in &tp.bound {
            let b_span = file.ast.ty(b).span;
            for (_, rid) in typed.hir.references_within(b_span) {
                if type_param_ids.contains(&rid) {
                    bound_by_trailing.insert(rid);
                }
            }
        }
    }
    for &b in &subject.bound {
        let b_span = file.ast.ty(b).span;
        for (_, rid) in typed.hir.references_within(b_span) {
            if type_param_ids.contains(&rid) && !bound_by_trailing.contains(&rid) {
                return false;
            }
        }
    }
    true
}

fn is_type_first_type_fn(typed: &TypedProgram, path: &lang_syntax::syntax::Path) -> bool {
    let Some(res) = typed.hir.resolve(path.span) else {
        return false;
    };
    let Some(def_id) = res.definition() else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    if def.kind != DefinitionKind::Type {
        return false;
    }
    let Some(stmt) = def.stmt else {
        return false;
    };
    let Some(def_file) = typed.hir.files().find(|f| f.id == def.name.span.file) else {
        return false;
    };
    let StmtKind::Type(decl) = &def_file.ast.stmt(stmt).value.kind else {
        return false;
    };
    let TypeDefinition::Function(params, _) = &decl.definition else {
        return false;
    };
    let Some(first) = params.first() else {
        return false;
    };
    first
        .name
        .value
        .starts_with(|c: char| c.is_ascii_uppercase())
}

fn render_piped_type_call(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    node_value: &Type,
    node_span: Span,
    needs_outer_parens: bool,
) -> Option<String> {
    let Type::Named(path) = node_value else {
        return None;
    };
    if !is_type_first_type_fn(typed, path) {
        return None;
    }
    let seg = path.segments.last()?;
    let (lang_syntax::syntax::GenericArg::Type(first_ty), rest_args) =
        seg.arguments.split_first()?
    else {
        return None;
    };
    let full_src = src.get(node_span.start..node_span.end)?;
    if full_src.contains("--") {
        return None;
    }
    let first_node = ast.ty(*first_ty);
    let lhs_rendered = if let Some(chained) =
        render_piped_type_call(typed, ast, src, &first_node.value, first_node.span, false)
    {
        chained
    } else {
        let first_txt = src.get(first_node.span.start..first_node.span.end)?.trim();
        let needs_lhs_parens = matches!(
            first_node.value,
            Type::Callable(_) | Type::TypeSet(_) | Type::Refined(..)
        ) && !(first_txt.starts_with('(') && first_txt.ends_with(')'));
        if needs_lhs_parens {
            format!("({first_txt})")
        } else {
            first_txt.to_owned()
        }
    };
    let callee_end = seg.name.span.end;
    let callee_txt = src.get(path.span.start..callee_end)?.trim();
    let rhs = if rest_args.is_empty() {
        callee_txt.to_owned()
    } else {
        let mut rendered_rest = Vec::with_capacity(rest_args.len());
        for arg in rest_args {
            let arg_span = match arg {
                lang_syntax::syntax::GenericArg::Type(t) => ast.ty(*t).span,
                lang_syntax::syntax::GenericArg::Value(e) => ast.expr(*e).span,
                lang_syntax::syntax::GenericArg::Effect(_, s)
                | lang_syntax::syntax::GenericArg::Angled { span: s, .. } => *s,
                lang_syntax::syntax::GenericArg::Mode(s) => s
                    .mode_span
                    .or(s.slot_path.as_ref().map(|p| p.span))
                    .or(s.mode_path.as_ref().map(|p| p.span))?,
            };
            rendered_rest.push(src.get(arg_span.start..arg_span.end)?.trim().to_owned());
        }
        format!("{callee_txt}<{}>", rendered_rest.join(", "))
    };
    let combined = format!("{lhs_rendered} |> {rhs}");
    if needs_outer_parens {
        Some(format!("({combined})"))
    } else {
        Some(combined)
    }
}

pub(super) fn check_prefer_type_pipelines(ctx: &mut LintContext<'_>, env: TypedEnv<'_>) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if !ctx.may_fire(&registry::PREFER_TYPE_PIPELINE) {
        return;
    }
    let mut pattern_type_spans: Vec<Span> = Vec::new();
    for pat in ast.patterns() {
        if let Pattern::Type(ty_id) = pat.value {
            pattern_type_spans.push(ast.ty(ty_id).span);
        }
    }
    let mut parent_requires_parens = std::collections::HashSet::new();
    let mut handled_as_nested_lhs = std::collections::HashSet::new();
    for node in ast.types_iter() {
        match &node.value {
            Type::Option(inner)
            | Type::Array(_, inner)
            | Type::Raw(inner)
            | Type::Project { base: inner, .. } => {
                parent_requires_parens.insert(ast.ty(*inner).span);
            }
            Type::Named(path) if is_type_first_type_fn(typed, path) => {
                if let Some(seg) = path.segments.last()
                    && let Some(lang_syntax::syntax::GenericArg::Type(first_ty)) =
                        seg.arguments.first()
                {
                    handled_as_nested_lhs.insert(ast.ty(*first_ty).span);
                }
            }
            _ => {}
        }
    }
    for node in ast.types_iter() {
        if handled_as_nested_lhs.contains(&node.span) || ctx.is_in_pruned_meta_branch(node.span) {
            continue;
        }
        if pattern_type_spans
            .iter()
            .any(|ps| node.span.start >= ps.start && node.span.end <= ps.end)
        {
            continue;
        }
        let needs_outer = parent_requires_parens.contains(&node.span);
        let Some(replacement) =
            render_piped_type_call(typed, ast, src, &node.value, node.span, needs_outer)
        else {
            continue;
        };
        let fix = Fix {
            id: format!("prefer_type_pipeline:{}:{}", file_id.0, node.span.start),
            title: format!("Rewrite as `{replacement}`"),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(node.span, replacement.clone())],
            delta: None,
        };
        ctx.report(
            &registry::PREFER_TYPE_PIPELINE,
            node.span,
            format!("prefer pipeline syntax `{replacement}` for type-function application"),
        )
        .with_fix(fix);
    }
}

fn static_proof_subject_base_type_text(
    typed: &TypedProgram,
    current_file: FileId,
    tf_id: DefinitionId,
    visited: &mut std::collections::HashSet<DefinitionId>,
) -> Option<String> {
    if !visited.insert(tf_id) {
        return None;
    }
    let def = typed.hir.definition(tf_id);
    let stmt = def.stmt?;
    let def_file = def.name.span.file;
    let file = typed.hir.files().find(|f| f.id == def_file)?;
    let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind else {
        return None;
    };
    if let TypeDefinition::Data(ty_id) = &decl.definition
        && decl.kind == lang_syntax::syntax::TypeKind::Alias
        && let Type::Range { start, end, .. } = &file.ast.ty(*ty_id).value
    {
        return Some(range_expr_base_type(&file.ast, *start, *end).to_owned());
    }
    let TypeDefinition::Function(params, _) = &decl.definition else {
        return None;
    };
    let subject = params.first()?;
    if !subject
        .name
        .value
        .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
    {
        return None;
    }
    if subject.bound.is_empty() {
        let inner_tf = subject
            .guards
            .first()
            .and_then(|g| typed.hir.resolve_static_proof_guard(g))?;
        return static_proof_subject_base_type_text(typed, current_file, inner_tf, visited);
    }
    if subject.bound.len() != 1 {
        return None;
    }
    let bound_id = *subject.bound.first()?;
    render_safe_subject_type(typed, current_file, def_file, &file.ast, bound_id)
}

fn range_expr_base_type(ast: &Ast, start: Option<ExprId>, end: Option<ExprId>) -> &'static str {
    let is_f64 = |id: ExprId| match &ast.expr(id).value {
        Expr::Literal(lit) => lit.kind == lang_syntax::syntax::LiteralKind::F64,
        Expr::Unary { value, .. } => matches!(
            &ast.expr(*value).value,
            Expr::Literal(lit) if lit.kind == lang_syntax::syntax::LiteralKind::F64
        ),
        _ => false,
    };
    if start.is_some_and(is_f64) || end.is_some_and(is_f64) {
        "f64"
    } else {
        "int"
    }
}

fn render_safe_subject_type(
    typed: &TypedProgram,
    current_file: FileId,
    def_file: FileId,
    def_ast: &Ast,
    ty_id: TypeId,
) -> Option<String> {
    match &def_ast.ty(ty_id).value {
        Type::Unit => Some("()".to_owned()),
        Type::Range { start, end, .. } => {
            Some(range_expr_base_type(def_ast, *start, *end).to_owned())
        }
        Type::Refined(Some(base), _) => {
            render_safe_subject_type(typed, current_file, def_file, def_ast, *base)
        }
        Type::Refined(None, preds) => match preds.first()? {
            RefinementPred::Range { start, end, .. } => {
                Some(range_expr_base_type(def_ast, *start, *end).to_owned())
            }
            RefinementPred::Named(path) => {
                let inner_tf = typed.hir.resolve_static_proof_guard(path)?;
                let mut visited = std::collections::HashSet::new();
                static_proof_subject_base_type_text(typed, current_file, inner_tf, &mut visited)
            }
            _ => None,
        },
        Type::Named(path) if path.segments.len() == 1 => {
            let seg = path.segments.first()?;
            if !seg.arguments.is_empty() {
                return None;
            }
            if matches!(
                seg.name.value.as_str(),
                "int" | "f32" | "f64" | "bool" | "str" | "bytes" | "never"
            ) {
                return Some(seg.name.value.clone());
            }
            if def_file == current_file
                && !is_closed_type_set_ast_type(
                    typed,
                    def_ast,
                    ty_id,
                    &mut std::collections::HashSet::new(),
                )
            {
                return Some(seg.name.value.clone());
            }
            None
        }
        Type::Array(st, elem) if !st.variable && st.mode == lang_syntax::syntax::Mode::Plain => {
            let inner = render_safe_subject_type(typed, current_file, def_file, def_ast, *elem)?;
            Some(format!("[]{inner}"))
        }
        Type::Option(inner) => {
            let inner = render_safe_subject_type(typed, current_file, def_file, def_ast, *inner)?;
            Some(format!("?{inner}"))
        }
        _ => None,
    }
}

fn infer_safe_base_type_for_pred(
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    pred: &RefinementPred,
) -> Option<String> {
    match pred {
        RefinementPred::Range { start, end, .. } => {
            Some(range_expr_base_type(ast, *start, *end).to_owned())
        }
        RefinementPred::Named(path) => {
            let tf_id = typed.hir.resolve_static_proof_guard(path)?;
            let mut visited = std::collections::HashSet::new();
            static_proof_subject_base_type_text(typed, file_id, tf_id, &mut visited)
        }
        _ => None,
    }
}

fn is_plain_unrefined_base_type(typed: &TypedProgram, ast: &Ast, ty_id: TypeId) -> bool {
    match &ast.ty(ty_id).value {
        Type::Option(_) | Type::Result(_, _) | Type::Range { .. } | Type::Refined(..) => false,
        Type::Named(path) => {
            let Some(def_id) = typed
                .hir
                .resolve(path.span)
                .and_then(lang_hir::Resolution::definition)
            else {
                return true;
            };
            let def = typed.hir.definition(def_id);
            let Some(stmt) = def.stmt else {
                return true;
            };
            let Some(file) = typed.hir.files().find(|f| f.id == def.name.span.file) else {
                return true;
            };
            if let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind
                && decl.kind == lang_syntax::syntax::TypeKind::Alias
                && let TypeDefinition::Data(inner) = &decl.definition
            {
                return !matches!(
                    file.ast.ty(*inner).value,
                    Type::Range { .. } | Type::Refined(..) | Type::Option(_) | Type::Result(_, _)
                );
            }
            true
        }
        _ => true,
    }
}

fn is_compound_range_bound(ast: &Ast, expr_id: ExprId) -> bool {
    if ast.is_grouped(expr_id) {
        return false;
    }
    match &ast.expr(expr_id).value {
        Expr::Literal(_) | Expr::Path(_) | Expr::Member { .. } | Expr::Raw { .. } => false,
        Expr::Unary { op, value } if op.value == "-" => !matches!(
            &ast.expr(*value).value,
            Expr::Literal(lit)
                if matches!(
                    lit.kind,
                    lang_syntax::syntax::LiteralKind::Int | lang_syntax::syntax::LiteralKind::F64
                )
        ),
        _ => true,
    }
}

fn format_range_bound_for_fix(ast: &Ast, src: &str, expr_id: ExprId) -> Option<String> {
    let sp = ast.expr(expr_id).span;
    let raw = src.get(sp.start..sp.end)?.trim();
    if is_compound_range_bound(ast, expr_id) {
        Some(format!("({raw})"))
    } else {
        Some(raw.to_owned())
    }
}

fn check_between_guard(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    guard: &lang_syntax::syntax::Path,
    in_where: bool,
) {
    let Some(tf_id) = typed.hir.resolve_static_proof_guard(guard) else {
        return;
    };
    let def = typed.hir.definition(tf_id);
    if !matches!(def.name.value.as_str(), "Between" | "BetweenF")
        || !typed
            .hir
            .file(def.name.span.file)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/prim.ril")
    {
        return;
    }
    let Some(seg) = guard.segments.last() else {
        return;
    };
    let repl = if in_where {
        let [
            lang_syntax::syntax::GenericArg::Value(x_id),
            lang_syntax::syntax::GenericArg::Value(lo_id),
            lang_syntax::syntax::GenericArg::Value(hi_id),
        ] = seg.arguments.as_slice()
        else {
            return;
        };
        let x_sp = ast.expr(*x_id).span;
        let (Some(x_txt), Some(lo_txt), Some(hi_txt)) = (
            src.get(x_sp.start..x_sp.end).map(str::trim),
            format_range_bound_for_fix(ast, src, *lo_id),
            format_range_bound_for_fix(ast, src, *hi_id),
        ) else {
            return;
        };
        format!("In<{x_txt}, {lo_txt}..={hi_txt}>")
    } else {
        let [
            lang_syntax::syntax::GenericArg::Value(lo_id),
            lang_syntax::syntax::GenericArg::Value(hi_id),
        ] = seg.arguments.as_slice()
        else {
            return;
        };
        let (Some(lo_txt), Some(hi_txt)) = (
            format_range_bound_for_fix(ast, src, *lo_id),
            format_range_bound_for_fix(ast, src, *hi_id),
        ) else {
            return;
        };
        format!("{lo_txt}..={hi_txt}")
    };
    ctx.report(
        &registry::PREFER_RANGE_TYPE_OVER_BETWEEN,
        guard.span,
        format!(
            "`{}` can be written as first-class range `{repl}`",
            def.name.value
        ),
    )
    .with_help(format!("use `{repl}`"))
    .with_fix(Fix {
        id: format!(
            "prefer_range_type_over_between:{}:{}",
            file_id.0, guard.span.start
        ),
        title: format!("Replace with `{repl}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(guard.span, repl)],
        delta: None,
    });
}

fn leading_named_guard_for_slot<'a>(
    ast: &'a Ast,
    ty: Option<TypeId>,
    guards: &'a [lang_syntax::syntax::Path],
) -> Option<(TypeId, &'a lang_syntax::syntax::Path)> {
    if let (Some(ty_id), Some(first_guard)) = (ty, guards.first()) {
        return Some((ty_id, first_guard));
    }
    if let Some(ty_id) = ty
        && let Type::Refined(Some(base_id), preds) = &ast.ty(ty_id).value
        && let Some(RefinementPred::Named(first_guard)) = preds.first()
    {
        return Some((*base_id, first_guard));
    }
    None
}

fn is_pure_range_type_alias(
    typed: &TypedProgram,
    def_id: DefinitionId,
    seen: &mut std::collections::HashSet<DefinitionId>,
) -> bool {
    if !seen.insert(def_id) {
        return false;
    }
    let def = typed.hir.definition(def_id);
    let Some(stmt) = def.stmt else {
        return false;
    };
    let Some(file) = typed.hir.files().find(|f| f.id == def.name.span.file) else {
        return false;
    };
    let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind else {
        return false;
    };
    if decl.kind != lang_syntax::syntax::TypeKind::Alias {
        return false;
    }
    let TypeDefinition::Data(ty_id) = &decl.definition else {
        return false;
    };
    match &file.ast.ty(*ty_id).value {
        Type::Range { .. } => true,
        Type::Named(path) => typed
            .hir
            .resolve(path.span)
            .and_then(lang_hir::Resolution::definition)
            .is_some_and(|next| is_pure_range_type_alias(typed, next, seen)),
        _ => false,
    }
}

fn is_pure_range_pred(typed: &TypedProgram, pred: &RefinementPred) -> bool {
    match pred {
        RefinementPred::Range { .. } => true,
        RefinementPred::Named(path) => typed
            .hir
            .resolve(path.span)
            .and_then(lang_hir::Resolution::definition)
            .is_some_and(|id| {
                is_pure_range_type_alias(typed, id, &mut std::collections::HashSet::new())
            }),
        RefinementPred::Expr(_) | RefinementPred::Lambda { .. } => false,
    }
}

pub(super) fn check_explicit_return_base_type_for_signature(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    sig: &Signature,
) {
    if !ctx.may_fire(&registry::EXPLICIT_RETURN_BASE_TYPE) {
        return;
    }
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;

    let (pipe_pos, report_span, first_pred_owned): (usize, Span, RefinementPred) =
        if let Some(ret_id) = sig.result {
            let ret_node = ast.ty(ret_id);
            let Type::Refined(None, preds) = &ret_node.value else {
                return;
            };
            let Some(first) = preds.first() else {
                return;
            };
            (ret_node.span.start, ret_node.span, first.clone())
        } else if let Some(first_guard) = sig.guards.first() {
            let search_start = sig.result_mode_span.map_or(sig.arrow_span.end, |sp| sp.end);
            let Some(between) = src.get(search_start..first_guard.span.start) else {
                return;
            };
            let Some(rel) = between.rfind("|>") else {
                return;
            };
            let pipe_start = search_start + rel;
            (
                pipe_start,
                Span::new(file_id, pipe_start, first_guard.span.end),
                RefinementPred::Named(first_guard.clone()),
            )
        } else {
            return;
        };

    // Exempt pure range literals (`-> |> 0..=32`) and pure range type aliases (`-> |> U32`,
    // `-> |> Nat`, including chained proofs starting with a pure range like `-> |> U32 |> NonZero`).
    if is_pure_range_pred(typed, &first_pred_owned) {
        return;
    }

    let builder = ctx.report(
        &registry::EXPLICIT_RETURN_BASE_TYPE,
        report_span,
        "function return type should explicitly spell its base type before `|>`",
    );
    if let Some(base_ty) = infer_safe_base_type_for_pred(typed, file_id, ast, &first_pred_owned) {
        builder
            .with_help(format!("write `-> {base_ty} |> ...`"))
            .with_fix(Fix {
                id: format!("explicit_return_base_type:{}:{}", file_id.0, pipe_pos),
                title: format!("Add explicit return base type `{base_ty}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(
                    Span::new(file_id, pipe_pos, pipe_pos),
                    format!("{base_ty} "),
                )],
                delta: None,
            });
    }
}

pub(super) fn check_between_in_where_proofs(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    proofs: &[WhereProof],
) {
    if !ctx.may_fire(&registry::PREFER_RANGE_TYPE_OVER_BETWEEN) {
        return;
    }
    let file_path = env
        .typed
        .hir
        .file(env.file_id)
        .path
        .to_string_lossy()
        .replace('\\', "/");
    if file_path.ends_with("std/prim.ril") {
        return;
    }
    for wp in proofs {
        if let WhereProofKind::Entry(RefinementPred::Named(path))
        | WhereProofKind::Exit(RefinementPred::Named(path)) = &wp.kind
        {
            check_between_guard(ctx, env.typed, env.file_id, env.ast, env.src, path, true);
        }
    }
}

pub(super) fn check_type_level_proof_lints(ctx: &mut LintContext<'_>, env: TypedEnv<'_>) {
    let want_explicit = ctx.may_fire(&registry::EXPLICIT_RETURN_BASE_TYPE);
    let want_redundant = ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE);
    let want_between = ctx.may_fire(&registry::PREFER_RANGE_TYPE_OVER_BETWEEN)
        && !env
            .typed
            .hir
            .file(env.file_id)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/prim.ril");
    if !want_explicit && !want_redundant && !want_between {
        return;
    }

    struct TypeProofVisitor<'a, 'b> {
        ctx: &'a mut LintContext<'b>,
        env: TypedEnv<'a>,
        want_explicit: bool,
        want_redundant: bool,
        want_between: bool,
    }
    impl<'ast> lang_syntax::visit::AstVisitor<'ast> for TypeProofVisitor<'_, '_> {
        fn visit_ty(&mut self, ast: &'ast Ast, ty_id: TypeId) {
            let node = ast.ty(ty_id);
            if !self.ctx.is_in_pruned_meta_branch(node.span) {
                match &node.value {
                    Type::Callable(sig) => {
                        if self.want_explicit {
                            check_explicit_return_base_type_for_signature(self.ctx, self.env, sig);
                        }
                        if self.want_redundant {
                            check_redundant_param_proof_base_types(self.ctx, self.env, &sig.params);
                        }
                        if self.want_between {
                            for p in &sig.params {
                                for g in &p.guards {
                                    check_between_guard(
                                        self.ctx,
                                        self.env.typed,
                                        self.env.file_id,
                                        ast,
                                        self.env.src,
                                        g,
                                        false,
                                    );
                                }
                            }
                            for g in &sig.guards {
                                check_between_guard(
                                    self.ctx,
                                    self.env.typed,
                                    self.env.file_id,
                                    ast,
                                    self.env.src,
                                    g,
                                    false,
                                );
                            }
                        }
                    }
                    Type::Record { fields, .. } if self.want_redundant => {
                        for f in fields {
                            if f.is_method {
                                continue;
                            }
                            if let Some((base_id, first_guard)) =
                                leading_named_guard_for_slot(ast, Some(f.ty), &[])
                                && is_plain_unrefined_base_type(self.env.typed, ast, base_id)
                                && let Some(tf_id) =
                                    self.env.typed.hir.resolve_static_proof_guard(first_guard)
                                && static_proof_uniquely_determines_subject(self.env.typed, tf_id)
                                && let Some(guard_txt) = self
                                    .env
                                    .src
                                    .get(first_guard.span.start..first_guard.span.end)
                            {
                                let replace_span = Span::new(
                                    self.env.file_id,
                                    f.name.span.end,
                                    first_guard.span.end,
                                );
                                let full_span = Span::new(
                                    self.env.file_id,
                                    f.name.span.start,
                                    first_guard.span.end,
                                );
                                let fix = Fix {
                                    id: format!(
                                        "redundant_proof_base_type:{}:{}",
                                        self.env.file_id.0, full_span.start
                                    ),
                                    title: format!("Simplify to `{} |> {guard_txt}`", f.name.value),
                                    safety: FixSafety::Safe,
                                    kind: FixKind::Lint,
                                    is_preferred: true,
                                    is_organize_imports: false,
                                    edits: vec![TextEdit::new(
                                        replace_span,
                                        format!(" |> {guard_txt}"),
                                    )],
                                    delta: None,
                                };
                                self.ctx
                                    .report(
                                        &registry::REDUNDANT_PROOF_BASE_TYPE,
                                        full_span,
                                        format!(
                                            "redundant base type before `|> {guard_txt}`; write `{} |> {guard_txt}` directly",
                                            f.name.value
                                        ),
                                    )
                                    .with_fix(fix);
                            }
                        }
                    }
                    Type::Refined(_, preds) if self.want_between => {
                        for pred in preds {
                            if let RefinementPred::Named(path) = pred {
                                check_between_guard(
                                    self.ctx,
                                    self.env.typed,
                                    self.env.file_id,
                                    ast,
                                    self.env.src,
                                    path,
                                    false,
                                );
                            }
                        }
                    }
                    _ => {}
                }
            }
            lang_syntax::visit::walk_ty(self, ast, ty_id);
        }

        fn visit_pattern(&mut self, ast: &'ast Ast, pat_id: lang_syntax::syntax::PatternId) {
            let node = ast.pattern(pat_id);
            if self.want_redundant
                && !self.ctx.is_in_pruned_meta_branch(node.span)
                && let Pattern::Typed { pattern: inner, ty } = &node.value
                && let Some((base_id, first_guard)) =
                    leading_named_guard_for_slot(ast, Some(*ty), &[])
                && is_plain_unrefined_base_type(self.env.typed, ast, base_id)
                && let Some(tf_id) = self.env.typed.hir.resolve_static_proof_guard(first_guard)
                && static_proof_uniquely_determines_subject(self.env.typed, tf_id)
                && let Some(guard_txt) = self
                    .env
                    .src
                    .get(first_guard.span.start..first_guard.span.end)
            {
                let inner_sp = ast.pattern(*inner).span;
                let inner_txt = self
                    .env
                    .src
                    .get(inner_sp.start..inner_sp.end)
                    .unwrap_or("_");
                let replace_span = Span::new(self.env.file_id, inner_sp.end, first_guard.span.end);
                let full_span = Span::new(self.env.file_id, inner_sp.start, first_guard.span.end);
                let fix = Fix {
                    id: format!(
                        "redundant_proof_base_type:{}:{}",
                        self.env.file_id.0, full_span.start
                    ),
                    title: format!("Simplify to `{inner_txt} |> {guard_txt}`"),
                    safety: FixSafety::Safe,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
                    delta: None,
                };
                self.ctx
                    .report(
                        &registry::REDUNDANT_PROOF_BASE_TYPE,
                        full_span,
                        format!(
                            "redundant base type before `|> {guard_txt}`; write `{inner_txt} |> {guard_txt}` directly"
                        ),
                    )
                    .with_fix(fix);
            }
            lang_syntax::visit::walk_pattern(self, ast, pat_id);
        }

        fn visit_expr(&mut self, ast: &'ast Ast, expr_id: ExprId) {
            let node = ast.expr(expr_id);
            if !self.ctx.is_in_pruned_meta_branch(node.span) {
                match &node.value {
                    Expr::Closure { params, .. } if self.want_redundant => {
                        check_redundant_param_proof_base_types(self.ctx, self.env, params);
                    }
                    Expr::RecurLoop { spec, .. } | Expr::RecurIn { spec, .. }
                        if self.want_between =>
                    {
                        check_between_in_where_proofs(self.ctx, self.env, &spec.invariants);
                    }
                    _ => {}
                }
            }
            lang_syntax::visit::walk_expr(self, ast, expr_id);
        }
    }

    let mut visitor = TypeProofVisitor {
        ctx,
        env,
        want_explicit,
        want_redundant,
        want_between,
    };
    lang_syntax::visit::walk_ast(&mut visitor, env.ast);
}

fn check_redundant_param_proof_base_types(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    params: &[lang_syntax::syntax::Parameter],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    for param in params {
        let Some((base_id, first_guard)) =
            leading_named_guard_for_slot(ast, param.ty, &param.guards)
        else {
            continue;
        };
        if !is_plain_unrefined_base_type(typed, ast, base_id) {
            continue;
        }
        let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
            continue;
        };
        if !static_proof_uniquely_determines_subject(typed, tf_id) {
            continue;
        }
        let guard_span = first_guard.span;
        let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
            continue;
        };
        if let Some(name) = &param.name {
            let replace_span = Span::new(file_id, name.span.end, guard_span.end);
            let full_span = Span::new(file_id, name.span.start, guard_span.end);
            let fix = Fix {
                id: format!(
                    "redundant_proof_base_type:{}:{}",
                    file_id.0, full_span.start
                ),
                title: format!("Simplify to `{} |> {guard_txt}`", name.value),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_PROOF_BASE_TYPE,
                full_span,
                format!(
                    "redundant base type before `|> {guard_txt}`; write `{} |> {guard_txt}` directly",
                    name.value
                ),
            )
            .with_fix(fix);
        } else {
            let ty_span = ast.ty(base_id).span;
            let full_span = Span::new(file_id, ty_span.start, guard_span.end);
            let fix = Fix {
                id: format!(
                    "redundant_proof_base_type:{}:{}",
                    file_id.0, full_span.start
                ),
                title: format!("Simplify to `|> {guard_txt}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(full_span, format!("|> {guard_txt}"))],
                delta: None,
            };
            ctx.report(
                &registry::REDUNDANT_PROOF_BASE_TYPE,
                full_span,
                format!(
                    "redundant base type before `|> {guard_txt}`; write `|> {guard_txt}` directly"
                ),
            )
            .with_fix(fix);
        }
    }
}

pub(super) fn check_redundant_proof_base_types(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    fun: &Function,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if ctx.may_fire(&registry::PREFER_RANGE_TYPE_OVER_BETWEEN) {
        let file_path = typed
            .hir
            .file(file_id)
            .path
            .to_string_lossy()
            .replace('\\', "/");
        if !file_path.ends_with("std/prim.ril") {
            for param in &fun.signature.params {
                for guard in &param.guards {
                    check_between_guard(ctx, typed, file_id, ast, src, guard, false);
                }
            }
            for guard in &fun.signature.guards {
                check_between_guard(ctx, typed, file_id, ast, src, guard, false);
            }
            check_between_in_where_proofs(ctx, env, &fun.signature.where_proofs);
        }
    }

    if ctx.may_fire(&registry::EXPLICIT_RETURN_BASE_TYPE) {
        check_explicit_return_base_type_for_signature(ctx, env, &fun.signature);
    }

    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    check_redundant_param_proof_base_types(ctx, env, &fun.signature.params);
}

pub(super) fn check_redundant_binding_proof_base_type(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    pattern: lang_syntax::syntax::PatternId,
    ty: Option<lang_syntax::syntax::TypeId>,
    guards: &[lang_syntax::syntax::Path],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if ctx.may_fire(&registry::PREFER_RANGE_TYPE_OVER_BETWEEN) {
        let file_path = typed
            .hir
            .file(file_id)
            .path
            .to_string_lossy()
            .replace('\\', "/");
        if !file_path.ends_with("std/prim.ril") {
            for guard in guards {
                check_between_guard(ctx, typed, file_id, ast, src, guard, false);
            }
        }
    }
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    let Some((base_id, first_guard)) = leading_named_guard_for_slot(ast, ty, guards) else {
        return;
    };
    if !is_plain_unrefined_base_type(typed, ast, base_id) {
        return;
    }
    let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
        return;
    };
    if !static_proof_uniquely_determines_subject(typed, tf_id) {
        return;
    }
    let guard_span = first_guard.span;
    let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let pat_span = ast.pattern(pattern).span;
    let pat_txt = src.get(pat_span.start..pat_span.end).unwrap_or("_");
    let replace_span = Span::new(file_id, pat_span.end, guard_span.end);
    let full_span = Span::new(file_id, pat_span.start, guard_span.end);
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            file_id.0, full_span.start
        ),
        title: format!("Simplify to `{pat_txt} |> {guard_txt}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
        delta: None,
    };
    ctx.report(
        &registry::REDUNDANT_PROOF_BASE_TYPE,
        full_span,
        format!(
            "redundant base type before `|> {guard_txt}`; write `{pat_txt} |> {guard_txt}` directly"
        ),
    )
    .with_fix(fix);
}

pub(super) fn check_redundant_generic_proof_base_types(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    params: &[lang_syntax::syntax::GenericParam],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    for param in params {
        // Only value generic parameters (`x: T |> Proof`); type parameters (`T |> Check`)
        // have no base value type to omit.
        if !param
            .name
            .value
            .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        {
            continue;
        }
        if param.bound.len() != 1 {
            continue;
        }
        let Some((base_id, first_guard)) =
            leading_named_guard_for_slot(ast, param.bound.first().copied(), &param.guards)
        else {
            continue;
        };
        if !is_plain_unrefined_base_type(typed, ast, base_id) {
            continue;
        }
        let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_guard) else {
            continue;
        };
        if !static_proof_uniquely_determines_subject(typed, tf_id) {
            continue;
        }
        let guard_span = first_guard.span;
        let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
            continue;
        };
        let replace_span = Span::new(file_id, param.name.span.end, guard_span.end);
        let full_span = Span::new(file_id, param.name.span.start, guard_span.end);
        let fix = Fix {
            id: format!(
                "redundant_proof_base_type:{}:{}",
                file_id.0, full_span.start
            ),
            title: format!("Simplify to `{} |> {guard_txt}`", param.name.value),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(replace_span, format!(" |> {guard_txt}"))],
            delta: None,
        };
        ctx.report(
            &registry::REDUNDANT_PROOF_BASE_TYPE,
            full_span,
            format!(
                "redundant base type before `|> {guard_txt}`; write `{} |> {guard_txt}` directly",
                param.name.value
            ),
        )
        .with_fix(fix);
    }
}

fn expr_references_other_param(
    ast: &Ast,
    typed: &TypedProgram,
    expr_id: ExprId,
    param_defs: &std::collections::HashMap<DefinitionId, &str>,
    this_param: DefinitionId,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(path) => typed
            .hir
            .resolve(path.span)
            .and_then(lang_hir::Resolution::definition)
            .is_some_and(|def| def != this_param && param_defs.contains_key(&def)),
        Expr::Member { base, .. } => {
            expr_references_other_param(ast, typed, *base, param_defs, this_param)
        }
        Expr::Unary { value, .. } => {
            expr_references_other_param(ast, typed, *value, param_defs, this_param)
        }
        _ => false,
    }
}

pub(super) fn check_proof_placement(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    fun: &Function,
) {
    if !ctx.may_fire(&registry::PROOF_PLACEMENT) {
        return;
    }
    let mode = ctx.config.options.proof_placement;
    if mode == ProofPlacement::Any {
        return;
    }
    let param_defs: std::collections::HashMap<DefinitionId, &str> = fun
        .signature
        .params
        .iter()
        .filter_map(|p| {
            let name = p.name.as_ref()?;
            let def_id = typed.hir.def_by_name_span(name.span)?;
            Some((def_id, name.value.as_str()))
        })
        .collect();

    match mode {
        ProofPlacement::Signature => {
            if fun.signature.where_proofs.is_empty() {
                return;
            }
            for wp in &fun.signature.where_proofs {
                let lang_syntax::syntax::WhereProofKind::Entry(
                    lang_syntax::syntax::RefinementPred::Named(path),
                ) = &wp.kind
                else {
                    continue;
                };
                let Some(last_seg) = path.segments.last() else {
                    continue;
                };
                let Some(lang_syntax::syntax::GenericArg::Value(first_arg)) =
                    last_seg.arguments.first()
                else {
                    continue;
                };
                let Expr::Path(arg_path) = &ast.expr(*first_arg).value else {
                    continue;
                };
                let Some(arg_def) = typed
                    .hir
                    .resolve(arg_path.span)
                    .and_then(lang_hir::Resolution::definition)
                else {
                    continue;
                };
                let Some(&param_name) = param_defs.get(&arg_def) else {
                    continue;
                };
                let proof_name = path
                    .segments
                    .iter()
                    .map(|s| s.name.value.as_str())
                    .collect::<Vec<_>>()
                    .join("::");
                let rest_args: Vec<&str> = last_seg
                    .arguments
                    .iter()
                    .skip(1)
                    .filter_map(|arg| match arg {
                        lang_syntax::syntax::GenericArg::Value(e) => {
                            let sp = ast.expr(*e).span;
                            src.get(sp.start..sp.end)
                        }
                        lang_syntax::syntax::GenericArg::Type(t) => {
                            let sp = ast.ty(*t).span;
                            src.get(sp.start..sp.end)
                        }
                        _ => None,
                    })
                    .collect();
                let suggested = if rest_args.is_empty() {
                    format!("{param_name} |> {proof_name}")
                } else {
                    format!("{param_name} |> {proof_name}<{}>", rest_args.join(", "))
                };
                ctx.report(
                    &registry::PROOF_PLACEMENT,
                    wp.span,
                    format!(
                        "precondition on parameter `{param_name}` belongs on the parameter under `proof_placement = \"signature\"`; write `{suggested}`"
                    ),
                );
            }
        }
        ProofPlacement::WhereMulti => {
            for param in &fun.signature.params {
                let Some(name) = &param.name else {
                    continue;
                };
                let Some(this_def) = typed.hir.def_by_name_span(name.span) else {
                    continue;
                };
                for guard in &param.guards {
                    let Some(last_seg) = guard.segments.last() else {
                        continue;
                    };
                    let refs_other = last_seg.arguments.iter().any(|arg| match arg {
                        lang_syntax::syntax::GenericArg::Value(expr_id) => {
                            expr_references_other_param(ast, typed, *expr_id, &param_defs, this_def)
                        }
                        _ => false,
                    });
                    if refs_other {
                        let proof_name = guard
                            .segments
                            .iter()
                            .map(|s| s.name.value.as_str())
                            .collect::<Vec<_>>()
                            .join("::");
                        let args_txt: Vec<&str> = last_seg
                            .arguments
                            .iter()
                            .filter_map(|arg| match arg {
                                lang_syntax::syntax::GenericArg::Value(e) => {
                                    let sp = ast.expr(*e).span;
                                    src.get(sp.start..sp.end)
                                }
                                lang_syntax::syntax::GenericArg::Type(t) => {
                                    let sp = ast.ty(*t).span;
                                    src.get(sp.start..sp.end)
                                }
                                _ => None,
                            })
                            .collect();
                        let suggested =
                            format!("{proof_name}<{}, {}>", name.value, args_txt.join(", "));
                        ctx.report(
                            &registry::PROOF_PLACEMENT,
                            guard.span,
                            format!(
                                "multi-parameter proof on `{}` belongs in `where` under `proof_placement = \"where_multi\"`; write `where {suggested}`",
                                name.value
                            ),
                        );
                    }
                }
            }
        }
        ProofPlacement::Any => {}
    }
}

fn param_expects_type_value(
    typed: &TypedProgram,
    path: &lang_syntax::syntax::Path,
    arg_idx: usize,
) -> bool {
    let Some(res) = typed.hir.resolve(path.span) else {
        return false;
    };
    let Some(def_id) = res.definition() else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    let Some(stmt) = def.stmt else {
        return false;
    };
    let def_file = def.name.span.file;
    let Some(file) = typed.hir.files().find(|f| f.id == def_file) else {
        return false;
    };
    let params = match &file.ast.stmt(stmt).value.kind {
        StmtKind::Type(decl) => match &decl.definition {
            TypeDefinition::Function(params, _) => params.as_slice(),
            _ => decl.generics.as_slice(),
        },
        StmtKind::Function(fun) => fun.generics.as_slice(),
        StmtKind::Effect { generics, .. } => generics.as_slice(),
        _ => return false,
    };
    let check_param = |p: &lang_syntax::syntax::GenericParam| {
        p.name
            .value
            .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
            && p.bound.first().is_some_and(|&bound| {
                matches!(
                    &file.ast.ty(bound).value,
                    Type::Named(bpath)
                        if bpath.segments.last().is_some_and(|seg| seg.name.value == "Type")
                )
            })
    };
    // Check direct position; also handle `|>` guard +1 subject shift when present.
    params.get(arg_idx).is_some_and(check_param)
        || (params.get(arg_idx + 1).is_some_and(check_param)
            && params.first().is_some_and(|p| {
                p.name
                    .value
                    .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
            }))
}

pub(super) fn check_nested_angle_generic_args(ctx: &mut LintContext<'_>, env: TypedEnv<'_>) {
    if !ctx.may_fire(&registry::NESTED_ANGLE_GENERIC_ARG) {
        return;
    }
    struct NestedAngleVisitor<'a, 'b> {
        ctx: &'a mut LintContext<'b>,
        env: TypedEnv<'a>,
        seen: std::collections::HashSet<Span>,
    }
    impl<'ast> lang_syntax::visit::AstVisitor<'ast> for NestedAngleVisitor<'_, '_> {
        fn visit_path(&mut self, ast: &'ast Ast, path: &'ast lang_syntax::syntax::Path) {
            if !self.ctx.is_in_pruned_meta_branch(path.span) {
                for seg in &path.segments {
                    for (arg_idx, arg) in seg.arguments.iter().enumerate() {
                        self.check_arg(ast, path, arg_idx, arg);
                    }
                }
            }
            lang_syntax::visit::walk_path(self, ast, path);
        }
    }
    impl NestedAngleVisitor<'_, '_> {
        fn check_arg(
            &mut self,
            ast: &Ast,
            path: &lang_syntax::syntax::Path,
            arg_idx: usize,
            arg: &lang_syntax::syntax::GenericArg,
        ) {
            let TypedEnv {
                typed,
                file_id,
                src,
                ..
            } = self.env;
            enum Kind {
                Quote { outer: Span, inner: Span },
                Unquote { outer: Span },
            }
            let found = match arg {
                lang_syntax::syntax::GenericArg::Value(expr_id) => {
                    let sp = ast.expr(*expr_id);
                    if let Expr::Quote(inner_ty) = sp.value
                        && !matches!(ast.ty(inner_ty).value, Type::Unquote(_))
                    {
                        Some(Kind::Quote {
                            outer: sp.span,
                            inner: ast.ty(inner_ty).span,
                        })
                    } else {
                        None
                    }
                }
                lang_syntax::syntax::GenericArg::Type(ty_id) => {
                    let sp = ast.ty(*ty_id);
                    if let Type::Unquote(inner_expr) = sp.value
                        && !matches!(ast.expr(inner_expr).value, Expr::Quote(_))
                    {
                        Some(Kind::Unquote { outer: sp.span })
                    } else {
                        None
                    }
                }
                lang_syntax::syntax::GenericArg::Angled {
                    unquote,
                    quote,
                    span,
                } => match typed.hir.angled_arg_kind(*span) {
                    Some(lang_hir::AngledKind::Quote) => {
                        if let Expr::Quote(inner_ty) = ast.expr(*quote).value
                            && !matches!(ast.ty(inner_ty).value, Type::Unquote(_))
                        {
                            Some(Kind::Quote {
                                outer: *span,
                                inner: ast.ty(inner_ty).span,
                            })
                        } else {
                            None
                        }
                    }
                    _ => {
                        if let Type::Unquote(inner_expr) = ast.ty(*unquote).value
                            && !matches!(ast.expr(inner_expr).value, Expr::Quote(_))
                        {
                            Some(Kind::Unquote { outer: *span })
                        } else {
                            None
                        }
                    }
                },
                lang_syntax::syntax::GenericArg::Mode(_)
                | lang_syntax::syntax::GenericArg::Effect(..) => None,
            };
            match found {
                Some(Kind::Quote { outer, inner }) => {
                    if !self.seen.insert(outer) {
                        return;
                    }
                    if param_expects_type_value(typed, path, arg_idx)
                        && let Some(inner_src) = src.get(inner.start..inner.end)
                    {
                        let fix = Fix {
                            id: format!("nested_angle_generic_arg:{}:{}", file_id.0, outer.start),
                            title: format!("Replace `<{inner_src}>` with bare type `{inner_src}`"),
                            safety: FixSafety::Safe,
                            kind: FixKind::Lint,
                            is_preferred: true,
                            is_organize_imports: false,
                            edits: vec![TextEdit::new(outer, inner_src.to_owned())],
                            delta: None,
                        };
                        self.ctx
                            .report(
                                &registry::NESTED_ANGLE_GENERIC_ARG,
                                outer,
                                format!(
                                    "nested `<{inner_src}>` inside generic argument list is unnecessary; this parameter accepts bare type `{inner_src}` directly"
                                ),
                            )
                            .with_fix(fix);
                    } else {
                        self.ctx
                            .report(
                                &registry::NESTED_ANGLE_GENERIC_ARG,
                                outer,
                                "nested `<...>` inside generic argument list obscures whether a type or `Type<T>` value is passed",
                            )
                            .with_help("bind `meta let TY = <...>` and pass `TY` cleanly");
                    }
                }
                Some(Kind::Unquote { outer }) => {
                    if !self.seen.insert(outer) {
                        return;
                    }
                    self.ctx
                        .report(
                            &registry::NESTED_ANGLE_GENERIC_ARG,
                            outer,
                            "nested `<...>` unquote inside generic argument list obscures whether a type or `Type<T>` value is passed",
                        )
                        .with_help(
                            "bind `type Elem = <...>` (or use the enclosing type parameter directly, or `?<...>` / `[]<...>` shorthand)",
                        );
                }
                None => {}
            }
        }
    }
    let mut visitor = NestedAngleVisitor {
        ctx,
        env,
        seen: std::collections::HashSet::new(),
    };
    lang_syntax::visit::walk_ast(&mut visitor, env.ast);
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

fn is_panic_call_expr(typed: &TypedProgram, ast: &Ast, expr_id: ExprId) -> bool {
    let inner = unwrap_single_block_expr(ast, expr_id);
    let Expr::Call { callee, .. } = &ast.expr(inner).value else {
        return false;
    };
    let Expr::Path(path) = &ast.expr(*callee).value else {
        return false;
    };
    typed
        .hir
        .resolve(path.span)
        .and_then(Resolution::definition)
        .is_some_and(|def_id| typed.hir.intrinsic(def_id) == Some(Intrinsic::Panic))
}

fn is_param_projection(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    param_defs: &std::collections::HashSet<DefinitionId>,
    refs_param: &mut bool,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(path) => {
            let is_param = typed
                .hir
                .resolve(path.span)
                .and_then(Resolution::definition)
                .is_some_and(|id| param_defs.contains(&id));
            if is_param {
                *refs_param = true;
            }
            is_param
        }
        Expr::Member {
            base, safe: false, ..
        }
        | Expr::Raw { base, safe: false } => {
            is_param_projection(typed, ast, *base, param_defs, refs_param)
        }
        _ => false,
    }
}

fn is_numeric_or_bool_ty(typed: &TypedProgram, ast: &Ast, expr_id: ExprId) -> bool {
    typed
        .types
        .get(&ast.expr(expr_id).span)
        .map(unwrap_refined_ty)
        .is_some_and(|ty| matches!(ty, Ty::Int | Ty::F32 | Ty::F64 | Ty::Bool))
}

fn is_solver_expressible_param_cond(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    param_defs: &std::collections::HashSet<DefinitionId>,
    refs_param: &mut bool,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(_) | Expr::Member { safe: false, .. } | Expr::Raw { safe: false, .. } => {
            is_param_projection(typed, ast, expr_id, param_defs, refs_param)
        }
        Expr::Literal(lit) => matches!(
            lit.kind,
            LiteralKind::Int | LiteralKind::F64 | LiteralKind::Bool | LiteralKind::Char
        ),
        Expr::Unary { op, value } if matches!(op.value.as_str(), "!" | "-") => {
            is_solver_expressible_param_cond(typed, ast, *value, param_defs, refs_param)
        }
        Expr::Binary { op, left, right } => match op.value.as_str() {
            "&&" | "||" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" => {
                is_solver_expressible_param_cond(typed, ast, *left, param_defs, refs_param)
                    && is_solver_expressible_param_cond(typed, ast, *right, param_defs, refs_param)
            }
            "==" | "!=" => {
                is_numeric_or_bool_ty(typed, ast, *left)
                    && is_numeric_or_bool_ty(typed, ast, *right)
                    && is_solver_expressible_param_cond(typed, ast, *left, param_defs, refs_param)
                    && is_solver_expressible_param_cond(typed, ast, *right, param_defs, refs_param)
            }
            _ => false,
        },
        Expr::In { value, target, .. } => {
            let val_ok =
                is_solver_expressible_param_cond(typed, ast, *value, param_defs, refs_param);
            if !val_ok {
                return false;
            }
            match target {
                InTarget::Range { start, end, .. } => {
                    start.is_none_or(|e| {
                        is_solver_expressible_param_cond(typed, ast, e, param_defs, refs_param)
                    }) && end.is_none_or(|e| {
                        is_solver_expressible_param_cond(typed, ast, e, param_defs, refs_param)
                    })
                }
                InTarget::Expr(t) => is_param_projection(typed, ast, *t, param_defs, refs_param),
            }
        }
        Expr::Call { callee, args } if args.len() == 1 => {
            let Some(arg0) = args.first() else {
                return false;
            };
            if arg0.name.is_some() {
                return false;
            }
            let Expr::Path(path) = &ast.expr(*callee).value else {
                return false;
            };
            let is_len = typed
                .hir
                .resolve(path.span)
                .and_then(Resolution::definition)
                .is_some_and(|id| typed.hir.intrinsic(id) == Some(Intrinsic::Len));
            is_len && is_param_projection(typed, ast, arg0.value, param_defs, refs_param)
        }
        _ => false,
    }
}

pub(super) fn check_prefer_precondition_over_panic_guard(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    visibility: Visibility,
    attrs: &[ExprId],
    fun: &Function,
    fn_fallible: bool,
    file_path: &str,
) {
    if !ctx.may_fire(&registry::PREFER_PRECONDITION_OVER_PANIC_GUARD) {
        return;
    }
    if visibility != Visibility::Private
        || fun.is_meta
        || fun.name.value == "main"
        || fn_fallible
        || file_path.ends_with("_test.ril")
        || file_path.starts_with("tests/")
        || file_path.contains("/tests/")
    {
        return;
    }
    let Some(body_id) = fun.body else {
        return;
    };
    let TypedEnv { typed, ast, .. } = env;
    if attrs_have_test_attr(typed, ast, attrs) {
        return;
    }
    let Expr::Block { statements, .. } = &ast.expr(body_id).value else {
        return;
    };
    let param_defs: std::collections::HashSet<DefinitionId> = fun
        .signature
        .params
        .iter()
        .filter_map(|p| {
            p.name
                .as_ref()
                .and_then(|n| typed.hir.def_by_name_span(n.span))
        })
        .collect();
    if param_defs.is_empty() {
        return;
    }
    for &stmt_id in statements {
        let StmtKind::Expr(expr_id) = ast.stmt(stmt_id).value.kind else {
            break;
        };
        let Expr::If {
            is_meta: false,
            condition,
            yes,
            no: None,
        } = &ast.expr(expr_id).value
        else {
            break;
        };
        if !is_panic_call_expr(typed, ast, *yes) {
            break;
        }
        let Some(cond_expr) = condition.as_single_expr() else {
            continue;
        };
        // Avoid double-reporting when `redundant_bounds_check` already flags a statically proved guard.
        if typed
            .proofs
            .proved_conditions
            .contains_key(&ast.expr(cond_expr).span)
        {
            continue;
        }
        let mut refs_param = false;
        if is_solver_expressible_param_cond(typed, ast, cond_expr, &param_defs, &mut refs_param)
            && refs_param
        {
            ctx.report(
                &registry::PREFER_PRECONDITION_OVER_PANIC_GUARD,
                ast.expr(expr_id).span,
                "leading `if ... { panic(...) }` guard on a private function can be expressed as a static precondition",
            )
            .with_help(
                "encode this requirement as a parameter refinement (`|>`), range type, or `where` precondition so callers prove it statically",
            );
        }
    }
}

fn is_closed_type_set_ast_type(
    typed: &TypedProgram,
    ast: &Ast,
    ty_id: TypeId,
    seen: &mut std::collections::HashSet<DefinitionId>,
) -> bool {
    match &ast.ty(ty_id).value {
        Type::TypeSet(_) => true,
        Type::Named(path) => {
            let Some(def_id) = typed
                .hir
                .resolve(path.span)
                .and_then(Resolution::definition)
            else {
                return false;
            };
            if !seen.insert(def_id) {
                return false;
            }
            let def = typed.hir.definition(def_id);
            let Some(stmt) = def.stmt else {
                return false;
            };
            let Some(file) = typed.hir.files().find(|f| f.id == def.name.span.file) else {
                return false;
            };
            let StmtKind::Type(decl) = &file.ast.stmt(stmt).value.kind else {
                return false;
            };
            if decl.kind != lang_syntax::syntax::TypeKind::Alias {
                return false;
            }
            let TypeDefinition::Data(inner) = &decl.definition else {
                return false;
            };
            is_closed_type_set_ast_type(typed, &file.ast, *inner, seen)
        }
        _ => false,
    }
}

fn collect_refs_in_span(
    typed: &TypedProgram,
    outer: Span,
    target: DefinitionId,
    out: &mut std::collections::HashSet<Span>,
) {
    for (sp, rid) in typed.hir.references_within(outer) {
        if rid == target && sp.end <= outer.end {
            out.insert(sp);
        }
    }
}

pub(super) fn check_redundant_type_fn_generic(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    visibility: Visibility,
    params: &[GenericParam],
    body: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_TYPE_FN_GENERIC) {
        return;
    }
    let v = params
        .iter()
        .take_while(|p| {
            p.name
                .value
                .starts_with(|c: char| c.is_ascii_lowercase() || c == '_')
        })
        .count();
    if v == 0 || v == params.len() {
        return;
    }
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let (value_params, type_params) = params.split_at(v);
    let body_span = ast.expr(body).span;

    for tp in type_params {
        if tp.is_effect || !tp.guards.is_empty() || tp.default.is_some() || tp.bound.is_empty() {
            continue;
        }
        let is_domain = tp.bound.len() > 1
            || tp.bound.first().is_some_and(|&first_ty| {
                is_closed_type_set_ast_type(
                    typed,
                    ast,
                    first_ty,
                    &mut std::collections::HashSet::new(),
                )
            });
        if !is_domain {
            continue;
        }
        let Some(tp_def_id) = typed.hir.def_by_name_span(tp.name.span) else {
            continue;
        };
        let mut refs = std::collections::HashSet::new();
        for p in params {
            for &b in &p.bound {
                collect_refs_in_span(typed, ast.ty(b).span, tp_def_id, &mut refs);
            }
            for g in &p.guards {
                collect_refs_in_span(typed, g.span, tp_def_id, &mut refs);
            }
            if let Some(d) = &p.default {
                let d_span = match d {
                    lang_syntax::syntax::GenericArg::Type(t) => Some(ast.ty(*t).span),
                    lang_syntax::syntax::GenericArg::Value(e) => Some(ast.expr(*e).span),
                    lang_syntax::syntax::GenericArg::Effect(_, s)
                    | lang_syntax::syntax::GenericArg::Angled { span: s, .. } => Some(*s),
                    lang_syntax::syntax::GenericArg::Mode(m) => m
                        .mode_span
                        .or(m.slot_path.as_ref().map(|p| p.span))
                        .or(m.mode_path.as_ref().map(|p| p.span)),
                };
                if let Some(ds) = d_span {
                    collect_refs_in_span(typed, ds, tp_def_id, &mut refs);
                }
            }
        }
        collect_refs_in_span(typed, body_span, tp_def_id, &mut refs);
        if refs.len() != 1 {
            continue;
        }
        let Some(&sole_span) = refs.iter().next() else {
            continue;
        };
        let Some((vp, val_span)) = value_params.iter().find_map(|vp| {
            let [bound_ty] = vp.bound.as_slice() else {
                return None;
            };
            let node = ast.ty(*bound_ty);
            let Type::Named(path) = &node.value else {
                return None;
            };
            let [seg] = path.segments.as_slice() else {
                return None;
            };
            (path.span == sole_span && seg.arguments.is_empty()).then_some((vp, node.span))
        }) else {
            continue;
        };
        let (Some(&first_b), Some(&last_b)) = (tp.bound.first(), tp.bound.last()) else {
            continue;
        };
        let bound_start = ast.ty(first_b).span.start;
        let bound_end = ast.ty(last_b).span.end;
        let Some(bound_text) = src.get(bound_start..bound_end).map(str::trim) else {
            continue;
        };
        let mut builder = ctx
            .report(
                &registry::REDUNDANT_TYPE_FN_GENERIC,
                tp.name.span,
                format!(
                    "type parameter `{}` is only used as the type of `{}` and can be replaced directly by `{bound_text}`",
                    tp.name.value, vp.name.value
                ),
            )
            .with_label(val_span, format!("write `{}: {bound_text}` directly", vp.name.value));

        // Build non-overlapping autofix by removing the preceding comma + trailing type param.
        let bytes = src.as_bytes();
        let mut comma_search = tp.name.span.start;
        while comma_search > 0
            && matches!(
                bytes.get(comma_search - 1),
                Some(b' ' | b'\t' | b'\n' | b'\r')
            )
        {
            comma_search -= 1;
        }
        if comma_search > 0
            && bytes.get(comma_search - 1) == Some(&b',')
            && val_span.end < comma_search
        {
            let del_start = comma_search - 1;
            let del_end = bound_end;
            let val_src = src.get(val_span.start..val_span.end).unwrap_or("");
            let del_src = src.get(del_start..del_end).unwrap_or("");
            if !val_src.contains("--") && !del_src.contains("--") && !bound_text.contains("--") {
                let safety = if visibility == Visibility::Private {
                    FixSafety::Safe
                } else {
                    FixSafety::Assist
                };
                builder = builder.with_fix(Fix {
                    id: format!(
                        "redundant_type_fn_generic:{}:{}",
                        file_id.0, tp.name.span.start
                    ),
                    title: format!(
                        "Inline `{bound_text}` on `{}` and remove `{}`",
                        vp.name.value, tp.name.value
                    ),
                    safety,
                    kind: FixKind::Lint,
                    is_preferred: true,
                    is_organize_imports: false,
                    edits: vec![
                        TextEdit::new(val_span, bound_text.to_owned()),
                        TextEdit::new(Span::new(file_id, del_start, del_end), String::new()),
                    ],
                    delta: None,
                });
            }
        }
        let _ = builder;
    }
}
