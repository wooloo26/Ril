use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{Ast, Expr, ExprId, Function, Pattern, StmtKind, Type, TypeDefinition};
use lang_ty::{Callable, TypedProgram};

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

pub(super) fn check_redundant_proof_base_types(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    fun: &Function,
    callable: Option<&Callable>,
) {
    if ctx.may_fire(&registry::PREFER_RANGE_TYPE_OVER_BETWEEN) {
        let file_path = typed
            .hir
            .file(file_id)
            .path
            .to_string_lossy()
            .replace('\\', "/");
        if !file_path.ends_with("std/core.ril") {
            let check_between = |ctx: &mut LintContext<'_>, guard: &lang_syntax::syntax::Path| {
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
                        .ends_with("std/core.ril")
                {
                    return;
                }
                let Some(seg) = guard.segments.last() else {
                    return;
                };
                let [
                    lang_syntax::syntax::GenericArg::Value(lo_id),
                    lang_syntax::syntax::GenericArg::Value(hi_id),
                ] = seg.arguments.as_slice()
                else {
                    return;
                };
                let lo_sp = ast.expr(*lo_id).span;
                let hi_sp = ast.expr(*hi_id).span;
                let (Some(lo_txt), Some(hi_txt)) = (
                    src.get(lo_sp.start..lo_sp.end).map(str::trim),
                    src.get(hi_sp.start..hi_sp.end).map(str::trim),
                ) else {
                    return;
                };
                let repl = format!("{lo_txt}..={hi_txt}");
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
            };
            for param in &fun.signature.params {
                for guard in &param.guards {
                    check_between(ctx, guard);
                }
            }
            for guard in &fun.signature.guards {
                check_between(ctx, guard);
            }
        }
    }

    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    for param in &fun.signature.params {
        let Some(first_guard) = param.guards.first() else {
            continue;
        };
        let Some(ty_id) = param.ty else {
            continue;
        };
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
            let ty_span = ast.ty(ty_id).span;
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

    // Check return type (skip `?T |> Proof` and `!<T, E> |> Proof` payload proofs).
    let Some(first_ret_guard) = fun.signature.guards.first() else {
        return;
    };
    let Some(ret_ty_id) = fun.signature.result else {
        return;
    };
    let ret_ty_node = ast.ty(ret_ty_id);
    if matches!(ret_ty_node.value, Type::Option(_) | Type::Result(_, _)) {
        return;
    }
    if callable.is_some_and(|c| c.result.is_option(&typed.hir) || c.result.is_result(&typed.hir)) {
        return;
    }
    let Some(tf_id) = typed.hir.resolve_static_proof_guard(first_ret_guard) else {
        return;
    };
    if !static_proof_uniquely_determines_subject(typed, tf_id) {
        return;
    }
    let guard_span = first_ret_guard.span;
    let Some(guard_txt) = src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let full_span = Span::new(file_id, ret_ty_node.span.start, guard_span.end);
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            file_id.0, full_span.start
        ),
        title: format!("Simplify return type to `|> {guard_txt}`"),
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
            "redundant return base type before `|> {guard_txt}`; write `|> {guard_txt}` directly"
        ),
    )
    .with_fix(fix);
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
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE) {
        return;
    }
    let (Some(_ty_id), Some(first_guard)) = (ty, guards.first()) else {
        return;
    };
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
    typed: &TypedProgram,
    file_id: FileId,
    src: &str,
    params: &[lang_syntax::syntax::GenericParam],
) {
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
        if param.bound.is_empty() {
            continue;
        }
        let Some(first_guard) = param.guards.first() else {
            continue;
        };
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
