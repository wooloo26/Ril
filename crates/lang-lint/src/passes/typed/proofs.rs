use lang_hir::{DefinitionId, DefinitionKind, Intrinsic, Resolution};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{
    Ast, Expr, ExprId, Function, GenericParam, InTarget, LiteralKind, Pattern, RefinementPred,
    StmtKind, Type, TypeDefinition, TypeId, Visibility,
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
    let TypeDefinition::Function(params, _, _) = &decl.definition else {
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
        return false;
    }
    if let [only] = subject.bound.as_slice()
        && let Type::Refined(None, preds) = &file.ast.ty(*only).value
    {
        return preds
            .first()
            .and_then(|pred| match pred {
                RefinementPred::Named(g) => typed.hir.resolve_static_proof_guard(g),
                _ => None,
            })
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
    let stmt_node = def_file.ast.stmt(stmt);
    let StmtKind::Type(decl) = &stmt_node.value.kind else {
        return false;
    };
    let TypeDefinition::Function(params, ret, body) = &decl.definition else {
        return false;
    };
    if is_pure_type_alias_wrapper(
        typed,
        &def_file.ast,
        stmt_node.value.visibility,
        &stmt_node.value.attrs,
        decl,
        params,
        *ret,
        *body,
    )
    .is_some()
    {
        return false;
    }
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
    // A refinement is already a pipeline. Keep the constructor around its
    // argument instead of rewriting Box<int |> NonZero> as (int |> NonZero) |> Box.
    if matches!(first_node.value, Type::Refined(..)) {
        return None;
    }
    let lhs_rendered = if let Some(chained) =
        render_piped_type_call(typed, ast, src, &first_node.value, first_node.span, false)
    {
        chained
    } else {
        let first_txt = src.get(first_node.span.start..first_node.span.end)?.trim();
        let needs_lhs_parens = matches!(first_node.value, Type::Callable(_) | Type::TypeSet(_))
            && !(first_txt.starts_with('(') && first_txt.ends_with(')'));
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
                lang_syntax::syntax::GenericArg::Effect(_, s) => *s,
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
                if is_pure_range_type_alias(typed, def_id, &mut std::collections::HashSet::new()) {
                    return false;
                }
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

fn is_default_range_scalar_base(ast: &Ast, ty_id: TypeId) -> bool {
    let Type::Named(path) = &ast.ty(ty_id).value else {
        return false;
    };
    path.segments.len() == 1
        && path.segments.first().is_some_and(|seg| {
            matches!(seg.name.value.as_str(), "int" | "f64") && seg.arguments.is_empty()
        })
}

#[derive(Clone, Copy)]
enum RedundantLeadingKind {
    RedundantBaseForPredicate,
    RedundantBaseForRange,
    PipeOnPureRange,
}

fn classify_leading_refined_type(
    typed: &TypedProgram,
    ast: &Ast,
    ty_id: TypeId,
    allow_non_range_predicate: bool,
) -> Option<(RedundantLeadingKind, Span)> {
    let Type::Refined(base_opt, preds) = &ast.ty(ty_id).value else {
        return None;
    };
    let first = preds.first()?;
    match (base_opt, first) {
        (None, RefinementPred::Range { span, .. }) => {
            Some((RedundantLeadingKind::PipeOnPureRange, *span))
        }
        (None, RefinementPred::Named(path)) => {
            let tf_id = typed.hir.resolve_static_proof_guard(path)?;
            if is_pure_range_type_alias(typed, tf_id, &mut std::collections::HashSet::new()) {
                Some((RedundantLeadingKind::PipeOnPureRange, path.span))
            } else {
                None
            }
        }
        (Some(base_id), RefinementPred::Range { span, .. }) => {
            if is_default_range_scalar_base(ast, *base_id) {
                Some((RedundantLeadingKind::RedundantBaseForRange, *span))
            } else {
                None
            }
        }
        (Some(base_id), RefinementPred::Named(path)) => {
            if !is_plain_unrefined_base_type(typed, ast, *base_id) {
                return None;
            }
            let tf_id = typed.hir.resolve_static_proof_guard(path)?;
            if !static_proof_uniquely_determines_subject(typed, tf_id) {
                return None;
            }
            if is_pure_range_type_alias(typed, tf_id, &mut std::collections::HashSet::new()) {
                Some((RedundantLeadingKind::RedundantBaseForRange, path.span))
            } else if allow_non_range_predicate {
                Some((RedundantLeadingKind::RedundantBaseForPredicate, path.span))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn report_redundant_named_slot(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    slot_span: Span,
    slot_txt: &str,
    ty_id: TypeId,
) {
    let Some((kind, guard_span)) = classify_leading_refined_type(env.typed, env.ast, ty_id, true)
    else {
        return;
    };
    let Some(guard_txt) = env.src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let sep = match kind {
        RedundantLeadingKind::RedundantBaseForPredicate => " |> ",
        RedundantLeadingKind::RedundantBaseForRange | RedundantLeadingKind::PipeOnPureRange => ": ",
    };
    let replace_span = Span::new(env.file_id, slot_span.end, guard_span.end);
    let full_span = Span::new(env.file_id, slot_span.start, guard_span.end);
    let message = match kind {
        RedundantLeadingKind::PipeOnPureRange => format!(
            "pure range `{guard_txt}` is a type; write `{slot_txt}: {guard_txt}` instead of `|> {guard_txt}`"
        ),
        RedundantLeadingKind::RedundantBaseForRange
        | RedundantLeadingKind::RedundantBaseForPredicate => format!(
            "redundant base type before `|> {guard_txt}`; write `{slot_txt}{sep}{guard_txt}` directly"
        ),
    };
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            env.file_id.0, full_span.start
        ),
        title: format!("Simplify to `{slot_txt}{sep}{guard_txt}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(replace_span, format!("{sep}{guard_txt}"))],
        delta: None,
    };
    ctx.report(&registry::REDUNDANT_PROOF_BASE_TYPE, full_span, message)
        .with_fix(fix);
}

fn report_redundant_standalone_type(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    ty_id: TypeId,
    allow_non_range_predicate: bool,
) {
    let Some((kind, guard_span)) =
        classify_leading_refined_type(env.typed, env.ast, ty_id, allow_non_range_predicate)
    else {
        return;
    };
    let Some(guard_txt) = env.src.get(guard_span.start..guard_span.end) else {
        return;
    };
    let ty_span = env.ast.ty(ty_id).span;
    let full_span = Span::new(env.file_id, ty_span.start, guard_span.end);
    let replacement = match kind {
        RedundantLeadingKind::RedundantBaseForPredicate => format!("|> {guard_txt}"),
        RedundantLeadingKind::RedundantBaseForRange | RedundantLeadingKind::PipeOnPureRange => {
            guard_txt.to_owned()
        }
    };
    let message = match kind {
        RedundantLeadingKind::PipeOnPureRange => format!(
            "pure range `{guard_txt}` is a type; write `{replacement}` instead of `|> {guard_txt}`"
        ),
        RedundantLeadingKind::RedundantBaseForRange
        | RedundantLeadingKind::RedundantBaseForPredicate => {
            format!("redundant base type before `|> {guard_txt}`; write `{replacement}` directly")
        }
    };
    let fix = Fix {
        id: format!(
            "redundant_proof_base_type:{}:{}",
            env.file_id.0, full_span.start
        ),
        title: format!("Simplify to `{replacement}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(full_span, replacement)],
        delta: None,
    };
    ctx.report(&registry::REDUNDANT_PROOF_BASE_TYPE, full_span, message)
        .with_fix(fix);
}

fn is_nominal_redundant_range_payload(
    ast: &Ast,
    decl: &lang_syntax::syntax::TypeDecl,
) -> Option<TypeId> {
    if decl.kind != lang_syntax::syntax::TypeKind::Nominal {
        return None;
    }
    let TypeDefinition::Data(data_ty) = decl.definition else {
        return None;
    };
    let Type::Refined(Some(base_id), preds) = &ast.ty(data_ty).value else {
        return None;
    };
    let [RefinementPred::Range { .. }] = preds.as_slice() else {
        return None;
    };
    let Type::Named(base_path) = &ast.ty(*base_id).value else {
        return None;
    };
    let is_prim_num = base_path.segments.len() == 1
        && base_path.segments.first().is_some_and(|s| {
            matches!(s.name.value.as_str(), "int" | "f32" | "f64") && s.arguments.is_empty()
        });
    is_prim_num.then_some(data_ty)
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

pub(super) fn check_type_level_proof_lints(ctx: &mut LintContext<'_>, env: TypedEnv<'_>) {
    if !ctx.may_fire(&registry::REDUNDANT_PROOF_BASE_TYPE)
        && !ctx.may_fire(&registry::PREFER_IN_RANGE)
    {
        return;
    }

    struct TypeProofVisitor<'a, 'b> {
        ctx: &'a mut LintContext<'b>,
        env: TypedEnv<'a>,
        handled_types: std::collections::HashSet<TypeId>,
        in_type_pattern: bool,
        in_predicate: bool,
    }
    impl<'ast> lang_syntax::visit::AstVisitor<'ast> for TypeProofVisitor<'_, '_> {
        fn visit_stmt(&mut self, ast: &'ast Ast, stmt_id: lang_syntax::syntax::StmtId) {
            let node = ast.stmt(stmt_id);
            if !self.ctx.is_in_pruned_meta_branch(node.span) {
                match &node.value.kind {
                    StmtKind::Function(fun) => {
                        check_redundant_param_proof_base_types(
                            self.ctx,
                            self.env,
                            &fun.signature.params,
                            &mut self.handled_types,
                        );
                        check_redundant_generic_proof_base_types(
                            self.ctx,
                            self.env,
                            &fun.generics,
                            &mut self.handled_types,
                        );
                    }
                    StmtKind::Type(decl) => {
                        check_redundant_generic_proof_base_types(
                            self.ctx,
                            self.env,
                            &decl.generics,
                            &mut self.handled_types,
                        );
                        if let TypeDefinition::Function(params, _, _) = &decl.definition {
                            check_redundant_generic_proof_base_types(
                                self.ctx,
                                self.env,
                                params,
                                &mut self.handled_types,
                            );
                        }
                        if let Some(skip_ty) = is_nominal_redundant_range_payload(ast, decl) {
                            self.handled_types.insert(skip_ty);
                        }
                    }
                    StmtKind::Effect { generics, .. } => {
                        check_redundant_generic_proof_base_types(
                            self.ctx,
                            self.env,
                            generics,
                            &mut self.handled_types,
                        );
                    }
                    StmtKind::Binding(binding) => {
                        if let Some(ty_id) = binding.ty {
                            self.handled_types.insert(ty_id);
                            let pat_span = ast.pattern(binding.pattern).span;
                            let pat_txt = self
                                .env
                                .src
                                .get(pat_span.start..pat_span.end)
                                .unwrap_or("_");
                            report_redundant_named_slot(
                                self.ctx, self.env, pat_span, pat_txt, ty_id,
                            );
                        }
                    }
                    _ => {}
                }
            }
            lang_syntax::visit::walk_stmt(self, ast, stmt_id);
        }

        fn visit_ty(&mut self, ast: &'ast Ast, ty_id: TypeId) {
            let node = ast.ty(ty_id);
            if !self.ctx.is_in_pruned_meta_branch(node.span) {
                match &node.value {
                    Type::Callable(sig) => {
                        check_redundant_param_proof_base_types(
                            self.ctx,
                            self.env,
                            &sig.params,
                            &mut self.handled_types,
                        );
                    }
                    Type::Record { fields, .. } => {
                        for f in fields {
                            self.handled_types.insert(f.ty);
                            report_redundant_named_slot(
                                self.ctx,
                                self.env,
                                f.name.span,
                                &f.name.value,
                                f.ty,
                            );
                        }
                    }
                    Type::Refined(_, _)
                        if !self.in_type_pattern && !self.handled_types.contains(&ty_id) =>
                    {
                        report_redundant_standalone_type(self.ctx, self.env, ty_id, false);
                    }
                    _ => {}
                }
            }
            lang_syntax::visit::walk_ty(self, ast, ty_id);
        }

        fn visit_pattern(&mut self, ast: &'ast Ast, pat_id: lang_syntax::syntax::PatternId) {
            let node = ast.pattern(pat_id);
            if !self.ctx.is_in_pruned_meta_branch(node.span) {
                match &node.value {
                    Pattern::Type(_) => {
                        let prev = self.in_type_pattern;
                        self.in_type_pattern = true;
                        lang_syntax::visit::walk_pattern(self, ast, pat_id);
                        self.in_type_pattern = prev;
                        return;
                    }
                    Pattern::Typed { pattern: inner, ty } => {
                        self.handled_types.insert(*ty);
                        let inner_sp = ast.pattern(*inner).span;
                        let inner_txt = self
                            .env
                            .src
                            .get(inner_sp.start..inner_sp.end)
                            .unwrap_or("_");
                        report_redundant_named_slot(self.ctx, self.env, inner_sp, inner_txt, *ty);
                    }
                    _ => {}
                }
            }
            lang_syntax::visit::walk_pattern(self, ast, pat_id);
        }

        fn visit_refinement_pred(&mut self, ast: &'ast Ast, predicate: &'ast RefinementPred) {
            let previous = self.in_predicate;
            self.in_predicate = matches!(
                predicate,
                RefinementPred::Expr(_) | RefinementPred::Lambda { .. }
            );
            lang_syntax::visit::walk_refinement_pred(self, ast, predicate);
            self.in_predicate = previous;
        }

        fn visit_expr(&mut self, ast: &'ast Ast, expr_id: ExprId) {
            let node = ast.expr(expr_id);
            // Contracts are outside the runtime expression walk. Do not rerun
            // the rule on type function bodies with whole-declaration fixes.
            if self.in_predicate
                && let Expr::Binary { op, left, right } = &node.value
                && matches!(op.value.as_str(), "&&" | "||")
                && self.ctx.may_fire(&registry::PREFER_IN_RANGE)
                && !self.ctx.is_in_pruned_meta_branch(node.span)
            {
                let path = self
                    .env
                    .typed
                    .hir
                    .file(self.env.file_id)
                    .path
                    .to_string_lossy();
                super::exprs::check_prefer_in_range(
                    self.ctx, self.env, &op.value, *left, *right, &path,
                );
            }
            if !self.ctx.is_in_pruned_meta_branch(node.span)
                && let Expr::Closure { params, .. } = &node.value
            {
                check_redundant_param_proof_base_types(
                    self.ctx,
                    self.env,
                    params,
                    &mut self.handled_types,
                );
            }
            lang_syntax::visit::walk_expr(self, ast, expr_id);
        }
    }

    let mut visitor = TypeProofVisitor {
        ctx,
        env,
        handled_types: std::collections::HashSet::new(),
        in_type_pattern: false,
        in_predicate: false,
    };
    lang_syntax::visit::walk_ast(&mut visitor, env.ast);
}

fn check_redundant_param_proof_base_types(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    params: &[lang_syntax::syntax::Parameter],
    handled_types: &mut std::collections::HashSet<TypeId>,
) {
    for param in params {
        let Some(ty_id) = param.ty else {
            continue;
        };
        handled_types.insert(ty_id);
        if let Some(name) = &param.name {
            report_redundant_named_slot(ctx, env, name.span, &name.value, ty_id);
        } else if let Some(pat_id) = param.pattern {
            let pat_span = env.ast.pattern(pat_id).span;
            let pat_txt = env.src.get(pat_span.start..pat_span.end).unwrap_or("_");
            report_redundant_named_slot(ctx, env, pat_span, pat_txt, ty_id);
        } else {
            report_redundant_standalone_type(ctx, env, ty_id, true);
        }
    }
}

fn check_redundant_generic_proof_base_types(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    params: &[lang_syntax::syntax::GenericParam],
    handled_types: &mut std::collections::HashSet<TypeId>,
) {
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
        let Some(&ty_id) = param.bound.first() else {
            continue;
        };
        handled_types.insert(ty_id);
        report_redundant_named_slot(ctx, env, param.name.span, &param.name.value, ty_id);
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
                if let Some(ty_id) = param.ty
                    && let lang_syntax::syntax::Type::Refined(_, preds) = &ast.ty(ty_id).value
                {
                    for pred in preds {
                        if let RefinementPred::In { target, span } = pred {
                            let refs_other = match target {
                                InTarget::Expr(expr_id) => expr_references_other_param(
                                    ast,
                                    typed,
                                    *expr_id,
                                    &param_defs,
                                    this_def,
                                ),
                                InTarget::Range { start, end, .. } => {
                                    start.is_some_and(|e| {
                                        expr_references_other_param(
                                            ast,
                                            typed,
                                            e,
                                            &param_defs,
                                            this_def,
                                        )
                                    }) || end.is_some_and(|e| {
                                        expr_references_other_param(
                                            ast,
                                            typed,
                                            e,
                                            &param_defs,
                                            this_def,
                                        )
                                    })
                                }
                            };
                            if refs_other {
                                let target_span = match target {
                                    InTarget::Expr(e) => ast.expr(*e).span,
                                    InTarget::Range { span: rspan, .. } => *rspan,
                                };
                                let target_txt =
                                    src.get(target_span.start..target_span.end).unwrap_or("...");
                                let suggested = format!("in({}, {target_txt})", name.value);
                                ctx.report(
                                    &registry::PROOF_PLACEMENT,
                                    *span,
                                    format!(
                                        "multi-parameter proof on `{}` belongs in `where` under `proof_placement = \"where_multi\"`; write `where {suggested}`",
                                        name.value
                                    ),
                                );
                            }
                        }
                    }
                }
                for guard in ast.refined_named_guards_opt(param.ty) {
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
            TypeDefinition::Function(params, _, _) => params.as_slice(),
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
            && p.bound
                .first()
                .is_some_and(|&bound| matches!(&file.ast.ty(bound).value, Type::TypeValue(_)))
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
            let found = match arg {
                lang_syntax::syntax::GenericArg::Value(expr_id) => {
                    let sp = ast.expr(*expr_id);
                    if let Expr::Quote(lang_syntax::syntax::QuoteTarget::Type(inner_ty)) = sp.value
                    {
                        Some((sp.span, ast.ty(inner_ty).span))
                    } else {
                        None
                    }
                }
                lang_syntax::syntax::GenericArg::Type(_)
                | lang_syntax::syntax::GenericArg::Mode(_)
                | lang_syntax::syntax::GenericArg::Effect(..) => None,
            };
            if let Some((outer, inner)) = found {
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
                            "nested `<...>` inside generic argument list obscures whether a type or `type<T>` value is passed",
                        )
                        .with_help("bind `meta let TY = <...>` and pass `TY` cleanly");
                }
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
        def.name.value == "Case" && typed.hir.is_testing_stdlib_file(def.name.span.file)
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
    ret: lang_syntax::syntax::TypeFnReturn,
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
        if tp.is_effect
            || !ast.generic_param_named_guards(tp).is_empty()
            || tp.default.is_some()
            || tp.bound.is_empty()
        {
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
            if let Some(d) = &p.default {
                let d_span = match d {
                    lang_syntax::syntax::GenericArg::Type(t) => Some(ast.ty(*t).span),
                    lang_syntax::syntax::GenericArg::Value(e) => Some(ast.expr(*e).span),
                    lang_syntax::syntax::GenericArg::Effect(_, s) => Some(*s),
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
        if let lang_syntax::syntax::TypeFnReturn::Type(ret_ty) = ret {
            collect_refs_in_span(typed, ast.ty(ret_ty).span, tp_def_id, &mut refs);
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

#[derive(Clone, Debug)]
pub(super) enum ConstIntBound {
    Lit(i128),
    Const(String),
}

impl ConstIntBound {
    fn render(&self) -> String {
        match self {
            Self::Lit(n) => n.to_string(),
            Self::Const(s) => s.clone(),
        }
    }
}

fn parse_int_literal_i128(text: &str) -> Option<i128> {
    let clean: String = text.chars().filter(|&c| c != '_').collect();
    if let Some(rest) = clean
        .strip_prefix("0x")
        .or_else(|| clean.strip_prefix("0X"))
    {
        i128::from_str_radix(rest, 16).ok()
    } else if let Some(rest) = clean
        .strip_prefix("0o")
        .or_else(|| clean.strip_prefix("0O"))
    {
        i128::from_str_radix(rest, 8).ok()
    } else if let Some(rest) = clean
        .strip_prefix("0b")
        .or_else(|| clean.strip_prefix("0B"))
    {
        i128::from_str_radix(rest, 2).ok()
    } else {
        clean.parse::<i128>().ok()
    }
}

pub(super) fn extract_const_int_bound(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
) -> Option<ConstIntBound> {
    let node = ast.expr(expr_id);
    match &node.value {
        Expr::Literal(lit) if lit.kind == lang_syntax::syntax::LiteralKind::Int => {
            parse_int_literal_i128(&lit.text).map(ConstIntBound::Lit)
        }
        Expr::Unary { op, value } if op.value == "-" => {
            if let Expr::Literal(lit) = &ast.expr(*value).value
                && lit.kind == lang_syntax::syntax::LiteralKind::Int
            {
                parse_int_literal_i128(&lit.text)
                    .and_then(i128::checked_neg)
                    .map(ConstIntBound::Lit)
            } else {
                None
            }
        }
        Expr::Path(path) => {
            let def_id = typed
                .hir
                .resolve(path.span)
                .and_then(Resolution::definition)?;
            if typed.hir.definition(def_id).kind != lang_hir::DefinitionKind::Constant {
                return None;
            }
            let ty = typed.types.get(&node.span)?;
            if ty.erased_base() != Ty::Int {
                return None;
            }
            let txt = src.get(path.span.start..path.span.end)?.trim();
            (!txt.is_empty()).then(|| ConstIntBound::Const(txt.to_owned()))
        }
        _ => None,
    }
}

fn is_param_path(
    typed: &TypedProgram,
    ast: &Ast,
    expr_id: ExprId,
    param_def: DefinitionId,
) -> bool {
    matches!(
        &ast.expr(expr_id).value,
        Expr::Path(p)
            if typed
                .hir
                .resolve(p.span)
                .and_then(Resolution::definition)
                == Some(param_def)
    )
}

#[derive(Clone, Debug)]
struct IntInterval {
    lo: Option<ConstIntBound>,
    hi: Option<(ConstIntBound, bool)>,
}

fn extract_single_cmp_interval(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    param_def: DefinitionId,
) -> Option<IntInterval> {
    let Expr::Binary { op, left, right } = &ast.expr(expr_id).value else {
        return None;
    };
    let (op_norm, bound_expr) = if is_param_path(typed, ast, *left, param_def) {
        (op.value.as_str(), *right)
    } else if is_param_path(typed, ast, *right, param_def) {
        let flipped = match op.value.as_str() {
            "<" => ">",
            "<=" => ">=",
            ">" => "<",
            ">=" => "<=",
            _ => return None,
        };
        (flipped, *left)
    } else {
        return None;
    };
    let bound = extract_const_int_bound(typed, ast, src, bound_expr)?;
    match op_norm {
        ">=" => Some(IntInterval {
            lo: Some(bound),
            hi: None,
        }),
        ">" => match bound {
            ConstIntBound::Lit(n) => Some(IntInterval {
                lo: Some(ConstIntBound::Lit(n.checked_add(1)?)),
                hi: None,
            }),
            ConstIntBound::Const(_) => None,
        },
        "<=" => Some(IntInterval {
            lo: None,
            hi: Some((bound, true)),
        }),
        "<" => Some(IntInterval {
            lo: None,
            hi: Some((bound, false)),
        }),
        _ => None,
    }
}

fn extract_int_range_interval(
    typed: &TypedProgram,
    ast: &Ast,
    src: &str,
    expr_id: ExprId,
    param_def: DefinitionId,
) -> Option<IntInterval> {
    match &ast.expr(expr_id).value {
        Expr::In {
            value,
            target:
                InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                },
            ..
        } if is_param_path(typed, ast, *value, param_def) => {
            if start.is_none() && end.is_none() {
                return None;
            }
            let lo = match start {
                Some(s) => Some(extract_const_int_bound(typed, ast, src, *s)?),
                None => None,
            };
            let hi = match end {
                Some(e) => Some((extract_const_int_bound(typed, ast, src, *e)?, *inclusive)),
                None => None,
            };
            Some(IntInterval { lo, hi })
        }
        Expr::Binary { op, left, right } if op.value == "&&" => {
            let a = extract_single_cmp_interval(typed, ast, src, *left, param_def)?;
            let b = extract_single_cmp_interval(typed, ast, src, *right, param_def)?;
            match (a.lo, a.hi, b.lo, b.hi) {
                (Some(lo), None, None, Some(hi)) | (None, Some(hi), Some(lo), None) => {
                    Some(IntInterval {
                        lo: Some(lo),
                        hi: Some(hi),
                    })
                }
                _ => None,
            }
        }
        _ => extract_single_cmp_interval(typed, ast, src, expr_id, param_def),
    }
}

fn is_plain_primitive_ty_ast(ast: &Ast, ty_id: TypeId, name: &str) -> bool {
    matches!(
        &ast.ty(ty_id).value,
        Type::Named(path)
            if path.segments.len() == 1
                && path
                    .segments
                    .first()
                    .is_some_and(|s| s.name.value == name && s.arguments.is_empty())
    )
}

fn is_valid_type_alias_rep(ast: &Ast, ty_id: TypeId) -> bool {
    match &ast.ty(ty_id).value {
        Type::Named(path) => path.segments.iter().all(|seg| {
            seg.arguments.iter().all(|arg| match arg {
                lang_syntax::syntax::GenericArg::Type(t) => is_valid_type_alias_rep(ast, *t),
                _ => true,
            })
        }),
        Type::Unit | Type::Literal(_) | Type::Range { .. } => true,
        Type::Tuple(elems) => elems.iter().all(|(_, t)| is_valid_type_alias_rep(ast, *t)),
        Type::Array(_, elem) | Type::Option(elem) | Type::Raw(elem) => {
            is_valid_type_alias_rep(ast, *elem)
        }
        Type::SizedArray { elem, .. } => is_valid_type_alias_rep(ast, *elem),
        Type::Map(k, _, v) | Type::Result(k, v) => {
            is_valid_type_alias_rep(ast, *k) && is_valid_type_alias_rep(ast, *v)
        }
        Type::Record { fields, .. } => fields.iter().all(|f| is_valid_type_alias_rep(ast, f.ty)),
        Type::Callable(sig) => {
            sig.params
                .iter()
                .all(|p| p.ty.is_none_or(|t| is_valid_type_alias_rep(ast, t)))
                && sig.result.is_none_or(|t| is_valid_type_alias_rep(ast, t))
        }
        Type::TypeValue(Some(inner)) => is_valid_type_alias_rep(ast, *inner),
        Type::Project { base, field } => {
            !matches!(field, lang_syntax::syntax::Member::Computed(_))
                && is_valid_type_alias_rep(ast, *base)
        }
        Type::Refined(base, _) => base.is_none_or(|t| is_valid_type_alias_rep(ast, t)),
        Type::PatternBinding(_)
        | Type::PatternWildcard
        | Type::PatternLiteral(_)
        | Type::TupleAny
        | Type::Mapped { .. }
        | Type::MappedTuple { .. }
        | Type::TypeFn { .. }
        | Type::TypeValue(None)
        | Type::SumLiteral(_)
        | Type::CallablePattern { .. }
        | Type::NominalPattern { .. }
        | Type::SumPattern { .. }
        | Type::TypeSet(_)
        | Type::StaticExpr(_)
        | Type::Macro(_) => false,
    }
}

fn has_non_type_alias_use(typed: &TypedProgram, ast: &Ast, target_def: DefinitionId) -> bool {
    struct UseScanner<'a> {
        typed: &'a TypedProgram,
        target: DefinitionId,
        disallowed: bool,
    }

    impl<'ast> lang_syntax::visit::AstVisitor<'ast> for UseScanner<'_> {
        fn visit_ty(&mut self, ast: &'ast Ast, ty_id: TypeId) {
            if self.disallowed {
                return;
            }
            if let Type::Refined(_, preds) = &ast.ty(ty_id).value {
                for pred in preds {
                    if let RefinementPred::Named(path) = pred
                        && self
                            .typed
                            .hir
                            .resolve(path.span)
                            .and_then(Resolution::definition)
                            == Some(self.target)
                    {
                        self.disallowed = true;
                        return;
                    }
                }
            }
            lang_syntax::visit::walk_ty(self, ast, ty_id);
        }

        fn visit_expr(&mut self, ast: &'ast Ast, expr_id: ExprId) {
            if self.disallowed {
                return;
            }
            if let Expr::Path(path) = &ast.expr(expr_id).value
                && self
                    .typed
                    .hir
                    .resolve(path.span)
                    .and_then(Resolution::definition)
                    == Some(self.target)
            {
                self.disallowed = true;
                return;
            }
            lang_syntax::visit::walk_expr(self, ast, expr_id);
        }
    }

    let mut scanner = UseScanner {
        typed,
        target: target_def,
        disallowed: false,
    };
    lang_syntax::visit::walk_ast(&mut scanner, ast);
    scanner.disallowed
}

#[allow(clippy::too_many_arguments)]
fn is_pure_type_alias_wrapper(
    typed: &TypedProgram,
    ast: &Ast,
    visibility: Visibility,
    attrs: &[ExprId],
    decl: &lang_syntax::syntax::TypeDecl,
    params: &[GenericParam],
    ret: lang_syntax::syntax::TypeFnReturn,
    body: ExprId,
) -> Option<TypeId> {
    if visibility != Visibility::Private || !attrs.is_empty() {
        return None;
    }
    let lang_syntax::syntax::TypeFnReturn::Type(ret_ty) = ret else {
        return None;
    };
    if !matches!(ast.ty(ret_ty).value, Type::TypeValue(None)) {
        return None;
    }
    if !params.iter().all(|p| {
        !p.is_effect
            && p.bound.is_empty()
            && p.default.is_none()
            && ast.generic_param_named_guards(p).is_empty()
            && p.name.value.starts_with(|c: char| c.is_ascii_uppercase())
    }) {
        return None;
    }
    let single_body = match &ast.expr(body).value {
        Expr::Block {
            statements,
            helpers,
        } if helpers.is_empty() && statements.len() == 1 => {
            if let Some(&s0) = statements.first()
                && let StmtKind::Expr(e) = ast.stmt(s0).value.kind
            {
                e
            } else {
                return None;
            }
        }
        Expr::Block { .. } => return None,
        _ => body,
    };
    let Expr::Quote(lang_syntax::syntax::QuoteTarget::Type(rep_ty)) = &ast.expr(single_body).value
    else {
        return None;
    };
    if !is_valid_type_alias_rep(ast, *rep_ty) {
        return None;
    }
    let decl_def = typed.hir.def_by_name_span(decl.name.span)?;
    if has_non_type_alias_use(typed, ast, decl_def) {
        return None;
    }
    Some(*rep_ty)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn check_simplify_type_fn(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    stmt_span: Span,
    visibility: Visibility,
    attrs: &[ExprId],
    decl: &lang_syntax::syntax::TypeDecl,
    params: &[GenericParam],
    ret: lang_syntax::syntax::TypeFnReturn,
    body: ExprId,
) -> bool {
    if !ctx.may_fire(&registry::SIMPLIFY_TYPE_FN) || !attrs.is_empty() {
        return false;
    }
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let lang_syntax::syntax::TypeFnReturn::Type(ret_ty) = ret else {
        return false;
    };
    let single_body = match &ast.expr(body).value {
        Expr::Block {
            statements,
            helpers,
        } if helpers.is_empty() && statements.len() == 1 => {
            if let Some(&s0) = statements.first()
                && let StmtKind::Expr(e) = ast.stmt(s0).value.kind
            {
                e
            } else {
                return false;
            }
        }
        Expr::Block { .. } => return false,
        _ => body,
    };
    let vis_prefix = match visibility {
        Visibility::Public => "pub ",
        Visibility::Package => "pkg ",
        Visibility::Private => "",
    };
    let stmt_src = src.get(stmt_span.start..stmt_span.end).unwrap_or("");
    let safe_to_edit = !stmt_src.contains("--");

    // Part (a): constant-bounded single-interval `int` range predicate -> `type Name = lo..hi`
    if let [p] = params
        && !p.is_effect
        && p.default.is_none()
        && ast.generic_param_named_guards(p).is_empty()
        && p.name.value != "_"
        && p.name.value.starts_with(|c: char| c.is_ascii_lowercase())
        && let [bound_ty] = p.bound.as_slice()
        && is_plain_primitive_ty_ast(ast, *bound_ty, "int")
        && is_plain_primitive_ty_ast(ast, ret_ty, "bool")
        && let Some(param_def) = typed.hir.def_by_name_span(p.name.span)
        && let Some(interval) = extract_int_range_interval(typed, ast, src, single_body, param_def)
    {
        let range_text = match (interval.lo, interval.hi) {
            (Some(lo), Some((hi, true))) => format!("{}..={}", lo.render(), hi.render()),
            (Some(lo), Some((hi, false))) => format!("{}..{}", lo.render(), hi.render()),
            (Some(lo), None) => format!("{}..", lo.render()),
            (None, Some((hi, true))) => format!("..={}", hi.render()),
            (None, Some((hi, false))) => format!("..{}", hi.render()),
            (None, None) => return false,
        };
        let repl = format!("{vis_prefix}type {} = {range_text}", decl.name.value);
        let mut builder = ctx
            .report(
                &registry::SIMPLIFY_TYPE_FN,
                stmt_span,
                format!(
                    "constant-bounded `int` range predicate `type fn {}` can be written directly as `{repl}`",
                    decl.name.value
                ),
            )
            .with_help(format!("simplify to `{repl}`"));
        if safe_to_edit {
            let safety = if visibility == Visibility::Private {
                FixSafety::Safe
            } else {
                FixSafety::Assist
            };
            builder = builder.with_fix(Fix {
                id: format!("simplify_type_fn:{}:{}", file_id.0, stmt_span.start),
                title: format!("Simplify to `{repl}`"),
                safety,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(stmt_span, repl)],
                delta: None,
            });
        }
        let _ = builder;
        return true;
    }

    // Part (b): private pure type-alias wrapper `type fn F<T> -> type { <Rep> }` -> `type F<T> = Rep`
    if let Some(rep_ty) =
        is_pure_type_alias_wrapper(typed, ast, visibility, attrs, decl, params, ret, body)
    {
        let rep_span = ast.ty(rep_ty).span;
        let Some(rep_txt) = src.get(rep_span.start..rep_span.end).map(str::trim) else {
            return false;
        };
        if rep_txt.is_empty() || rep_txt.contains("--") {
            return false;
        }
        let gen_txt = if params.is_empty() {
            String::new()
        } else {
            let names: Vec<&str> = params.iter().map(|p| p.name.value.as_str()).collect();
            format!("<{}>", names.join(", "))
        };
        let repl = format!("type {}{gen_txt} = {rep_txt}", decl.name.value);
        let mut builder = ctx
            .report(
                &registry::SIMPLIFY_TYPE_FN,
                stmt_span,
                format!(
                    "pure type-alias wrapper `type fn {}` can be written directly as `{repl}`",
                    decl.name.value
                ),
            )
            .with_help(format!("simplify to `{repl}`"));
        if safe_to_edit {
            builder = builder.with_fix(Fix {
                id: format!("simplify_type_fn:{}:{}", file_id.0, stmt_span.start),
                title: format!("Simplify to `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(stmt_span, repl)],
                delta: None,
            });
        }
        let _ = builder;
        return true;
    }
    false
}
