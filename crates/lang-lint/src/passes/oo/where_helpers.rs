use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Ast, Condition, ConditionItem, Expr, ExprId, Function, GuardArm, Mode, Pattern, StateKind,
    StmtId, StmtKind,
};
use lang_ty::TypedProgram;

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::{
    DirectCall, FileIndex, LocalBindingInfo, bare_ident_def, collect_pattern_def_ids, param_ty,
};

pub(super) fn collect_where_helper_groups(
    index: &FileIndex,
    ast: &Ast,
    stmts: &[StmtId],
    visible_locals: &BTreeSet<DefinitionId>,
    out: &mut Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)>,
) {
    let mut cur_locals = visible_locals.clone();
    for &stmt_id in stmts {
        let spanned = ast.stmt(stmt_id);
        match &spanned.value.kind {
            StmtKind::Function(fun) => {
                let mut fn_locals = cur_locals.clone();
                for param in &fun.signature.params {
                    if let Some(name) = &param.name
                        && let Some(def_id) = index.def_at(name.span)
                    {
                        fn_locals.insert(def_id);
                    }
                    if let Some(pat) = param.pattern {
                        collect_pattern_def_ids(index, ast, pat, &mut fn_locals);
                    }
                    if let Some(def) = param.default {
                        collect_where_helper_groups_expr(index, ast, def, &cur_locals, out);
                    }
                }
                if let Some(body) = fun.body {
                    collect_where_helper_groups_expr(index, ast, body, &fn_locals, out);
                }
            }
            StmtKind::Sub { items, .. } => {
                let empty = BTreeSet::new();
                collect_where_helper_groups(index, ast, items, &empty, out);
            }
            StmtKind::Binding(binding) => {
                let pattern = &binding.pattern;
                let value = &binding.value;
                let fallback = &binding.fallback;
                if let Some(v) = value {
                    collect_where_helper_groups_expr(index, ast, *v, &cur_locals, out);
                }
                if let Some(f) = fallback {
                    collect_where_helper_groups_expr(index, ast, *f, &cur_locals, out);
                }
                collect_pattern_def_ids(index, ast, *pattern, &mut cur_locals);
            }
            StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                collect_where_helper_groups_expr(index, ast, *e, &cur_locals, out);
            }
            StmtKind::With(handlers) => {
                for h in handlers {
                    collect_where_helper_groups_expr(index, ast, h.value, &cur_locals, out);
                }
            }
            StmtKind::WithCall { call, .. } => {
                collect_where_helper_groups_expr(index, ast, *call, &cur_locals, out);
            }
            StmtKind::Effect { operations, .. } => {
                collect_where_helper_groups(index, ast, operations, &cur_locals, out);
            }
            _ => {}
        }
    }
}

fn collect_where_helper_groups_expr(
    index: &FileIndex,
    ast: &Ast,
    expr_id: ExprId,
    visible_locals: &BTreeSet<DefinitionId>,
    out: &mut Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)>,
) {
    let node = ast.expr(expr_id);
    match &node.value {
        Expr::Block {
            statements,
            helpers,
        } => {
            let mut block_locals = visible_locals.clone();
            for &s in statements {
                match &ast.stmt(s).value.kind {
                    StmtKind::Binding(binding) => {
                        collect_pattern_def_ids(index, ast, binding.pattern, &mut block_locals);
                    }
                    StmtKind::WithCall {
                        binding: Some(pat), ..
                    } => {
                        collect_pattern_def_ids(index, ast, *pat, &mut block_locals);
                    }
                    _ => {}
                }
            }
            if !helpers.is_empty() {
                out.push((node.span, helpers.clone(), block_locals.clone()));
            }
            collect_where_helper_groups(index, ast, statements, visible_locals, out);
            collect_where_helper_groups(index, ast, helpers, &block_locals, out);
        }
        Expr::Derive { base, body, .. } => {
            collect_where_helper_groups_expr(index, ast, *base, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *body, visible_locals, out);
        }
        Expr::GuardMatch { arms, .. } => {
            for arm in arms {
                match arm {
                    GuardArm::Cond { condition, body } => {
                        let mut arm_locals = visible_locals.clone();
                        collect_where_helper_groups_cond(
                            index,
                            ast,
                            condition,
                            &mut arm_locals,
                            out,
                        );
                        collect_where_helper_groups_expr(index, ast, *body, &arm_locals, out);
                    }
                    GuardArm::Wildcard(body) => {
                        collect_where_helper_groups_expr(index, ast, *body, visible_locals, out);
                    }
                }
            }
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            let mut yes_locals = visible_locals.clone();
            collect_where_helper_groups_cond(index, ast, condition, &mut yes_locals, out);
            collect_where_helper_groups_expr(index, ast, *yes, &yes_locals, out);
            if let Some(no) = no {
                collect_where_helper_groups_expr(index, ast, *no, visible_locals, out);
            }
        }
        Expr::Match { value, arms, .. } => {
            fn collect_match_arms(
                index: &FileIndex,
                ast: &Ast,
                arms: &[lang_syntax::syntax::MatchArm],
                visible_locals: &BTreeSet<DefinitionId>,
                out: &mut Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)>,
            ) {
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::MatchArm::Case {
                            pattern,
                            guard,
                            body,
                        } => {
                            let mut arm_locals = visible_locals.clone();
                            collect_pattern_def_ids(index, ast, *pattern, &mut arm_locals);
                            if let Some(g) = guard {
                                collect_where_helper_groups_cond(
                                    index,
                                    ast,
                                    g,
                                    &mut arm_locals,
                                    out,
                                );
                            }
                            collect_where_helper_groups_expr(index, ast, *body, &arm_locals, out);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Each {
                                pattern,
                                source,
                                items: arms,
                                ..
                            },
                        ) => {
                            collect_where_helper_groups_expr(
                                index,
                                ast,
                                *source,
                                visible_locals,
                                out,
                            );
                            let mut loop_locals = visible_locals.clone();
                            collect_pattern_def_ids(index, ast, *pattern, &mut loop_locals);
                            collect_match_arms(index, ast, arms, &loop_locals, out);
                        }
                        lang_syntax::syntax::MatchArm::Expansion(
                            lang_syntax::syntax::TemplateExpansion::Select {
                                condition,
                                yes,
                                no,
                                ..
                            },
                        ) => {
                            let mut yes_locals = visible_locals.clone();
                            collect_where_helper_groups_cond(
                                index,
                                ast,
                                condition,
                                &mut yes_locals,
                                out,
                            );
                            collect_match_arms(index, ast, yes, &yes_locals, out);
                            collect_match_arms(index, ast, no, visible_locals, out);
                        }
                    }
                }
            }
            collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
            collect_match_arms(index, ast, arms, visible_locals, out);
        }
        Expr::Per {
            source,
            pattern,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            collect_where_helper_groups_expr(index, ast, *source, visible_locals, out);
            let mut loop_locals = visible_locals.clone();
            if let Some(st) = state {
                collect_where_helper_groups_expr(index, ast, st.value, visible_locals, out);
                collect_pattern_def_ids(index, ast, st.pattern, &mut loop_locals);
            }
            collect_pattern_def_ids(index, ast, *pattern, &mut loop_locals);
            if !spec.helpers.is_empty() {
                out.push((node.span, spec.helpers.clone(), loop_locals.clone()));
            }
            collect_where_helper_groups_expr(index, ast, *body, &loop_locals, out);
            if let Some(eb) = exit {
                collect_where_helper_groups_expr(index, ast, *eb, &loop_locals, out);
            }
            collect_where_helper_groups(index, ast, &spec.helpers, &loop_locals, out);
        }
        Expr::Loop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            let mut loop_locals = visible_locals.clone();
            for init in inits {
                collect_where_helper_groups_expr(index, ast, init.value, visible_locals, out);
                collect_pattern_def_ids(index, ast, init.pattern, &mut loop_locals);
            }
            if !spec.helpers.is_empty() {
                out.push((node.span, spec.helpers.clone(), loop_locals.clone()));
            }
            collect_where_helper_groups_expr(index, ast, *body, &loop_locals, out);
            if let Some(eb) = exit {
                collect_where_helper_groups_expr(index, ast, *eb, &loop_locals, out);
            }
            collect_where_helper_groups(index, ast, &spec.helpers, &loop_locals, out);
        }
        Expr::Closure { params, body, .. } => {
            let mut cl_locals = visible_locals.clone();
            for p in params {
                if let Some(name) = &p.name
                    && let Some(def_id) = index.def_at(name.span)
                {
                    cl_locals.insert(def_id);
                }
                if let Some(pat) = p.pattern {
                    collect_pattern_def_ids(index, ast, pat, &mut cl_locals);
                }
            }
            collect_where_helper_groups_expr(index, ast, *body, &cl_locals, out);
        }
        Expr::Call { callee, args } => {
            collect_where_helper_groups_expr(index, ast, *callee, visible_locals, out);
            for a in args {
                collect_where_helper_groups_expr(index, ast, a.value, visible_locals, out);
            }
        }
        Expr::Wrap { args, .. } => {
            for a in args {
                collect_where_helper_groups_expr(index, ast, a.value, visible_locals, out);
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_where_helper_groups_expr(index, ast, *left, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *right, visible_locals, out);
        }
        Expr::Pipeline { value, target, .. } => {
            collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *target, visible_locals, out);
        }
        Expr::Unary { value, .. }
        | Expr::Raw { base: value, .. }
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Meta(value) => {
            collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
        }
        Expr::Index {
            base,
            index: idx_expr,
            ..
        } => {
            collect_where_helper_groups_expr(index, ast, *base, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *idx_expr, visible_locals, out);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_where_helper_groups_expr(index, ast, *s, visible_locals, out);
            }
            if let Some(e) = end {
                collect_where_helper_groups_expr(index, ast, *e, visible_locals, out);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    collect_where_helper_groups_expr(index, ast, v, visible_locals, out);
                }
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            for &it in items {
                collect_where_helper_groups_expr(index, ast, it, visible_locals, out);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                collect_where_helper_groups_expr(index, ast, k, visible_locals, out);
                collect_where_helper_groups_expr(index, ast, v, visible_locals, out);
            }
        }
        Expr::ArrayComp { source, body, .. } => {
            collect_where_helper_groups_expr(index, ast, *source, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *body, visible_locals, out);
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            collect_where_helper_groups_expr(index, ast, *source, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *key, visible_locals, out);
            collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
        }
        Expr::Transfer { value: Some(v), .. } => {
            collect_where_helper_groups_expr(index, ast, *v, visible_locals, out);
        }
        Expr::TailJump { args, .. } => {
            for a in args {
                collect_where_helper_groups_expr(index, ast, a.value, visible_locals, out);
            }
        }
        Expr::RecurJump { args } => {
            for a in args {
                collect_where_helper_groups_expr(index, ast, a.value, visible_locals, out);
            }
        }
        _ => {}
    }
}

fn collect_where_helper_groups_cond(
    index: &FileIndex,
    ast: &Ast,
    cond: &Condition,
    visible_locals: &mut BTreeSet<DefinitionId>,
    out: &mut Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)>,
) {
    for item in &cond.items {
        match item {
            ConditionItem::Expr(e) => {
                collect_where_helper_groups_expr(index, ast, *e, visible_locals, out);
            }
            ConditionItem::Let { pattern, value, .. } => {
                collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
                collect_pattern_def_ids(index, ast, *pattern, visible_locals);
            }
        }
    }
}

// ============================================================================
// 2. `redundant_where_param` (default `Warn`, `FixSafety::Assist`)
// ============================================================================

pub(super) fn check_redundant_where_params(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    index: &FileIndex,
    helper_groups: &[(Span, Vec<StmtId>, BTreeSet<DefinitionId>)],
    binding_info: &BTreeMap<DefinitionId, LocalBindingInfo>,
    call_sites: &[DirectCall],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    let hir = &typed.hir;

    for (_, helpers, visible_locals) in helper_groups {
        for &helper_stmt_id in helpers {
            let helper_stmt = ast.stmt(helper_stmt_id);
            let StmtKind::Function(fun) = &helper_stmt.value.kind else {
                continue;
            };
            let Some(body) = fun.body else {
                continue;
            };
            if fun.is_meta || fun.signature.params.is_empty() {
                continue;
            }
            let Some(helper_def_id) = index.def_at(fun.name.span) else {
                continue;
            };

            let calls: Vec<&DirectCall> = call_sites
                .iter()
                .filter(|c| c.callee_def == helper_def_id)
                .collect();
            if calls.is_empty() {
                continue;
            }

            // Exempt helpers that escape as a first-class value (non-direct-call reference).
            let direct_callee_spans: BTreeSet<Span> = calls.iter().map(|c| c.callee_span).collect();
            let escapes = ctx.def_refs(helper_def_id).iter().any(|&ref_span| {
                ref_span != fun.name.span && !direct_callee_spans.contains(&ref_span)
            });
            if escapes {
                continue;
            }

            let declared_up_defs: BTreeSet<DefinitionId> = fun
                .signature
                .obligations
                .state
                .iter()
                .filter(|c| c.kind == StateKind::Environment)
                .flat_map(|c| c.bindings.iter())
                .filter_map(|(_, p)| index.ref_at(p.span))
                .collect();

            let helper_span = helper_stmt.span;
            let body_span = ast.expr(body).span;

            for (p_idx, param) in fun.signature.params.iter().enumerate() {
                if param.is_meta
                    || param.mode == Mode::Via
                    || param.default.is_some()
                    || param
                        .ty
                        .is_some_and(|t| !ast.refined_named_guards(t).is_empty())
                {
                    continue;
                }
                let Some(param_name) = &param.name else {
                    continue;
                };
                if param_name.value == "_" {
                    continue;
                }
                let Some(param_def_id) = index.def_at(param_name.span) else {
                    continue;
                };
                if param_ty(typed, index, Some(helper_def_id), p_idx, param).is_some_and(|ty| {
                    typed.is_must_consume(&ty)
                        || ty.has_via_members()
                        || matches!(
                            ty.base_ty(),
                            lang_ty::Ty::Callable(cb) if cb.open_state || cb.is_up_mut() || cb.is_up_ref()
                        )
                }) {
                    continue;
                }

                // Every non-recursive call must pass the exact same outer `DefinitionId`,
                // and every recursive call must forward that same outer def or `param_def_id`.
                let mut outer_def: Option<DefinitionId> = None;
                let mut any_outer_call = false;
                let mut any_closure_or_ctl_call = false;
                let mut consistent = true;
                let mut named_args_present = false;

                for call in &calls {
                    if call.args.iter().any(|a| a.name.is_some()) {
                        named_args_present = true;
                    }
                    let Some(arg) = call.args.get(p_idx) else {
                        consistent = false;
                        break;
                    };
                    if arg.mode != param.mode {
                        consistent = false;
                        break;
                    }
                    let Some(arg_def) = bare_ident_def(index, ast, arg.value) else {
                        consistent = false;
                        break;
                    };
                    let is_recursive = call.expr_span.file == helper_span.file
                        && call.expr_span.start >= helper_span.start
                        && call.expr_span.end <= helper_span.end;
                    if is_recursive {
                        if arg_def == param_def_id {
                            continue;
                        }
                        if let Some(prev) = outer_def {
                            if arg_def != prev {
                                consistent = false;
                                break;
                            }
                        } else {
                            outer_def = Some(arg_def);
                        }
                    } else {
                        any_outer_call = true;
                        if call.in_closure_or_ctl {
                            any_closure_or_ctl_call = true;
                        }
                        if let Some(prev) = outer_def {
                            if arg_def != prev {
                                consistent = false;
                                break;
                            }
                        } else {
                            outer_def = Some(arg_def);
                        }
                    }
                }

                if !consistent || !any_outer_call {
                    continue;
                }
                let Some(arg_def_id) = outer_def else {
                    continue;
                };
                if arg_def_id == param_def_id {
                    continue;
                }

                // Lexical visibility guard: `arg_def_id` MUST be lexically visible at this
                // `where` helper's definition site (enclosing fn param or direct binding of
                // the owning/enclosing block — excluding inner `recur`/`if let`/`match` locals).
                let arg_def = hir.definition(arg_def_id);
                if arg_def.kind != DefinitionKind::Local || !visible_locals.contains(&arg_def_id) {
                    continue;
                }
                // Guard against `arg_def` declared inside `helper_span`.
                if arg_def.name.span.file == helper_span.file
                    && arg_def.name.span.start >= helper_span.start
                    && arg_def.name.span.end <= helper_span.end
                {
                    continue;
                }

                let arg_info = binding_info
                    .get(&arg_def_id)
                    .copied()
                    .unwrap_or(LocalBindingInfo {
                        variable: false,
                        mode: Mode::Plain,
                    });

                // Exempt `var` bindings (capturing a `var` changes pass-by-value snapshot
                // semantics into live cell reads).
                if arg_info.variable {
                    continue;
                }

                // Check for shadowing of `arg_def.name.value` inside the helper body
                // (other than the parameter itself when same-named).
                let shadowed_in_body = body_shadows_name(ast, body, &arg_def.name.value);
                if shadowed_in_body {
                    continue;
                }
                if param_name.value != arg_def.name.value
                    && fun.signature.params.iter().any(|p| {
                        p.name
                            .as_ref()
                            .is_some_and(|n| n.value == arg_def.name.value)
                    })
                {
                    continue;
                }

                let arg_name = &arg_def.name.value;
                match param.mode {
                    Mode::Plain if arg_info.mode == Mode::Plain => {
                        let msg = format!(
                            "`where` helper `{}` redundantly threads outer immutable binding `{arg_name}` as parameter `{}`",
                            fun.name.value, param_name.value
                        );
                        let help = format!(
                            "remove parameter `{}` and read `{arg_name}` directly from the enclosing scope (immutable `let` bindings need no `&up` clause)",
                            param_name.value
                        );
                        let mut diag = ctx
                            .report(&registry::REDUNDANT_WHERE_PARAM, param_name.span, msg)
                            .with_label(
                                arg_def.name.span,
                                format!("`{arg_name}` is already in scope here"),
                            )
                            .with_help(help);

                        if param_name.value == *arg_name
                            && !named_args_present
                            && let Some(fix) = build_remove_where_param_fix(
                                file_id, ast, src, fun, p_idx, &calls, body_span,
                            )
                        {
                            diag = diag.with_fix(fix);
                        }
                    }
                    Mode::Mut | Mode::Ref | Mode::Shared => {
                        if any_closure_or_ctl_call || declared_up_defs.contains(&arg_def_id) {
                            continue;
                        }
                        // Ensure no aliasing conflict with any other argument at any call site.
                        let has_sibling_alias = calls.iter().any(|call| {
                            call.args.iter().enumerate().any(|(other_idx, other_arg)| {
                                other_idx != p_idx
                                    && hir
                                        .references_within(ast.expr(other_arg.value).span)
                                        .any(|(_, id)| id == arg_def_id)
                            })
                        });
                        if has_sibling_alias {
                            continue;
                        }
                        let mode_kw = param.mode.as_str().unwrap_or("mut");
                        let msg = format!(
                            "`where` helper `{}` redundantly threads outer live binding `{arg_name}` as `{mode_kw} {}`",
                            fun.name.value, param_name.value
                        );
                        let help = format!(
                            "remove parameter `{mode_kw} {}` and capture it via `&up({mode_kw} {arg_name})`",
                            param_name.value
                        );
                        ctx.report(&registry::REDUNDANT_WHERE_PARAM, param_name.span, msg)
                            .with_label(
                                arg_def.name.span,
                                format!("`{arg_name}` is already in scope here"),
                            )
                            .with_help(help);
                    }
                    _ => {}
                }
            }
        }
    }
}

fn body_shadows_name(ast: &Ast, body: ExprId, target: &str) -> bool {
    let body_span = ast.expr(body).span;
    for spanned in ast.statements() {
        if spanned.span.file != body_span.file
            || spanned.span.start < body_span.start
            || spanned.span.end > body_span.end
        {
            continue;
        }
        if let StmtKind::Binding(binding) = &spanned.value.kind
            && pattern_binds_name(ast, binding.pattern, target)
        {
            return true;
        }
    }
    false
}

fn pattern_binds_name(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, target: &str) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) => name.value == target,
        Pattern::Tuple(items) => items.iter().any(|&p| pattern_binds_name(ast, p, target)),
        Pattern::Record { fields, .. } => fields.iter().any(|f| {
            f.pattern.map_or(f.name.value == target, |p| {
                pattern_binds_name(ast, p, target)
            })
        }),
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => pattern_binds_name(ast, *p, target),
        Pattern::Constructor(_, Some(args)) | Pattern::Wrap(_, args) => {
            args.iter().any(|&p| pattern_binds_name(ast, p, target))
        }
        Pattern::Slice { elements, .. } => {
            elements.iter().any(|&p| pattern_binds_name(ast, p, target))
        }
        Pattern::Rest(Some(name)) => name.value == target,
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => pattern_binds_name(ast, *binding, target),
        Pattern::Or(alts) => alts.iter().any(|&p| pattern_binds_name(ast, p, target)),
        _ => false,
    }
}

fn build_remove_where_param_fix(
    file_id: FileId,
    ast: &Ast,
    src: &str,
    fun: &Function,
    p_idx: usize,
    calls: &[&DirectCall],
    _body_span: Span,
) -> Option<Fix> {
    let param = fun.signature.params.get(p_idx)?;
    let p_start = param
        .mode_span
        .or_else(|| param.name.as_ref().map(|n| n.span))?
        .start;
    let p_end = param
        .ty
        .map(|t| ast.ty(t).span.end)
        .or_else(|| param.name.as_ref().map(|n| n.span.end))?;
    let param_del = list_item_removal_span(
        src,
        file_id,
        p_start,
        p_end,
        p_idx,
        fun.signature.params.len(),
    )?;

    let mut edits = vec![TextEdit::new(param_del, String::new())];
    for call in calls {
        let arg = call.args.get(p_idx)?;
        let a_span = ast.expr(arg.value).span;
        let a_start = arg.mode_span.map_or(a_span.start, |s| s.start);
        let a_del =
            list_item_removal_span(src, file_id, a_start, a_span.end, p_idx, call.args.len())?;
        edits.push(TextEdit::new(a_del, String::new()));
    }

    // Refuse if any edit span contains a comment `--`.
    if edits.iter().any(|e| {
        src.get(e.span.start..e.span.end)
            .is_some_and(|t| t.contains("--"))
    }) {
        return None;
    }

    let param_name = param.name.as_ref()?.value.as_str();
    Some(Fix {
        id: format!("redundant_where_param:{}:{}", file_id.0, p_start),
        title: format!("Remove redundant parameter `{param_name}` and capture directly"),
        safety: FixSafety::Assist,
        kind: FixKind::Lint,
        is_preferred: false,
        is_organize_imports: false,
        edits,
        delta: None,
    })
}

fn list_item_removal_span(
    src: &str,
    file_id: FileId,
    item_start: usize,
    item_end: usize,
    idx: usize,
    len: usize,
) -> Option<Span> {
    let bytes = src.as_bytes();
    if len == 1 {
        let mut end = item_end;
        while end < bytes.len() && bytes.get(end).is_some_and(|b| b.is_ascii_whitespace()) {
            end += 1;
        }
        if bytes.get(end) == Some(&b',') {
            end += 1;
        } else {
            end = item_end;
        }
        return Some(Span::new(file_id, item_start, end));
    }
    if idx + 1 < len {
        // Delete item through the trailing comma and following horizontal whitespace.
        let mut end = item_end;
        while end < bytes.len() && bytes.get(end).is_some_and(|b| matches!(b, b' ' | b'\t')) {
            end += 1;
        }
        if bytes.get(end) != Some(&b',') {
            return None;
        }
        end += 1;
        while end < bytes.len() && bytes.get(end).is_some_and(|b| matches!(b, b' ' | b'\t')) {
            end += 1;
        }
        Some(Span::new(file_id, item_start, end))
    } else {
        // Last item: delete preceding comma and whitespace up through `item_end`.
        let mut start = item_start;
        while start > 0
            && bytes
                .get(start - 1)
                .is_some_and(|b| b.is_ascii_whitespace())
        {
            start -= 1;
        }
        if start == 0 || bytes.get(start - 1) != Some(&b',') {
            return None;
        }
        start -= 1;
        Some(Span::new(file_id, start, item_end))
    }
}

// ============================================================================
// 3. `bundle_up_captures` (pedantic / `Allow`)
// ============================================================================

pub(super) fn check_bundle_up_captures(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    index: &FileIndex,
    ast: &Ast,
    helper_groups: &[(Span, Vec<StmtId>, BTreeSet<DefinitionId>)],
    binding_info: &BTreeMap<DefinitionId, LocalBindingInfo>,
) {
    let hir = &typed.hir;
    let max_up = ctx.config.options.max_up_captures;

    for (_, helpers, _) in helper_groups {
        let mut per_helper: Vec<(&Function, BTreeSet<DefinitionId>)> = Vec::new();
        for &stmt_id in helpers {
            let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind else {
                continue;
            };
            if fun.body.is_none() || fun.is_meta {
                continue;
            }
            let mut writable_ups = BTreeSet::new();
            for clause in &fun.signature.obligations.state {
                if clause.kind != StateKind::Environment {
                    continue;
                }
                for (storage, path) in &clause.bindings {
                    let Some(def_id) = index.ref_at(path.span) else {
                        continue;
                    };
                    let is_var = binding_info.get(&def_id).is_some_and(|b| b.variable);
                    if storage.variable
                        || is_var
                        || matches!(storage.mode, Mode::Mut | Mode::Shared)
                    {
                        writable_ups.insert(def_id);
                    }
                }
            }
            if writable_ups.len() > max_up {
                let names: Vec<String> = writable_ups
                    .iter()
                    .map(|&id| hir.definition(id).name.value.clone())
                    .collect();
                ctx.report(
                    &registry::BUNDLE_UP_CAPTURES,
                    fun.name.span,
                    format!(
                        "`where` helper `{}` captures {} writable outer bindings ({}) (max configured: {max_up})",
                        fun.name.value,
                        writable_ups.len(),
                        names.join(", ")
                    ),
                )
                .with_help(
                    "bundle these mutable locals into a local `Writable` state record (`let mut state = .{ ... }`) and capture `&up(mut state)`",
                );
            }
            per_helper.push((fun, writable_ups));
        }

        if per_helper.len() >= 2 {
            let mut capture_counts: BTreeMap<DefinitionId, usize> = BTreeMap::new();
            for (_, ups) in &per_helper {
                for &id in ups {
                    *capture_counts.entry(id).or_default() += 1;
                }
            }
            let shared_ups: Vec<DefinitionId> = capture_counts
                .into_iter()
                .filter(|&(_, count)| count >= 2)
                .map(|(id, _)| id)
                .collect();
            let helpers_sharing_many = per_helper
                .iter()
                .filter(|(_, ups)| {
                    shared_ups.iter().filter(|id| ups.contains(id)).count() >= max_up
                })
                .count();
            if shared_ups.len() >= max_up
                && helpers_sharing_many >= 2
                && let Some((first_fun, _)) = per_helper
                    .iter()
                    .find(|(_, ups)| shared_ups.iter().all(|id| ups.contains(id)))
                    .or_else(|| per_helper.first())
            {
                let names: Vec<String> = shared_ups
                    .iter()
                    .map(|&id| hir.definition(id).name.value.clone())
                    .collect();
                ctx.report(
                    &registry::BUNDLE_UP_CAPTURES,
                    first_fun.name.span,
                    format!(
                        "{} sibling `where` helpers share {} writable `&up(...)` captures ({})",
                        per_helper.len(),
                        shared_ups.len(),
                        names.join(", ")
                    ),
                )
                .with_help(
                    "group the shared mutable locals into one `Writable` state record (`let mut state = .{ ... }`) and capture `&up(mut state)` across the `where` helpers",
                );
            }
        }
    }
}
