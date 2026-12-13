use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_source::span::Span;
use lang_syntax::{
    syntax::{Ast, Expr, ExprId, Function, Mode, StmtId, StmtKind, TypeId, Visibility},
    visit::{AstVisitor, WithExprMode, walk_expr, walk_stmt},
};
use lang_ty::TypedProgram;

use crate::{LintContext, registry};

use super::{CallerAttribution, DirectCall, FileIndex, bare_ident_def, param_ty};

pub(super) fn collect_direct_calls(hir: &Program, index: &FileIndex, ast: &Ast) -> Vec<DirectCall> {
    struct Collector<'a> {
        hir: &'a Program,
        index: &'a FileIndex,
        in_closure_or_ctl: bool,
        out: Vec<DirectCall>,
    }

    impl<'ast> AstVisitor<'ast> for Collector<'_> {
        fn with_expr_mode(&self) -> WithExprMode {
            WithExprMode::Desugared
        }

        fn visit_ty(&mut self, _ast: &'ast Ast, _id: TypeId) {}

        fn visit_stmt(&mut self, ast: &'ast Ast, id: StmtId) {
            match &ast.stmt(id).value.kind {
                StmtKind::Function(fun) => {
                    let prev = std::mem::replace(&mut self.in_closure_or_ctl, false);
                    for param in &fun.signature.params {
                        if let Some(def) = param.default {
                            self.visit_expr(ast, def);
                        }
                    }
                    self.visit_stmt_list(ast, &fun.helpers);
                    if let Some(body) = fun.body {
                        self.visit_expr(ast, body);
                    }
                    self.in_closure_or_ctl = prev;
                }
                StmtKind::Sub { items, .. }
                | StmtKind::Effect {
                    operations: items, ..
                } => {
                    let prev = std::mem::replace(&mut self.in_closure_or_ctl, false);
                    self.visit_stmt_list(ast, items);
                    self.in_closure_or_ctl = prev;
                }
                StmtKind::With(h) => {
                    let prev = self.in_closure_or_ctl;
                    self.in_closure_or_ctl = prev || h.is_ctl;
                    self.visit_expr(ast, h.value);
                    self.in_closure_or_ctl = prev;
                }
                _ => walk_stmt(self, ast, id),
            }
        }

        fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
            let node = ast.expr(id);
            match &node.value {
                Expr::Call { callee, args } => {
                    if let Expr::Path(path) = &ast.expr(*callee).value
                        && let Some(def_id) = self.index.ref_at(path.span)
                        && self.hir.definition(def_id).kind == DefinitionKind::Function
                    {
                        self.out.push(DirectCall {
                            expr_span: node.span,
                            callee_def: def_id,
                            callee_span: path.span,
                            args: args.clone(),
                            in_closure_or_ctl: self.in_closure_or_ctl,
                        });
                    }
                    walk_expr(self, ast, id);
                }
                Expr::Block {
                    statements,
                    helpers,
                } => {
                    let prev = self.in_closure_or_ctl;
                    for &s in statements {
                        if matches!(&ast.stmt(s).value.kind, StmtKind::With(h) if h.is_ctl) {
                            self.in_closure_or_ctl = true;
                        }
                        self.visit_stmt(ast, s);
                        if matches!(ast.stmt(s).value.kind, StmtKind::WithExpr { .. }) {
                            break;
                        }
                    }
                    self.in_closure_or_ctl = false;
                    self.visit_stmt_list(ast, helpers);
                    self.in_closure_or_ctl = prev;
                }
                Expr::Derive { base, body, .. } => {
                    self.visit_expr(ast, *base);
                    self.visit_expr(ast, *body);
                }
                Expr::With {
                    handlers,
                    statements,
                    helpers,
                } => {
                    let prev = self.in_closure_or_ctl;
                    let has_ctl = handlers.iter().any(|h| h.is_ctl);
                    for h in handlers {
                        self.in_closure_or_ctl = prev || h.is_ctl;
                        self.visit_expr(ast, h.value);
                    }
                    self.in_closure_or_ctl = prev || has_ctl;
                    self.visit_stmt_list(ast, statements);
                    self.in_closure_or_ctl = false;
                    self.visit_stmt_list(ast, helpers);
                    self.in_closure_or_ctl = prev;
                }
                Expr::Closure { body, .. } => {
                    let prev = std::mem::replace(&mut self.in_closure_or_ctl, true);
                    self.visit_expr(ast, *body);
                    self.in_closure_or_ctl = prev;
                }
                Expr::GuardMatch { arms, helpers, .. } => {
                    for arm in arms {
                        self.visit_guard_arm(ast, arm);
                    }
                    let prev = std::mem::replace(&mut self.in_closure_or_ctl, false);
                    self.visit_stmt_list(ast, helpers);
                    self.in_closure_or_ctl = prev;
                }
                _ => walk_expr(self, ast, id),
            }
        }
    }

    let mut collector = Collector {
        hir,
        index,
        in_closure_or_ctl: false,
        out: Vec::new(),
    };
    collector.visit_ast(ast);
    collector.out
}

// ============================================================================
// 4. `parameter_trampoline` (pedantic / `Allow`)
// ============================================================================

#[derive(Clone)]
struct ForwardedParam {
    param_def: DefinitionId,
    is_live_shared: bool,
}

pub(super) fn check_parameter_trampoline(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    index: &FileIndex,
    ast: &Ast,
    fn_spans: &[(Span, DefinitionId, String, Span)],
    callers: &BTreeMap<DefinitionId, CallerAttribution>,
) {
    let hir = &typed.hir;
    let calls = collect_direct_calls(hir, index, ast);

    // Map DefinitionId -> (&Function, Visibility, Span) for top-level / `sub` functions.
    let mut fn_by_id: BTreeMap<DefinitionId, (&Function, Visibility, Span)> = BTreeMap::new();
    for spanned in ast.statements() {
        let StmtKind::Function(fun) = &spanned.value.kind else {
            continue;
        };
        if let Some(def_id) = index.def_at(fun.name.span)
            && fn_spans.iter().any(|(_, id, ..)| *id == def_id)
        {
            fn_by_id.insert(def_id, (fun, spanned.value.visibility, spanned.span));
        }
    }

    // For each function F, inspect direct calls made directly inside F's body to other
    // same-file private functions G, tracking which parameters of F are forwarded verbatim.
    let mut reported: BTreeSet<Span> = BTreeSet::new();

    for (&fn_id, &(fun, vis, _fn_span)) in &fn_by_id {
        let Some(body) = fun.body else {
            continue;
        };
        if fun.is_meta || fun.signature.params.len() < 2 {
            continue;
        }
        let mut param_map: BTreeMap<DefinitionId, ForwardedParam> = BTreeMap::new();
        for (idx, param) in fun.signature.params.iter().enumerate() {
            if param.is_meta || param.mode == Mode::Via {
                continue;
            }
            if let Some(name) = &param.name
                && let Some(p_def) = index.def_at(name.span)
            {
                let is_live_shared = matches!(param.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                    && param_ty(typed, index, Some(fn_id), idx, param)
                        .is_some_and(|ty| typed.is_shared_object(&ty) == Some(true));
                param_map.insert(
                    p_def,
                    ForwardedParam {
                        param_def: p_def,
                        is_live_shared,
                    },
                );
            }
        }
        if param_map.is_empty() {
            continue;
        }

        // Collect all calls inside F's body (excluding nested where-helper bodies).
        let body_span = ast.expr(body).span;
        let helper_spans: Vec<Span> = fun.helpers.iter().map(|&sid| ast.stmt(sid).span).collect();
        let fn_calls: Vec<&DirectCall> = calls
            .iter()
            .filter(|c| {
                c.callee_def != fn_id
                    && c.expr_span.file == body_span.file
                    && c.expr_span.start >= body_span.start
                    && c.expr_span.end <= body_span.end
                    && !helper_spans.iter().any(|hs| {
                        c.expr_span.file == hs.file
                            && c.expr_span.start >= hs.start
                            && c.expr_span.end <= hs.end
                    })
                    && fn_by_id.contains_key(&c.callee_def)
            })
            .collect();
        if fn_calls.is_empty() {
            continue;
        }

        // Spans of arguments inside forwarding calls so we can check if a param is ONLY forwarded.
        let mut ref_counts: BTreeMap<DefinitionId, usize> = BTreeMap::new();
        for (_, ref_def) in hir.references_within(body_span) {
            if param_map.contains_key(&ref_def) {
                *ref_counts.entry(ref_def).or_default() += 1;
            }
        }

        // Per callee, collect which params of F are passed verbatim.
        let mut callee_forwarded: BTreeMap<DefinitionId, BTreeSet<DefinitionId>> = BTreeMap::new();
        let mut forwarded_ref_counts: BTreeMap<DefinitionId, usize> = BTreeMap::new();
        for call in &fn_calls {
            for arg in &call.args {
                if let Some(arg_def) = bare_ident_def(index, ast, arg.value)
                    && param_map.contains_key(&arg_def)
                {
                    callee_forwarded
                        .entry(call.callee_def)
                        .or_default()
                        .insert(arg_def);
                    *forwarded_ref_counts.entry(arg_def).or_default() += 1;
                }
            }
        }

        // Pattern A (Chain `A -> B -> C`): private middleman `B` forwards >= 2 live
        // SharedObjects verbatim to `C` without reading/using them directly in `B`.
        if vis == Visibility::Private {
            for (&callee_id, fwd_defs) in &callee_forwarded {
                let passthrough: Vec<&ForwardedParam> = fwd_defs
                    .iter()
                    .filter(|id| ref_counts.get(id) == forwarded_ref_counts.get(id))
                    .filter_map(|id| param_map.get(id))
                    .collect();
                let live_shared = passthrough.iter().filter(|p| p.is_live_shared).count();
                if live_shared >= 2 && reported.insert(fun.name.span) {
                    let callee_name = &hir.definition(callee_id).name.value;
                    let help = if matches!(
                        callers.get(&fn_id),
                        Some(CallerAttribution::Single { .. })
                    ) {
                        "fold this single-caller helper into its caller's `where` block with `&up(mut state)` so shared state does not need to be threaded through intermediate signatures"
                    } else {
                        "bundle the forwarded `SharedObject` state into a cohesive receiver record passed as `mut state: State`"
                    };
                    ctx.report(
                        &registry::PARAMETER_TRAMPOLINE,
                        fun.name.span,
                        format!(
                            "function `{}` forwards {} parameter(s) verbatim to `{callee_name}` without using them directly",
                            fun.name.value,
                            passthrough.len()
                        ),
                    )
                    .with_help(help);
                    break;
                }
            }
        }

        // Pattern B (Fan-out hub `A -> {B1, B2, ...}`): `A` passes the same >= 2 live
        // SharedObjects verbatim to >= 2 distinct private callees.
        if !reported.contains(&fun.name.span) && callee_forwarded.len() >= 2 {
            let mut param_callee_counts: BTreeMap<DefinitionId, usize> = BTreeMap::new();
            for (&callee_id, fwd_defs) in &callee_forwarded {
                if fn_by_id
                    .get(&callee_id)
                    .is_some_and(|(_, c_vis, _)| *c_vis == Visibility::Private)
                {
                    for &p_def in fwd_defs {
                        *param_callee_counts.entry(p_def).or_default() += 1;
                    }
                }
            }
            let fanned: Vec<&ForwardedParam> = param_callee_counts
                .into_iter()
                .filter(|&(_, count)| count >= 2)
                .filter_map(|(id, _)| param_map.get(&id))
                .collect();
            let live_shared = fanned.iter().filter(|p| p.is_live_shared).count();
            if live_shared >= 2 && reported.insert(fun.name.span) {
                let names: Vec<String> = fanned
                    .iter()
                    .map(|p| hir.definition(p.param_def).name.value.clone())
                    .collect();
                ctx.report(
                    &registry::PARAMETER_TRAMPOLINE,
                    fun.name.span,
                    format!(
                        "function `{}` fans out {} parameters ({}) to multiple private helpers",
                        fun.name.value,
                        fanned.len(),
                        names.join(", ")
                    ),
                )
                .with_help(
                    "move single-caller helpers into a `where` block with `&up(mut state)` or bundle the shared state into a `SharedObject` receiver record",
                );
            }
        }
    }
}
