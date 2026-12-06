use std::collections::{BTreeMap, BTreeSet};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_sema::ty::TypedProgram;
use lang_source::span::Span;
use lang_syntax::syntax::{Ast, Expr, ExprId, Mode, StmtId, StmtKind, Visibility};

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::{CallerAttribution, FileIndex, param_ty};

// ============================================================================
// 1. Upgraded `too_many_arguments`
// ============================================================================

fn is_pure_record_constructor(ast: &Ast, body: ExprId) -> bool {
    let mut cur = body;
    loop {
        match &ast.expr(cur).value {
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() && statements.len() == 1 => {
                if let Some(&stmt_id) = statements.first()
                    && let StmtKind::Expr(inner) = ast.stmt(stmt_id).value.kind
                {
                    cur = inner;
                    continue;
                }
                return false;
            }
            Expr::Record { .. } => return true,
            Expr::Wrap { args, .. } if args.len() == 1 => {
                if let Some(arg) = args.first() {
                    cur = arg.value;
                    continue;
                }
                return false;
            }
            _ => return false,
        }
    }
}

fn is_thin_primitive_wrapper(hir: &Program, index: &FileIndex, ast: &Ast, body: ExprId) -> bool {
    let mut cur = body;
    loop {
        match &ast.expr(cur).value {
            Expr::Block {
                statements,
                helpers,
            } if helpers.is_empty() && statements.len() == 1 => {
                if let Some(&stmt_id) = statements.first()
                    && let StmtKind::Expr(inner) = ast.stmt(stmt_id).value.kind
                {
                    cur = inner;
                    continue;
                }
                return false;
            }
            Expr::Call { callee, .. } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(def_id) = index.ref_at(path.span)
                {
                    return matches!(hir.definition(def_id).kind, DefinitionKind::Primitive(_));
                }
                return false;
            }
            _ => return false,
        }
    }
}

pub(super) fn check_too_many_arguments(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    index: &FileIndex,
    is_executable: bool,
    non_where_spans: &BTreeSet<Span>,
    callers: &BTreeMap<DefinitionId, CallerAttribution>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        ..
    } = env;
    let max_args = ctx.config.options.max_args;
    for spanned in ast.statements() {
        let StmtKind::Function(fun) = &spanned.value.kind else {
            continue;
        };
        let Some(body) = fun.body else {
            continue;
        };
        if fun.is_meta || fun.signature.params.len() <= max_args {
            continue;
        }
        if is_pure_record_constructor(ast, body)
            || is_thin_primitive_wrapper(&typed.hir, index, ast, body)
        {
            continue;
        }

        let is_where_helper = !non_where_spans.contains(&spanned.span);
        let is_main = !is_where_helper && is_executable && fun.name.value == "main";
        let is_test = !is_where_helper && typed.hir.stmt_has_test_attr(file_id, &spanned.value);
        let param_count = fun.signature.params.len();
        let def_id = index.def_at(fun.name.span);

        let mut live_shared_count = 0usize;
        let mut defaulted_count = 0usize;
        for (idx, param) in fun.signature.params.iter().enumerate() {
            if param.default.is_some() {
                defaulted_count += 1;
            }
            if matches!(param.mode, Mode::Mut | Mode::Shared | Mode::Ref)
                && param_ty(typed, index, def_id, idx, param)
                    .is_some_and(|ty| typed.is_shared_object(&ty) == Some(true))
            {
                live_shared_count += 1;
            }
        }

        let msg = format!(
            "function `{}` has {param_count} parameters (max configured: {max_args})",
            fun.name.value
        );
        if is_where_helper {
            let help = if live_shared_count >= 2 {
                "bundle outer live `SharedObject` locals into a single state record and capture `&up(mut state)`, or read outer immutable `let` bindings directly"
            } else {
                "read outer immutable `let` bindings directly or capture outer live state via `&up(...)`, or group related parameters into a cohesive record"
            };
            ctx.report(&registry::TOO_MANY_ARGUMENTS, fun.name.span, msg)
                .with_help(help);
            continue;
        }
        if spanned.value.visibility == Visibility::Private
            && !is_main
            && !is_test
            && let Some(id) = def_id
            && let Some(CallerAttribution::Single {
                name: caller_name,
                name_span: caller_span,
                ..
            }) = callers.get(&id)
        {
            let help = if live_shared_count >= 2 {
                format!(
                    "move `{}` into `{caller_name}`'s `where` block with a local `SharedObject` state record captured via `&up(mut state)`, or group live parameters into a state record",
                    fun.name.value
                )
            } else {
                format!(
                    "move `{}` into `{caller_name}`'s `where` block (reading outer `let` bindings directly and capturing live state via `&up(...)`), or group related parameters into a cohesive domain record",
                    fun.name.value
                )
            };
            ctx.report(&registry::TOO_MANY_ARGUMENTS, fun.name.span, msg)
                .with_label(*caller_span, format!("only referenced by `{caller_name}`"))
                .with_help(help);
            continue;
        }
        let help = if live_shared_count >= 2 {
            "group the live `SharedObject` state parameters into a cohesive mutable state record passed as `mut state: State`"
        } else if defaulted_count >= 2 {
            "group optional parameters into a record with field defaults (`.{ ... }`)"
        } else {
            "group related parameters into a cohesive domain record (avoid an uncohesive catch-all context record)"
        };
        ctx.report(&registry::TOO_MANY_ARGUMENTS, fun.name.span, msg)
            .with_help(help);
    }
}

// ============================================================================

// ============================================================================
// 5. `shared_param_cluster` (pedantic / `Allow`)
// ============================================================================

struct SiblingSig {
    name: String,
    name_span: Span,
    shared_keys: BTreeSet<String>,
    live_shared_count: usize,
}

pub(super) fn check_shared_param_clusters(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    index: &FileIndex,
    ast: &Ast,
    stmts: &[StmtId],
) {
    let mut siblings: Vec<SiblingSig> = Vec::new();
    for &stmt_id in stmts {
        let spanned = ast.stmt(stmt_id);
        match &spanned.value.kind {
            StmtKind::Sub { items, .. } => {
                check_shared_param_clusters(ctx, typed, index, ast, items);
            }
            StmtKind::Function(fun) => {
                if fun.body.is_none() || fun.is_meta {
                    continue;
                }
                let def_id = index.def_at(fun.name.span);
                let mut shared_keys = BTreeSet::new();
                let mut live_shared_count = 0usize;
                for (idx, param) in fun.signature.params.iter().enumerate() {
                    if param.is_meta || param.mode == Mode::Via {
                        continue;
                    }
                    let Some(ty) = param_ty(typed, index, def_id, idx, param) else {
                        continue;
                    };
                    if typed.is_shared_object(&ty) != Some(true) {
                        continue;
                    }
                    // Exempt generic parameters so collection APIs (`Array::*`, `Map::*`) never flag.
                    let mut tparams = BTreeSet::new();
                    typed.collect_type_params(&ty, &mut tparams);
                    if !tparams.is_empty() {
                        continue;
                    }
                    let key = format!("{}", ty.display(&typed.hir));
                    shared_keys.insert(key);
                    if matches!(param.mode, Mode::Mut | Mode::Shared | Mode::Ref) {
                        live_shared_count += 1;
                    }
                }
                if shared_keys.len() >= 2 && live_shared_count >= 1 {
                    siblings.push(SiblingSig {
                        name: fun.name.value.clone(),
                        name_span: fun.name.span,
                        shared_keys,
                        live_shared_count,
                    });
                }
            }
            _ => {}
        }
    }

    if siblings.len() < 3 {
        return;
    }

    let mut clustered: BTreeSet<usize> = BTreeSet::new();
    for i in 0..siblings.len() {
        if clustered.contains(&i) {
            continue;
        }
        let Some(seed) = siblings.get(i) else {
            continue;
        };
        let mut members = vec![i];
        let mut common = seed.shared_keys.clone();
        for (j, other) in siblings.iter().enumerate().skip(i + 1) {
            if clustered.contains(&j) {
                continue;
            }
            let inter = seed.shared_keys.intersection(&other.shared_keys).count();
            let union = seed.shared_keys.union(&other.shared_keys).count();
            if inter >= 2 && union > 0 && inter * 5 >= union * 3 {
                members.push(j);
                common = common.intersection(&other.shared_keys).cloned().collect();
            }
        }
        if members.len() >= 3 && common.len() >= 2 {
            for &m in &members {
                clustered.insert(m);
            }
            let types_list: Vec<String> = common.into_iter().collect();
            let fn_names: Vec<&str> = members
                .iter()
                .filter_map(|&m| siblings.get(m).map(|s| s.name.as_str()))
                .collect();
            let mut diag = ctx
                .report(
                    &registry::SHARED_PARAM_CLUSTER,
                    seed.name_span,
                    format!(
                        "{} sibling functions ({}) repeat the same concrete `SharedObject` parameter cluster ({})",
                        members.len(),
                        fn_names.join(", "),
                        types_list.join(", ")
                    ),
                )
                .with_help(
                    "bundle these repeated `SharedObject` parameters into a cohesive state record (e.g. `type State = .{ ... }`) passed as `mut state: State`",
                );
            for &m in members.iter().skip(1) {
                if let Some(other) = siblings.get(m) {
                    let _ = other.live_shared_count;
                    diag = diag
                        .with_label(other.name_span, "also repeats this state parameter cluster");
                }
            }
        }
    }
}
