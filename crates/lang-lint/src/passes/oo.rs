//! Typed OO-ergonomics & structural lint pass:
//! - `too_many_arguments` (default `Warn`, upgraded with `SharedObject`/default/constructor awareness)
//! - `redundant_where_param` (default `Warn`, `FixSafety::Assist` for same-name immutable `let`)
//! - `bundle_up_captures` (pedantic / `Allow`)
//! - `parameter_trampoline` (pedantic / `Allow`)
//! - `shared_param_cluster` (pedantic / `Allow`)

use std::collections::{BTreeMap, BTreeSet, HashMap};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_sema::ty::{Ty, TypedProgram};
use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::{FileId, Span},
};
use lang_syntax::syntax::{
    Argument, Ast, Condition, ConditionItem, Expr, ExprId, Function, GuardArm, Mode, Parameter,
    Pattern, StateKind, StmtId, StmtKind, StringPart, Visibility,
};

use crate::{LintContext, registry};

struct FileIndex {
    defs_by_span: HashMap<Span, DefinitionId>,
    refs_by_span: HashMap<Span, DefinitionId>,
}

impl FileIndex {
    fn build(hir: &Program, file_id: FileId) -> Self {
        let mut defs_by_span = HashMap::new();
        for (id, def) in hir.definitions() {
            if def.name.span.file == file_id {
                defs_by_span.insert(def.name.span, id);
            }
        }
        let mut refs_by_span = HashMap::new();
        for &(span, def_id) in hir.file_resolutions(file_id) {
            refs_by_span.insert(span, def_id);
        }
        Self {
            defs_by_span,
            refs_by_span,
        }
    }

    fn def_at(&self, span: Span) -> Option<DefinitionId> {
        self.defs_by_span.get(&span).copied()
    }

    fn ref_at(&self, span: Span) -> Option<DefinitionId> {
        self.refs_by_span.get(&span).copied()
    }
}

pub fn run(ctx: &mut LintContext<'_>) {
    let Some(typed) = ctx.typed else {
        return;
    };
    let check_tma = ctx.may_fire(&registry::TOO_MANY_ARGUMENTS);
    let check_rwp = ctx.may_fire(&registry::REDUNDANT_WHERE_PARAM);
    let check_buc = ctx.may_fire(&registry::BUNDLE_UP_CAPTURES);
    let check_pt = ctx.may_fire(&registry::PARAMETER_TRAMPOLINE);
    let check_spc = ctx.may_fire(&registry::SHARED_PARAM_CLUSTER);
    if !(check_tma || check_rwp || check_buc || check_pt || check_spc) {
        return;
    }

    let file_ids: Vec<FileId> = ctx.target_files.iter().copied().collect();
    for file_id in file_ids {
        let Some(file) = typed.hir.files().find(|f| f.id == file_id) else {
            continue;
        };
        let ast = file.ast.clone();
        let src = ctx.source_text(file_id).to_owned();
        let is_executable = file.kind == lang_syntax::parser::FileKind::Executable;
        let index = FileIndex::build(&typed.hir, file_id);

        let mut non_where_spans = BTreeSet::new();
        let mut fn_spans: Vec<(Span, DefinitionId, String, Span)> = Vec::new();
        collect_non_where_fns(
            &index,
            &ast,
            &ast.items,
            &mut non_where_spans,
            &mut fn_spans,
        );
        fn_spans.sort_by_key(|(span, ..)| span.start);

        let callers = if check_tma || check_pt {
            compute_caller_attribution(&typed.hir, file_id, &ast, &fn_spans)
        } else {
            BTreeMap::new()
        };

        if check_tma {
            check_too_many_arguments(
                ctx,
                typed,
                &index,
                file_id,
                &ast,
                is_executable,
                &non_where_spans,
                &callers,
            );
        }

        if check_rwp || check_buc {
            let binding_info = collect_local_binding_info(&index, &ast);
            let call_sites = collect_direct_calls(&typed.hir, &index, &ast);
            let mut helper_groups: Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)> = Vec::new();
            let empty_locals = BTreeSet::new();
            collect_where_helper_groups(
                &index,
                &ast,
                &ast.items,
                &empty_locals,
                &mut helper_groups,
            );

            if check_rwp {
                check_redundant_where_params(
                    ctx,
                    typed,
                    &index,
                    file_id,
                    &ast,
                    &src,
                    &helper_groups,
                    &binding_info,
                    &call_sites,
                );
            }
            if check_buc {
                check_bundle_up_captures(ctx, typed, &index, &ast, &helper_groups, &binding_info);
            }
        }

        if check_pt {
            check_parameter_trampoline(ctx, typed, &index, &ast, &fn_spans, &callers);
        }

        if check_spc {
            check_shared_param_clusters(ctx, typed, &index, &ast, &ast.items);
        }
    }
}

#[derive(Clone, Debug)]
enum CallerAttribution {
    None,
    Single {
        def_id: DefinitionId,
        name: String,
        name_span: Span,
    },
    MultipleOrExternal,
}

#[derive(Clone, Copy, Debug)]
struct LocalBindingInfo {
    variable: bool,
    mode: Mode,
}

#[derive(Clone, Debug)]
struct DirectCall {
    expr_span: Span,
    callee_def: DefinitionId,
    callee_span: Span,
    args: Vec<Argument>,
    in_closure_or_ctl: bool,
}

fn collect_pattern_def_ids(
    index: &FileIndex,
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    out: &mut BTreeSet<DefinitionId>,
) {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) => {
            if let Some(def_id) = index.def_at(name.span) {
                out.insert(def_id);
            }
        }
        Pattern::Tuple(items) => {
            for &item in items {
                collect_pattern_def_ids(index, ast, item, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                if let Some(sub) = field.pattern {
                    collect_pattern_def_ids(index, ast, sub, out);
                } else if let Some(def_id) = index.def_at(field.name.span) {
                    out.insert(def_id);
                }
            }
        }
        Pattern::Constructor(_, Some(args)) | Pattern::Wrap(_, args) => {
            for &arg in args {
                collect_pattern_def_ids(index, ast, arg, out);
            }
        }
        Pattern::Slice { elements, .. } => {
            for &elem in elements {
                collect_pattern_def_ids(index, ast, elem, out);
            }
        }
        Pattern::Rest(Some(name)) => {
            if let Some(def_id) = index.def_at(name.span) {
                out.insert(def_id);
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            collect_pattern_def_ids(index, ast, *binding, out);
        }
        Pattern::Or(alts) => {
            for &alt in alts {
                collect_pattern_def_ids(index, ast, alt, out);
            }
        }
        _ => {}
    }
}

fn collect_non_where_fns(
    index: &FileIndex,
    ast: &Ast,
    stmts: &[StmtId],
    non_where_spans: &mut BTreeSet<Span>,
    fn_spans: &mut Vec<(Span, DefinitionId, String, Span)>,
) {
    for &stmt_id in stmts {
        let spanned = ast.stmt(stmt_id);
        match &spanned.value.kind {
            StmtKind::Function(fun) => {
                non_where_spans.insert(spanned.span);
                if let Some(def_id) = index.def_at(fun.name.span) {
                    fn_spans.push((spanned.span, def_id, fun.name.value.clone(), fun.name.span));
                }
            }
            StmtKind::Sub { items, .. } => {
                collect_non_where_fns(index, ast, items, non_where_spans, fn_spans);
            }
            _ => {}
        }
    }
}

fn compute_caller_attribution(
    hir: &Program,
    file_id: FileId,
    ast: &Ast,
    fn_spans: &[(Span, DefinitionId, String, Span)],
) -> BTreeMap<DefinitionId, CallerAttribution> {
    let mut callers: BTreeMap<DefinitionId, CallerAttribution> = BTreeMap::new();
    for (&ref_span, &res) in hir.resolutions() {
        let Some(target_id) = res.definition() else {
            continue;
        };
        let target_def = hir.definition(target_id);
        if target_def.kind != DefinitionKind::Function
            || target_def.name.span.file != file_id
            || target_def.name.span == ref_span
        {
            continue;
        }
        if let Some(target_stmt) = target_def.stmt {
            let target_stmt_span = ast.stmt(target_stmt).span;
            if ref_span.file == file_id
                && ref_span.start >= target_stmt_span.start
                && ref_span.end <= target_stmt_span.end
            {
                continue;
            }
        }
        let entry = callers.entry(target_id).or_insert(CallerAttribution::None);
        if matches!(entry, CallerAttribution::MultipleOrExternal) {
            continue;
        }
        if ref_span.file != file_id {
            *entry = CallerAttribution::MultipleOrExternal;
            continue;
        }
        let idx = fn_spans.partition_point(|(s, ..)| s.start <= ref_span.start);
        let enclosing = idx
            .checked_sub(1)
            .and_then(|i| fn_spans.get(i))
            .filter(|(s, ..)| ref_span.end <= s.end);
        match enclosing {
            Some((_, caller_id, caller_name, caller_span)) => match entry {
                CallerAttribution::None => {
                    *entry = CallerAttribution::Single {
                        def_id: *caller_id,
                        name: caller_name.clone(),
                        name_span: *caller_span,
                    };
                }
                CallerAttribution::Single { def_id, .. } if *def_id == *caller_id => {}
                _ => *entry = CallerAttribution::MultipleOrExternal,
            },
            None => *entry = CallerAttribution::MultipleOrExternal,
        }
    }
    callers
}

fn param_ty(
    typed: &TypedProgram,
    index: &FileIndex,
    fun_def: Option<DefinitionId>,
    param_idx: usize,
    param: &Parameter,
) -> Option<Ty> {
    if let Some(id) = fun_def
        && let Some(callable) = typed.callables.get(&id)
        && let Some(p) = callable.parameters.get(param_idx)
    {
        return Some(p.ty.clone());
    }
    param
        .name
        .as_ref()
        .and_then(|n| index.def_at(n.span))
        .and_then(|def_id| typed.bindings.get(&def_id).cloned())
}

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

#[allow(clippy::too_many_arguments)]
fn check_too_many_arguments(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    index: &FileIndex,
    file_id: FileId,
    ast: &Ast,
    is_executable: bool,
    non_where_spans: &BTreeSet<Span>,
    callers: &BTreeMap<DefinitionId, CallerAttribution>,
) {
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
// Shared collectors for `where` helpers & direct calls
// ============================================================================

fn collect_local_binding_info(
    index: &FileIndex,
    ast: &Ast,
) -> BTreeMap<DefinitionId, LocalBindingInfo> {
    let mut info = BTreeMap::new();
    for spanned in ast.statements() {
        match &spanned.value.kind {
            StmtKind::Binding {
                storage, pattern, ..
            } => {
                collect_pattern_binding_info(
                    index,
                    ast,
                    *pattern,
                    storage.variable,
                    storage.mode,
                    &mut info,
                );
            }
            StmtKind::Function(fun) => {
                for param in &fun.signature.params {
                    if let Some(name) = &param.name
                        && let Some(def_id) = index.def_at(name.span)
                    {
                        info.insert(
                            def_id,
                            LocalBindingInfo {
                                variable: false,
                                mode: param.mode,
                            },
                        );
                    }
                    if let Some(pat) = param.pattern {
                        collect_pattern_binding_info(index, ast, pat, false, param.mode, &mut info);
                    }
                }
            }
            _ => {}
        }
    }
    info
}

fn collect_pattern_binding_info(
    index: &FileIndex,
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    variable: bool,
    outer_mode: Mode,
    info: &mut BTreeMap<DefinitionId, LocalBindingInfo>,
) {
    let pat = ast.pattern(pat_id);
    match &pat.value {
        Pattern::Binding(storage, name) => {
            if let Some(def_id) = index.def_at(name.span) {
                let effective = if storage.mode != Mode::Plain {
                    storage.mode
                } else {
                    outer_mode
                };
                info.insert(
                    def_id,
                    LocalBindingInfo {
                        variable: variable || storage.variable,
                        mode: effective,
                    },
                );
            }
        }
        Pattern::Tuple(items) => {
            for &item in items {
                collect_pattern_binding_info(index, ast, item, variable, outer_mode, info);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                if let Some(sub) = field.pattern {
                    collect_pattern_binding_info(index, ast, sub, variable, outer_mode, info);
                } else if let Some(def_id) = index.def_at(field.name.span) {
                    let effective = if field.storage.mode != Mode::Plain {
                        field.storage.mode
                    } else {
                        outer_mode
                    };
                    info.insert(
                        def_id,
                        LocalBindingInfo {
                            variable: variable || field.storage.variable,
                            mode: effective,
                        },
                    );
                }
            }
        }
        Pattern::Constructor(_, Some(args)) | Pattern::Wrap(_, args) => {
            for &arg in args {
                collect_pattern_binding_info(index, ast, arg, variable, outer_mode, info);
            }
        }
        Pattern::Slice { elements, .. } => {
            for &elem in elements {
                collect_pattern_binding_info(index, ast, elem, variable, outer_mode, info);
            }
        }
        Pattern::Rest(Some(name)) => {
            if let Some(def_id) = index.def_at(name.span) {
                info.insert(
                    def_id,
                    LocalBindingInfo {
                        variable,
                        mode: outer_mode,
                    },
                );
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            collect_pattern_binding_info(index, ast, *binding, variable, outer_mode, info);
        }
        Pattern::Or(alts) => {
            for &alt in alts {
                collect_pattern_binding_info(index, ast, alt, variable, outer_mode, info);
            }
        }
        _ => {}
    }
}

fn collect_where_helper_groups(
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
            StmtKind::Binding {
                pattern,
                value,
                fallback,
                ..
            } => {
                if let Some(v) = value {
                    collect_where_helper_groups_expr(index, ast, *v, &cur_locals, out);
                }
                if let Some(f) = fallback {
                    collect_where_helper_groups_expr(index, ast, *f, &cur_locals, out);
                }
                collect_pattern_def_ids(index, ast, *pattern, &mut cur_locals);
            }
            StmtKind::Expr(e) | StmtKind::Defer(e) => {
                collect_where_helper_groups_expr(index, ast, *e, &cur_locals, out);
            }
            StmtKind::With(h) => {
                collect_where_helper_groups_expr(index, ast, h.value, &cur_locals, out);
            }
            StmtKind::WithExpr { expr, desugared } => {
                collect_where_helper_groups_expr(index, ast, *expr, &cur_locals, out);
                collect_where_helper_groups_expr(index, ast, *desugared, &cur_locals, out);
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
                if matches!(ast.stmt(s).value.kind, StmtKind::WithExpr { .. }) {
                    break;
                }
                if let StmtKind::Binding { pattern, .. } = ast.stmt(s).value.kind {
                    collect_pattern_def_ids(index, ast, pattern, &mut block_locals);
                }
            }
            if !helpers.is_empty() {
                out.push((node.span, helpers.clone(), block_locals.clone()));
            }
            collect_where_helper_groups(index, ast, statements, visible_locals, out);
            collect_where_helper_groups(index, ast, helpers, &block_locals, out);
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            for h in handlers {
                collect_where_helper_groups_expr(index, ast, h.value, visible_locals, out);
            }
            let mut block_locals = visible_locals.clone();
            for &s in statements {
                if matches!(ast.stmt(s).value.kind, StmtKind::WithExpr { .. }) {
                    break;
                }
                if let StmtKind::Binding { pattern, .. } = ast.stmt(s).value.kind {
                    collect_pattern_def_ids(index, ast, pattern, &mut block_locals);
                }
            }
            if !helpers.is_empty() {
                out.push((node.span, helpers.clone(), block_locals.clone()));
            }
            collect_where_helper_groups(index, ast, statements, visible_locals, out);
            collect_where_helper_groups(index, ast, helpers, &block_locals, out);
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            if !helpers.is_empty() {
                out.push((node.span, helpers.clone(), visible_locals.clone()));
            }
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
            collect_where_helper_groups(index, ast, helpers, visible_locals, out);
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
            collect_where_helper_groups_expr(index, ast, *value, visible_locals, out);
            for arm in arms {
                let mut arm_locals = visible_locals.clone();
                collect_pattern_def_ids(index, ast, arm.pattern, &mut arm_locals);
                if let Some(g) = &arm.guard {
                    collect_where_helper_groups_cond(index, ast, g, &mut arm_locals, out);
                }
                collect_where_helper_groups_expr(index, ast, arm.body, &arm_locals, out);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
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
        | Expr::Raw(value)
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. } => {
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
                if let Some(v) = f.value {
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
        Expr::Transfer { value: Some(v), .. } => {
            collect_where_helper_groups_expr(index, ast, *v, visible_locals, out);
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

fn collect_direct_calls(hir: &Program, index: &FileIndex, ast: &Ast) -> Vec<DirectCall> {
    let mut out = Vec::new();
    for &stmt_id in &ast.items {
        collect_calls_stmt(hir, index, ast, stmt_id, false, &mut out);
    }
    out
}

fn collect_calls_stmt(
    hir: &Program,
    index: &FileIndex,
    ast: &Ast,
    stmt_id: StmtId,
    in_closure_or_ctl: bool,
    out: &mut Vec<DirectCall>,
) {
    let spanned = ast.stmt(stmt_id);
    match &spanned.value.kind {
        StmtKind::Function(fun) => {
            for param in &fun.signature.params {
                if let Some(def) = param.default {
                    collect_calls_expr(hir, index, ast, def, false, out);
                }
            }
            if let Some(body) = fun.body {
                collect_calls_expr(hir, index, ast, body, false, out);
            }
        }
        StmtKind::Sub { items, .. }
        | StmtKind::Effect {
            operations: items, ..
        } => {
            for &it in items {
                collect_calls_stmt(hir, index, ast, it, false, out);
            }
        }
        StmtKind::Binding {
            value, fallback, ..
        } => {
            if let Some(v) = value {
                collect_calls_expr(hir, index, ast, *v, in_closure_or_ctl, out);
            }
            if let Some(f) = fallback {
                collect_calls_expr(hir, index, ast, *f, in_closure_or_ctl, out);
            }
        }
        StmtKind::Expr(e) | StmtKind::Defer(e) => {
            collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
        }
        StmtKind::With(h) => {
            collect_calls_expr(hir, index, ast, h.value, in_closure_or_ctl || h.is_ctl, out);
        }
        StmtKind::WithExpr { desugared, .. } => {
            collect_calls_expr(hir, index, ast, *desugared, in_closure_or_ctl, out);
        }
        _ => {}
    }
}

fn collect_calls_expr(
    hir: &Program,
    index: &FileIndex,
    ast: &Ast,
    expr_id: ExprId,
    in_closure_or_ctl: bool,
    out: &mut Vec<DirectCall>,
) {
    let node = ast.expr(expr_id);
    match &node.value {
        Expr::Call { callee, args } => {
            if let Expr::Path(path) = &ast.expr(*callee).value
                && let Some(def_id) = index.ref_at(path.span)
                && hir.definition(def_id).kind == DefinitionKind::Function
            {
                out.push(DirectCall {
                    expr_span: node.span,
                    callee_def: def_id,
                    callee_span: path.span,
                    args: args.clone(),
                    in_closure_or_ctl,
                });
            }
            collect_calls_expr(hir, index, ast, *callee, in_closure_or_ctl, out);
            for a in args {
                collect_calls_expr(hir, index, ast, a.value, in_closure_or_ctl, out);
            }
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            let mut ctl_seen = in_closure_or_ctl;
            for &s in statements {
                if matches!(&ast.stmt(s).value.kind, StmtKind::With(h) if h.is_ctl) {
                    ctl_seen = true;
                }
                collect_calls_stmt(hir, index, ast, s, ctl_seen, out);
            }
            for &h in helpers {
                collect_calls_stmt(hir, index, ast, h, false, out);
            }
        }
        Expr::With {
            handlers,
            statements,
            helpers,
        } => {
            let has_ctl = handlers.iter().any(|h| h.is_ctl);
            for h in handlers {
                collect_calls_expr(hir, index, ast, h.value, in_closure_or_ctl || h.is_ctl, out);
            }
            for &s in statements {
                collect_calls_stmt(hir, index, ast, s, in_closure_or_ctl || has_ctl, out);
            }
            for &h in helpers {
                collect_calls_stmt(hir, index, ast, h, false, out);
            }
        }
        Expr::Closure { body, .. } => {
            collect_calls_expr(hir, index, ast, *body, true, out);
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            collect_calls_cond(hir, index, ast, condition, in_closure_or_ctl, out);
            collect_calls_expr(hir, index, ast, *yes, in_closure_or_ctl, out);
            if let Some(no) = no {
                collect_calls_expr(hir, index, ast, *no, in_closure_or_ctl, out);
            }
        }
        Expr::Match { value, arms, .. } => {
            collect_calls_expr(hir, index, ast, *value, in_closure_or_ctl, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_calls_cond(hir, index, ast, g, in_closure_or_ctl, out);
                }
                collect_calls_expr(hir, index, ast, arm.body, in_closure_or_ctl, out);
            }
        }
        Expr::GuardMatch { arms, helpers, .. } => {
            for arm in arms {
                match arm {
                    GuardArm::Cond { condition, body } => {
                        collect_calls_cond(hir, index, ast, condition, in_closure_or_ctl, out);
                        collect_calls_expr(hir, index, ast, *body, in_closure_or_ctl, out);
                    }
                    GuardArm::Wildcard(body) => {
                        collect_calls_expr(hir, index, ast, *body, in_closure_or_ctl, out);
                    }
                }
            }
            for &h in helpers {
                collect_calls_stmt(hir, index, ast, h, false, out);
            }
        }
        Expr::RecurLoop {
            inits,
            spec,
            body,
            exit,
        } => {
            for init in inits {
                collect_calls_expr(hir, index, ast, init.value, in_closure_or_ctl, out);
            }
            collect_calls_expr(hir, index, ast, *body, in_closure_or_ctl, out);
            if let Some(eb) = exit {
                collect_calls_expr(hir, index, ast, *eb, in_closure_or_ctl, out);
            }
            for &h in &spec.helpers {
                collect_calls_stmt(hir, index, ast, h, false, out);
            }
        }
        Expr::Wrap { args, .. } => {
            for a in args {
                collect_calls_expr(hir, index, ast, a.value, in_closure_or_ctl, out);
            }
        }
        Expr::Binary { left, right, .. } => {
            collect_calls_expr(hir, index, ast, *left, in_closure_or_ctl, out);
            collect_calls_expr(hir, index, ast, *right, in_closure_or_ctl, out);
        }
        Expr::Pipeline { value, target, .. } => {
            collect_calls_expr(hir, index, ast, *value, in_closure_or_ctl, out);
            collect_calls_expr(hir, index, ast, *target, in_closure_or_ctl, out);
        }
        Expr::Unary { value, .. }
        | Expr::Raw(value)
        | Expr::Cast { value, .. }
        | Expr::Member { base: value, .. }
        | Expr::Meta(value)
        | Expr::MetaBlock { body: value, .. } => {
            collect_calls_expr(hir, index, ast, *value, in_closure_or_ctl, out);
        }
        Expr::Index {
            base,
            index: idx_expr,
            ..
        } => {
            collect_calls_expr(hir, index, ast, *base, in_closure_or_ctl, out);
            collect_calls_expr(hir, index, ast, *idx_expr, in_closure_or_ctl, out);
        }
        Expr::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_calls_expr(hir, index, ast, *s, in_closure_or_ctl, out);
            }
            if let Some(e) = end {
                collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
            }
        }
        Expr::Record { fields, .. } => {
            for f in fields {
                if let Some(v) = f.value {
                    collect_calls_expr(hir, index, ast, v, in_closure_or_ctl, out);
                }
            }
        }
        Expr::Tuple(items) | Expr::Array(items) => {
            for &it in items {
                collect_calls_expr(hir, index, ast, it, in_closure_or_ctl, out);
            }
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                collect_calls_expr(hir, index, ast, k, in_closure_or_ctl, out);
                collect_calls_expr(hir, index, ast, v, in_closure_or_ctl, out);
            }
        }
        Expr::Transfer { value: Some(v), .. } => {
            collect_calls_expr(hir, index, ast, *v, in_closure_or_ctl, out);
        }
        Expr::RecurJump { args } => {
            for a in args {
                collect_calls_expr(hir, index, ast, a.value, in_closure_or_ctl, out);
            }
        }
        Expr::Interpolated(parts) => {
            for part in parts {
                if let StringPart::Interpolation(e) = part {
                    collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
                }
            }
        }
        Expr::In { value, target, .. } => {
            collect_calls_expr(hir, index, ast, *value, in_closure_or_ctl, out);
            match target {
                lang_syntax::syntax::InTarget::Expr(e) => {
                    collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
                }
                lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                    if let Some(s) = start {
                        collect_calls_expr(hir, index, ast, *s, in_closure_or_ctl, out);
                    }
                    if let Some(e) = end {
                        collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
                    }
                }
            }
        }
        _ => {}
    }
}

fn collect_calls_cond(
    hir: &Program,
    index: &FileIndex,
    ast: &Ast,
    cond: &Condition,
    in_closure_or_ctl: bool,
    out: &mut Vec<DirectCall>,
) {
    for item in &cond.items {
        match item {
            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => {
                collect_calls_expr(hir, index, ast, *e, in_closure_or_ctl, out);
            }
        }
    }
}

fn bare_ident_def(index: &FileIndex, ast: &Ast, expr_id: ExprId) -> Option<DefinitionId> {
    let Expr::Path(path) = &ast.expr(expr_id).value else {
        return None;
    };
    if path.segments.len() != 1 {
        return None;
    }
    index.ref_at(path.span)
}

// ============================================================================
// 2. `redundant_where_param` (default `Warn`, `FixSafety::Assist`)
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn check_redundant_where_params(
    ctx: &mut LintContext<'_>,
    typed: &TypedProgram,
    index: &FileIndex,
    file_id: FileId,
    ast: &Ast,
    src: &str,
    helper_groups: &[(Span, Vec<StmtId>, BTreeSet<DefinitionId>)],
    binding_info: &BTreeMap<DefinitionId, LocalBindingInfo>,
    call_sites: &[DirectCall],
) {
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
            let escapes = hir.resolutions().any(|(&ref_span, &res)| {
                res.definition() == Some(helper_def_id)
                    && ref_span != fun.name.span
                    && !direct_callee_spans.contains(&ref_span)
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
                    || !param.guards.is_empty()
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
                if param_ty(typed, index, Some(helper_def_id), p_idx, param)
                    .is_some_and(|ty| typed.is_must_consume(&ty))
                {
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
        if let StmtKind::Binding { pattern, .. } = &spanned.value.kind
            && pattern_binds_name(ast, *pattern, target)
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

fn check_bundle_up_captures(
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
                    "bundle these mutable locals into a local `SharedObject` state record (`let mut state = .{ ... }`) and capture `&up(mut state)`",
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
                    "group the shared mutable locals into one `SharedObject` state record (`let mut state = .{ ... }`) and capture `&up(mut state)` across the `where` helpers",
                );
            }
        }
    }
}

// ============================================================================
// 4. `parameter_trampoline` (pedantic / `Allow`)
// ============================================================================

#[derive(Clone)]
struct ForwardedParam {
    param_def: DefinitionId,
    is_live_shared: bool,
}

fn check_parameter_trampoline(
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

// ============================================================================
// 5. `shared_param_cluster` (pedantic / `Allow`)
// ============================================================================

struct SiblingSig {
    name: String,
    name_span: Span,
    shared_keys: BTreeSet<String>,
    live_shared_count: usize,
}

fn check_shared_param_clusters(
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
