//! Typed OO-ergonomics & structural lint pass:
//! - `too_many_arguments` (default `Warn`, upgraded with `SharedObject`/default/constructor awareness)
//! - `redundant_where_param` (default `Warn`, `FixSafety::Assist` for same-name immutable `let`)
//! - `bundle_up_captures` (pedantic / `Allow`)
//! - `parameter_trampoline` (pedantic / `Allow`)
//! - `shared_param_cluster` (pedantic / `Allow`)

use std::collections::{BTreeMap, BTreeSet, HashMap};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Argument, Ast, Expr, ExprId, Mode, Parameter, Pattern, StmtId, StmtKind,
};
use lang_ty::{Ty, TypedProgram};

mod methods;
mod receiver;
mod where_helpers;

use crate::{LintContext, passes::util::TypedEnv, registry};

pub(super) struct FileIndex {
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

    pub(super) fn def_at(&self, span: Span) -> Option<DefinitionId> {
        self.defs_by_span.get(&span).copied()
    }

    pub(super) fn ref_at(&self, span: Span) -> Option<DefinitionId> {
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
        let src = ctx.source_text(file_id);
        let env = TypedEnv {
            typed,
            file_id,
            ast: &ast,
            src,
        };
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
            compute_caller_attribution(ctx, &typed.hir, file_id, &ast, &fn_spans)
        } else {
            BTreeMap::new()
        };

        if check_tma {
            receiver::check_too_many_arguments(
                ctx,
                env,
                &index,
                is_executable,
                &non_where_spans,
                &callers,
            );
        }

        if check_rwp || check_buc {
            let binding_info = collect_local_binding_info(&index, &ast);
            let call_sites = methods::collect_direct_calls(&typed.hir, &index, &ast);
            let mut helper_groups: Vec<(Span, Vec<StmtId>, BTreeSet<DefinitionId>)> = Vec::new();
            let empty_locals = BTreeSet::new();
            where_helpers::collect_where_helper_groups(
                &index,
                &ast,
                &ast.items,
                &empty_locals,
                &mut helper_groups,
            );

            if check_rwp {
                where_helpers::check_redundant_where_params(
                    ctx,
                    env,
                    &index,
                    &helper_groups,
                    &binding_info,
                    &call_sites,
                );
            }
            if check_buc {
                where_helpers::check_bundle_up_captures(
                    ctx,
                    typed,
                    &index,
                    &ast,
                    &helper_groups,
                    &binding_info,
                );
            }
        }

        if check_pt {
            methods::check_parameter_trampoline(ctx, typed, &index, &ast, &fn_spans, &callers);
        }

        if check_spc {
            receiver::check_shared_param_clusters(ctx, typed, &index, &ast, &ast.items);
        }
    }
}

#[derive(Clone, Debug)]
pub(super) enum CallerAttribution {
    None,
    Single {
        def_id: DefinitionId,
        name: String,
        name_span: Span,
    },
    MultipleOrExternal,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct LocalBindingInfo {
    variable: bool,
    mode: Mode,
}

#[derive(Clone, Debug)]
pub(super) struct DirectCall {
    pub(super) expr_span: Span,
    pub(super) callee_def: DefinitionId,
    pub(super) callee_span: Span,
    pub(super) args: Vec<Argument>,
    pub(super) in_closure_or_ctl: bool,
}

pub(super) fn collect_pattern_def_ids(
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
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            collect_pattern_def_ids(index, ast, *p, out);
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

pub(super) fn collect_non_where_fns(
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

pub(super) fn compute_caller_attribution(
    ctx: &LintContext<'_>,
    hir: &Program,
    file_id: FileId,
    ast: &Ast,
    fn_spans: &[(Span, DefinitionId, String, Span)],
) -> BTreeMap<DefinitionId, CallerAttribution> {
    let mut callers: BTreeMap<DefinitionId, CallerAttribution> = BTreeMap::new();
    for &(_, target_id, _, _) in fn_spans {
        let target_def = hir.definition(target_id);
        if target_def.kind != DefinitionKind::Function || target_def.name.span.file != file_id {
            continue;
        }
        let target_stmt_span = target_def.stmt.map(|s| ast.stmt(s).span);
        for &ref_span in ctx.def_refs(target_id) {
            if target_def.name.span == ref_span {
                continue;
            }
            if let Some(ts) = target_stmt_span
                && ref_span.file == file_id
                && ref_span.start >= ts.start
                && ref_span.end <= ts.end
            {
                continue;
            }
            let entry = callers.entry(target_id).or_insert(CallerAttribution::None);
            if matches!(entry, CallerAttribution::MultipleOrExternal) {
                break;
            }
            if ref_span.file != file_id {
                *entry = CallerAttribution::MultipleOrExternal;
                break;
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
    }
    callers
}

pub(super) fn param_ty(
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

// Shared collectors for `where` helpers & direct calls
// ============================================================================

pub(super) fn collect_local_binding_info(
    index: &FileIndex,
    ast: &Ast,
) -> BTreeMap<DefinitionId, LocalBindingInfo> {
    let mut info = BTreeMap::new();
    for spanned in ast.statements() {
        match &spanned.value.kind {
            StmtKind::Binding(binding) => {
                collect_pattern_binding_info(
                    index,
                    ast,
                    binding.pattern,
                    binding.storage.variable,
                    binding.storage.mode,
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
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            collect_pattern_binding_info(index, ast, *p, variable, outer_mode, info);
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

pub(super) fn bare_ident_def(
    index: &FileIndex,
    ast: &Ast,
    expr_id: ExprId,
) -> Option<DefinitionId> {
    let Expr::Path(path) = &ast.expr(expr_id).value else {
        return None;
    };
    if path.segments.len() != 1 {
        return None;
    }
    index.ref_at(path.span)
}
