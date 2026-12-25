use std::collections::{BTreeSet, HashMap, HashSet};

use lang_hir::{DefinitionId, Program, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::{
    syntax::{Ast, Expr, ExprId, Pattern, PatternId, StmtId, StmtKind, TypeId},
    visit::{AstVisitor, WithExprMode, walk_expr, walk_stmt},
};

/// Collects every mutable `var` binding captured by a closure or `&up(...)` clause
/// so MIR lowering allocates a shared cell for it.
pub(super) fn collect_boxed_var_captures(
    hir: &Program,
) -> (HashSet<DefinitionId>, BTreeSet<DefinitionId>) {
    let mut boxed = BTreeSet::new();
    let mut all_var_defs = HashSet::new();

    for file in hir.files() {
        for stmt in file.ast.statements() {
            if let StmtKind::Binding(binding) = &stmt.value.kind {
                collect_var_pattern_defs(
                    hir,
                    &file.ast,
                    binding.pattern,
                    binding.storage.variable,
                    &mut all_var_defs,
                );
            }
        }
        for pat in file.ast.patterns() {
            match &pat.value {
                Pattern::Binding(storage, name) if storage.variable => {
                    if let Some(Resolution::Definition(id)) = hir.resolve(name.span) {
                        all_var_defs.insert(id);
                    }
                }
                Pattern::Record { fields, .. } => {
                    for field in fields {
                        if field.storage.variable {
                            if let Some(sub) = field.pattern {
                                collect_var_pattern_defs(
                                    hir,
                                    &file.ast,
                                    sub,
                                    true,
                                    &mut all_var_defs,
                                );
                            } else if let Some(Resolution::Definition(id)) =
                                hir.resolve(field.name.span)
                            {
                                all_var_defs.insert(id);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let mut fn_up_captures: HashMap<DefinitionId, Vec<DefinitionId>> = HashMap::new();
    for (def_id, def) in hir.definitions() {
        let Some(stmt_id) = def.stmt else {
            continue;
        };
        if def.name.span.file == FileId::BUILTIN {
            continue;
        }
        let ast = &hir.file(def.name.span.file).ast;
        if let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind {
            let mut ups = Vec::new();
            for (storage, path) in fun
                .signature
                .obligations
                .state
                .iter()
                .flat_map(|clause| &clause.bindings)
            {
                if let Some(Resolution::Definition(target)) = hir.resolve(path.span) {
                    ups.push(target);
                    if storage.variable || all_var_defs.contains(&target) {
                        boxed.insert(target);
                    }
                }
            }
            if !ups.is_empty() {
                fn_up_captures.insert(def_id, ups);
            }
        }
    }

    let mut walker = CaptureWalker {
        hir,
        all_var_defs: &all_var_defs,
        fn_up_captures: &fn_up_captures,
        boxed: &mut boxed,
        refs: None,
    };
    for file in hir.files() {
        walker.visit_ast(&file.ast);
    }

    (all_var_defs, boxed)
}

fn collect_var_pattern_defs(
    hir: &Program,
    ast: &Ast,
    pat: PatternId,
    inherited_var: bool,
    out: &mut HashSet<DefinitionId>,
) {
    match &ast.pattern(pat).value {
        Pattern::Binding(storage, name) => {
            if (inherited_var || storage.variable)
                && let Some(Resolution::Definition(id)) = hir.resolve(name.span)
            {
                out.insert(id);
            }
        }
        Pattern::Rest(Some(name)) => {
            if inherited_var && let Some(Resolution::Definition(id)) = hir.resolve(name.span) {
                out.insert(id);
            }
        }
        Pattern::Tuple(items)
        | Pattern::Or(items)
        | Pattern::Slice {
            elements: items, ..
        } => {
            for &item in items {
                collect_var_pattern_defs(hir, ast, item, inherited_var, out);
            }
        }
        Pattern::Constructor(_, Some(payload)) | Pattern::Wrap(_, payload) => {
            for &item in payload {
                collect_var_pattern_defs(hir, ast, item, inherited_var, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                let is_var = inherited_var || field.storage.variable;
                if let Some(sub) = field.pattern {
                    collect_var_pattern_defs(hir, ast, sub, is_var, out);
                } else if is_var
                    && let Some(Resolution::Definition(id)) = hir.resolve(field.name.span)
                {
                    out.insert(id);
                }
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            collect_var_pattern_defs(hir, ast, *binding, inherited_var, out);
        }
        Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Literal(_)
        | Pattern::Rest(None)
        | Pattern::Constructor(_, None)
        | Pattern::Range { .. }
        | Pattern::RangeBind { .. }
        | Pattern::Type(_)
        | Pattern::TypeBinding(_) => {}
    }
}

fn collect_pattern_defs(hir: &Program, ast: &Ast, pat: PatternId, out: &mut HashSet<DefinitionId>) {
    match &ast.pattern(pat).value {
        Pattern::Binding(_, name) => {
            if let Some(Resolution::Definition(id)) = hir.resolve(name.span) {
                out.insert(id);
            }
        }
        Pattern::Rest(Some(name)) => {
            if let Some(Resolution::Definition(id)) = hir.resolve(name.span) {
                out.insert(id);
            }
        }
        Pattern::Tuple(items)
        | Pattern::Or(items)
        | Pattern::Slice {
            elements: items, ..
        } => {
            for &item in items {
                collect_pattern_defs(hir, ast, item, out);
            }
        }
        Pattern::Constructor(_, Some(payload)) | Pattern::Wrap(_, payload) => {
            for &item in payload {
                collect_pattern_defs(hir, ast, item, out);
            }
        }
        Pattern::Record { fields, rest } => {
            for field in fields {
                if let Some(sub) = field.pattern {
                    collect_pattern_defs(hir, ast, sub, out);
                } else if let Some(Resolution::Definition(id)) = hir.resolve(field.name.span) {
                    out.insert(id);
                }
            }
            if let Some(rest_name) = rest.binding()
                && let Some(Resolution::Definition(id)) = hir.resolve(rest_name.span)
            {
                out.insert(id);
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => {
            collect_pattern_defs(hir, ast, *binding, out);
        }
        Pattern::RangeBind { lo, hi, .. } => {
            if let Some(Resolution::Definition(id)) = hir.resolve(lo.span) {
                out.insert(id);
            }
            if let Some(Resolution::Definition(id)) = hir.resolve(hi.span) {
                out.insert(id);
            }
        }
        Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Literal(_)
        | Pattern::Rest(None)
        | Pattern::Constructor(_, None)
        | Pattern::Range { .. }
        | Pattern::Type(_)
        | Pattern::TypeBinding(_) => {}
    }
}

fn record_ref(
    target: DefinitionId,
    fn_up_captures: &HashMap<DefinitionId, Vec<DefinitionId>>,
    refs: &mut BTreeSet<DefinitionId>,
    visited: &mut HashSet<DefinitionId>,
) {
    if !visited.insert(target) {
        return;
    }
    refs.insert(target);
    if let Some(ups) = fn_up_captures.get(&target) {
        for &up in ups {
            record_ref(up, fn_up_captures, refs, visited);
        }
    }
}

struct CaptureWalker<'a> {
    hir: &'a Program,
    all_var_defs: &'a HashSet<DefinitionId>,
    fn_up_captures: &'a HashMap<DefinitionId, Vec<DefinitionId>>,
    boxed: &'a mut BTreeSet<DefinitionId>,
    refs: Option<BTreeSet<DefinitionId>>,
}

impl CaptureWalker<'_> {
    fn record_span_ref(&mut self, span: Span) {
        if let Some(refs) = self.refs.as_mut()
            && let Some(Resolution::Definition(id)) = self.hir.resolve(span)
        {
            record_ref(id, self.fn_up_captures, refs, &mut HashSet::new());
        }
    }

    fn flush_captured(
        &mut self,
        mut inner_refs: BTreeSet<DefinitionId>,
        excluded_params: Option<&HashSet<DefinitionId>>,
        scope_file: FileId,
        scope_start: usize,
        scope_end: usize,
    ) {
        inner_refs.retain(|def| {
            if excluded_params.is_some_and(|params| params.contains(def)) {
                return false;
            }
            let def_span = self.hir.definition(*def).name.span;
            !(def_span.file == scope_file
                && def_span.start >= scope_start
                && def_span.end <= scope_end)
        });
        for &captured in &inner_refs {
            if self.all_var_defs.contains(&captured) {
                self.boxed.insert(captured);
            }
            if let Some(outer) = self.refs.as_mut() {
                outer.insert(captured);
            }
        }
    }

    fn walk_in_scope<F>(
        &mut self,
        excluded_params: Option<&HashSet<DefinitionId>>,
        scope_file: FileId,
        scope_start: usize,
        scope_end: usize,
        f: F,
    ) where
        F: FnOnce(&mut Self),
    {
        let prev = self.refs.replace(BTreeSet::new());
        f(self);
        let inner = self.refs.take().unwrap_or_default();
        self.refs = prev;
        self.flush_captured(inner, excluded_params, scope_file, scope_start, scope_end);
    }
}

impl<'ast> AstVisitor<'ast> for CaptureWalker<'_> {
    fn with_expr_mode(&self) -> WithExprMode {
        WithExprMode::Desugared
    }

    fn visit_ty(&mut self, _ast: &'ast Ast, _id: TypeId) {}

    fn visit_stmt(&mut self, ast: &'ast Ast, id: StmtId) {
        match &ast.stmt(id).value.kind {
            StmtKind::Defer(expr) => {
                let defer_span = ast.stmt(id).span;
                self.walk_in_scope(
                    None,
                    defer_span.file,
                    defer_span.start,
                    defer_span.end,
                    |this| this.visit_expr(ast, *expr),
                );
            }
            StmtKind::Type(_)
            | StmtKind::Effect { .. }
            | StmtKind::EffectAlias { .. }
            | StmtKind::Import(_)
            | StmtKind::Resource(_)
            | StmtKind::Error => {}
            _ => walk_stmt(self, ast, id),
        }
    }

    fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
        let node = ast.expr(id);
        let span = node.span;
        match &node.value {
            Expr::Path(path) => {
                self.record_span_ref(path.span);
            }
            Expr::Closure { params, body, .. } => {
                let mut inner_params = HashSet::new();
                for param in params {
                    if let Some(pattern) = param.pattern {
                        collect_pattern_defs(self.hir, ast, pattern, &mut inner_params);
                    }
                    if let Some(name) = &param.name
                        && let Some(Resolution::Definition(pid)) = self.hir.resolve(name.span)
                    {
                        inner_params.insert(pid);
                    }
                }
                self.walk_in_scope(
                    Some(&inner_params),
                    span.file,
                    span.start,
                    span.end,
                    |this| this.visit_expr(ast, *body),
                );
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                let mut ctl_tail_start = None;
                for (idx, &stmt) in statements.iter().enumerate() {
                    match &ast.stmt(stmt).value.kind {
                        StmtKind::WithExpr { .. } => break,
                        StmtKind::With(h) if h.is_ctl => {
                            ctl_tail_start = Some(idx);
                            break;
                        }
                        _ => {}
                    }
                }
                if let Some(split) = ctl_tail_start {
                    for &stmt in statements.iter().take(split + 1) {
                        self.visit_stmt(ast, stmt);
                    }
                    let tail_start_offset = statements
                        .get(split)
                        .map_or(span.start, |&stmt| ast.stmt(stmt).span.end);
                    self.walk_in_scope(None, span.file, tail_start_offset, span.end, |this| {
                        this.visit_stmt_list(ast, statements.get(split + 1..).unwrap_or(&[]));
                        this.visit_stmt_list(ast, helpers);
                    });
                } else {
                    self.visit_stmt_list(ast, statements);
                    self.visit_stmt_list(ast, helpers);
                }
            }
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                let has_ctl = handlers.iter().any(|h| h.is_ctl);
                for handler in handlers {
                    self.visit_expr(ast, handler.value);
                }
                if has_ctl {
                    let body_start = statements
                        .first()
                        .map_or(span.start, |&s| ast.stmt(s).span.start);
                    self.walk_in_scope(None, span.file, body_start, span.end, |this| {
                        this.visit_stmt_list(ast, statements);
                        this.visit_stmt_list(ast, helpers);
                    });
                } else {
                    self.visit_stmt_list(ast, statements);
                    self.visit_stmt_list(ast, helpers);
                }
            }
            Expr::Record { fields, spread, .. } => {
                for field in fields {
                    if let Some(expr) = field.value {
                        self.visit_expr(ast, expr);
                    } else {
                        self.record_span_ref(field.name.span);
                    }
                }
                if let Some(spread_id) = spread {
                    self.visit_expr(ast, *spread_id);
                }
            }
            _ => walk_expr(self, ast, id),
        }
    }
}
