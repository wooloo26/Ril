use std::collections::{BTreeSet, HashMap, HashSet};

use lang_hir::{DefinitionId, DefinitionKind, Program as HirProgram, Resolution};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{
    Ast, Condition, ConditionItem, Expr, ExprId, GuardArm, Handler, InTarget, Literal, LiteralKind,
    LoopInit, MatchArm, Member, Parameter, Pattern, PatternId, RecurArg, StmtId, StmtKind,
    StringPart, Transfer, Type, TypeDefinition,
};

use crate::{Ty, TypedProgram, Value, pattern::text_slice_fragment};

use super::{
    TirArg, TirAssignOp, TirBinaryOp, TirCondItem, TirConst, TirExpr, TirExprId, TirExprNode,
    TirFn, TirGuardArm, TirHandler, TirInSource, TirMatchArm, TirMember, TirNavStep, TirParam,
    TirPat, TirPatId, TirPatNode, TirProgram, TirRecordDefault, TirRecordField, TirRecurArg,
    TirRecurInit, TirResourceKind, TirStmt, TirStmtId, TirStmtNode, TirStringPart, TirUnaryOp,
};

pub(super) fn build_tir(typed: &TypedProgram) -> TirProgram {
    let top_level_fns = collect_top_level_functions(typed);
    let mut lowerer = TirLowerer {
        typed,
        top_level_fns,
        program: TirProgram {
            boxed_vars: typed.boxed_var_captures.clone(),
            ..TirProgram::default()
        },
        lowered_stmts: HashMap::new(),
        lowered_exprs: HashMap::new(),
        lowered_pats: HashMap::new(),
        current_block_span: None,
    };
    lowerer.lower_all();
    lowerer.program
}

fn collect_top_level_functions(typed: &TypedProgram) -> HashSet<DefinitionId> {
    fn walk_items(
        typed: &TypedProgram,
        ast: &Ast,
        items: &[StmtId],
        out: &mut HashSet<DefinitionId>,
    ) {
        for &stmt_id in items {
            match &ast.stmt(stmt_id).value.kind {
                StmtKind::Function(fun) => {
                    if let Some(Resolution::Definition(id)) = typed.hir.resolve(fun.name.span) {
                        out.insert(id);
                    }
                }
                StmtKind::Sub { items, .. } => walk_items(typed, ast, items, out),
                _ => {}
            }
        }
    }

    let mut out = HashSet::new();
    for file in typed.hir.files() {
        walk_items(typed, &file.ast, &file.ast.items, &mut out);
    }
    out
}

fn compute_named_captures(typed: &TypedProgram, id: DefinitionId) -> Vec<DefinitionId> {
    let hir = &typed.hir;
    let def = hir.definition(id);
    let Some(root_stmt) = def.stmt else {
        return Vec::new();
    };
    let root_file = def.name.span.file;
    let root_ast = &hir.file(root_file).ast;
    let root_fn_span = root_ast.stmt(root_stmt).span;
    let mut captures = BTreeSet::new();
    let mut visited_fns = BTreeSet::new();
    let mut work = vec![id];
    while let Some(cur_id) = work.pop() {
        if !visited_fns.insert(cur_id) {
            continue;
        }
        let cur_def = hir.definition(cur_id);
        let Some(stmt_id) = cur_def.stmt else {
            continue;
        };
        let cur_file = cur_def.name.span.file;
        if cur_file != root_file {
            continue;
        }
        let ast = &hir.file(cur_file).ast;
        let cur_stmt_span = ast.stmt(stmt_id).span;
        let StmtKind::Function(fun) = &ast.stmt(stmt_id).value.kind else {
            continue;
        };
        let mut spans = Vec::new();
        if let Some(body_id) = fun.body {
            spans.push(ast.expr(body_id).span);
        }
        for &h in &fun.helpers {
            spans.push(ast.stmt(h).span);
        }
        for span in spans {
            for (_, ref_def_id) in hir.references_within(span) {
                if typed.staging.meta_parameters.contains(&ref_def_id) {
                    continue;
                }
                let ref_def = hir.definition(ref_def_id);
                let rspan = ref_def.name.span;
                match ref_def.kind {
                    DefinitionKind::Local => {
                        let inside_cur = rspan.file == cur_file
                            && rspan.start >= cur_stmt_span.start
                            && rspan.end <= cur_stmt_span.end;
                        let inside_root = rspan.file == root_file
                            && rspan.start >= root_fn_span.start
                            && rspan.end <= root_fn_span.end;
                        if !inside_cur && !inside_root && rspan.file == root_file {
                            captures.insert(ref_def_id);
                        }
                    }
                    DefinitionKind::Function => {
                        if let Some(target_stmt) = ref_def.stmt
                            && rspan.file == root_file
                            && !ast.items.contains(&target_stmt)
                        {
                            work.push(ref_def_id);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    captures.into_iter().collect()
}

struct TirLowerer<'a> {
    typed: &'a TypedProgram,
    top_level_fns: HashSet<DefinitionId>,
    program: TirProgram,
    lowered_stmts: HashMap<(FileId, StmtId), TirStmtId>,
    lowered_exprs: HashMap<(FileId, ExprId), TirExprId>,
    lowered_pats: HashMap<(FileId, PatternId), TirPatId>,
    current_block_span: Option<Span>,
}

impl<'a> TirLowerer<'a> {
    fn ast(&self, file: FileId) -> &'a Ast {
        &self.typed.hir.file(file).ast
    }

    fn resolve(&self, span: Span) -> Option<DefinitionId> {
        self.typed
            .hir
            .resolve(span)
            .and_then(Resolution::definition)
    }

    fn push_expr(&mut self, node: TirExprNode) -> TirExprId {
        let id = TirExprId(
            u32::try_from(self.program.exprs.len())
                .unwrap_or_else(|_| lang_source::ice!("TIR expr arena overflow")),
        );
        self.program.exprs.push(node);
        id
    }

    fn push_stmt(&mut self, node: TirStmtNode) -> TirStmtId {
        let id = TirStmtId(
            u32::try_from(self.program.stmts.len())
                .unwrap_or_else(|_| lang_source::ice!("TIR stmt arena overflow")),
        );
        self.program.stmts.push(node);
        id
    }

    fn push_pat(&mut self, node: TirPatNode) -> TirPatId {
        let id = TirPatId(
            u32::try_from(self.program.pats.len())
                .unwrap_or_else(|_| lang_source::ice!("TIR pat arena overflow")),
        );
        self.program.pats.push(node);
        id
    }

    fn lower_all(&mut self) {
        let defs: Vec<(DefinitionId, DefinitionKind, FileId, Option<StmtId>)> = self
            .typed
            .hir
            .definitions()
            .map(|(id, def)| (id, def.kind, def.name.span.file, def.stmt))
            .collect();

        for (id, kind, file, stmt_opt) in defs {
            let Some(stmt_id) = stmt_opt else {
                continue;
            };
            let ast = self.ast(file);
            let stmt_node = ast.stmt(stmt_id);
            match (kind, &stmt_node.value.kind) {
                (
                    DefinitionKind::Function | DefinitionKind::Primitive(_),
                    StmtKind::Function(fun),
                ) => {
                    let params = self.lower_params(file, &fun.signature.params);
                    let body = fun.body.map(|b| self.lower_expr(file, b));
                    let captures = if self.top_level_fns.contains(&id) {
                        Vec::new()
                    } else {
                        compute_named_captures(self.typed, id)
                    };
                    self.program.fns.insert(
                        id,
                        TirFn {
                            name: fun.name.value.clone(),
                            span: stmt_node.span,
                            name_span: fun.name.span,
                            params,
                            body,
                            captures,
                            is_top_level: self.top_level_fns.contains(&id),
                            is_with: fun.is_with,
                        },
                    );
                }
                (DefinitionKind::Constant, StmtKind::Binding(binding)) => {
                    if let Some(val_id) = binding.value {
                        if binding.is_meta {
                            let val_span = ast.expr(val_id).span;
                            if let Some(val) = self.typed.staging.static_values.get(&val_span) {
                                self.program.meta_consts.insert(id, val.clone());
                                match val {
                                    Value::Str(s) => {
                                        self.program.consts.insert(
                                            id,
                                            TirConst::Resource {
                                                kind: TirResourceKind::Str,
                                                bytes: std::sync::Arc::from(s.as_bytes()),
                                            },
                                        );
                                        continue;
                                    }
                                    Value::Bytes(b) => {
                                        self.program.consts.insert(
                                            id,
                                            TirConst::Resource {
                                                kind: TirResourceKind::Bytes,
                                                bytes: std::sync::Arc::from(b.as_slice()),
                                            },
                                        );
                                        continue;
                                    }
                                    _ => {}
                                }
                            }
                        }
                        let expr = self.lower_expr(file, val_id);
                        self.program.consts.insert(id, TirConst::Expr(expr));
                    }
                }
                (DefinitionKind::Type, StmtKind::Type(decl)) => {
                    if let TypeDefinition::Data(repr) = decl.definition {
                        let repr = HirProgram::peel_refined_ty(ast, repr);
                        if let Type::Record { fields, .. } = &ast.ty(repr).value {
                            let defaults = fields
                                .iter()
                                .map(|field| TirRecordDefault {
                                    name: field.name.value.clone(),
                                    def: self.resolve(field.name.span),
                                    default: field.default.map(|d| self.lower_expr(file, d)),
                                })
                                .collect();
                            self.program.record_defaults.insert(id, defaults);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    fn lower_params(&mut self, file: FileId, params: &[Parameter]) -> Vec<TirParam> {
        params
            .iter()
            .map(|p| TirParam {
                name: p.name.as_ref().map(|n| n.value.clone()),
                def: p.name.as_ref().and_then(|n| self.resolve(n.span)),
                pattern: p.pattern.map(|pat| self.lower_pat(file, pat)),
                default: p.default.map(|d| self.lower_expr(file, d)),
                is_meta: p.is_meta,
                span: p.name.as_ref().map_or_else(
                    || {
                        p.pattern.map_or(Span::new(file, 0, 0), |pat| {
                            self.ast(file).pattern(pat).span
                        })
                    },
                    |n| n.span,
                ),
            })
            .collect()
    }

    fn lower_member(&mut self, file: FileId, member: &Member) -> TirMember {
        match member {
            Member::Name(name) => TirMember::Name(name.value.clone()),
            Member::Index(index) => TirMember::Index(index.value.clone()),
            Member::Computed(expr) => TirMember::Computed(self.lower_expr(file, *expr)),
        }
    }

    fn lower_handler(&mut self, file: FileId, handler: &Handler) -> TirHandler {
        let op_def = self.resolve(handler.operation.span);
        let tail_resume_k = if handler.is_ctl
            && !op_def.is_some_and(|op| self.typed.hir.is_abort_only_ctl_operation(op))
        {
            self.typed.hir.tail_resumptive_ctl_k(file, handler.value)
        } else {
            None
        };
        TirHandler {
            is_ctl: handler.is_ctl,
            op_span: handler.operation.span,
            op_def,
            value: self.lower_expr(file, handler.value),
            tail_resume_k,
        }
    }

    fn lower_cond(&mut self, file: FileId, cond: &Condition) -> Vec<TirCondItem> {
        cond.items
            .iter()
            .map(|item| match item {
                ConditionItem::Expr(expr) => TirCondItem::Expr(self.lower_expr(file, *expr)),
                ConditionItem::Let {
                    mode,
                    pattern,
                    value,
                    ..
                } => TirCondItem::Let {
                    mode: *mode,
                    pattern: self.lower_pat(file, *pattern),
                    value: self.lower_expr(file, *value),
                },
            })
            .collect()
    }

    fn lower_stmt_list(
        &mut self,
        file: FileId,
        stmts: &[StmtId],
        block_span: Option<Span>,
    ) -> Vec<TirStmtId> {
        let prev_block = self.current_block_span;
        self.current_block_span = block_span;
        let mut out = Vec::with_capacity(stmts.len());
        for &stmt_id in stmts {
            out.push(self.lower_stmt(file, stmt_id));
        }
        self.current_block_span = prev_block;
        out
    }

    fn lower_stmt(&mut self, file: FileId, id: StmtId) -> TirStmtId {
        if let Some(&cached) = self.lowered_stmts.get(&(file, id)) {
            return cached;
        }
        let node = self.ast(file).stmt(id);
        let span = node.span;
        let kind = match &node.value.kind {
            StmtKind::Expr(expr) => TirStmt::Expr(self.lower_expr(file, *expr)),
            StmtKind::Binding(binding) if binding.value.is_some() => {
                if binding.is_meta {
                    TirStmt::Noop
                } else {
                    let value = binding
                        .value
                        .map(|v| self.lower_expr(file, v))
                        .unwrap_or_else(|| lang_source::ice!("checked binding value"));
                    TirStmt::Binding {
                        pattern: self.lower_pat(file, binding.pattern),
                        value,
                        fallback: binding.fallback.map(|f| self.lower_expr(file, f)),
                        is_meta: false,
                    }
                }
            }
            StmtKind::Defer { guard, body } => {
                let disarm_target = guard
                    .as_ref()
                    .and_then(|g| self.typed.hir.resolve(g.span).and_then(|r| r.definition()));
                TirStmt::Defer {
                    expr: self.lower_expr(file, *body),
                    disarm_target,
                }
            }
            StmtKind::With(handlers) => TirStmt::With(
                handlers
                    .iter()
                    .map(|h| self.lower_handler(file, h))
                    .collect(),
            ),
            StmtKind::WithCall { call, binding } => {
                let (target_call, try_span) = match &self.ast(file).expr(*call).value {
                    Expr::Unary { op, value } if op.value == "^" => {
                        (*value, Some(self.ast(file).expr(*call).span))
                    }
                    _ => (*call, None),
                };
                let target_node = self.ast(file).expr(target_call);
                if let Expr::Call { callee, args } = &target_node.value
                    && let Expr::Path(p) = &self.ast(file).expr(*callee).value
                    && let Some(callee_def) = self.resolve(p.span)
                    && self.typed.hir.is_with_fn(callee_def)
                {
                    let tir_args = args
                        .iter()
                        .map(|a| TirArg {
                            name: a.name.as_ref().map(|n| n.value.clone()),
                            mode: a.mode,
                            value: self.lower_expr(file, a.value),
                        })
                        .collect();
                    let tir_binding = binding.map(|pat| self.lower_pat(file, pat));
                    TirStmt::WithCall {
                        callee: callee_def,
                        callee_span: self.ast(file).expr(*callee).span,
                        call_span: target_node.span,
                        args: tir_args,
                        try_span,
                        binding: tir_binding,
                    }
                } else {
                    TirStmt::Expr(self.lower_expr(file, *call))
                }
            }
            _ => TirStmt::Noop,
        };
        let tid = self.push_stmt(TirStmtNode { kind, span });
        self.lowered_stmts.insert((file, id), tid);
        tid
    }

    fn lower_expr(&mut self, file: FileId, id: ExprId) -> TirExprId {
        if let Some(&cached) = self.lowered_exprs.get(&(file, id)) {
            return cached;
        }
        let ast = self.ast(file);
        let node = ast.expr(id);
        let span = node.span;
        let ty = self.typed.types.get(&span).cloned();
        let narrowing_depth = u8::try_from(
            self.typed
                .proofs
                .narrowings
                .get(&span)
                .copied()
                .unwrap_or(0),
        )
        .unwrap_or(u8::MAX);

        if let Some((base_id, step_ids)) = ast.navigation_chain(id) {
            let base = self.lower_expr(file, base_id);
            let mut steps = Vec::with_capacity(step_ids.len());
            for step_id in step_ids {
                let snode = ast.expr(step_id);
                let sty = self.typed.navigation_values.get(&snode.span).cloned();
                match &snode.value {
                    Expr::Member { member, safe, .. } => {
                        steps.push(TirNavStep::Member {
                            safe: *safe,
                            member: self.lower_member(file, member),
                            span: snode.span,
                            ty: sty,
                        });
                    }
                    Expr::Raw { safe, .. } => {
                        steps.push(TirNavStep::Raw {
                            safe: *safe,
                            span: snode.span,
                            ty: sty,
                        });
                    }
                    Expr::Index { index, safe, .. } => {
                        if let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = ast.expr(*index).value
                        {
                            steps.push(TirNavStep::Slice {
                                safe: *safe,
                                start: start.map(|s| self.lower_expr(file, s)),
                                end: end.map(|e| self.lower_expr(file, e)),
                                inclusive,
                                span: snode.span,
                            });
                        } else {
                            steps.push(TirNavStep::Index {
                                safe: *safe,
                                index: self.lower_expr(file, *index),
                                span: snode.span,
                                ty: sty,
                            });
                        }
                    }
                    _ => lang_source::ice!("unexpected navigation step in TIR lowering"),
                }
            }
            let tid = self.push_expr(TirExprNode {
                kind: TirExpr::Navigate { base, steps },
                ty,
                span,
                narrowing_depth,
            });
            self.lowered_exprs.insert((file, id), tid);
            return tid;
        }

        let kind = match &node.value {
            Expr::Unit => TirExpr::Unit,
            Expr::Literal(lit) => {
                let is_f32 = lit.kind == lang_syntax::syntax::LiteralKind::F64
                    && self
                        .typed
                        .types
                        .get(&span)
                        .is_some_and(|t| t.erased_base() == Ty::F32);
                let parsed = if is_f32 {
                    crate::value::literal_f32(lit)
                } else {
                    crate::literal(lit)
                };
                match parsed {
                    Ok(val) => TirExpr::Lit(val),
                    Err(_) => TirExpr::Unsupported,
                }
            }
            Expr::Path(path) => TirExpr::Path {
                def: self.resolve(path.span),
                path_span: path.span,
            },
            Expr::Block {
                statements,
                helpers,
            } => TirExpr::Block {
                stmts: self.lower_stmt_list(file, statements, Some(span)),
                helper_spans: helpers.iter().map(|&h| ast.stmt(h).span).collect(),
            },
            Expr::Closure { params, body, .. } => TirExpr::Closure {
                params: self.lower_params(file, params),
                body: self.lower_expr(file, *body),
            },
            Expr::Accessor(path) => {
                let flattens = self.typed.accessor_flattens.get(&span);
                TirExpr::Accessor(
                    path.iter()
                        .enumerate()
                        .map(|(idx, (safe, step))| {
                            let lowered = match step {
                                lang_syntax::syntax::AccessorStep::Member(member) => {
                                    super::TirAccessorStep::Member(self.lower_member(file, member))
                                }
                                lang_syntax::syntax::AccessorStep::Raw => {
                                    super::TirAccessorStep::Raw {
                                        flattens_option: flattens
                                            .and_then(|v| v.get(idx))
                                            .copied()
                                            .unwrap_or(false),
                                    }
                                }
                            };
                            (*safe, lowered)
                        })
                        .collect(),
                )
            }
            Expr::Derive {
                base, draft, body, ..
            } => TirExpr::Derive {
                base: self.lower_expr(file, *base),
                draft_def: (draft.value != "_")
                    .then(|| self.typed.hir.def_by_name_span(draft.span))
                    .flatten(),
                body: self.lower_expr(file, *body),
            },
            Expr::Unary { op, value } => {
                let inner = self.lower_expr(file, *value);
                match op.value.as_str() {
                    "new" | "ref" | "^mut" => {
                        if narrowing_depth == 0 {
                            self.lowered_exprs.insert((file, id), inner);
                            return inner;
                        }
                        // Preserve narrowing depth on outer wrapper via single-statement block or keep node
                        TirExpr::Block {
                            stmts: vec![self.push_stmt(TirStmtNode {
                                kind: TirStmt::Expr(inner),
                                span,
                            })],
                            helper_spans: Vec::new(),
                        }
                    }
                    "^" => TirExpr::Unary {
                        op: TirUnaryOp::Propagate,
                        value: inner,
                    },
                    "!" => TirExpr::Unary {
                        op: TirUnaryOp::Not,
                        value: inner,
                    },
                    "-" => TirExpr::Unary {
                        op: TirUnaryOp::Neg,
                        value: inner,
                    },
                    "~" => TirExpr::Unary {
                        op: TirUnaryOp::BitNot,
                        value: inner,
                    },
                    _ => TirExpr::Unsupported,
                }
            }
            Expr::Binary { op, left, right } => {
                let lhs = self.lower_expr(file, *left);
                let rhs = self.lower_expr(file, *right);
                let proved_small_shift = self.typed.proofs.proved_small_shifts.contains(&span);
                match op.value.as_str() {
                    "=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Assign,
                        value: rhs,
                        proved_small_shift,
                    },
                    "+=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Add),
                        value: rhs,
                        proved_small_shift,
                    },
                    "-=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Sub),
                        value: rhs,
                        proved_small_shift,
                    },
                    "*=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Mul),
                        value: rhs,
                        proved_small_shift,
                    },
                    "/=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Div),
                        value: rhs,
                        proved_small_shift,
                    },
                    "%=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Rem),
                        value: rhs,
                        proved_small_shift,
                    },
                    "&=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::BitAnd),
                        value: rhs,
                        proved_small_shift,
                    },
                    "|=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::BitOr),
                        value: rhs,
                        proved_small_shift,
                    },
                    "^=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::BitXor),
                        value: rhs,
                        proved_small_shift,
                    },
                    "<<=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Shl),
                        value: rhs,
                        proved_small_shift,
                    },
                    ">>=" => TirExpr::Assign {
                        target: lhs,
                        op: TirAssignOp::Compound(TirBinaryOp::Shr),
                        value: rhs,
                        proved_small_shift,
                    },
                    token => {
                        if let Some(bop) = parse_binary_op(token) {
                            TirExpr::Binary {
                                op: bop,
                                left: lhs,
                                right: rhs,
                                proved_small_shift,
                            }
                        } else {
                            TirExpr::Unsupported
                        }
                    }
                }
            }
            Expr::In { value, target, .. } => {
                let lhs = self.lower_expr(file, *value);
                match target {
                    InTarget::Range {
                        start,
                        end,
                        inclusive,
                        ..
                    } => TirExpr::InRange {
                        value: lhs,
                        start: start.map(|s| self.lower_expr(file, s)),
                        end: end.map(|e| self.lower_expr(file, e)),
                        inclusive: *inclusive,
                    },
                    InTarget::Expr(target_expr) => TirExpr::InExpr {
                        value: lhs,
                        target: self.lower_expr(file, *target_expr),
                    },
                }
            }
            Expr::Call { callee, args } => TirExpr::Call {
                callee: self.lower_expr(file, *callee),
                args: args
                    .iter()
                    .map(|a| TirArg {
                        name: a.name.as_ref().map(|n| n.value.clone()),
                        mode: a.mode,
                        value: self.lower_expr(file, a.value),
                    })
                    .collect(),
            },
            Expr::Wrap { path, args } => {
                if let [single] = args.as_slice()
                    && let Expr::Record {
                        name: None,
                        fields,
                        spread,
                    } = &ast.expr(single.value).value
                {
                    let arg_span = ast.expr(single.value).span;
                    let arg_ty = self.typed.types.get(&arg_span).cloned();
                    let rec_ty = match arg_ty {
                        Some(ref a)
                            if crate::subst::any_ty(a, &mut |t| matches!(t, Ty::Unknown)) =>
                        {
                            ty.or(arg_ty)
                        }
                        other => other.or(ty),
                    };
                    let lowered_fields = self.lower_record_fields(file, fields);
                    let lowered_spread = spread.map(|s| self.lower_expr(file, s));
                    let rec_id = self.push_expr(TirExprNode {
                        kind: TirExpr::Record {
                            defaults_def: self.resolve(path.span),
                            fields: lowered_fields,
                            spread: lowered_spread,
                        },
                        ty: rec_ty,
                        span: arg_span,
                        narrowing_depth,
                    });
                    self.lowered_exprs.insert((file, id), rec_id);
                    return rec_id;
                }
                TirExpr::Wrap {
                    args: args
                        .iter()
                        .map(|a| self.lower_expr(file, a.value))
                        .collect(),
                }
            }
            Expr::Pipeline {
                value,
                target,
                propagate,
                ..
            } => {
                let first_arg = TirArg {
                    name: None,
                    mode: lang_syntax::syntax::Mode::Plain,
                    value: self.lower_expr(file, *value),
                };
                let (callee, mut call_args) =
                    if let Expr::Call { callee, args } = &ast.expr(*target).value {
                        let c = self.lower_expr(file, *callee);
                        let mut all = Vec::with_capacity(args.len() + 1);
                        all.push(first_arg);
                        for a in args {
                            all.push(TirArg {
                                name: a.name.as_ref().map(|n| n.value.clone()),
                                mode: a.mode,
                                value: self.lower_expr(file, a.value),
                            });
                        }
                        (c, all)
                    } else {
                        (self.lower_expr(file, *target), vec![first_arg])
                    };
                if propagate.is_some() {
                    let call_node = self.push_expr(TirExprNode {
                        kind: TirExpr::Call {
                            callee,
                            args: std::mem::take(&mut call_args),
                        },
                        ty: ty.clone(),
                        span,
                        narrowing_depth: 0,
                    });
                    TirExpr::Unary {
                        op: TirUnaryOp::Propagate,
                        value: call_node,
                    }
                } else {
                    TirExpr::Call {
                        callee,
                        args: call_args,
                    }
                }
            }
            Expr::Cast { value, .. } | Expr::Raw { base: value, .. } => {
                TirExpr::Transparent(self.lower_expr(file, *value))
            }
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => TirExpr::If {
                is_meta: *is_meta,
                cond: self.lower_cond(file, condition),
                cond_span: condition.span,
                yes: self.lower_expr(file, *yes),
                no: no.map(|n| self.lower_expr(file, n)),
            },
            Expr::Per {
                is_meta: true,
                body,
                ..
            } => TirExpr::MetaRecur {
                body: self.lower_expr(file, *body),
            },
            Expr::Per {
                is_meta: false,
                source,
                pattern,
                state,
                body,
                exit,
                ..
            } => TirExpr::Per {
                source: self.lower_in_source(file, *source),
                pattern: self.lower_pat(file, *pattern),
                state: state.as_deref().map(|st| {
                    Box::new(TirRecurInit {
                        iter_source: None,
                        pattern: self.lower_pat(file, st.pattern),
                        value: self.lower_expr(file, st.value),
                    })
                }),
                body: self.lower_expr(file, *body),
                exit: exit.map(|e| self.lower_expr(file, e)),
            },
            Expr::Loop {
                inits, body, exit, ..
            } => TirExpr::RecurLoop {
                inits: inits
                    .iter()
                    .map(|init: &LoopInit| TirRecurInit {
                        iter_source: None,
                        pattern: self.lower_pat(file, init.pattern),
                        value: self.lower_expr(file, init.value),
                    })
                    .collect(),
                body: self.lower_expr(file, *body),
                exit: exit.map(|e| self.lower_expr(file, e)),
            },
            Expr::RecurJump { args } => TirExpr::RecurJump {
                args: args
                    .iter()
                    .map(|a: &RecurArg| TirRecurArg {
                        name: a.name.as_ref().map(|n| n.value.clone()),
                        value: self.lower_expr(file, a.value),
                    })
                    .collect(),
            },
            Expr::Match {
                is_meta,
                mode,
                value,
                arms,
                ..
            } => TirExpr::Match {
                is_meta: *is_meta,
                mode: *mode,
                value: self.lower_expr(file, *value),
                arms: self.lower_match_arms(file, arms),
            },
            Expr::GuardMatch { is_meta, arms } => TirExpr::GuardMatch {
                is_meta: *is_meta,
                arms: arms
                    .iter()
                    .map(|arm| match arm {
                        GuardArm::Wildcard(body) => {
                            TirGuardArm::Wildcard(self.lower_expr(file, *body))
                        }
                        GuardArm::Cond { condition, body } => TirGuardArm::Cond {
                            cond: self.lower_cond(file, condition),
                            cond_span: condition.span,
                            body: self.lower_expr(file, *body),
                        },
                    })
                    .collect(),
            },
            Expr::Transfer { kind, value } => match kind {
                Transfer::Return => TirExpr::Return(value.map(|v| self.lower_expr(file, v))),
                Transfer::Leave => TirExpr::Leave(value.map(|v| self.lower_expr(file, v))),
                Transfer::Onward => TirExpr::Onward(value.map(|v| self.lower_expr(file, v))),
            },
            Expr::TailJump { target, args } => TirExpr::TailJump {
                target: self.resolve(target.span),
                target_span: target.span,
                args: args
                    .iter()
                    .map(|a| TirArg {
                        name: a.name.as_ref().map(|n| n.value.clone()),
                        mode: a.mode,
                        value: self.lower_expr(file, a.value),
                    })
                    .collect(),
            },
            Expr::Record {
                name,
                fields,
                spread,
            } => TirExpr::Record {
                defaults_def: name.as_ref().and_then(|p| self.resolve(p.span)),
                fields: self.lower_record_fields(file, fields),
                spread: spread.map(|s| self.lower_expr(file, s)),
            },
            Expr::MappedRecord { name, value, .. } => TirExpr::MappedRecord {
                defaults_def: name.as_ref().and_then(|p| self.resolve(p.span)),
                value: self.lower_expr(file, *value),
            },
            Expr::MappedTuple { value, .. } => TirExpr::MappedTuple {
                value: self.lower_expr(file, *value),
            },
            Expr::DynamicMember { args, .. } => TirExpr::DynamicMember {
                args: args.as_ref().map(|list| {
                    list.iter()
                        .map(|a| self.lower_expr(file, a.value))
                        .collect()
                }),
            },
            Expr::Array(items) => {
                TirExpr::Array(items.iter().map(|&e| self.lower_expr(file, e)).collect())
            }
            Expr::ArrayComp {
                pattern,
                source,
                body,
                ..
            } => {
                let body_span = ast.expr(*body).span;
                let elem_is_f64 = self
                    .typed
                    .types
                    .get(&body_span)
                    .is_some_and(|t| matches!(t.erased_base(), Ty::F64));
                TirExpr::ArrayComp {
                    source: self.lower_in_source(file, *source),
                    pattern: self.lower_pat(file, *pattern),
                    body: self.lower_expr(file, *body),
                    elem_is_f64,
                }
            }
            Expr::MapComp {
                pattern,
                source,
                key,
                value,
                ..
            } => TirExpr::MapComp {
                source: self.lower_in_source(file, *source),
                pattern: self.lower_pat(file, *pattern),
                key: self.lower_expr(file, *key),
                value: self.lower_expr(file, *value),
            },
            Expr::Tuple(items) => {
                TirExpr::Tuple(items.iter().map(|&e| self.lower_expr(file, e)).collect())
            }
            Expr::Map(entries) => TirExpr::Map(
                entries
                    .iter()
                    .map(|&(k, v)| (self.lower_expr(file, k), self.lower_expr(file, v)))
                    .collect(),
            ),
            Expr::Range {
                start,
                end,
                inclusive,
            } => TirExpr::Range {
                start: start.map(|s| self.lower_expr(file, s)),
                end: end.map(|e| self.lower_expr(file, e)),
                inclusive: *inclusive,
            },
            Expr::Member { base, member, .. } => TirExpr::Member {
                base: self.lower_expr(file, *base),
                member: self.lower_member(file, member),
            },
            Expr::Index { base, index, .. } => {
                let lowered_base = self.lower_expr(file, *base);
                if let Expr::Range {
                    start,
                    end,
                    inclusive,
                } = ast.expr(*index).value
                {
                    TirExpr::Slice {
                        base: lowered_base,
                        start: start.map(|s| self.lower_expr(file, s)),
                        end: end.map(|e| self.lower_expr(file, e)),
                        inclusive,
                    }
                } else {
                    TirExpr::Index {
                        base: lowered_base,
                        index: self.lower_expr(file, *index),
                    }
                }
            }
            Expr::Interpolated(parts) => {
                let mut lowered = Vec::with_capacity(parts.len());
                for part in parts {
                    match part {
                        StringPart::Text(text) => {
                            let decoded = crate::literal(&Literal {
                                kind: LiteralKind::String,
                                text: text.clone(),
                            })
                            .ok()
                            .and_then(|v| match v {
                                Value::Str(s) => Some(s),
                                _ => None,
                            })
                            .unwrap_or_else(|| text.clone());
                            lowered.push(TirStringPart::Text(decoded));
                        }
                        StringPart::Interpolation(expr) => {
                            lowered
                                .push(TirStringPart::Interpolation(self.lower_expr(file, *expr)));
                        }
                    }
                }
                TirExpr::Interpolated(lowered)
            }
            Expr::Quote(target) => {
                let quoted_ty = match target {
                    lang_syntax::syntax::QuoteTarget::Type(ty_id) => {
                        self.typed.types.get(&ast.ty(*ty_id).span).cloned()
                    }
                    _ => None,
                };
                TirExpr::Quote(quoted_ty)
            }
            _ => TirExpr::Unsupported,
        };

        let tid = self.push_expr(TirExprNode {
            kind,
            ty,
            span,
            narrowing_depth,
        });
        self.lowered_exprs.insert((file, id), tid);
        tid
    }

    fn lower_match_arms(&mut self, file: FileId, arms: &[MatchArm]) -> Vec<TirMatchArm> {
        arms.iter()
            .map(|arm| match arm {
                MatchArm::Case {
                    pattern,
                    guard,
                    body,
                } => TirMatchArm::Case {
                    pattern: self.lower_pat(file, *pattern),
                    guard: guard.as_ref().map(|g| self.lower_cond(file, g)),
                    guard_span: guard.as_ref().map(|g| g.span),
                    body: self.lower_expr(file, *body),
                },
                MatchArm::MetaPer { arms, span, .. } => TirMatchArm::MetaRecur {
                    span: *span,
                    arms: self.lower_match_arms(file, arms),
                },
                MatchArm::MetaIf {
                    condition,
                    yes,
                    no,
                    span,
                    ..
                } => TirMatchArm::MetaIf {
                    span: *span,
                    cond_span: condition.span,
                    yes: self.lower_match_arms(file, yes),
                    no: self.lower_match_arms(file, no),
                },
            })
            .collect()
    }

    fn lower_record_fields(
        &mut self,
        file: FileId,
        fields: &[lang_syntax::syntax::ValueField],
    ) -> Vec<TirRecordField> {
        fields
            .iter()
            .map(|field| {
                let value = if let Some(val_id) = field.value {
                    self.lower_expr(file, val_id)
                } else {
                    let span = field.name.span;
                    self.push_expr(TirExprNode {
                        kind: TirExpr::Path {
                            def: self.resolve(span),
                            path_span: span,
                        },
                        ty: self.typed.types.get(&span).cloned(),
                        span,
                        narrowing_depth: 0,
                    })
                };
                TirRecordField {
                    name: field.name.value.clone(),
                    value,
                }
            })
            .collect()
    }

    fn lower_pat(&mut self, file: FileId, id: PatternId) -> TirPatId {
        if let Some(&cached) = self.lowered_pats.get(&(file, id)) {
            return cached;
        }
        let ast = self.ast(file);
        let node = ast.pattern(id);
        let span = node.span;
        let ty = self.typed.types.get(&span).cloned();

        let kind = match &node.value {
            Pattern::Typed { pattern, .. } => {
                let inner = self.lower_pat(file, *pattern);
                self.lowered_pats.insert((file, id), inner);
                return inner;
            }
            Pattern::Wildcard => TirPat::Wildcard,
            Pattern::Unit => TirPat::Unit,
            Pattern::Binding(_, name) => TirPat::Binding {
                def: self.resolve(name.span),
                name: name.value.clone(),
            },
            Pattern::Literal(lit) => {
                let is_f32 = lit.kind == lang_syntax::syntax::LiteralKind::F64
                    && self
                        .typed
                        .types
                        .get(&span)
                        .is_some_and(|t| t.erased_base() == Ty::F32);
                let parsed = if is_f32 {
                    crate::value::literal_f32(lit)
                } else {
                    crate::literal(lit)
                };
                match parsed {
                    Ok(v) => TirPat::Lit(v),
                    Err(_) => TirPat::Wildcard,
                }
            }
            Pattern::DynamicConstructor { payload, .. } => TirPat::DynamicConstructor {
                payload: payload.map(|p| self.lower_pat(file, p)),
            },
            Pattern::Wrap(_, items) => {
                let (before, rest, after) = ast.slice_parts(items);
                TirPat::Wrap {
                    before: before.iter().map(|&p| self.lower_pat(file, p)).collect(),
                    rest: rest.map(|r| self.lower_pat(file, r)),
                    after: after.iter().map(|&p| self.lower_pat(file, p)).collect(),
                }
            }
            Pattern::Constructor(path, payload) => {
                let is_subset = payload.is_none() && self.typed.subset_tags.contains_key(&span);
                let resolved = self.resolve(path.span);
                let is_unit_ctor = resolved.is_some_and(|def| self.typed.hir.unit_constructor(def));
                let tag = resolved
                    .map(|def| self.typed.hir.definition(def).name.value.clone())
                    .or_else(|| path.segments.last().map(|part| part.name.value.clone()))
                    .unwrap_or_default();
                let is_unit_variant = payload.as_ref().is_none_or(Vec::is_empty)
                    && (resolved.is_some_and(|def| self.typed.is_unit_variant(def))
                        || (resolved.is_none()
                            && ty.as_ref().map(Ty::base_ty).is_some_and(|base| match base {
                                Ty::Adt(adt) if adt.kind == crate::AdtKind::Sum => self
                                    .typed
                                    .sum_variants_ref(adt)
                                    .and_then(|vars| vars.get(&tag).map(Vec::is_empty))
                                    .unwrap_or(false),
                                _ => false,
                            })));
                let packed_tuple = self.typed.packed_tuple_patterns.contains(&span);
                let lowered_payload = payload
                    .as_ref()
                    .map(|items| items.iter().map(|&p| self.lower_pat(file, p)).collect())
                    .unwrap_or_default();
                TirPat::Constructor {
                    tag,
                    is_unit_ctor,
                    is_unit_variant,
                    is_subset,
                    packed_tuple,
                    payload: lowered_payload,
                }
            }
            Pattern::Tuple(items) => {
                TirPat::Tuple(items.iter().map(|&p| self.lower_pat(file, p)).collect())
            }
            Pattern::Slice { text, elements } => {
                let (before, rest, after) = ast.slice_parts(elements);
                let text_before = if *text {
                    text_slice_fragment(ast, before)
                } else {
                    None
                };
                let text_after = if *text {
                    text_slice_fragment(ast, after)
                } else {
                    None
                };
                TirPat::Slice {
                    text: *text,
                    before: before.iter().map(|&p| self.lower_pat(file, p)).collect(),
                    rest: rest.map(|r| self.lower_pat(file, r)),
                    after: after.iter().map(|&p| self.lower_pat(file, p)).collect(),
                    text_before,
                    text_after,
                }
            }
            Pattern::Record { fields, rest } => TirPat::Record {
                fields: fields
                    .iter()
                    .map(|f| {
                        (
                            f.name.value.clone(),
                            self.resolve(f.name.span),
                            f.pattern.map(|p| self.lower_pat(file, p)),
                        )
                    })
                    .collect(),
                rest_binding: rest.binding().map(|n| (self.resolve(n.span), n.span)),
            },
            Pattern::Or(items) => {
                TirPat::Or(items.iter().map(|&p| self.lower_pat(file, p)).collect())
            }
            Pattern::Subset { binding, .. } => TirPat::Subset {
                binding: self.lower_pat(file, *binding),
            },
            Pattern::Range {
                start,
                end,
                inclusive,
            } => TirPat::Range {
                start: start.map(|e| self.lower_expr(file, e)),
                end: end.map(|e| self.lower_expr(file, e)),
                inclusive: *inclusive,
            },
            Pattern::RangeBind { lo, hi, inclusive } => TirPat::RangeBind {
                lo: self.resolve(lo.span),
                lo_name: lo.value.clone(),
                hi: self.resolve(hi.span),
                hi_name: hi.value.clone(),
                inclusive: *inclusive,
            },
            Pattern::Rest(name) => TirPat::Rest(name.as_ref().and_then(|n| self.resolve(n.span))),
            Pattern::Type(_) | Pattern::TypeBinding(_) => TirPat::Wildcard,
        };

        let tid = self.push_pat(TirPatNode { kind, ty, span });
        self.lowered_pats.insert((file, id), tid);
        tid
    }

    fn lower_in_source(&mut self, file: FileId, source: ExprId) -> TirInSource {
        let ast = self.ast(file);
        let source_span = ast.expr(source).span;
        if let Expr::Range {
            start: Some(start),
            end: Some(end),
            inclusive,
        } = ast.expr(source).value
        {
            return TirInSource::Range {
                start: self.lower_expr(file, start),
                end: self.lower_expr(file, end),
                inclusive,
            };
        }
        let lowered = self.lower_expr(file, source);
        let base = self.typed.types.get(&source_span).map(Ty::erased_base);
        if self
            .typed
            .types
            .get(&source_span)
            .is_some_and(|t| t.as_set(&self.typed.hir).is_some())
        {
            return TirInSource::Set(lowered);
        }
        match base {
            Some(Ty::Array(member)) => {
                if matches!(member.ty.erased_base(), Ty::F64) {
                    TirInSource::FloatArray(lowered)
                } else {
                    TirInSource::Array(lowered)
                }
            }
            Some(Ty::Bytes) => TirInSource::Bytes(lowered),
            Some(Ty::Map(..)) => TirInSource::Map(lowered),
            _ => TirInSource::Array(lowered),
        }
    }
}

fn parse_binary_op(token: &str) -> Option<TirBinaryOp> {
    Some(match token {
        "+" => TirBinaryOp::Add,
        "-" => TirBinaryOp::Sub,
        "*" => TirBinaryOp::Mul,
        "/" => TirBinaryOp::Div,
        "%" => TirBinaryOp::Rem,
        "&" => TirBinaryOp::BitAnd,
        "|" => TirBinaryOp::BitOr,
        "^" => TirBinaryOp::BitXor,
        "<<" => TirBinaryOp::Shl,
        ">>" => TirBinaryOp::Shr,
        "==" => TirBinaryOp::Eq,
        "!=" => TirBinaryOp::Ne,
        "<" => TirBinaryOp::Lt,
        "<=" => TirBinaryOp::Le,
        ">" => TirBinaryOp::Gt,
        ">=" => TirBinaryOp::Ge,
        "&&" => TirBinaryOp::And,
        "||" => TirBinaryOp::Or,
        "??" => TirBinaryOp::Coalesce,
        _ => return None,
    })
}
