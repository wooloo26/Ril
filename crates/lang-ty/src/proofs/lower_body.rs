use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{self, Expr, ExprId, Pattern, StmtKind, Type};
use num_traits::ToPrimitive;

use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env, Phase},
    solver::{KeyConst, PathStep, ProofAtom, ProofPlace, ProofPred},
};

use super::{LinExpr, LowerError, TfLocal, combine_if_pred};

pub(super) struct TfLowerCtx<'a> {
    pub(super) file: FileId,
    pub(super) locals: &'a mut HashMap<DefinitionId, TfLocal>,
    pub(super) type_bindings: &'a HashMap<DefinitionId, Ty>,
    pub(super) stack: &'a mut HashSet<DefinitionId>,
}

impl Checker<'_> {
    pub(super) fn lower_tf_body_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        let span = node.span;
        match &node.value {
            Expr::Block { statements, .. } => {
                let mut local_env = locals.clone();
                let mut tail_pred = None;
                for (idx, &stmt_id) in statements.iter().enumerate() {
                    let is_last = idx + 1 == statements.len();
                    let stmt = self.ast(file).stmt(stmt_id);
                    match &stmt.value.kind {
                        StmtKind::Binding(binding)
                            if !binding.storage.variable
                                && binding.fallback.is_none()
                                && let Some(rhs) = binding.value =>
                        {
                            let pat = self.ast(file).pattern(binding.pattern).value.clone();
                            let mut tf_ctx = TfLowerCtx {
                                file,
                                locals: &mut local_env,
                                type_bindings,
                                stack,
                            };
                            self.bind_tf_pattern(&mut tf_ctx, &pat, rhs, stmt.span)?;
                        }
                        StmtKind::Expr(e) if is_last => {
                            tail_pred = Some(self.lower_tf_body_with_types(
                                file,
                                *e,
                                &local_env,
                                type_bindings,
                                stack,
                            )?);
                        }
                        _ => {
                            return Err(LowerError {
                                span: stmt.span,
                                reason: "statement is outside the decidable symbolic proof fragment; use a 'meta' parameter for arbitrary compile-time checks",
                            });
                        }
                    }
                }
                tail_pred.ok_or(LowerError {
                    span,
                    reason: "proof type function block must end with a boolean expression",
                })
            }
            Expr::Transfer {
                kind: syntax::Transfer::Return,
                value: Some(value),
            } => self.lower_tf_body_with_types(file, *value, locals, type_bindings, stack),
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } if let Some(cond) = condition.as_single_expr() => {
                let c = self.lower_tf_bool_with_types(file, cond, locals, type_bindings, stack)?;
                let y = self.lower_tf_body_with_types(file, *yes, locals, type_bindings, stack)?;
                let n = self.lower_tf_body_with_types(file, *no, locals, type_bindings, stack)?;
                Ok(combine_if_pred(c, y, n))
            }
            Expr::Match { value, arms, .. } => {
                let scrut = *value;
                let arms = arms.clone();
                // Static type dispatch `match <Target> { <Pat> -> ...; _ -> ... }`.
                if let Expr::Quote(syntax::QuoteTarget::Type(quoted_ty)) =
                    self.ast(file).expr(scrut).value
                {
                    let actual_ty = self.resolve_tf_quoted_ty(file, quoted_ty, type_bindings);
                    for arm in &arms {
                        let Some((arm_pat, arm_guard, arm_body)) = arm.as_case() else {
                            return Err(LowerError {
                                span,
                                reason: "meta match arm is outside the decidable proof fragment",
                            });
                        };
                        if arm_guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let mut arm_types = type_bindings.clone();
                        let matched = match &self.ast(file).pattern(arm_pat).value.clone() {
                            Pattern::Wildcard => true,
                            Pattern::Binding(_, name) => {
                                if let Some(bid) = self.resolve(name.span) {
                                    arm_types.insert(bid, actual_ty.clone());
                                }
                                true
                            }
                            Pattern::Type(pat_ty) => self.match_tf_type_pattern(
                                file,
                                *pat_ty,
                                &actual_ty,
                                &mut arm_types,
                            ),
                            _ => false,
                        };
                        if matched {
                            return self.lower_tf_body_with_types(
                                file, arm_body, locals, &arm_types, stack,
                            );
                        }
                    }
                    return Err(LowerError {
                        span,
                        reason: "type match in proof type function had no matching arm",
                    });
                }
                if let Ok(scrut_pred) =
                    self.lower_tf_bool_with_types(file, scrut, locals, type_bindings, stack)
                {
                    // Compositional `match Positive<n> { true -> ..., false -> ... }`.
                    let mut true_branch = None;
                    let mut false_branch = None;
                    for arm in &arms {
                        let Some((arm_pat, arm_guard, arm_body)) = arm.as_case() else {
                            return Err(LowerError {
                                span,
                                reason: "meta match arm is outside the decidable proof fragment",
                            });
                        };
                        if arm_guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let body_p = self.lower_tf_body_with_types(
                            file,
                            arm_body,
                            locals,
                            type_bindings,
                            stack,
                        )?;
                        match &self.ast(file).pattern(arm_pat).value {
                            Pattern::Literal(lit) => match crate::literal(lit) {
                                Ok(Value::Bool(true)) => {
                                    true_branch.get_or_insert(body_p);
                                }
                                Ok(Value::Bool(false)) => {
                                    false_branch.get_or_insert(body_p);
                                }
                                _ => {
                                    return Err(LowerError {
                                        span,
                                        reason: "unsupported literal pattern in boolean match",
                                    });
                                }
                            },
                            Pattern::Wildcard | Pattern::Binding(_, _) => {
                                true_branch.get_or_insert(body_p.clone());
                                false_branch.get_or_insert(body_p);
                            }
                            _ => {
                                return Err(LowerError {
                                    span,
                                    reason: "unsupported match pattern in proof type function",
                                });
                            }
                        }
                    }
                    let y = true_branch.unwrap_or(ProofPred::False);
                    let n = false_branch.unwrap_or(ProofPred::False);
                    return Ok(combine_if_pred(scrut_pred, y, n));
                }
                // Integer match scrutinee.
                if let Ok(lin) = self.lower_tf_lin(file, scrut, locals) {
                    let mut prior_neg = Vec::new();
                    let mut disj = Vec::new();
                    for arm in &arms {
                        let Some((arm_pat, arm_guard, arm_body)) = arm.as_case() else {
                            return Err(LowerError {
                                span,
                                reason: "meta match arm is outside the decidable proof fragment",
                            });
                        };
                        if arm_guard.is_some() {
                            return Err(LowerError {
                                span,
                                reason: "guarded match arm is outside the decidable proof fragment",
                            });
                        }
                        let pat_pred = self.lower_tf_int_pattern(file, arm_pat, &lin, locals)?;
                        let body_p = self.lower_tf_body_with_types(
                            file,
                            arm_body,
                            locals,
                            type_bindings,
                            stack,
                        )?;
                        let mut branch = prior_neg.clone();
                        branch.push(pat_pred.clone());
                        branch.push(body_p);
                        disj.push(ProofPred::and(branch));
                        prior_neg.push(pat_pred.negate());
                    }
                    return Ok(ProofPred::or(disj));
                }
                Err(LowerError {
                    span,
                    reason: "match expression is outside the decidable symbolic proof fragment",
                })
            }
            // Failure is outside the symbolic fragment. Substituting
            // false would turn a static error under Not into a valid proof.
            _ => self.lower_tf_bool_with_types(file, expr, locals, type_bindings, stack),
        }
    }

    pub(super) fn lower_tf_generic_arg(
        &mut self,
        file: FileId,
        arg: &syntax::GenericArg,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<Option<TfLocal>, LowerError> {
        match arg {
            syntax::GenericArg::Value(expr) => Ok(Some(self.lower_tf_arg_with_types(
                file,
                *expr,
                locals,
                type_bindings,
                stack,
            )?)),
            syntax::GenericArg::Type(ty_id) => {
                if let Some((cid, _)) = self.constant_in_type_arg(file, *ty_id)
                    && let Some(val) = self.static_constant_value(cid)
                {
                    match val {
                        crate::Value::Int(n) => {
                            if let Some(c) = num_traits::ToPrimitive::to_i128(n) {
                                return Ok(Some(TfLocal::Lin(LinExpr::Const(c))));
                            }
                        }
                        crate::Value::Bool(b) => {
                            return Ok(Some(TfLocal::Pred(if *b {
                                ProofPred::True
                            } else {
                                ProofPred::False
                            })));
                        }
                        crate::Value::Str(s) => {
                            return Ok(Some(TfLocal::Const(KeyConst::Str(s.as_str().into()))));
                        }
                        crate::Value::F64(f) => {
                            return Ok(Some(TfLocal::Const(KeyConst::F64(*f))));
                        }
                        _ => {}
                    }
                }
                if let Some((sub_id, _)) = self.unapplied_type_fn_in_type_arg(file, *ty_id) {
                    return Ok(Some(TfLocal::TypeFnRef(sub_id)));
                }
                if let Some((sub_id, sub_path)) = self.value_type_fn_in_type_arg(file, *ty_id) {
                    if self.hir.intrinsic(sub_id) == Some(Intrinsic::ProofLen)
                        && let Some(seg) = sub_path.segments.last()
                        && let [syntax::GenericArg::Value(inner)] = seg.arguments.as_slice()
                        && let Some(place) = self.lower_tf_place(file, *inner, locals)
                    {
                        return Ok(Some(TfLocal::Lin(LinExpr::Pos {
                            atom: ProofAtom::Len(place),
                            offset: 0,
                        })));
                    }
                    if self.hir.intrinsic(sub_id) == Some(Intrinsic::Pre)
                        && let Some(seg) = sub_path.segments.last()
                        && let [syntax::GenericArg::Value(inner)] = seg.arguments.as_slice()
                        && let Some(mut place) = self.lower_tf_place(file, *inner, locals)
                    {
                        place.is_entry = true;
                        return Ok(Some(TfLocal::Place(place)));
                    }
                    if let Some(seg) = sub_path.segments.last()
                        && !seg.arguments.is_empty()
                    {
                        let mut sub_args = Vec::with_capacity(seg.arguments.len());
                        for sub_arg in &seg.arguments {
                            if let Some(val) = self.lower_tf_generic_arg(
                                file,
                                sub_arg,
                                locals,
                                type_bindings,
                                stack,
                            )? {
                                sub_args.push(val);
                            }
                        }
                        if let Ok(pred) = self.lower_type_fn_with_tf_args(sub_id, &sub_args, stack)
                        {
                            return Ok(Some(TfLocal::Pred(pred)));
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    /// Bind only names defined outside this argument. A closure's own
    /// binders and the locals of its block must not enter callers' proofs.
    pub(crate) fn static_free_values(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> std::collections::BTreeSet<DefinitionId> {
        let span = self.ast(file).expr(expr).span;
        self.hir
            .references_within(span)
            .filter_map(|(_, id)| {
                let def = self.hir.definition(id);
                let name = def.name.span;
                (def.kind == lang_hir::DefinitionKind::Local
                    && (name.file != span.file || name.start < span.start || name.end > span.end))
                    .then_some(id)
            })
            .collect()
    }

    pub(super) fn capture_predicate(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
    ) -> super::PredicateClosure {
        let mut captured = super::PredicateClosure {
            file,
            expr,
            locals: HashMap::new(),
            type_bindings: HashMap::new(),
        };
        for (_, id) in self.hir.references_within(self.ast(file).expr(expr).span) {
            if let Some(value) = locals.get(&id) {
                captured.locals.entry(id).or_insert_with(|| value.clone());
            }
            if let Some(ty) = type_bindings.get(&id) {
                captured
                    .type_bindings
                    .entry(id)
                    .or_insert_with(|| ty.clone());
            }
        }
        captured
    }

    pub(super) fn lower_tf_arg_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<TfLocal, LowerError> {
        match &self.ast(file).expr(expr).value.clone() {
            Expr::Range {
                start,
                end,
                inclusive,
            } => {
                let lo = match start {
                    Some(e) => Some(Box::new(self.lower_tf_arg_with_types(
                        file,
                        *e,
                        locals,
                        type_bindings,
                        stack,
                    )?)),
                    None => None,
                };
                let hi = match end {
                    Some(e) => Some(Box::new(self.lower_tf_arg_with_types(
                        file,
                        *e,
                        locals,
                        type_bindings,
                        stack,
                    )?)),
                    None => None,
                };
                let is_float = matches!(
                    lo.as_deref(),
                    Some(
                        TfLocal::FloatPlace(_)
                            | TfLocal::Const(KeyConst::F32(_) | KeyConst::F64(_))
                    )
                ) || matches!(
                    hi.as_deref(),
                    Some(
                        TfLocal::FloatPlace(_)
                            | TfLocal::Const(KeyConst::F32(_) | KeyConst::F64(_))
                    )
                ) || (*start).into_iter().chain(*end).any(|b| {
                    self.types
                        .get(&self.ast(file).expr(b).span)
                        .is_some_and(|t| matches!(t.erased_base(), Ty::F32 | Ty::F64))
                });
                return Ok(TfLocal::Range {
                    lo,
                    hi,
                    inclusive: *inclusive,
                    is_float,
                });
            }
            Expr::Closure { .. } => {
                return Ok(TfLocal::Closure(std::sync::Arc::new(
                    self.capture_predicate(file, expr, locals, type_bindings),
                )));
            }
            Expr::Block { statements, .. } => {
                let mut inner = locals.clone();
                let Some((&end, prelude)) = statements.split_last() else {
                    return Ok(TfLocal::Const(KeyConst::Unit));
                };
                for &stmt in prelude {
                    let node = self.ast(file).stmt(stmt);
                    let span = node.span;
                    let StmtKind::Binding(b) = &node.value.kind else {
                        return Err(LowerError {
                            span,
                            reason: "symbolic block requires immutable bindings",
                        });
                    };
                    let Some(rhs) = b
                        .value
                        .filter(|_| !b.storage.variable && b.fallback.is_none())
                    else {
                        return Err(LowerError {
                            span,
                            reason: "symbolic block requires immutable bindings",
                        });
                    };
                    let pat = self.ast(file).pattern(b.pattern).value.clone();
                    let mut ctx = TfLowerCtx {
                        file,
                        locals: &mut inner,
                        type_bindings,
                        stack,
                    };
                    self.bind_tf_pattern(&mut ctx, &pat, rhs, span)?;
                }
                let node = self.ast(file).stmt(end);
                let StmtKind::Expr(mut tail) = node.value.kind else {
                    return Err(LowerError {
                        span: node.span,
                        reason: "expected a static block result",
                    });
                };
                if let Expr::Transfer {
                    kind: syntax::Transfer::Return,
                    value: Some(result),
                } = self.ast(file).expr(tail).value
                {
                    tail = result;
                }
                return self.lower_tf_arg_with_types(file, tail, &inner, type_bindings, stack);
            }
            Expr::Path(path) if path.segments.last().is_some_and(|s| s.arguments.is_empty()) => {
                if let Some(id) = self.resolve(path.span) {
                    if let Some(
                        val @ (TfLocal::Range { .. }
                        | TfLocal::TypeFnRef(_)
                        | TfLocal::Closure(..)
                        | TfLocal::FloatPlace(_)),
                    ) = locals.get(&id)
                    {
                        return Ok(val.clone());
                    }
                    if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                        && self.is_value_type_fn_readonly(id)
                    {
                        return Ok(TfLocal::TypeFnRef(id));
                    }
                }
            }
            _ => {}
        }
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Ok(TfLocal::Place(place));
        }
        if let Ok(lin) = self.lower_tf_lin_with_types(file, expr, locals, type_bindings) {
            return Ok(TfLocal::Lin(lin));
        }
        if let Ok(pred) = self.lower_tf_bool_with_types(file, expr, locals, type_bindings, stack) {
            return Ok(TfLocal::Pred(pred));
        }
        if let Some(kc) = self.lower_tf_key_const(file, expr) {
            return Ok(TfLocal::Const(kc));
        }
        Err(LowerError {
            span: self.ast(file).expr(expr).span,
            reason: "expression is outside the decidable symbolic proof fragment",
        })
    }

    pub(super) fn lower_tf_key_const(&self, file: FileId, expr: ExprId) -> Option<KeyConst> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Unit => Some(KeyConst::Unit),
            Expr::Literal(lit) => {
                let is_f32 = lit.kind == lang_syntax::syntax::LiteralKind::F64
                    && self
                        .types
                        .get(&ast.expr(expr).span)
                        .is_some_and(|t| t.erased_base() == Ty::F32);
                let parsed = if is_f32 {
                    crate::value::literal_f32(lit).ok()?
                } else {
                    crate::literal(lit).ok()?
                };
                match parsed {
                    Value::Int(n) => n.to_i128().map(KeyConst::Int),
                    Value::F32(bits) => Some(KeyConst::F32(bits)),
                    Value::F64(bits) => Some(KeyConst::F64(bits)),
                    Value::Str(s) => Some(KeyConst::str(&s)),
                    Value::Bool(b) => Some(KeyConst::Bool(b)),
                    Value::Bytes(b) => Some(KeyConst::Bytes(b)),
                    _ => None,
                }
            }
            Expr::Unary { op, value } if op.value == "-" => match self
                .lower_tf_key_const(file, *value)
            {
                Some(KeyConst::Int(c)) => c.checked_neg().map(KeyConst::Int),
                Some(KeyConst::F32(bits)) => Some(KeyConst::F32((-f32::from_bits(bits)).to_bits())),
                Some(KeyConst::F64(bits)) => Some(KeyConst::F64((-f64::from_bits(bits)).to_bits())),
                _ => None,
            },
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                match self.static_constant_value(id)? {
                    Value::Int(n) => n.to_i128().map(KeyConst::Int),
                    Value::F32(bits) => Some(KeyConst::F32(*bits)),
                    Value::F64(bits) => Some(KeyConst::F64(*bits)),
                    Value::Str(s) => Some(KeyConst::str(s)),
                    Value::Bool(b) => Some(KeyConst::Bool(*b)),
                    Value::Bytes(b) => Some(KeyConst::Bytes(b.clone())),
                    Value::Unit => Some(KeyConst::Unit),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    pub(super) fn lower_tf_key_atom(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<ProofAtom> {
        if let Some(place) = self.lower_tf_place(file, expr, locals) {
            return Some(ProofAtom::Val(place));
        }
        if let Some(kc) = self.lower_tf_key_const(file, expr) {
            return Some(ProofAtom::Const(kc));
        }
        None
    }

    pub(super) fn lower_tf_int_pattern(
        &self,
        file: FileId,
        pat: syntax::PatternId,
        scrut: &LinExpr<ProofAtom>,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.pattern(pat);
        match &node.value {
            Pattern::Wildcard | Pattern::Binding(_, _) => Ok(ProofPred::True),
            Pattern::Literal(lit) => {
                let Value::Int(n) = crate::literal(lit).map_err(|_| LowerError {
                    span: node.span,
                    reason: "non-integer literal pattern in proof type function",
                })?
                else {
                    return Err(LowerError {
                        span: node.span,
                        reason: "non-integer literal pattern in proof type function",
                    });
                };
                let c = n.to_i128().ok_or(LowerError {
                    span: node.span,
                    reason: "integer literal exceeds proof solver width",
                })?;
                LinExpr::compare("==", scrut.clone(), LinExpr::Const(c)).ok_or(LowerError {
                    span: node.span,
                    reason: "non-linear pattern comparison",
                })
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let mut parts = Vec::new();
                if let Some(lo_expr) = start {
                    let lo_lin = self.lower_tf_lin(file, *lo_expr, locals)?;
                    parts.push(LinExpr::compare(">=", scrut.clone(), lo_lin).ok_or(
                        LowerError {
                            span: node.span,
                            reason: "non-linear range comparison",
                        },
                    )?);
                }
                if let Some(hi_expr) = end {
                    let hi_lin = self.lower_tf_lin(file, *hi_expr, locals)?;
                    let op = if *inclusive { "<=" } else { "<" };
                    parts.push(
                        LinExpr::compare(op, scrut.clone(), hi_lin).ok_or(LowerError {
                            span: node.span,
                            reason: "non-linear range comparison",
                        })?,
                    );
                }
                Ok(ProofPred::and(parts))
            }
            Pattern::Or(items) => {
                let mut alts = Vec::new();
                for &item in items {
                    alts.push(self.lower_tf_int_pattern(file, item, scrut, locals)?);
                }
                Ok(ProofPred::or(alts))
            }
            _ => Err(LowerError {
                span: node.span,
                reason: "unsupported pattern in proof type function",
            }),
        }
    }

    pub(super) fn bind_tf_pattern(
        &mut self,
        ctx: &mut TfLowerCtx<'_>,
        pat: &Pattern,
        rhs: ExprId,
        span: Span,
    ) -> Result<(), LowerError> {
        let file = ctx.file;
        match pat {
            Pattern::Wildcard => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    let val = self.lower_tf_arg_with_types(
                        file,
                        rhs,
                        ctx.locals,
                        ctx.type_bindings,
                        ctx.stack,
                    )?;
                    ctx.locals.insert(id, val);
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                let (before, rest, after) = {
                    let ast = self.ast(file);
                    let (b, r, a) = ast.slice_parts(elems);
                    (b.to_vec(), r, a.to_vec())
                };
                if let Expr::Tuple(exprs) = self.ast(file).expr(rhs).value.clone()
                    && (rest.is_some() && before.len() + after.len() <= exprs.len()
                        || rest.is_none() && exprs.len() == elems.len())
                {
                    for (&sub_pat_id, &sub_expr) in before.iter().zip(&exprs) {
                        let sub_pat = self.ast(file).pattern(sub_pat_id).value.clone();
                        self.bind_tf_pattern(ctx, &sub_pat, sub_expr, span)?;
                    }
                    let tail_start = exprs.len() - after.len();
                    for (&sub_pat_id, &sub_expr) in
                        after.iter().zip(exprs.get(tail_start..).unwrap_or(&[]))
                    {
                        let sub_pat = self.ast(file).pattern(sub_pat_id).value.clone();
                        self.bind_tf_pattern(ctx, &sub_pat, sub_expr, span)?;
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(
                    file,
                    rhs,
                    ctx.locals,
                    ctx.type_bindings,
                    ctx.stack,
                )?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "tuple destructuring binding is outside the decidable proof fragment",
                    });
                };
                let skipped = rest
                    .and_then(|r| {
                        self.rest_pattern_skipped
                            .get(&self.ast(file).pattern(r).span)
                    })
                    .map_or(0, Vec::len);
                for (i, &sub_pat_id) in before.iter().enumerate() {
                    let mut elem_place = base_place.clone();
                    elem_place.path.push(PathStep::Tuple(i));
                    self.bind_tf_place_pattern(file, sub_pat_id, elem_place, ctx.locals, span)?;
                }
                for (j, &sub_pat_id) in after.iter().enumerate() {
                    let mut elem_place = base_place.clone();
                    elem_place
                        .path
                        .push(PathStep::Tuple(before.len() + skipped + j));
                    self.bind_tf_place_pattern(file, sub_pat_id, elem_place, ctx.locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                if let Expr::Record {
                    fields: rhs_fields, ..
                } = self.ast(file).expr(rhs).value.clone()
                {
                    for f in fields {
                        if let Some(rf) = rhs_fields.iter().find(|rf| rf.name.value == f.name.value)
                            && let Some(val_expr) = rf.explicit_value()
                        {
                            if let Some(sub_pat_id) = f.pattern {
                                let sub_pat = self.ast(file).pattern(sub_pat_id).value.clone();
                                self.bind_tf_pattern(ctx, &sub_pat, val_expr, span)?;
                            } else if let Some(id) = self.resolve(f.name.span) {
                                let val = self.lower_tf_arg_with_types(
                                    file,
                                    val_expr,
                                    ctx.locals,
                                    ctx.type_bindings,
                                    ctx.stack,
                                )?;
                                ctx.locals.insert(id, val);
                            }
                        }
                    }
                    return Ok(());
                }
                let val = self.lower_tf_arg_with_types(
                    file,
                    rhs,
                    ctx.locals,
                    ctx.type_bindings,
                    ctx.stack,
                )?;
                let TfLocal::Place(base_place) = val else {
                    return Err(LowerError {
                        span,
                        reason: "record destructuring binding is outside the decidable proof fragment",
                    });
                };
                for f in fields {
                    let mut field_place = base_place.clone();
                    field_place.path.push(PathStep::field(&f.name.value));
                    if let Some(sub_pat_id) = f.pattern {
                        self.bind_tf_place_pattern(
                            file,
                            sub_pat_id,
                            field_place,
                            ctx.locals,
                            span,
                        )?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        ctx.locals.insert(id, TfLocal::Place(field_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "destructuring binding is outside the decidable proof fragment",
            }),
        }
    }

    pub(super) fn bind_tf_place_pattern(
        &self,
        file: FileId,
        pat_id: syntax::PatternId,
        place: ProofPlace,
        locals: &mut HashMap<DefinitionId, TfLocal>,
        span: Span,
    ) -> Result<(), LowerError> {
        match &self.ast(file).pattern(pat_id).value {
            Pattern::Wildcard | Pattern::Rest(None) => Ok(()),
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    locals.insert(id, TfLocal::Place(place));
                }
                Ok(())
            }
            Pattern::Tuple(elems) => {
                let ast = self.ast(file);
                let (before, rest, after) = ast.slice_parts(elems);
                let skipped = rest
                    .and_then(|r| self.rest_pattern_skipped.get(&ast.pattern(r).span))
                    .map_or(0, Vec::len);
                for (i, &sub) in before.iter().enumerate() {
                    let mut sub_place = place.clone();
                    sub_place.path.push(PathStep::Tuple(i));
                    self.bind_tf_place_pattern(file, sub, sub_place, locals, span)?;
                }
                for (j, &sub) in after.iter().enumerate() {
                    let mut sub_place = place.clone();
                    sub_place
                        .path
                        .push(PathStep::Tuple(before.len() + skipped + j));
                    self.bind_tf_place_pattern(file, sub, sub_place, locals, span)?;
                }
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    let mut sub_place = place.clone();
                    sub_place.path.push(PathStep::field(&f.name.value));
                    if let Some(sub_pat) = f.pattern {
                        self.bind_tf_place_pattern(file, sub_pat, sub_place, locals, span)?;
                    } else if let Some(id) = self.resolve(f.name.span) {
                        locals.insert(id, TfLocal::Place(sub_place));
                    }
                }
                Ok(())
            }
            _ => Err(LowerError {
                span,
                reason: "nested pattern binding is outside the decidable proof fragment",
            }),
        }
    }

    pub(super) fn resolve_tf_quoted_ty(
        &mut self,
        file: FileId,
        quoted_ty: syntax::TypeId,
        type_bindings: &HashMap<DefinitionId, Ty>,
    ) -> Ty {
        if let Type::Named(path) = &self.ast(file).ty(quoted_ty).value
            && path.segments.len() == 1
            && path
                .segments
                .first()
                .is_some_and(|s| s.arguments.is_empty())
            && let Some(pid) = self.resolve(path.span)
            && let Some(bound) = type_bindings.get(&pid)
        {
            return self.normalize(bound);
        }
        let mut tenv = Env::new(file, self.hir.module_scope(file));
        tenv.ctx.phase = Phase::TypeEval;
        tenv.flags.shadow = true;
        for (&pid, ty) in type_bindings {
            tenv.generics_mut()
                .values
                .insert(pid, GenericValue::Type(ty.clone()));
        }
        let resolved = self.type_expr(&mut tenv, quoted_ty);
        self.normalize(&resolved)
    }

    pub(super) fn match_tf_type_pattern(
        &mut self,
        file: FileId,
        pat_ty: syntax::TypeId,
        actual_ty: &Ty,
        type_bindings: &mut HashMap<DefinitionId, Ty>,
    ) -> bool {
        let actual = self.normalize(actual_ty);
        let pat_node = self.ast(file).ty(pat_ty).value.clone();
        match pat_node {
            Type::PatternWildcard => true,
            Type::PatternBinding(name) => {
                if let Some(bid) = self.resolve(name.span) {
                    type_bindings.insert(bid, actual);
                }
                true
            }
            Type::TypeFn {
                any_params,
                params: pat_params,
                result: pat_res,
            } => match &actual {
                Ty::TypeFn {
                    params: act_params,
                    result: act_res,
                } => {
                    if !any_params && pat_params.len() != act_params.len() {
                        return false;
                    }
                    if !any_params {
                        for (&pp, ap) in pat_params.iter().zip(act_params.iter()) {
                            if !self.match_tf_type_pattern(file, pp, ap, type_bindings) {
                                return false;
                            }
                        }
                    }
                    self.match_tf_type_pattern(file, pat_res, act_res, type_bindings)
                }
                _ => false,
            },
            Type::Array(_, pat_elem) => match &actual.erased_base() {
                Ty::Array(elem) => {
                    self.match_tf_type_pattern(file, pat_elem, &elem.ty, type_bindings)
                }
                _ => false,
            },
            Type::Map(pat_k, _, pat_v) => match &actual.erased_base() {
                Ty::Map(k, v) => {
                    self.match_tf_type_pattern(file, pat_k, k, type_bindings)
                        && self.match_tf_type_pattern(file, pat_v, &v.ty, type_bindings)
                }
                _ => false,
            },
            Type::Tuple(pat_items) => match &actual.erased_base() {
                Ty::Tuple(act_items) if act_items.len() == pat_items.len() => pat_items
                    .iter()
                    .zip(act_items.iter())
                    .all(|(p, a)| self.match_tf_type_pattern(file, p.1, &a.ty, type_bindings)),
                _ => false,
            },
            Type::Record { fields, tail } => match &actual.erased_base() {
                Ty::Record(act_fields, _) => {
                    if tail.is_none() && fields.len() != act_fields.len() {
                        return false;
                    }
                    fields.iter().all(|f| {
                        act_fields.get(&f.name.value).is_some_and(|am| {
                            self.match_tf_type_pattern(file, f.ty, &am.ty, type_bindings)
                        })
                    })
                }
                _ => false,
            },
            Type::Option(pat_inner) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Option) =>
                {
                    if let Some(GenericValue::Type(inner)) = adt.arguments.first() {
                        self.match_tf_type_pattern(file, pat_inner, inner, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Result(pat_ok, pat_err) => match &actual.erased_base() {
                Ty::Adt(adt)
                    if self.hir.std_type(adt.definition) == Some(lang_hir::StdType::Result) =>
                {
                    if let (Some(GenericValue::Type(ok)), Some(GenericValue::Type(err))) =
                        (adt.arguments.first(), adt.arguments.get(1))
                    {
                        self.match_tf_type_pattern(file, pat_ok, ok, type_bindings)
                            && self.match_tf_type_pattern(file, pat_err, err, type_bindings)
                    } else {
                        false
                    }
                }
                _ => false,
            },
            Type::Named(path) => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.ctx.phase = Phase::TypeEval;
                tenv.flags.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                if base == Ty::Unknown {
                    return false;
                }
                match (&base, &actual.erased_base()) {
                    (Ty::Set(_), Ty::Set(act_elem)) => {
                        if let Some(syntax::GenericArg::Type(pty)) =
                            path.segments.last().and_then(|s| s.arguments.first())
                        {
                            self.match_tf_type_pattern(file, *pty, act_elem, type_bindings)
                        } else {
                            true
                        }
                    }
                    (Ty::Adt(pa), Ty::Adt(aa)) if pa.definition == aa.definition => {
                        let args = path
                            .segments
                            .last()
                            .map(|s| s.arguments.as_slice())
                            .unwrap_or(&[]);
                        if args.is_empty() {
                            return true;
                        }
                        args.iter().zip(aa.arguments.iter()).all(|(ga, av)| {
                            if let (syntax::GenericArg::Type(pty), GenericValue::Type(aty)) =
                                (ga, av)
                            {
                                self.match_tf_type_pattern(file, *pty, aty, type_bindings)
                            } else {
                                true
                            }
                        })
                    }
                    _ => actual.erased_base() == base,
                }
            }
            _ => {
                let mut tenv = Env::new(file, self.hir.module_scope(file));
                tenv.ctx.phase = Phase::TypeEval;
                tenv.flags.shadow = true;
                let resolved = self.type_expr(&mut tenv, pat_ty);
                let base = self.normalize(&resolved).erased_base();
                base != Ty::Unknown && actual.erased_base() == base
            }
        }
    }

    pub(super) fn lower_tf_closure_call(
        &mut self,
        closure: &super::PredicateClosure,
        call_args: &[TfLocal],
        stack: &mut HashSet<DefinitionId>,
        span: Span,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let cfile = closure.file;
        let type_bindings = &closure.type_bindings;
        let Expr::Closure { params, body, .. } = self.ast(cfile).expr(closure.expr).value.clone()
        else {
            return Err(LowerError {
                span,
                reason: "expected static predicate closure",
            });
        };
        if call_args.len() != params.len() {
            return Err(LowerError {
                span,
                reason: "static predicate argument count mismatch",
            });
        }
        let mut closure_locals = closure.locals.clone();
        for (param, arg) in params.iter().zip(call_args.iter()) {
            if let Some(pname) = &param.name
                && let Some(id) = self.resolve(pname.span)
            {
                let param_base = param.ty.map(|ty_id| {
                    let mut tenv = Env::new(cfile, self.hir.module_scope(cfile));
                    tenv.generics_mut().values.extend(
                        type_bindings
                            .iter()
                            .map(|(&id, t)| (id, GenericValue::Type(t.clone()))),
                    );
                    tenv.ctx.phase = Phase::TypeEval;
                    tenv.flags.shadow = true;
                    let ty = self.type_expr(&mut tenv, ty_id);
                    self.normalize(&ty).erased_base()
                });
                let param_base = param_base.or_else(|| {
                    self.bindings
                        .get(&id)
                        .map(|ty| self.normalize(ty).erased_base())
                });
                let is_bool = param_base == Some(Ty::Bool);
                let is_f64 = matches!(param_base, Some(Ty::F32 | Ty::F64));
                let bound = match arg {
                    TfLocal::Place(p) if is_bool => TfLocal::Pred(ProofPred::Bool {
                        atom: ProofAtom::Val(p.clone()),
                        negated: false,
                    }),
                    TfLocal::Place(p) if is_f64 => TfLocal::FloatPlace(p.clone()),
                    other => other.clone(),
                };
                closure_locals.insert(id, bound);
            }
        }
        self.lower_tf_body_with_types(cfile, body, &closure_locals, type_bindings, stack)
    }
}
