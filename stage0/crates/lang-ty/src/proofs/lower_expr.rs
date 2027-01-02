use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_source::span::FileId;
use lang_syntax::syntax::{self, Expr, ExprId, Member, StmtKind, Type, TypeDefinition};
use num_traits::ToPrimitive;

use crate::{
    Ty, Value,
    check::{Checker, Env},
    solver::{FloatConstraint, KeyConst, PathStep, ProofAtom, ProofPlace, ProofPred},
};

use super::{LinExpr, LowerError, TfLocal, lower_range_pred};

impl Checker<'_> {
    pub(super) fn lower_tf_bool(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let empty = HashMap::new();
        self.lower_tf_bool_with_types(file, expr, locals, &empty, stack)
    }

    pub(super) fn lower_tf_bool_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
        stack: &mut HashSet<DefinitionId>,
    ) -> Result<ProofPred<ProofAtom>, LowerError> {
        let node_val = self.ast(file).expr(expr).value.clone();
        let span = self.ast(file).expr(expr).span;
        match &node_val {
            Expr::Literal(lit) => match crate::literal(lit) {
                Ok(Value::Bool(true)) => Ok(ProofPred::True),
                Ok(Value::Bool(false)) => Ok(ProofPred::False),
                _ => Err(LowerError {
                    span,
                    reason: "expected boolean condition in proof type function",
                }),
            },
            Expr::Path(path) => {
                if let Some(id) = self.resolve(path.span) {
                    if let Some(seg) = path.segments.last()
                        && !seg.arguments.is_empty()
                    {
                        match locals.get(&id).cloned() {
                            Some(TfLocal::Range {
                                lo,
                                hi,
                                inclusive,
                                is_float,
                            }) => {
                                let Some(arg0) = seg.arguments.first() else {
                                    return Err(LowerError {
                                        span,
                                        reason: "range type function requires 1 argument",
                                    });
                                };
                                let Some(subj) = self.lower_tf_generic_arg(
                                    file,
                                    arg0,
                                    locals,
                                    type_bindings,
                                    stack,
                                )?
                                else {
                                    return Err(LowerError {
                                        span,
                                        reason: "range argument is outside the decidable proof fragment",
                                    });
                                };
                                return lower_range_pred(
                                    &subj,
                                    lo.as_deref(),
                                    hi.as_deref(),
                                    inclusive,
                                    is_float,
                                    span,
                                );
                            }
                            Some(TfLocal::TypeFnRef(pred_tf_id)) => {
                                let mut call_args = Vec::with_capacity(seg.arguments.len());
                                for arg in &seg.arguments {
                                    if let Some(val) = self.lower_tf_generic_arg(
                                        file,
                                        arg,
                                        locals,
                                        type_bindings,
                                        stack,
                                    )? {
                                        call_args.push(val);
                                    }
                                }
                                return self
                                    .lower_type_fn_with_tf_args(pred_tf_id, &call_args, stack);
                            }
                            Some(TfLocal::Closure(closure)) => {
                                let mut call_args = Vec::with_capacity(seg.arguments.len());
                                for arg in &seg.arguments {
                                    if let Some(val) = self.lower_tf_generic_arg(
                                        file,
                                        arg,
                                        locals,
                                        type_bindings,
                                        stack,
                                    )? {
                                        call_args.push(val);
                                    }
                                }
                                return self
                                    .lower_tf_closure_call(&closure, &call_args, stack, span);
                            }
                            _ => {}
                        }
                    }
                    match locals.get(&id) {
                        Some(TfLocal::Pred(p)) => return Ok(p.clone()),
                        Some(TfLocal::Place(p)) => {
                            return Ok(ProofPred::Bool {
                                atom: ProofAtom::Val(p.clone()),
                                negated: false,
                            });
                        }
                        _ => {}
                    }
                    if let Some(Value::Bool(b)) = self.static_constant_value(id) {
                        return Ok(if *b {
                            ProofPred::True
                        } else {
                            ProofPred::False
                        });
                    }
                    if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr)
                        && intr == Intrinsic::IsTag
                        && let [x_arg, tag_arg] = val_args.as_slice()
                        && let Some(x_place) = self.lower_tf_place(file, *x_arg, locals)
                        && let Some(ProofAtom::Const(KeyConst::Str(tag))) =
                            self.lower_tf_key_atom(file, *tag_arg, locals)
                    {
                        return Ok(ProofPred::IsTag {
                            target: ProofAtom::Val(x_place),
                            tag,
                            negated: false,
                        });
                    }
                    if self.hir.definition(id).kind == lang_hir::DefinitionKind::Type
                        && let Some(stmt) = self.hir.definition(id).stmt
                        && matches!(
                            &self
                                .ast(self.hir.definition(id).name.span.file)
                                .stmt(stmt)
                                .value
                                .kind,
                            StmtKind::Type(decl)
                                if matches!(
                                    decl.definition,
                                    TypeDefinition::Function(_, _, _)
                                        | TypeDefinition::BuiltinFunction(_, _)
                                ) || matches!(
                                    decl.definition,
                                    TypeDefinition::Data(ty_id)
                                        if decl.kind == syntax::TypeKind::Alias
                                            && self.hir.is_refinement_alias_ty(
                                                self.hir.definition(id).name.span.file,
                                                ty_id,
                                            )
                                )
                        )
                    {
                        let mut val_args = Vec::new();
                        if let Some(seg) = path.segments.last() {
                            for arg in &seg.arguments {
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    arg,
                                    locals,
                                    type_bindings,
                                    stack,
                                )? {
                                    val_args.push(val);
                                }
                            }
                        }
                        return self.lower_type_fn_with_tf_args(id, &val_args, stack);
                    }
                }
                Err(LowerError {
                    span,
                    reason: "boolean variable is outside the decidable proof fragment",
                })
            }
            Expr::Member { safe: false, .. } | Expr::Raw { safe: false, .. } => {
                if let Some(p) = self.lower_tf_place(file, expr, locals) {
                    return Ok(ProofPred::Bool {
                        atom: ProofAtom::Val(p),
                        negated: false,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "boolean field access is outside the decidable proof fragment",
                })
            }
            Expr::Unary { op, value } if op.value == "!" => Ok(self
                .lower_tf_bool_with_types(file, *value, locals, type_bindings, stack)?
                .negate()),
            Expr::Binary { op, left, right } => match op.value.as_str() {
                "&&" => Ok(ProofPred::and(vec![
                    self.lower_tf_bool_with_types(file, *left, locals, type_bindings, stack)?,
                    self.lower_tf_bool_with_types(file, *right, locals, type_bindings, stack)?,
                ])),
                "||" => Ok(ProofPred::or(vec![
                    self.lower_tf_bool_with_types(file, *left, locals, type_bindings, stack)?,
                    self.lower_tf_bool_with_types(file, *right, locals, type_bindings, stack)?,
                ])),
                "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                    if let (Ok(l), Ok(r)) = (
                        self.lower_tf_lin_with_types(file, *left, locals, type_bindings),
                        self.lower_tf_lin_with_types(file, *right, locals, type_bindings),
                    ) {
                        return LinExpr::compare(&op.value, l, r).ok_or(LowerError {
                            span,
                            reason: "non-linear integer comparison is outside the decidable proof fragment",
                        });
                    }
                    // Bitwise power-of-two alignment predicates:
                    // `(x & (2^k - 1)) == 0` / `(x % 2^k) == 0` (and `!= 0`).
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let right_is_zero = matches!(
                            self.lower_tf_lin_with_types(file, *right, locals, type_bindings),
                            Ok(LinExpr::Const(0))
                        );
                        let left_is_zero = !right_is_zero
                            && matches!(
                                self.lower_tf_lin_with_types(file, *left, locals, type_bindings),
                                Ok(LinExpr::Const(0))
                            );
                        let candidate = if right_is_zero {
                            Some(*left)
                        } else if left_is_zero {
                            Some(*right)
                        } else {
                            None
                        };
                        if let Some(cand) = candidate
                            && let Expr::Binary {
                                op: bop,
                                left: bl,
                                right: br,
                            } = self.ast(file).expr(cand).value.clone()
                        {
                            if bop.value == "&" {
                                let pair = match (
                                    self.lower_tf_lin_with_types(file, bl, locals, type_bindings),
                                    self.lower_tf_lin_with_types(file, br, locals, type_bindings),
                                ) {
                                    (
                                        Ok(LinExpr::Pos { atom, offset: 0 }),
                                        Ok(LinExpr::Const(c)),
                                    )
                                    | (
                                        Ok(LinExpr::Const(c)),
                                        Ok(LinExpr::Pos { atom, offset: 0 }),
                                    ) => Some((atom, c)),
                                    _ => None,
                                };
                                if let Some((atom, c)) = pair
                                    && let Ok(mask) = u64::try_from(c)
                                {
                                    if mask == 0 {
                                        return Ok(if op.value == "==" {
                                            ProofPred::True
                                        } else {
                                            ProofPred::False
                                        });
                                    }
                                    if mask.checked_add(1).is_some_and(u64::is_power_of_two) {
                                        return Ok(ProofPred::Aligned {
                                            atom,
                                            mask,
                                            negated: op.value == "!=",
                                        });
                                    }
                                }
                            } else if bop.value == "%"
                                && let (Ok(LinExpr::Pos { atom, offset: 0 }), Ok(LinExpr::Const(k))) = (
                                    self.lower_tf_lin_with_types(file, bl, locals, type_bindings),
                                    self.lower_tf_lin_with_types(file, br, locals, type_bindings),
                                )
                                && let Ok(pow2) = u64::try_from(k)
                            {
                                if pow2 == 1 {
                                    return Ok(if op.value == "==" {
                                        ProofPred::True
                                    } else {
                                        ProofPred::False
                                    });
                                }
                                if pow2 >= 2 && pow2.is_power_of_two() {
                                    return Ok(ProofPred::Aligned {
                                        atom,
                                        mask: pow2 - 1,
                                        negated: op.value == "!=",
                                    });
                                }
                            }
                        }
                    }
                    if op.value == "=="
                        && let Some(predicate) =
                            super::product_equality(self.ast(file), *left, *right, |factor| {
                                match self.lower_tf_lin(file, factor, locals).ok()? {
                                    LinExpr::Pos { atom, offset: 0 } => Some(atom),
                                    LinExpr::Const(value) => {
                                        Some(ProofAtom::Const(KeyConst::Int(value)))
                                    }
                                    _ => None,
                                }
                            })
                    {
                        return Ok(predicate);
                    }
                    // Targeted 2D stride / rectangle product bound: `a * b <= rhs` or `rhs >= a * b`.
                    if matches!(op.value.as_str(), "<=" | ">=") {
                        let (mul_side, rhs_side) = if op.value == "<=" {
                            (*left, *right)
                        } else {
                            (*right, *left)
                        };
                        if let Expr::Binary {
                            op: mop,
                            left: ma,
                            right: mb,
                        } = &self.ast(file).expr(mul_side).value
                            && mop.value == "*"
                            && let (
                                Ok(LinExpr::Pos { atom: a, offset: 0 }),
                                Ok(LinExpr::Pos { atom: b, offset: 0 }),
                                Ok(LinExpr::Pos {
                                    atom: rhs,
                                    offset: 0,
                                }),
                            ) = (
                                self.lower_tf_lin(file, *ma, locals),
                                self.lower_tf_lin(file, *mb, locals),
                                self.lower_tf_lin(file, rhs_side, locals),
                            )
                        {
                            return Ok(ProofPred::MulLe {
                                a,
                                b,
                                rhs,
                                negated: false,
                            });
                        }
                    }
                    // Isolated IEEE-754 `f32`/`f64` identities:
                    // `(x - x) == 0.0` (or `0.0 == (x - x)`) <-> `Finite(x)`,
                    // `x == x` <-> `NonNaN(x)`.
                    if matches!(op.value.as_str(), "==" | "!=") {
                        let is_float_zero = |e: ExprId| -> bool {
                            matches!(
                                self.lower_tf_key_atom(file, e, locals),
                                Some(ProofAtom::Const(KeyConst::F64(bits))) if f64::from_bits(bits) == 0.0
                            ) || matches!(
                                self.lower_tf_key_atom(file, e, locals),
                                Some(ProofAtom::Const(KeyConst::F32(bits))) if f32::from_bits(bits) == 0.0
                            )
                        };
                        let self_sub_place = |e: ExprId| -> Option<ProofPlace> {
                            if let Expr::Binary {
                                op: sub_op,
                                left: sl,
                                right: sr,
                            } = &self.ast(file).expr(e).value
                                && sub_op.value == "-"
                                && let (Some(lp), Some(rp)) = (
                                    self.lower_tf_place(file, *sl, locals),
                                    self.lower_tf_place(file, *sr, locals),
                                )
                                && lp == rp
                            {
                                return Some(lp);
                            }
                            None
                        };
                        let finite_place = if is_float_zero(*right) {
                            self_sub_place(*left)
                        } else if is_float_zero(*left) {
                            self_sub_place(*right)
                        } else {
                            None
                        };
                        if let Some(fp) = finite_place {
                            return Ok(ProofPred::FloatBound {
                                atom: ProofAtom::Val(fp),
                                constraint: FloatConstraint::Finite,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                        if let (Some(lp), Some(rp)) = (
                            self.lower_tf_place(file, *left, locals),
                            self.lower_tf_place(file, *right, locals),
                        ) && lp == rp
                        {
                            return Ok(ProofPred::FloatBound {
                                atom: ProofAtom::Val(lp),
                                constraint: FloatConstraint::NonNaN,
                                rhs: None,
                                negated: op.value == "!=",
                            });
                        }
                    }
                    // Isolated IEEE-754 float comparison (`x != 0.0`, `x >= lo`, `lo <= x`, etc.).
                    let float_cmp = if let Some(p) = self.lower_tf_place(file, *left, locals)
                        && let Some(rhs_atom) = self.lower_tf_key_atom(file, *right, locals)
                    {
                        Some((ProofAtom::Val(p), op.value.as_str(), rhs_atom))
                    } else if let Some(p) = self.lower_tf_place(file, *right, locals)
                        && let Some(lhs_atom) = self.lower_tf_key_atom(file, *left, locals)
                    {
                        let flipped = match op.value.as_str() {
                            ">=" => "<=",
                            ">" => "<",
                            "<=" => ">=",
                            "<" => ">",
                            "!=" => "!=",
                            _ => "",
                        };
                        if flipped.is_empty() {
                            None
                        } else {
                            Some((ProofAtom::Val(p), flipped, lhs_atom))
                        }
                    } else {
                        None
                    };
                    if let Some((atom, norm_op, rhs_atom)) = float_cmp {
                        if norm_op == "!="
                            && (matches!(
                                rhs_atom,
                                ProofAtom::Const(KeyConst::F64(bits)) if f64::from_bits(bits) == 0.0
                            ) || matches!(
                                rhs_atom,
                                ProofAtom::Const(KeyConst::F32(bits)) if f32::from_bits(bits) == 0.0
                            ))
                        {
                            return Ok(ProofPred::FloatBound {
                                atom,
                                constraint: FloatConstraint::NonZero,
                                rhs: None,
                                negated: false,
                            });
                        }
                        let kind = match norm_op {
                            ">=" => Some(FloatConstraint::Ge),
                            ">" => Some(FloatConstraint::Gt),
                            "<=" => Some(FloatConstraint::Le),
                            "<" => Some(FloatConstraint::Lt),
                            _ => None,
                        };
                        if let Some(constraint) = kind {
                            return Ok(ProofPred::FloatBound {
                                atom,
                                constraint,
                                rhs: Some(rhs_atom),
                                negated: false,
                            });
                        }
                    }
                    if matches!(op.value.as_str(), "==" | "!=")
                        && let (Ok(l), Ok(r)) = (
                            self.lower_tf_bool_with_types(
                                file,
                                *left,
                                locals,
                                type_bindings,
                                stack,
                            ),
                            self.lower_tf_bool_with_types(
                                file,
                                *right,
                                locals,
                                type_bindings,
                                stack,
                            ),
                        )
                    {
                        return Ok(if op.value == "==" {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.negate(), r.clone()]),
                                ProofPred::or(vec![l, r.negate()]),
                            ])
                        } else {
                            ProofPred::and(vec![
                                ProofPred::or(vec![l.clone(), r.clone()]),
                                ProofPred::or(vec![l.negate(), r.negate()]),
                            ])
                        });
                    }
                    Err(LowerError {
                        span,
                        reason: "comparison is outside the decidable proof fragment",
                    })
                }
                _ => Err(LowerError {
                    span,
                    reason: "unsupported boolean operator in proof type function",
                }),
            },
            Expr::In { value, target, .. } => match target {
                syntax::InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                } => {
                    if let Ok(v_lin) =
                        self.lower_tf_lin_with_types(file, *value, locals, type_bindings)
                    {
                        let mut parts = Vec::new();
                        if let Some(lo) = start {
                            let lo_lin =
                                self.lower_tf_lin_with_types(file, *lo, locals, type_bindings)?;
                            parts.push(LinExpr::compare(">=", v_lin.clone(), lo_lin).ok_or(
                                LowerError {
                                    span,
                                    reason: "non-linear range comparison in 'in(...)'",
                                },
                            )?);
                        }
                        if let Some(hi) = end {
                            let hi_lin =
                                self.lower_tf_lin_with_types(file, *hi, locals, type_bindings)?;
                            let op = if *inclusive { "<=" } else { "<" };
                            parts.push(LinExpr::compare(op, v_lin, hi_lin).ok_or(LowerError {
                                span,
                                reason: "non-linear range comparison in 'in(...)'",
                            })?);
                        }
                        return Ok(ProofPred::and(parts));
                    }
                    if let Some(p) = self.lower_tf_place(file, *value, locals) {
                        let atom = ProofAtom::Val(p);
                        let mut parts = Vec::new();
                        if let Some(lo) = start
                            && let Some(lo_atom) = self.lower_tf_key_atom(file, *lo, locals)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom: atom.clone(),
                                constraint: FloatConstraint::Ge,
                                rhs: Some(lo_atom),
                                negated: false,
                            });
                        }
                        if let Some(hi) = end
                            && let Some(hi_atom) = self.lower_tf_key_atom(file, *hi, locals)
                        {
                            parts.push(ProofPred::FloatBound {
                                atom,
                                constraint: if *inclusive {
                                    FloatConstraint::Le
                                } else {
                                    FloatConstraint::Lt
                                },
                                rhs: Some(hi_atom),
                                negated: false,
                            });
                        }
                        if !parts.is_empty() {
                            return Ok(ProofPred::and(parts));
                        }
                    }
                    Err(LowerError {
                        span,
                        reason: "range 'in(...)' is outside the decidable symbolic proof fragment",
                    })
                }
                syntax::InTarget::Expr(target_expr) => {
                    let target_val = self.ast(file).expr(*target_expr).value.clone();
                    if let Expr::Path(tpath) = &target_val
                        && let Some(tid) = self.resolve(tpath.span)
                    {
                        match locals.get(&tid).cloned() {
                            Some(TfLocal::Range {
                                lo,
                                hi,
                                inclusive,
                                is_float,
                            }) => {
                                let Some(subj) = self.lower_tf_generic_arg(
                                    file,
                                    &syntax::GenericArg::Value(*value),
                                    locals,
                                    type_bindings,
                                    stack,
                                )?
                                else {
                                    return Err(LowerError {
                                        span,
                                        reason: "range argument is outside the decidable proof fragment",
                                    });
                                };
                                return lower_range_pred(
                                    &subj,
                                    lo.as_deref(),
                                    hi.as_deref(),
                                    inclusive,
                                    is_float,
                                    span,
                                );
                            }
                            Some(TfLocal::TypeFnRef(pred_tf_id)) => {
                                let mut call_args = Vec::with_capacity(1);
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    &syntax::GenericArg::Value(*value),
                                    locals,
                                    type_bindings,
                                    stack,
                                )? {
                                    call_args.push(val);
                                }
                                return self
                                    .lower_type_fn_with_tf_args(pred_tf_id, &call_args, stack);
                            }
                            Some(TfLocal::Closure(closure)) => {
                                let mut call_args = Vec::with_capacity(1);
                                if let Some(val) = self.lower_tf_generic_arg(
                                    file,
                                    &syntax::GenericArg::Value(*value),
                                    locals,
                                    type_bindings,
                                    stack,
                                )? {
                                    call_args.push(val);
                                }
                                return self
                                    .lower_tf_closure_call(&closure, &call_args, stack, span);
                            }
                            _ => {}
                        }
                        if let Some(pred_tf_id) = self.hir.resolve_static_proof_guard(tpath) {
                            let mut call_args = Vec::with_capacity(1);
                            if let Some(val) = self.lower_tf_generic_arg(
                                file,
                                &syntax::GenericArg::Value(*value),
                                locals,
                                type_bindings,
                                stack,
                            )? {
                                call_args.push(val);
                            }
                            return self.lower_type_fn_with_tf_args(pred_tf_id, &call_args, stack);
                        }
                    }
                    if matches!(target_val, Expr::Closure { .. }) {
                        let mut call_args = Vec::with_capacity(1);
                        if let Some(val) = self.lower_tf_generic_arg(
                            file,
                            &syntax::GenericArg::Value(*value),
                            locals,
                            type_bindings,
                            stack,
                        )? {
                            call_args.push(val);
                        }
                        let closure =
                            self.capture_predicate(file, *target_expr, locals, type_bindings);
                        return self.lower_tf_closure_call(&closure, &call_args, stack, span);
                    }
                    if let Some(c_place) = self.lower_tf_place(file, *target_expr, locals)
                        && let Some(k_atom) = self.lower_tf_key_atom(file, *value, locals)
                    {
                        return Ok(ProofPred::Contains {
                            container: ProofAtom::Val(c_place),
                            key: k_atom,
                            negated: false,
                        });
                    }
                    Err(LowerError {
                        span,
                        reason: "'in(...)' is outside the decidable symbolic proof fragment",
                    })
                }
            },
            Expr::Call { callee, args } => {
                if let Some(Value::Bool(b)) = self.staging.static_values.get(&span) {
                    return Ok(if *b {
                        ProofPred::True
                    } else {
                        ProofPred::False
                    });
                }
                if let Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::IsTag)
                    && let [x_arg, tag_arg] = args.as_slice()
                    && let Some(x_place) = self.lower_tf_place(file, x_arg.value, locals)
                    && let Some(ProofAtom::Const(KeyConst::Str(tag))) =
                        self.lower_tf_key_atom(file, tag_arg.value, locals)
                {
                    return Ok(ProofPred::IsTag {
                        target: ProofAtom::Val(x_place),
                        tag,
                        negated: false,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "condition is outside the decidable symbolic proof fragment",
                })
            }
            _ => Err(LowerError {
                span,
                reason: "condition is outside the decidable symbolic proof fragment",
            }),
        }
    }

    pub(crate) fn erased_pre_in_len_call(&self, file: FileId, expr: ExprId) -> Option<ExprId> {
        let Expr::Path(path) = &self.ast(file).expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        if self.hir.intrinsic(id) != Some(Intrinsic::ProofLen) {
            return None;
        }
        let seg = path.segments.last()?;
        let [arg] = seg.arguments.as_slice() else {
            return None;
        };
        match arg {
            syntax::GenericArg::Value(inner_expr) => {
                let (_, Intrinsic::Pre, inner_args) =
                    self.erased_type_fn_call(file, *inner_expr)?
                else {
                    return None;
                };
                inner_args.first().copied()
            }
            syntax::GenericArg::Type(ty_id) => {
                let Type::Named(inner_path) = &self.ast(file).ty(*ty_id).value else {
                    return None;
                };
                let inner_id = self.resolve(inner_path.span)?;
                if self.hir.intrinsic(inner_id) != Some(Intrinsic::Pre) {
                    return None;
                }
                let inner_seg = inner_path.segments.last()?;
                let [syntax::GenericArg::Value(inner_arg)] = inner_seg.arguments.as_slice() else {
                    return None;
                };
                Some(*inner_arg)
            }
            _ => None,
        }
    }

    pub(crate) fn erased_type_fn_call(
        &self,
        file: FileId,
        expr: ExprId,
    ) -> Option<(DefinitionId, Intrinsic, Vec<ExprId>)> {
        let Expr::Path(path) = &self.ast(file).expr(expr).value else {
            return None;
        };
        let id = self.resolve(path.span)?;
        let intr = self.hir.intrinsic(id)?;
        if !matches!(
            intr,
            Intrinsic::ProofLen | Intrinsic::Pre | Intrinsic::IsTag
        ) {
            return None;
        }
        let seg = path.segments.last()?;
        if seg.arguments.is_empty() {
            return None;
        }
        let mut args = Vec::new();
        for arg in &seg.arguments {
            if let syntax::GenericArg::Value(e) = arg {
                args.push(*e);
            }
        }
        Some((id, intr, args))
    }

    pub(super) fn lower_tf_place(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Option<ProofPlace> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.lower_tf_place(file, *value, locals)
            }
            Expr::Path(path) => {
                if let Some((_, Intrinsic::Pre, val_args)) = self.erased_type_fn_call(file, expr)
                    && let [arg] = val_args.as_slice()
                {
                    let mut p = self.lower_tf_place(file, *arg, locals)?;
                    p.is_entry = true;
                    return Some(p);
                }
                let id = self.resolve(path.span)?;
                match locals.get(&id)? {
                    TfLocal::Place(p) | TfLocal::FloatPlace(p) => Some(p.clone()),
                    _ => None,
                }
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut p = self.lower_tf_place(file, *base, locals)?;
                match member {
                    Member::Name(n) => p.path.push(PathStep::field(&n.value)),
                    Member::Index(n) => p.path.push(PathStep::Tuple(n.value.parse().ok()?)),
                    Member::Computed(_) => return None,
                }
                Some(p)
            }
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::Pre)
                    && let [arg] = args.as_slice()
                {
                    let mut p = self.lower_tf_place(file, arg.value, locals)?;
                    p.is_entry = true;
                    return Some(p);
                }
                None
            }
            Expr::Raw { base, safe: false } => {
                let mut p = self.lower_tf_place(file, *base, locals)?;
                p.path.push(PathStep::Inner);
                Some(p)
            }
            _ => None,
        }
    }

    pub(super) fn lower_tf_lin_with_types(
        &mut self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
        type_bindings: &HashMap<DefinitionId, Ty>,
    ) -> Result<LinExpr<ProofAtom>, LowerError> {
        let node = self.ast(file).expr(expr).clone();
        let span = node.span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Ok(LinExpr::Const(c));
        }
        match &node.value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &self.ast(file).expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && let Some(intr @ (Intrinsic::ReflectAlignOf | Intrinsic::ReflectSizeOf)) =
                        self.hir.intrinsic(id)
                    && let [arg] = args.as_slice()
                    && let Expr::Quote(syntax::QuoteTarget::Type(quoted_ty)) =
                        self.ast(file).expr(arg.value).value
                {
                    let target = self.resolve_tf_quoted_ty(file, quoted_ty, type_bindings);
                    let tenv = Env::new(file, self.hir.module_scope(file));
                    if let Some(Some((size, align))) = self.flat_layout_info_ty(&tenv, &target) {
                        let val = if intr == Intrinsic::ReflectAlignOf {
                            align
                        } else {
                            size
                        };
                        return Ok(LinExpr::Const(i128::from(val)));
                    }
                }
                self.lower_tf_lin(file, expr, locals)
            }
            Expr::Unary { op, value } if op.value == "-" => self
                .lower_tf_lin_with_types(file, *value, locals, type_bindings)?
                .neg()
                .ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                }),
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_tf_lin_with_types(file, *left, locals, type_bindings)?;
                let r = self.lower_tf_lin_with_types(file, *right, locals, type_bindings)?;
                let combined = if op.value == "+" { l.add(r) } else { l.sub(r) };
                combined.ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                })
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                let l = self.lower_tf_lin_with_types(file, *left, locals, type_bindings)?;
                let r = self.lower_tf_lin_with_types(file, *right, locals, type_bindings)?;
                let scaled = match (l, r) {
                    (LinExpr::Const(c), other) | (other, LinExpr::Const(c)) => other.scale(c),
                    _ => None,
                };
                scaled.ok_or(LowerError {
                    span,
                    reason: "non-linear multiplication is outside the decidable symbolic proof fragment",
                })
            }
            _ => self.lower_tf_lin(file, expr, locals),
        }
    }

    pub(super) fn lower_tf_lin(
        &self,
        file: FileId,
        expr: ExprId,
        locals: &HashMap<DefinitionId, TfLocal>,
    ) -> Result<LinExpr<ProofAtom>, LowerError> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        let span = node.span;
        if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
            && let Some(c) = n.to_i128()
        {
            return Ok(LinExpr::Const(c));
        }
        match &node.value {
            Expr::Literal(lit) => match crate::literal(lit) {
                Ok(Value::Int(n)) => n.to_i128().map(LinExpr::Const).ok_or(LowerError {
                    span,
                    reason: "integer literal exceeds proof solver width",
                }),
                _ => Err(LowerError {
                    span,
                    reason: "only integer arithmetic is supported in symbolic runtime proofs",
                }),
            },
            Expr::Path(path) => {
                if let Some(inner_arg) = self.erased_pre_in_len_call(file, expr)
                    && let Some(mut p) = self.lower_tf_place(file, inner_arg, locals)
                {
                    p.is_entry = true;
                    return Ok(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    });
                }
                if let Some((_, intr, val_args)) = self.erased_type_fn_call(file, expr) {
                    if intr == Intrinsic::ProofLen
                        && let [arg] = val_args.as_slice()
                        && let Some(p) = self.lower_tf_place(file, *arg, locals)
                    {
                        return Ok(LinExpr::Pos {
                            atom: ProofAtom::Len(p),
                            offset: 0,
                        });
                    }
                    if intr == Intrinsic::Pre
                        && let [arg] = val_args.as_slice()
                        && let Some(mut p) = self.lower_tf_place(file, *arg, locals)
                    {
                        p.is_entry = true;
                        return Ok(LinExpr::Pos {
                            atom: ProofAtom::Val(p),
                            offset: 0,
                        });
                    }
                }
                let Some(id) = self.resolve(path.span) else {
                    return Err(LowerError {
                        span,
                        reason: "unresolved identifier in proof type function",
                    });
                };
                if let Some(local) = locals.get(&id) {
                    return match local {
                        TfLocal::Place(p) => Ok(LinExpr::Pos {
                            atom: ProofAtom::Val(p.clone()),
                            offset: 0,
                        }),
                        TfLocal::Lin(l) => Ok(l.clone()),
                        TfLocal::Pred(_)
                        | TfLocal::Const(_)
                        | TfLocal::FloatPlace(_)
                        | TfLocal::Range { .. }
                        | TfLocal::TypeFnRef(_)
                        | TfLocal::Closure(..)
                        | TfLocal::Type(_) => Err(LowerError {
                            span,
                            reason: "non-integer value used in integer expression",
                        }),
                    };
                }
                if let Some(Value::Int(n)) = self.static_constant_value(id)
                    && let Some(c) = n.to_i128()
                {
                    return Ok(LinExpr::Const(c));
                }
                Err(LowerError {
                    span,
                    reason: "unsupported identifier in proof type function",
                })
            }
            Expr::Member { safe: false, .. } | Expr::Raw { safe: false, .. } => {
                let p = self.lower_tf_place(file, expr, locals).ok_or(LowerError {
                    span,
                    reason: "unsupported field access in proof type function",
                })?;
                Ok(LinExpr::Pos {
                    atom: ProofAtom::Val(p),
                    offset: 0,
                })
            }
            Expr::Call { callee, args } => {
                if let Some(Value::Int(n)) = self.staging.static_values.get(&span)
                    && let Some(c) = n.to_i128()
                {
                    return Ok(LinExpr::Const(c));
                }
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && let Some(id) = self.resolve(path.span)
                    && self.hir.intrinsic(id) == Some(Intrinsic::ProofLen)
                    && let [arg] = args.as_slice()
                    && let Some(p) = self.lower_tf_place(file, arg.value, locals)
                {
                    return Ok(LinExpr::Pos {
                        atom: ProofAtom::Len(p),
                        offset: 0,
                    });
                }
                Err(LowerError {
                    span,
                    reason: "call expression is outside the decidable symbolic proof fragment",
                })
            }
            Expr::Unary { op, value } if op.value == "-" => self
                .lower_tf_lin(file, *value, locals)?
                .neg()
                .ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                }),
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                let l = self.lower_tf_lin(file, *left, locals)?;
                let r = self.lower_tf_lin(file, *right, locals)?;
                let combined = if op.value == "+" { l.add(r) } else { l.sub(r) };
                combined.ok_or(LowerError {
                    span,
                    reason: "arithmetic overflow in proof expression",
                })
            }
            Expr::Binary { op, left, right } if op.value == "*" => {
                let l = self.lower_tf_lin(file, *left, locals)?;
                let r = self.lower_tf_lin(file, *right, locals)?;
                let scaled = match (l, r) {
                    (LinExpr::Const(c), other) | (other, LinExpr::Const(c)) => other.scale(c),
                    _ => None,
                };
                scaled.ok_or(LowerError {
                    span,
                    reason: "non-linear multiplication is outside the decidable symbolic proof fragment",
                })
            }
            _ => Err(LowerError {
                span,
                reason: "non-linear arithmetic is outside the decidable symbolic proof fragment",
            }),
        }
    }
}
