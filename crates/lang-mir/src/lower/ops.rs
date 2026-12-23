use super::*;

impl Builder<'_, '_> {
    pub(super) fn assign(
        &mut self,
        left: TirExprId,
        op: TirAssignOp,
        right: TirExprId,
        proved_small_shift: bool,
        span: Span,
    ) -> Result<Register> {
        let node = self.tir().expr(left);
        let target = match &node.kind {
            TirExpr::Path { def, .. } => {
                let slot =
                    def.ok_or_else(|| self.unsupported(node.span, "unresolved local assignment"))?;
                Destination::Local(slot)
            }
            TirExpr::Member { base, member } => {
                let base_ty = self.tir().expr(*base).ty.as_ref();
                let base_reg = self.expr(*base)?;
                if let TirMember::Name(name) = member
                    && let Some((slot, is_f64)) = self.record_field_info(base_ty, name)
                {
                    Destination::RecordField(base_reg, slot, is_f64)
                } else {
                    Destination::Object(base_reg, self.member_key(member)?)
                }
            }
            TirExpr::Index { base, index } => {
                let is_f64_arr = self.is_f64_array_expr(*base);
                let is_arr = self.is_generic_array_expr(*base);
                let proved = self.global.typed.proofs.proved_ops.contains(&node.span);
                let base_reg = self.expr(*base)?;
                let idx_reg = self.expr(*index)?;
                if is_f64_arr {
                    Destination::FloatArrayElement(base_reg, idx_reg, proved)
                } else if is_arr {
                    Destination::ArrayElement(base_reg, idx_reg, proved)
                } else {
                    Destination::Object(base_reg, idx_reg)
                }
            }
            _ => return Err(self.unsupported(node.span, "non-addressable assignment")),
        };
        let current = match op {
            TirAssignOp::Assign => None,
            TirAssignOp::Compound(_) => Some(match target {
                Destination::Local(slot) => self.read(slot, node.span)?,
                Destination::RecordField(base, slot, true) => {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    let raw = self.runtime(RuntimeOp::RecordGetF64, vec![base, idx]);
                    self.instruction(Instruction::BoxF64(raw))
                }
                Destination::RecordField(base, slot, false) => {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    self.runtime(RuntimeOp::RecordGet, vec![base, idx])
                }
                Destination::FloatArrayElement(base, idx, proved) => {
                    let op = if proved {
                        RuntimeOp::F64ArrayGetProved
                    } else {
                        RuntimeOp::F64ArrayGet
                    };
                    let raw = self.runtime(op, vec![base, idx]);
                    self.instruction(Instruction::BoxF64(raw))
                }
                Destination::ArrayElement(base, idx, proved) => {
                    let op = if proved {
                        RuntimeOp::ArrayGetProved
                    } else {
                        RuntimeOp::ArrayGet
                    };
                    self.runtime(op, vec![base, idx])
                }
                Destination::Object(base, key) => self.runtime(RuntimeOp::Load, vec![base, key]),
            }),
        };
        let lhs_is_f64 = self.is_f64_expr(left);
        let mut right = self.expr(right)?;
        if let (Some(current), TirAssignOp::Compound(bop)) = (current, op) {
            let token = bop.token();
            right = if lhs_is_f64 && let Some(fop) = FloatBinOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF64(current));
                let b = self.instruction(Instruction::UnboxF64(right));
                let res = self.instruction(Instruction::FloatBinOp {
                    op: fop,
                    left: a,
                    right: b,
                });
                self.instruction(Instruction::BoxF64(res))
            } else if lhs_is_f64 && bop == TirBinaryOp::Rem {
                let a = self.instruction(Instruction::UnboxF64(current));
                let b = self.instruction(Instruction::UnboxF64(right));
                let res = self.runtime(RuntimeOp::F64RemRaw, vec![a, b]);
                self.instruction(Instruction::BoxF64(res))
            } else if let Some(iop) = IntBinOp::from_token(token)
                && (iop != IntBinOp::Shl || proved_small_shift)
            {
                self.instruction(Instruction::IntBinOp {
                    op: iop,
                    left: current,
                    right,
                })
            } else {
                let op = ManagedInt
                    .binary(token)
                    .ok_or_else(|| self.unsupported(span, "compound operator"))?;
                self.runtime(op, vec![current, right])
            };
        }
        match target {
            Destination::Local(slot) => {
                if self.global.is_boxed(slot)
                    && let Some(&cell) = self.locals.get(&slot)
                {
                    let key = self.integer("0");
                    self.runtime(RuntimeOp::Store, vec![cell, key, right]);
                } else {
                    self.locals.insert(slot, right);
                }
            }
            Destination::RecordField(base, slot, true) => {
                let idx = self.instruction(Instruction::RawU64(slot as u64));
                let raw = self.instruction(Instruction::UnboxF64(right));
                self.runtime(RuntimeOp::RecordSetF64, vec![base, idx, raw]);
            }
            Destination::RecordField(base, slot, false) => {
                let idx = self.instruction(Instruction::RawU64(slot as u64));
                self.runtime(RuntimeOp::RecordSet, vec![base, idx, right]);
            }
            Destination::FloatArrayElement(base, idx, proved) => {
                let raw = self.instruction(Instruction::UnboxF64(right));
                let op = if proved {
                    RuntimeOp::F64ArraySetProved
                } else {
                    RuntimeOp::F64ArraySet
                };
                self.runtime(op, vec![base, idx, raw]);
            }
            Destination::ArrayElement(base, idx, proved) => {
                let op = if proved {
                    RuntimeOp::ArraySetProved
                } else {
                    RuntimeOp::ArraySet
                };
                self.runtime(op, vec![base, idx, right]);
            }
            Destination::Object(base, key) => {
                self.runtime(RuntimeOp::Store, vec![base, key, right]);
            }
        }
        Ok(self.unit())
    }

    pub(super) fn binary(
        &mut self,
        bop: TirBinaryOp,
        left: TirExprId,
        right: TirExprId,
        proved_small_shift: bool,
        span: Span,
    ) -> Result<Register> {
        if matches!(bop, TirBinaryOp::Eq | TirBinaryOp::Ne)
            && let (Some(Value::Type(left)), Some(Value::Type(right))) =
                (self.static_expr(left), self.static_expr(right))
        {
            return Ok(self.boolean((left == right) == (bop == TirBinaryOp::Eq)));
        }
        if matches!(
            bop,
            TirBinaryOp::And | TirBinaryOp::Or | TirBinaryOp::Coalesce
        ) {
            return self.short_circuit(left, right, bop);
        }
        let token = bop.token();
        let is_f64 = self.is_f64_expr(left);
        let left = self.expr(left)?;
        let right = self.expr(right)?;
        if is_f64 {
            if let Some(op) = FloatBinOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF64(left));
                let b = self.instruction(Instruction::UnboxF64(right));
                let res = self.instruction(Instruction::FloatBinOp {
                    op,
                    left: a,
                    right: b,
                });
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            if bop == TirBinaryOp::Rem {
                let a = self.instruction(Instruction::UnboxF64(left));
                let b = self.instruction(Instruction::UnboxF64(right));
                let res = self.runtime(RuntimeOp::F64RemRaw, vec![a, b]);
                return Ok(self.instruction(Instruction::BoxF64(res)));
            }
            if let Some(op) = FloatCmpOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF64(left));
                let b = self.instruction(Instruction::UnboxF64(right));
                return Ok(self.instruction(Instruction::FloatCmp {
                    op,
                    left: a,
                    right: b,
                }));
            }
        }
        if let Some(op) = IntBinOp::from_token(token)
            && (op != IntBinOp::Shl || proved_small_shift)
        {
            return Ok(self.instruction(Instruction::IntBinOp { op, left, right }));
        }
        let name = ManagedInt
            .binary(token)
            .ok_or_else(|| self.unsupported(span, "binary operator"))?;
        Ok(self.runtime(name, vec![left, right]))
    }

    pub(super) fn in_range(
        &mut self,
        value: TirExprId,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    ) -> Result<Register> {
        let lhs = self.expr(value)?;
        match (start, end) {
            (Some(lo), Some(hi)) => {
                let lo_reg = self.expr(lo)?;
                let ge = self.instruction(Instruction::IntBinOp {
                    op: IntBinOp::Ge,
                    left: lhs,
                    right: lo_reg,
                });
                let names: Vec<_> = self.locals.keys().copied().collect();
                let rhs = self.block(0);
                let early = self.block(0);
                let join = self.block(1 + names.len());
                self.terminate(Terminator::Branch {
                    condition: ge,
                    yes: rhs,
                    no: early,
                });
                self.current = Some(early);
                let false_val = self.boolean(false);
                self.join_with(join, &names, false_val);
                self.current = Some(rhs);
                let hi_reg = self.expr(hi)?;
                let hi_cmp = self.instruction(Instruction::IntBinOp {
                    op: if inclusive {
                        IntBinOp::Le
                    } else {
                        IntBinOp::Lt
                    },
                    left: lhs,
                    right: hi_reg,
                });
                self.join_with(join, &names, hi_cmp);
                Ok(self.join_result(join, &names))
            }
            (Some(lo), None) => {
                let lo_reg = self.expr(lo)?;
                Ok(self.instruction(Instruction::IntBinOp {
                    op: IntBinOp::Ge,
                    left: lhs,
                    right: lo_reg,
                }))
            }
            (None, Some(hi)) => {
                let hi_reg = self.expr(hi)?;
                Ok(self.instruction(Instruction::IntBinOp {
                    op: if inclusive {
                        IntBinOp::Le
                    } else {
                        IntBinOp::Lt
                    },
                    left: lhs,
                    right: hi_reg,
                }))
            }
            (None, None) => Ok(self.boolean(true)),
        }
    }

    pub(super) fn in_expr(&mut self, value: TirExprId, target_expr: TirExprId) -> Result<Register> {
        if let (Some(Value::Type(lhs)), Some(Value::Type(rhs))) =
            (self.static_expr(value), self.static_expr(target_expr))
        {
            let matched = match rhs.as_ref() {
                ty::Ty::Domain(members) => members.iter().any(|m| m == lhs.as_ref()),
                other => lhs.as_ref() == other,
            };
            return Ok(self.boolean(matched));
        }
        let key = self.expr(value)?;
        let container = self.expr(target_expr)?;
        Ok(self.runtime(RuntimeOp::MapContains, vec![container, key]))
    }

    fn short_circuit(
        &mut self,
        left: TirExprId,
        right: TirExprId,
        op: TirBinaryOp,
    ) -> Result<Register> {
        if matches!(op, TirBinaryOp::And | TirBinaryOp::Or)
            && let Some(Value::Bool(value)) = self.static_expr(left)
        {
            return if value == (op == TirBinaryOp::And) {
                self.expr(right)
            } else {
                Ok(self.boolean(value))
            };
        }
        let value = self.expr(left)?;
        let names: Vec<_> = self.locals.keys().copied().collect();
        let rhs = self.block(0);
        let early = self.block(0);
        let join = self.block(1 + names.len());
        let (condition, yes, no) = match op {
            TirBinaryOp::Coalesce => (self.is_tag(value, "None", true), rhs, early),
            TirBinaryOp::And => (value, rhs, early),
            _ => (value, early, rhs),
        };
        self.terminate(Terminator::Branch { condition, yes, no });
        self.current = Some(early);
        let early_value = if op == TirBinaryOp::Coalesce {
            let zero = self.integer("0");
            self.runtime(RuntimeOp::Load, vec![value, zero])
        } else {
            value
        };
        self.join_with(join, &names, early_value);
        self.current = Some(rhs);
        let right = self.expr(right)?;
        self.join_with(join, &names, right);
        Ok(self.join_result(join, &names))
    }

    pub(super) fn slice_range(
        &mut self,
        base: Register,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
        safe: bool,
    ) -> Result<Register> {
        let start = if let Some(start) = start {
            self.expr(start)?
        } else {
            self.unit()
        };
        let end = if let Some(end) = end {
            self.expr(end)?
        } else {
            self.unit()
        };
        let inclusive = self.boolean(inclusive);
        Ok(self.runtime(
            if safe {
                RuntimeOp::SafeSlice
            } else {
                RuntimeOp::Slice
            },
            vec![base, start, end, inclusive],
        ))
    }

    pub(super) fn index_elem(
        &mut self,
        base: Register,
        index: TirExprId,
        safe: bool,
        is_f64_arr: bool,
        is_arr: bool,
        proved: bool,
    ) -> Result<Register> {
        let key = self.expr(index)?;
        if !safe && is_f64_arr {
            let op = if proved {
                RuntimeOp::F64ArrayGetProved
            } else {
                RuntimeOp::F64ArrayGet
            };
            let raw = self.runtime(op, vec![base, key]);
            return Ok(self.instruction(Instruction::BoxF64(raw)));
        }
        if !safe && is_arr {
            let op = if proved {
                RuntimeOp::ArrayGetProved
            } else {
                RuntimeOp::ArrayGet
            };
            return Ok(self.runtime(op, vec![base, key]));
        }
        Ok(self.runtime(
            if safe {
                RuntimeOp::SafeLoad
            } else {
                RuntimeOp::Load
            },
            vec![base, key],
        ))
    }

    pub(super) fn navigation(
        &mut self,
        base: TirExprId,
        steps: &[TirNavStep],
        span: Span,
    ) -> Result<Register> {
        let mut receiver = self.tir().expr(base).ty.as_ref();
        let mut value = self.collection(base)?;
        let names: Vec<_> = self.locals.keys().copied().collect();
        let join = self.block(1 + names.len());
        let mut last_was_safe_index_on_non_option = false;
        for step in steps {
            last_was_safe_index_on_non_option = false;
            match step {
                TirNavStep::Member {
                    safe,
                    member,
                    ty: step_ty,
                    ..
                } => {
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                    if !*safe
                        && let TirMember::Name(name) = member
                        && let Some((slot, is_f64)) = self.record_field_info(receiver, name)
                    {
                        let idx = self.instruction(Instruction::RawU64(slot as u64));
                        value = if is_f64 {
                            let raw = self.runtime(RuntimeOp::RecordGetF64, vec![value, idx]);
                            self.instruction(Instruction::BoxF64(raw))
                        } else {
                            self.runtime(RuntimeOp::RecordGet, vec![value, idx])
                        };
                    } else {
                        let key = self.member_key(member)?;
                        value = self.runtime(RuntimeOp::Load, vec![value, key]);
                    }
                    receiver = step_ty.as_ref();
                }
                TirNavStep::Raw {
                    safe, ty: step_ty, ..
                } => {
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                    receiver = step_ty.as_ref();
                }
                TirNavStep::Index {
                    safe,
                    index,
                    ty: step_ty,
                    span: step_span,
                } => {
                    let is_f64_arr = !*safe && self.is_f64_array_ty(receiver);
                    let is_arr = !*safe && self.is_generic_array_ty(receiver);
                    let proved = !*safe && self.global.typed.proofs.proved_ops.contains(step_span);
                    if *safe {
                        if receiver
                            .is_some_and(|ty| self.concrete(ty).is_option(&self.global.typed.hir))
                        {
                            value = self.navigation_payload(value, join, &names);
                        } else {
                            last_was_safe_index_on_non_option = true;
                        }
                    }
                    value = self.index_elem(value, *index, *safe, is_f64_arr, is_arr, proved)?;
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                    receiver = step_ty.as_ref();
                }
                TirNavStep::Slice {
                    safe,
                    start,
                    end,
                    inclusive,
                    span: step_span,
                } => {
                    if *safe {
                        if receiver
                            .is_some_and(|ty| self.concrete(ty).is_option(&self.global.typed.hir))
                        {
                            value = self.navigation_payload(value, join, &names);
                        } else {
                            last_was_safe_index_on_non_option = true;
                        }
                    }
                    value = self.slice_range(value, *start, *end, *inclusive, *safe)?;
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                    receiver = self.global.typed.navigation_values.get(step_span);
                }
            }
        }
        if last_was_safe_index_on_non_option
            || !self
                .global
                .typed
                .navigation_values
                .get(&span)
                .is_some_and(|ty| self.concrete(ty).is_option(&self.global.typed.hir))
        {
            value = self.tag("Some", vec![value]);
        }
        self.join_with(join, &names, value);
        Ok(self.join_result(join, &names))
    }

    pub(super) fn navigation_payload(
        &mut self,
        option: Register,
        join: BlockId,
        names: &[DefinitionId],
    ) -> Register {
        let condition = self.is_tag(option, "None", true);
        let missing = self.block(0);
        let present = self.block(0);
        self.terminate(Terminator::Branch {
            condition,
            yes: missing,
            no: present,
        });
        self.current = Some(missing);
        self.join_with(join, names, option);
        self.current = Some(present);
        let zero = self.integer("0");
        self.runtime(RuntimeOp::Load, vec![option, zero])
    }

    pub(super) fn static_expr(&self, expr: TirExprId) -> Option<Value> {
        let node = self.tir().expr(expr);
        if let Ok(Some(value)) =
            self.global
                .typed
                .static_value(node.span, &self.statics, &self.types)
        {
            return Some(value);
        }
        match &node.kind {
            TirExpr::Lit(val) => Some(val.clone()),
            TirExpr::Binary {
                op: op @ (TirBinaryOp::Eq | TirBinaryOp::Ne),
                left,
                right,
                ..
            } => {
                let (Value::Type(left), Value::Type(right)) =
                    (self.static_expr(*left)?, self.static_expr(*right)?)
                else {
                    return None;
                };
                Some(Value::Bool((left == right) == (*op == TirBinaryOp::Eq)))
            }
            TirExpr::InExpr { value, target } => {
                let (Value::Type(lhs), Value::Type(rhs)) =
                    (self.static_expr(*value)?, self.static_expr(*target)?)
                else {
                    return None;
                };
                let matched = match rhs.as_ref() {
                    ty::Ty::Domain(members) => members.iter().any(|m| m == lhs.as_ref()),
                    other => lhs.as_ref() == other,
                };
                Some(Value::Bool(matched))
            }
            TirExpr::Quote(quoted_ty) => quoted_ty
                .as_ref()
                .map(|ty| Value::Type(Box::new(self.concrete(ty)))),
            TirExpr::Path { def: Some(id), .. } => {
                if let Some(value) = self.statics.get(id) {
                    return Some(value.clone());
                }
                self.tir().meta_consts.get(id).cloned()
            }
            TirExpr::Binary {
                op, left, right, ..
            } => {
                let left = self.static_expr(*left)?;
                let right = self.static_expr(*right)?;
                ty::arithmetic(op.token(), left, right).ok()
            }
            TirExpr::Unary {
                op: TirUnaryOp::Not,
                value,
            } => match self.static_expr(*value)? {
                Value::Bool(value) => Some(Value::Bool(!value)),
                _ => None,
            },
            _ => None,
        }
    }
}

enum Destination {
    Local(lang_hir::DefinitionId),
    RecordField(Register, usize, bool),
    FloatArrayElement(Register, Register, bool),
    ArrayElement(Register, Register, bool),
    Object(Register, Register),
}
