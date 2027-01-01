//! Structural equality on the strict C target. Stack composites have distinct
//! addresses even when their values are equal. Check tags before loading a
//! payload, then compare fields using the representation of each leaf.

use super::*;

#[derive(PartialEq, Eq)]
pub(super) enum FlatEquality {
    Word(MirTy),
    F32,
    F64,
    RecordF64,
    Record(Vec<Self>),
    Tuple(Vec<Self>),
    Sum(Vec<(String, Vec<Self>)>),
}

impl Builder<'_, '_> {
    pub(super) fn c_equality(&self, left: TirExprId, right: TirExprId) -> Option<FlatEquality> {
        let left = self.comparison_operand_type(left)?;
        if !matches!(
            left.base_ty(),
            Ty::Adt(_) | Ty::Tuple(_) | Ty::Record(_, false)
        ) {
            return None;
        }
        let right = self.comparison_operand_type(right)?;
        // Reuse the ABI check for cycles, open records and non-flat data.
        self.global.typed.flat_sret_bytes(&left)?;
        self.global.typed.flat_sret_bytes(&right)?;
        let layout = self.equality_layout(&left)?;
        // A nominal wrapping a bounded integer may arrive as an erased
        // sum payload. Its declared layout still proves it fits an immediate.
        if !matches!(
            layout,
            FlatEquality::Record(_)
                | FlatEquality::Tuple(_)
                | FlatEquality::Sum(_)
                | FlatEquality::Word(MirTy::SmallInt)
        ) {
            return None;
        }
        (layout == self.equality_layout(&right)?).then_some(layout)
    }

    // Tuple construction normally widens integer literals to int. Recover the
    // literal for this use only, so layout validation can prove its storage
    // without assuming anything about the other operand.
    fn comparison_operand_type(&self, expression: TirExprId) -> Option<Ty> {
        use lang_ty::tir::TirExpr;
        let mut ty = self.expr_ty(expression)?;
        if let Ty::Tuple(members) = &mut ty
            && let TirExpr::Tuple(items) = &self.tir().expr(self.peel_transparent(expression)).kind
            && members.len() == items.len()
        {
            for (member, &item) in members.iter_mut().zip(items) {
                if member.ty == Ty::Int
                    && let TirExpr::Lit(value @ Value::Int(_)) =
                        &self.tir().expr(self.peel_transparent(item)).kind
                {
                    member.ty = Ty::Literal(value.clone());
                }
            }
        }
        Some(ty)
    }

    fn equality_layout(&self, ty: &Ty) -> Option<FlatEquality> {
        use FlatEquality as Eq;
        let ty = self.unwrap_nominal_ty(ty);
        match ty.base_ty() {
            Ty::Unit => Some(Eq::Word(MirTy::Unit)),
            Ty::Bool | Ty::Literal(Value::Bool(_)) => Some(Eq::Word(MirTy::Bool)),
            Ty::Int | Ty::Literal(Value::Int(_)) => {
                Self::fits_small_int(self.ty_int_bounds(Some(&ty)))
                    .then_some(Eq::Word(MirTy::SmallInt))
            }
            Ty::F32 => Some(Eq::F32),
            Ty::F64 => Some(Eq::F64),
            Ty::Record(fields, false) => fields
                .values()
                .map(|field| {
                    if field.ty.erased_base() == Ty::F64 {
                        Some(Eq::RecordF64)
                    } else {
                        self.equality_layout(&field.ty)
                    }
                })
                .collect::<Option<_>>()
                .map(Eq::Record),
            Ty::Tuple(fields) => fields
                .iter()
                .map(|f| self.equality_layout(&f.ty))
                .collect::<Option<_>>()
                .map(Eq::Tuple),
            Ty::Adt(adt) if self.global.typed.is_pure_tag_sum_adt(adt) => {
                Some(Eq::Word(MirTy::Unit))
            }
            Ty::Adt(adt) if adt.kind == ty::AdtKind::Sum => {
                let variants = self.global.typed.sum_variants_instantiated(adt)?;
                variants
                    .into_iter()
                    .map(|(name, payload)| {
                        let fields = payload
                            .iter()
                            .map(|f| self.equality_layout(f))
                            .collect::<Option<_>>()?;
                        Some((name, fields))
                    })
                    .collect::<Option<_>>()
                    .map(Eq::Sum)
            }
            _ => None,
        }
    }

    pub(super) fn compare_flat_values(
        &mut self,
        layout: &FlatEquality,
        left: Register,
        right: Register,
        equal: bool,
    ) -> Register {
        if matches!(layout, FlatEquality::Word(MirTy::SmallInt)) {
            // Refine this use without retagging registers used on other paths.
            let left = self.instruction(Instruction::RefineSmallInt(left));
            let right = self.instruction(Instruction::RefineSmallInt(right));
            return self.instruction(Instruction::IntBinOp {
                op: if equal { IntBinOp::Eq } else { IntBinOp::Ne },
                left,
                right,
            });
        }
        let yes = self.block(0);
        let no = self.block(0);
        let join = self.block(1);
        self.branch_if_equal(layout, left, right, yes, no);
        for (block, result) in [(yes, equal), (no, !equal)] {
            self.current = Some(block);
            let value = self.boolean(result);
            self.terminate(Terminator::Jump(join, vec![value]));
        }
        self.join_result(join, &[])
    }

    fn branch_if_equal(
        &mut self,
        layout: &FlatEquality,
        left: Register,
        right: Register,
        yes: BlockId,
        no: BlockId,
    ) {
        use FlatEquality as Eq;
        let condition = match layout {
            Eq::Word(ty) => {
                // The field accessors return erased words. Both layouts above
                // must establish the same immediate representation.
                for reg in [left, right] {
                    if let Some(slot) = self.function.reg_types.get_mut(reg.0)
                        && *slot == MirTy::Any
                    {
                        *slot = *ty;
                    }
                }
                self.instruction(Instruction::IntBinOp {
                    op: IntBinOp::Eq,
                    left,
                    right,
                })
            }
            Eq::F32 => {
                let left = self.instruction(Instruction::UnboxF32(left));
                let right = self.instruction(Instruction::UnboxF32(right));
                self.instruction(Instruction::F32Cmp {
                    op: FloatCmpOp::Eq,
                    left,
                    right,
                })
            }
            Eq::F64 | Eq::RecordF64 => {
                let mut raw = |reg| {
                    if matches!(layout, Eq::RecordF64) {
                        reg
                    } else {
                        self.instruction(Instruction::UnboxF64(reg))
                    }
                };
                let left = raw(left);
                let right = raw(right);
                self.instruction(Instruction::FloatCmp {
                    op: FloatCmpOp::Eq,
                    left,
                    right,
                })
            }
            Eq::Tuple(fields) | Eq::Record(fields) => {
                return self.compare_fields(
                    fields,
                    (left, right),
                    matches!(layout, Eq::Record(_)),
                    yes,
                    no,
                );
            }
            Eq::Sum(variants) => {
                for (name, payload) in variants {
                    let check_right = self.block(0);
                    let next = self.block(0);
                    let condition = self.is_tag(left, name, payload.is_empty());
                    self.terminate(Terminator::Branch {
                        condition,
                        yes: check_right,
                        no: next,
                    });
                    self.current = Some(check_right);
                    let fields = self.block(0);
                    let condition = self.is_tag(right, name, payload.is_empty());
                    self.terminate(Terminator::Branch {
                        condition,
                        yes: fields,
                        no,
                    });
                    self.current = Some(fields);
                    self.compare_fields(payload, (left, right), false, yes, no);
                    self.current = Some(next);
                }
                self.terminate(Terminator::Jump(no, Vec::new()));
                return;
            }
        };
        self.terminate(Terminator::Branch { condition, yes, no });
    }

    fn compare_fields(
        &mut self,
        fields: &[FlatEquality],
        (left, right): (Register, Register),
        record: bool,
        yes: BlockId,
        no: BlockId,
    ) {
        for (index, field) in fields.iter().enumerate() {
            let (op, key) = if record {
                let get = if matches!(field, FlatEquality::RecordF64) {
                    RuntimeOp::RecordGetF64
                } else {
                    RuntimeOp::RecordGet
                };
                (get, self.instruction(Instruction::RawU64(index as u64)))
            } else {
                (RuntimeOp::Load, self.integer(&index.to_string()))
            };
            let a = self.runtime(op, vec![left, key]);
            let b = self.runtime(op, vec![right, key]);
            let next = self.block(0);
            self.branch_if_equal(field, a, b, next, no);
            self.current = Some(next);
        }
        self.terminate(Terminator::Jump(yes, Vec::new()));
    }
}
