use super::*;

pub(super) enum IndexElemTarget {
    SysBuf(SysBufElemKind),
    FloatArray,
    Raw64Array(crate::StackArrayElem),
    Array,
    Generic,
}

impl IndexElemTarget {
    pub(super) fn from_flags(
        sys_buf: Option<SysBufElemKind>,
        is_f64_arr: bool,
        raw64_arr: Option<crate::StackArrayElem>,
        is_arr: bool,
    ) -> Self {
        if let Some(kind) = sys_buf {
            Self::SysBuf(kind)
        } else if is_f64_arr {
            Self::FloatArray
        } else if let Some(elem) = raw64_arr {
            Self::Raw64Array(elem)
        } else if is_arr {
            Self::Array
        } else {
            Self::Generic
        }
    }
}

impl Builder<'_, '_> {
    pub(super) fn assign(
        &mut self,
        left: TirExprId,
        op: TirAssignOp,
        right: TirExprId,
        proved_small_shift: bool,
        span: Span,
    ) -> Result<Register> {
        let left = self.peel_transparent(left);
        let node = self.tir().expr(left);
        let target = match &node.kind {
            TirExpr::Path { def, .. } => {
                let slot =
                    def.ok_or_else(|| self.unsupported(node.span, "unresolved local assignment"))?;
                Destination::Local(slot)
            }
            TirExpr::Member { base, member } => {
                let base_ty = self.expr_ty(*base);
                let base_reg = self.expr(*base)?;
                if let TirMember::Name(name) = member
                    && let Some((slot, is_f64)) = self.record_field_info(base_ty.as_ref(), name)
                {
                    Destination::RecordField(base_reg, slot, is_f64)
                } else {
                    Destination::Object(base_reg, self.member_key(member)?)
                }
            }
            TirExpr::Index { base, index } => {
                let sys_buf = self.sys_buf_elem_kind_expr(*base);
                let is_f64_arr = self.is_f64_array_expr(*base);
                let raw64_arr = self.raw64_array_elem_expr(*base);
                let is_arr = self.is_generic_array_expr(*base);
                let proved = self.global.typed.proofs.proved_ops.contains(&node.span);
                let base_reg = self.expr(*base)?;
                let idx_reg = self.expr(*index)?;
                if let Some(kind) = sys_buf {
                    // Direct literal write `buf[i] = .{ ... }` / `buf[i] = Nom::(.{ ... })`
                    // stores field words directly into the buffer with zero record allocation.
                    if op == TirAssignOp::Assign
                        && let SysBufElemKind::FlatRecord(ref field_spec) = kind
                    {
                        let mut rhs_inner = right;
                        loop {
                            match &self.tir().expr(rhs_inner).kind {
                                TirExpr::Wrap { args, .. } => {
                                    if let [single] = args.as_slice() {
                                        rhs_inner = *single;
                                    } else {
                                        break;
                                    }
                                }
                                TirExpr::Transparent(inner) => {
                                    rhs_inner = *inner;
                                }
                                _ => break,
                            }
                        }
                        if let TirExpr::Record {
                            fields: lit_fields,
                            spread: None,
                            defaults_def,
                        } = &self.tir().expr(rhs_inner).kind
                        {
                            let lit_fields = lit_fields.clone();
                            let defaults_def = *defaults_def;
                            let mut provided = BTreeMap::new();
                            for field in &lit_fields {
                                provided.insert(field.name.clone(), self.expr(field.value)?);
                            }
                            if let Some(def) = defaults_def {
                                self.defaults(def, &mut provided)?;
                            }
                            for (slot, (name, is_f64)) in field_spec.iter().enumerate() {
                                if let Some(&val) = provided.get(name) {
                                    let word = if *is_f64 {
                                        let raw = self.instruction(Instruction::UnboxF64(val));
                                        self.instruction(Instruction::BitcastF64ToU64(raw))
                                    } else {
                                        val
                                    };
                                    let word_idx =
                                        self.instruction(Instruction::RawU64(slot as u64));
                                    self.runtime(
                                        RuntimeOp::SysBufSetWord,
                                        vec![base_reg, idx_reg, word_idx, word],
                                    );
                                }
                            }
                            return Ok(self.unit());
                        }
                    }
                    let buf_mode = match kind {
                        SysBufElemKind::F64 => SysBufStoreMode::F64,
                        SysBufElemKind::RawU64 => SysBufStoreMode::RawU64,
                        SysBufElemKind::RawI64 => SysBufStoreMode::RawI64,
                        SysBufElemKind::Scalar | SysBufElemKind::FlatRecord(_) => {
                            SysBufStoreMode::Value
                        }
                    };
                    Destination::SysBufElement(base_reg, idx_reg, buf_mode)
                } else if is_f64_arr {
                    Destination::FloatArrayElement(base_reg, idx_reg, proved)
                } else if let Some(elem) = raw64_arr {
                    Destination::Raw64ArrayElement(base_reg, idx_reg, elem, proved)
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
                Destination::SysBufElement(base, idx, SysBufStoreMode::F64) => {
                    let raw = self.runtime(RuntimeOp::SysBufGetF64, vec![base, idx]);
                    self.instruction(Instruction::BoxF64(raw))
                }
                Destination::SysBufElement(base, idx, SysBufStoreMode::RawU64) => {
                    let raw = self.runtime(RuntimeOp::SysBufGet, vec![base, idx]);
                    if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                        *slot = MirTy::IntU64;
                    }
                    self.instruction(Instruction::BoxU64(raw))
                }
                Destination::SysBufElement(base, idx, SysBufStoreMode::RawI64) => {
                    let raw = self.runtime(RuntimeOp::SysBufGet, vec![base, idx]);
                    if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                        *slot = MirTy::IntI64;
                    }
                    self.instruction(Instruction::BoxI64(raw))
                }
                Destination::SysBufElement(base, idx, SysBufStoreMode::Value) => {
                    self.runtime(RuntimeOp::SysBufGet, vec![base, idx])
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
                Destination::Raw64ArrayElement(base, idx, elem, proved) => {
                    let op = if proved {
                        RuntimeOp::Raw64ArrayGetProved
                    } else {
                        RuntimeOp::Raw64ArrayGet
                    };
                    let raw = self.runtime(op, vec![base, idx]);
                    match elem {
                        crate::StackArrayElem::I64 => {
                            if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                                *slot = MirTy::IntI64;
                            }
                            self.instruction(Instruction::BoxI64(raw))
                        }
                        _ => {
                            if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                                *slot = MirTy::IntU64;
                            }
                            self.instruction(Instruction::BoxU64(raw))
                        }
                    }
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
        let lhs_is_f32 = self.is_f32_expr(left);
        let lhs_is_int = self
            .tir()
            .expr(left)
            .ty
            .as_ref()
            .is_some_and(|t| self.concrete(t).erased_base() == Ty::Int);
        let lhs_bounds = self.expr_int_bounds_of(left);
        let rhs_bounds = self.expr_int_bounds_of(right);
        let assign_res_bounds = self
            .global
            .typed
            .proofs
            .expr_int_bounds
            .get(&span)
            .copied()
            .or_else(|| self.ty_int_bounds(self.expr_ty(left).as_ref()));
        let lhs_prefer_i64 = self.expr_prefers_i64(left);
        let rhs_prefer_i64 = self.expr_prefers_i64(right);
        let mut right = self.expr(right)?;
        if let (Some(current), TirAssignOp::Compound(bop)) = (current, op) {
            let token = bop.token();
            let narrow_int = if lhs_is_int && let Some(iop) = IntBinOp::from_token(token) {
                const SMALL_MIN: i128 = -(1i128 << 62);
                const SMALL_MAX: i128 = (1i128 << 62) - 1;
                let fits_smi = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= SMALL_MIN && hi <= SMALL_MAX)
                };
                let fits_u32 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= 0 && hi <= u32::MAX as i128)
                };
                let fits_i32 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= i32::MIN as i128 && hi <= i32::MAX as i128)
                };
                let fits_u64 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= 0 && hi <= u64::MAX as i128)
                };
                let fits_i64 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
                };
                let shift32_ok = !matches!(iop, IntBinOp::Shl | IntBinOp::Shr)
                    || rhs_bounds.is_some_and(|(lo, hi)| lo >= 0 && hi <= 31);
                let shift64_ok = !matches!(iop, IntBinOp::Shl | IntBinOp::Shr)
                    || rhs_bounds.is_some_and(|(lo, hi)| lo >= 0 && hi <= 63);
                let div_nonzero = !matches!(iop, IntBinOp::Div | IntBinOp::Rem)
                    || rhs_bounds.is_some_and(|(lo, hi)| lo > 0 || hi < 0);
                let i32_div_safe = !matches!(iop, IntBinOp::Div | IntBinOp::Rem)
                    || lhs_bounds.is_some_and(|(lo, _)| lo > i32::MIN as i128)
                    || rhs_bounds.is_some_and(|(lo, hi)| lo > -1 || hi < -1);
                let i64_div_safe = !matches!(iop, IntBinOp::Div | IntBinOp::Rem)
                    || lhs_bounds.is_some_and(|(lo, _)| lo > i64::MIN as i128)
                    || rhs_bounds.is_some_and(|(lo, hi)| lo > -1 || hi < -1);
                let all_smi =
                    fits_smi(lhs_bounds) && fits_smi(rhs_bounds) && fits_smi(assign_res_bounds);
                let prefer_i64 = lhs_prefer_i64
                    || rhs_prefer_i64
                    || self.reg_is_boxed_i64(current)
                    || self.reg_is_boxed_i64(right);
                if self.global.target.is_c()
                    && shift32_ok
                    && div_nonzero
                    && fits_u32(lhs_bounds)
                    && fits_u32(rhs_bounds)
                    && fits_u32(assign_res_bounds)
                {
                    let a = self.instruction(Instruction::UnboxU32(current));
                    let b = self.instruction(Instruction::UnboxU32(right));
                    let raw = self.instruction(Instruction::U32BinOp {
                        op: iop,
                        left: a,
                        right: b,
                    });
                    Some(self.instruction(Instruction::U32ToSmallInt(raw)))
                } else if self.global.target.is_c()
                    && shift32_ok
                    && div_nonzero
                    && i32_div_safe
                    && fits_i32(lhs_bounds)
                    && fits_i32(rhs_bounds)
                    && fits_i32(assign_res_bounds)
                {
                    let a = self.instruction(Instruction::UnboxI32(current));
                    let b = self.instruction(Instruction::UnboxI32(right));
                    let raw = self.instruction(Instruction::I32BinOp {
                        op: iop,
                        left: a,
                        right: b,
                    });
                    Some(self.instruction(Instruction::I32ToSmallInt(raw)))
                } else if !all_smi
                    && shift64_ok
                    && div_nonzero
                    && prefer_i64
                    && i64_div_safe
                    && fits_i64(lhs_bounds)
                    && fits_i64(rhs_bounds)
                    && fits_i64(assign_res_bounds)
                {
                    let a = self.instruction(Instruction::UnboxI64(current));
                    let b = self.instruction(Instruction::UnboxI64(right));
                    let raw = self.instruction(Instruction::I64BinOp {
                        op: iop,
                        left: a,
                        right: b,
                    });
                    if fits_smi(assign_res_bounds) {
                        Some(self.instruction(Instruction::I64ToSmallInt(raw)))
                    } else {
                        Some(self.instruction(Instruction::BoxI64(raw)))
                    }
                } else if !all_smi
                    && shift64_ok
                    && div_nonzero
                    && fits_u64(lhs_bounds)
                    && fits_u64(rhs_bounds)
                    && fits_u64(assign_res_bounds)
                {
                    let a = self.instruction(Instruction::UnboxU64(current));
                    let b = self.instruction(Instruction::UnboxU64(right));
                    let raw = self.instruction(Instruction::U64BinOp {
                        op: iop,
                        left: a,
                        right: b,
                    });
                    if fits_smi(assign_res_bounds) {
                        Some(self.instruction(Instruction::U64ToSmallInt(raw)))
                    } else {
                        Some(self.instruction(Instruction::BoxU64(raw)))
                    }
                } else if !all_smi
                    && shift64_ok
                    && div_nonzero
                    && i64_div_safe
                    && fits_i64(lhs_bounds)
                    && fits_i64(rhs_bounds)
                    && fits_i64(assign_res_bounds)
                {
                    let a = self.instruction(Instruction::UnboxI64(current));
                    let b = self.instruction(Instruction::UnboxI64(right));
                    let raw = self.instruction(Instruction::I64BinOp {
                        op: iop,
                        left: a,
                        right: b,
                    });
                    if fits_smi(assign_res_bounds) {
                        Some(self.instruction(Instruction::I64ToSmallInt(raw)))
                    } else {
                        Some(self.instruction(Instruction::BoxI64(raw)))
                    }
                } else {
                    None
                }
            } else {
                None
            };
            right = if let Some(res) = narrow_int {
                res
            } else if lhs_is_f32 && let Some(fop) = FloatBinOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF32(current));
                let b = self.instruction(Instruction::UnboxF32(right));
                let res = self.instruction(Instruction::F32BinOp {
                    op: fop,
                    left: a,
                    right: b,
                });
                self.instruction(Instruction::BoxF32(res))
            } else if lhs_is_f32 && bop == TirBinaryOp::Rem {
                let a = self.instruction(Instruction::UnboxF32(current));
                let b = self.instruction(Instruction::UnboxF32(right));
                let res = self.runtime(RuntimeOp::F32RemRaw, vec![a, b]);
                self.instruction(Instruction::BoxF32(res))
            } else if lhs_is_f64 && let Some(fop) = FloatBinOp::from_token(token) {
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
                let res = self.instruction(Instruction::IntBinOp {
                    op: iop,
                    left: current,
                    right,
                });
                const SMALL_INT_MIN: i128 = -(1i128 << 62);
                const SMALL_INT_MAX: i128 = (1i128 << 62) - 1;
                if self
                    .global
                    .typed
                    .proofs
                    .expr_int_bounds
                    .get(&span)
                    .is_some_and(|&(lo, hi)| lo >= SMALL_INT_MIN && hi <= SMALL_INT_MAX)
                    && let Some(slot) = self.function.reg_types.get_mut(res.0)
                    && matches!(*slot, MirTy::Any | MirTy::Int)
                {
                    *slot = MirTy::SmallInt;
                }
                res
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
                } else if self.use_stack_flat()
                    && let Some(bytes) = self.flat_def_sret_bytes(slot)
                {
                    let buf = if let Some(&(existing, _)) = self.flat_var_bufs.get(&slot) {
                        existing
                    } else {
                        let fresh =
                            self.instruction_at(BlockId(0), Instruction::StackSretBuf(bytes));
                        self.flat_var_bufs.insert(slot, (fresh, bytes));
                        fresh
                    };
                    // Double-buffer through a scratch slot so self-updates (`x = Outer.{ inner: x.inner }`)
                    // never overwrite `buf` while `sret_copy` is still reading nested pointers from it.
                    let scratch = self.instruction(Instruction::StackSretBuf(bytes));
                    let staged = self.runtime(RuntimeOp::SretCopy, vec![scratch, right]);
                    let copied = self.runtime(RuntimeOp::SretCopy, vec![buf, staged]);
                    self.locals.insert(slot, copied);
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
            Destination::SysBufElement(base, idx, SysBufStoreMode::F64) => {
                let raw = self.instruction(Instruction::UnboxF64(right));
                self.runtime(RuntimeOp::SysBufSetF64, vec![base, idx, raw]);
            }
            Destination::SysBufElement(base, idx, SysBufStoreMode::RawU64) => {
                let raw = self.instruction(Instruction::UnboxU64(right));
                self.runtime(RuntimeOp::SysBufSet, vec![base, idx, raw]);
            }
            Destination::SysBufElement(base, idx, SysBufStoreMode::RawI64) => {
                let raw = self.instruction(Instruction::UnboxI64(right));
                self.runtime(RuntimeOp::SysBufSet, vec![base, idx, raw]);
            }
            Destination::SysBufElement(base, idx, SysBufStoreMode::Value) => {
                self.runtime(RuntimeOp::SysBufSet, vec![base, idx, right]);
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
            Destination::Raw64ArrayElement(base, idx, elem, proved) => {
                let raw = match elem {
                    crate::StackArrayElem::I64 => self.instruction(Instruction::UnboxI64(right)),
                    _ => self.instruction(Instruction::UnboxU64(right)),
                };
                let op = if proved {
                    RuntimeOp::Raw64ArraySetProved
                } else {
                    RuntimeOp::Raw64ArraySet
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
        let is_f32 = self.is_f32_expr(left);
        let is_f64 = self.is_f64_expr(left);
        let left_base = self.expr_ty(left).map(|t| t.erased_base());
        let left_is_int = left_base == Some(Ty::Int);
        let left_is_str_or_bytes = matches!(left_base, Some(Ty::Str | Ty::Bytes));
        let left_bounds = self.expr_int_bounds_of(left);
        let right_bounds = self.expr_int_bounds_of(right);
        let res_bounds = self.global.typed.proofs.expr_int_bounds.get(&span).copied();
        let left_prefer_i64 = self.expr_prefers_i64(left);
        let right_prefer_i64 = self.expr_prefers_i64(right);
        let left_raw64 = self
            .expr_ty(left)
            .is_some_and(|t| self.raw64_int_kind(&t).is_some());
        let right_raw64 = self
            .expr_ty(right)
            .is_some_and(|t| self.raw64_int_kind(&t).is_some());
        let equality =
            if self.global.target.is_c() && matches!(bop, TirBinaryOp::Eq | TirBinaryOp::Ne) {
                self.c_equality(left, right)
            } else {
                None
            };
        let left = self.expr(left)?;
        let right = self.expr(right)?;
        if let Some(layout) = equality {
            return Ok(self.compare_flat_values(&layout, left, right, bop == TirBinaryOp::Eq));
        }
        if left_is_str_or_bytes && matches!(bop, TirBinaryOp::Eq | TirBinaryOp::Ne) {
            let eq = self.runtime(RuntimeOp::BytesEq, vec![left, right]);
            return Ok(if bop == TirBinaryOp::Ne {
                self.instruction(Instruction::BoolNot(eq))
            } else {
                eq
            });
        }
        if left_is_str_or_bytes
            && let Some(op) = match bop {
                TirBinaryOp::Lt => Some(IntBinOp::Lt),
                TirBinaryOp::Le => Some(IntBinOp::Le),
                TirBinaryOp::Gt => Some(IntBinOp::Gt),
                TirBinaryOp::Ge => Some(IntBinOp::Ge),
                _ => None,
            }
        {
            let cmp = self.runtime(RuntimeOp::BytesCmp, vec![left, right]);
            let zero = self.instruction(Instruction::ConstSmallInt(0));
            return Ok(self.instruction(Instruction::IntBinOp {
                op,
                left: cmp,
                right: zero,
            }));
        }
        if is_f32 {
            if let Some(op) = FloatBinOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF32(left));
                let b = self.instruction(Instruction::UnboxF32(right));
                let res = self.instruction(Instruction::F32BinOp {
                    op,
                    left: a,
                    right: b,
                });
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            if bop == TirBinaryOp::Rem {
                let a = self.instruction(Instruction::UnboxF32(left));
                let b = self.instruction(Instruction::UnboxF32(right));
                let res = self.runtime(RuntimeOp::F32RemRaw, vec![a, b]);
                return Ok(self.instruction(Instruction::BoxF32(res)));
            }
            if let Some(op) = FloatCmpOp::from_token(token) {
                let a = self.instruction(Instruction::UnboxF32(left));
                let b = self.instruction(Instruction::UnboxF32(right));
                return Ok(self.instruction(Instruction::F32Cmp {
                    op,
                    left: a,
                    right: b,
                }));
            }
        }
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
        if left_is_int && let Some(op) = IntBinOp::from_token(token) {
            const SMALL_MIN: i128 = -(1i128 << 62);
            const SMALL_MAX: i128 = (1i128 << 62) - 1;
            let fits_smi = |b: Option<(i128, i128)>| {
                b.is_some_and(|(lo, hi)| lo >= SMALL_MIN && hi <= SMALL_MAX)
            };
            let fits_u32 = |b: Option<(i128, i128)>| {
                b.is_some_and(|(lo, hi)| lo >= 0 && hi <= u32::MAX as i128)
            };
            let fits_i32 = |b: Option<(i128, i128)>| {
                b.is_some_and(|(lo, hi)| lo >= i32::MIN as i128 && hi <= i32::MAX as i128)
            };
            let fits_u64 = |b: Option<(i128, i128)>| {
                b.is_some_and(|(lo, hi)| lo >= 0 && hi <= u64::MAX as i128)
            };
            let fits_i64 = |b: Option<(i128, i128)>| {
                b.is_some_and(|(lo, hi)| lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
            };
            let is_cmp = matches!(
                op,
                IntBinOp::Eq
                    | IntBinOp::Ne
                    | IntBinOp::Lt
                    | IntBinOp::Le
                    | IntBinOp::Gt
                    | IntBinOp::Ge
            );
            let div_nonzero = !matches!(op, IntBinOp::Div | IntBinOp::Rem)
                || right_bounds.is_some_and(|(lo, hi)| lo > 0 || hi < 0);
            let shift32_ok = !matches!(op, IntBinOp::Shl | IntBinOp::Shr)
                || right_bounds.is_some_and(|(lo, hi)| lo >= 0 && hi <= 31);
            if self.global.target.is_c() && shift32_ok && div_nonzero {
                if fits_u32(left_bounds)
                    && fits_u32(right_bounds)
                    && (is_cmp || fits_u32(res_bounds))
                {
                    let a = self.instruction(Instruction::UnboxU32(left));
                    let b = self.instruction(Instruction::UnboxU32(right));
                    let raw = self.instruction(Instruction::U32BinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    if is_cmp {
                        return Ok(raw);
                    }
                    return Ok(self.instruction(Instruction::U32ToSmallInt(raw)));
                }
                let i32_div_safe = !matches!(op, IntBinOp::Div | IntBinOp::Rem)
                    || left_bounds.is_some_and(|(lo, _)| lo > i32::MIN as i128)
                    || right_bounds.is_some_and(|(lo, hi)| lo > -1 || hi < -1);
                if i32_div_safe
                    && fits_i32(left_bounds)
                    && fits_i32(right_bounds)
                    && (is_cmp || fits_i32(res_bounds))
                {
                    let a = self.instruction(Instruction::UnboxI32(left));
                    let b = self.instruction(Instruction::UnboxI32(right));
                    let raw = self.instruction(Instruction::I32BinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    if is_cmp {
                        return Ok(raw);
                    }
                    return Ok(self.instruction(Instruction::I32ToSmallInt(raw)));
                }
            }
            let all_smi = !left_raw64
                && !right_raw64
                && fits_smi(left_bounds)
                && fits_smi(right_bounds)
                && (is_cmp || fits_smi(res_bounds));
            let shift_ok = !matches!(op, IntBinOp::Shl | IntBinOp::Shr)
                || right_bounds.is_some_and(|(lo, hi)| lo >= 0 && hi <= 63);
            if !all_smi && shift_ok && div_nonzero {
                let i64_div_safe = !matches!(op, IntBinOp::Div | IntBinOp::Rem)
                    || left_bounds.is_some_and(|(lo, _)| lo > i64::MIN as i128)
                    || right_bounds.is_some_and(|(lo, hi)| lo > -1 || hi < -1);
                let prefer_i64 = left_prefer_i64
                    || right_prefer_i64
                    || self.reg_is_boxed_i64(left)
                    || self.reg_is_boxed_i64(right);
                if prefer_i64
                    && i64_div_safe
                    && fits_i64(left_bounds)
                    && fits_i64(right_bounds)
                    && (is_cmp || fits_i64(res_bounds))
                {
                    let a = self.instruction(Instruction::UnboxI64(left));
                    let b = self.instruction(Instruction::UnboxI64(right));
                    let raw = self.instruction(Instruction::I64BinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    if is_cmp {
                        return Ok(raw);
                    }
                    if fits_smi(res_bounds) {
                        return Ok(self.instruction(Instruction::I64ToSmallInt(raw)));
                    }
                    return Ok(self.instruction(Instruction::BoxI64(raw)));
                }
                if fits_u64(left_bounds)
                    && fits_u64(right_bounds)
                    && (is_cmp || fits_u64(res_bounds))
                {
                    let a = self.instruction(Instruction::UnboxU64(left));
                    let b = self.instruction(Instruction::UnboxU64(right));
                    let raw = self.instruction(Instruction::U64BinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    if is_cmp {
                        return Ok(raw);
                    }
                    if fits_smi(res_bounds) {
                        return Ok(self.instruction(Instruction::U64ToSmallInt(raw)));
                    }
                    return Ok(self.instruction(Instruction::BoxU64(raw)));
                }
                if i64_div_safe
                    && fits_i64(left_bounds)
                    && fits_i64(right_bounds)
                    && (is_cmp || fits_i64(res_bounds))
                {
                    let a = self.instruction(Instruction::UnboxI64(left));
                    let b = self.instruction(Instruction::UnboxI64(right));
                    let raw = self.instruction(Instruction::I64BinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    if is_cmp {
                        return Ok(raw);
                    }
                    if fits_smi(res_bounds) {
                        return Ok(self.instruction(Instruction::I64ToSmallInt(raw)));
                    }
                    return Ok(self.instruction(Instruction::BoxI64(raw)));
                }
                // A signed interval may have an unsigned width, and adding an
                // unsigned offset can produce a signed point in that interval.
                // The mathematical result must already be proved representable.
                // Unsigned arithmetic computes the same low 64 bits without
                // relying on signed overflow or changing comparison semantics.
                if matches!(op, IntBinOp::Add | IntBinOp::Sub)
                    && (fits_u64(left_bounds) || fits_i64(left_bounds))
                    && (fits_u64(right_bounds) || fits_i64(right_bounds))
                    && (fits_u64(res_bounds) || fits_i64(res_bounds))
                {
                    let mut as_word = |value, bounds, signed| {
                        if fits_i64(bounds) && (signed || !fits_u64(bounds)) {
                            let scalar = self.instruction(Instruction::UnboxI64(value));
                            self.instruction(Instruction::I64ToU64(scalar))
                        } else {
                            self.instruction(Instruction::UnboxU64(value))
                        }
                    };
                    let left = as_word(left, left_bounds, left_prefer_i64);
                    let right = as_word(right, right_bounds, right_prefer_i64);
                    let bits = self.instruction(Instruction::U64BinOp { op, left, right });
                    let result = if fits_i64(res_bounds) && (!fits_u64(res_bounds) || prefer_i64) {
                        let signed = self.instruction(Instruction::U64ToI64(bits));
                        if fits_smi(res_bounds) {
                            Instruction::I64ToSmallInt(signed)
                        } else {
                            Instruction::BoxI64(signed)
                        }
                    } else if fits_smi(res_bounds) {
                        Instruction::U64ToSmallInt(bits)
                    } else {
                        Instruction::BoxU64(bits)
                    };
                    return Ok(self.instruction(result));
                }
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

    pub(super) fn range_cmp(
        &mut self,
        typed_expr: TirExprId,
        left: Register,
        right: Register,
        op: IntBinOp,
    ) -> Register {
        self.range_cmp_with_bounds(typed_expr, left, right, op, None, None)
    }

    fn range_cmp_with_bounds(
        &mut self,
        typed_expr: TirExprId,
        left: Register,
        right: Register,
        op: IntBinOp,
        left_bounds: Option<(i128, i128)>,
        right_bounds: Option<(i128, i128)>,
    ) -> Register {
        let base = self
            .tir()
            .expr(typed_expr)
            .ty
            .as_ref()
            .map(|t| self.concrete(t).erased_base());
        let fcmp = match op {
            IntBinOp::Ge => FloatCmpOp::Ge,
            IntBinOp::Le => FloatCmpOp::Le,
            IntBinOp::Lt => FloatCmpOp::Lt,
            IntBinOp::Gt => FloatCmpOp::Gt,
            IntBinOp::Eq => FloatCmpOp::Eq,
            _ => FloatCmpOp::Ne,
        };
        if base == Some(Ty::F32) {
            let a = self.instruction(Instruction::UnboxF32(left));
            let b = self.instruction(Instruction::UnboxF32(right));
            return self.instruction(Instruction::F32Cmp {
                op: fcmp,
                left: a,
                right: b,
            });
        }
        if base == Some(Ty::F64) {
            let a = self.instruction(Instruction::UnboxF64(left));
            let b = self.instruction(Instruction::UnboxF64(right));
            return self.instruction(Instruction::FloatCmp {
                op: fcmp,
                left: a,
                right: b,
            });
        }
        const SMALL_MIN: i128 = -(1i128 << 62);
        const SMALL_MAX: i128 = (1i128 << 62) - 1;
        let fits_smi =
            |b: Option<(i128, i128)>| b.is_some_and(|(lo, hi)| lo >= SMALL_MIN && hi <= SMALL_MAX);
        let fits_i64 = |b: Option<(i128, i128)>| {
            b.is_some_and(|(lo, hi)| lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
        };
        let fits_u64 =
            |b: Option<(i128, i128)>| b.is_some_and(|(lo, hi)| lo >= 0 && hi <= u64::MAX as i128);
        if left_bounds.is_some()
            && right_bounds.is_some()
            && !(fits_smi(left_bounds) && fits_smi(right_bounds))
        {
            let prefer_i64 = self.reg_is_boxed_i64(left)
                || self.reg_is_boxed_i64(right)
                || left_bounds.is_some_and(|(lo, _)| lo < 0)
                || right_bounds.is_some_and(|(lo, _)| lo < 0);
            if prefer_i64 && fits_i64(left_bounds) && fits_i64(right_bounds) {
                let a = self.instruction(Instruction::UnboxI64(left));
                let b = self.instruction(Instruction::UnboxI64(right));
                return self.instruction(Instruction::I64BinOp {
                    op,
                    left: a,
                    right: b,
                });
            }
            if fits_u64(left_bounds) && fits_u64(right_bounds) {
                let a = self.instruction(Instruction::UnboxU64(left));
                let b = self.instruction(Instruction::UnboxU64(right));
                return self.instruction(Instruction::U64BinOp {
                    op,
                    left: a,
                    right: b,
                });
            }
            if fits_i64(left_bounds) && fits_i64(right_bounds) {
                let a = self.instruction(Instruction::UnboxI64(left));
                let b = self.instruction(Instruction::UnboxI64(right));
                return self.instruction(Instruction::I64BinOp {
                    op,
                    left: a,
                    right: b,
                });
            }
        }
        self.instruction(Instruction::IntBinOp { op, left, right })
    }

    pub(super) fn in_range(
        &mut self,
        value: TirExprId,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    ) -> Result<Register> {
        let lhs_bounds = self.expr_int_bounds_of(value);
        let lhs = self.expr(value)?;
        match (start, end) {
            (Some(lo), Some(hi)) => {
                let lo_bounds = self.expr_int_bounds_of(lo);
                let lo_reg = self.expr(lo)?;
                let ge = self.range_cmp_with_bounds(
                    value,
                    lhs,
                    lo_reg,
                    IntBinOp::Ge,
                    lhs_bounds,
                    lo_bounds,
                );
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
                let hi_bounds = self.expr_int_bounds_of(hi);
                let hi_reg = self.expr(hi)?;
                let hi_cmp = self.range_cmp_with_bounds(
                    value,
                    lhs,
                    hi_reg,
                    if inclusive {
                        IntBinOp::Le
                    } else {
                        IntBinOp::Lt
                    },
                    lhs_bounds,
                    hi_bounds,
                );
                self.join_with(join, &names, hi_cmp);
                Ok(self.join_result(join, &names))
            }
            (Some(lo), None) => {
                let lo_bounds = self.expr_int_bounds_of(lo);
                let lo_reg = self.expr(lo)?;
                Ok(self.range_cmp_with_bounds(
                    value,
                    lhs,
                    lo_reg,
                    IntBinOp::Ge,
                    lhs_bounds,
                    lo_bounds,
                ))
            }
            (None, Some(hi)) => {
                let hi_bounds = self.expr_int_bounds_of(hi);
                let hi_reg = self.expr(hi)?;
                Ok(self.range_cmp_with_bounds(
                    value,
                    lhs,
                    hi_reg,
                    if inclusive {
                        IntBinOp::Le
                    } else {
                        IntBinOp::Lt
                    },
                    lhs_bounds,
                    hi_bounds,
                ))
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

    fn load_sys_buf_elem(
        &mut self,
        base: Register,
        key: Register,
        kind: &SysBufElemKind,
    ) -> Register {
        match kind {
            SysBufElemKind::F64 => {
                let raw = self.runtime(RuntimeOp::SysBufGetF64, vec![base, key]);
                self.instruction(Instruction::BoxF64(raw))
            }
            SysBufElemKind::RawU64 => {
                let raw = self.runtime(RuntimeOp::SysBufGet, vec![base, key]);
                if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                    *slot = MirTy::IntU64;
                }
                self.instruction(Instruction::BoxU64(raw))
            }
            SysBufElemKind::RawI64 => {
                let raw = self.runtime(RuntimeOp::SysBufGet, vec![base, key]);
                if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                    *slot = MirTy::IntI64;
                }
                self.instruction(Instruction::BoxI64(raw))
            }
            SysBufElemKind::Scalar => self.runtime(RuntimeOp::SysBufGet, vec![base, key]),
            SysBufElemKind::FlatRecord(fields) => {
                let mut provided = BTreeMap::new();
                let mut f64_fields = BTreeSet::new();
                for (slot, (name, is_f64)) in fields.iter().enumerate() {
                    let word_idx = self.instruction(Instruction::RawU64(slot as u64));
                    let val = if *is_f64 {
                        f64_fields.insert(name.clone());
                        let raw =
                            self.runtime(RuntimeOp::SysBufGetWordF64, vec![base, key, word_idx]);
                        self.instruction(Instruction::BoxF64(raw))
                    } else {
                        self.runtime(RuntimeOp::SysBufGetWord, vec![base, key, word_idx])
                    };
                    provided.insert(name.clone(), val);
                }
                self.build_record_in(provided, &f64_fields, self.arena_depth > 0)
            }
        }
    }

    pub(super) fn index_elem(
        &mut self,
        base: Register,
        index: TirExprId,
        target: IndexElemTarget,
        safe: bool,
        proved: bool,
        elem_ty: Option<Ty>,
    ) -> Result<Register> {
        let key = self.expr(index)?;
        if safe && !matches!(target, IndexElemTarget::Generic) {
            let names: Vec<_> = self.locals.keys().copied().collect();
            let zero = self.integer("0");
            let ge0 = self.instruction(Instruction::IntBinOp {
                op: IntBinOp::Ge,
                left: key,
                right: zero,
            });
            let check_hi = self.block(0);
            let in_bounds = self.block(0);
            let oob = self.block(0);
            let join = self.block(1 + names.len());
            self.terminate(Terminator::Branch {
                condition: ge0,
                yes: check_hi,
                no: oob,
            });
            self.current = Some(check_hi);
            let len_op = if matches!(target, IndexElemTarget::SysBuf(_)) {
                RuntimeOp::SysBufLen
            } else {
                RuntimeOp::Len
            };
            let len_reg = self.runtime(len_op, vec![base]);
            let lt_len = self.instruction(Instruction::IntBinOp {
                op: IntBinOp::Lt,
                left: key,
                right: len_reg,
            });
            self.terminate(Terminator::Branch {
                condition: lt_len,
                yes: in_bounds,
                no: oob,
            });
            self.current = Some(in_bounds);
            let elem = match &target {
                IndexElemTarget::SysBuf(kind) => self.load_sys_buf_elem(base, key, kind),
                IndexElemTarget::FloatArray => {
                    let raw = self.runtime(RuntimeOp::F64ArrayGetProved, vec![base, key]);
                    self.instruction(Instruction::BoxF64(raw))
                }
                IndexElemTarget::Raw64Array(elem) => {
                    let raw = self.runtime(RuntimeOp::Raw64ArrayGetProved, vec![base, key]);
                    match elem {
                        crate::StackArrayElem::I64 => {
                            if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                                *slot = MirTy::IntI64;
                            }
                            self.instruction(Instruction::BoxI64(raw))
                        }
                        _ => {
                            if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                                *slot = MirTy::IntU64;
                            }
                            self.instruction(Instruction::BoxU64(raw))
                        }
                    }
                }
                IndexElemTarget::Array => self.runtime(RuntimeOp::ArrayGetProved, vec![base, key]),
                IndexElemTarget::Generic => unreachable!(),
            };
            let some = self.tag_in_typed("Some", vec![elem], &[elem_ty], self.arena_depth > 0);
            self.join_with(join, &names, some);
            self.current = Some(oob);
            let none = self.tag("None", Vec::new());
            self.join_with(join, &names, none);
            return Ok(self.join_result(join, &names));
        }
        match target {
            IndexElemTarget::SysBuf(kind) => Ok(self.load_sys_buf_elem(base, key, &kind)),
            IndexElemTarget::FloatArray => {
                let op = if proved {
                    RuntimeOp::F64ArrayGetProved
                } else {
                    RuntimeOp::F64ArrayGet
                };
                let raw = self.runtime(op, vec![base, key]);
                Ok(self.instruction(Instruction::BoxF64(raw)))
            }
            IndexElemTarget::Raw64Array(elem) => {
                let op = if proved {
                    RuntimeOp::Raw64ArrayGetProved
                } else {
                    RuntimeOp::Raw64ArrayGet
                };
                let raw = self.runtime(op, vec![base, key]);
                match elem {
                    crate::StackArrayElem::I64 => {
                        if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                            *slot = MirTy::IntI64;
                        }
                        Ok(self.instruction(Instruction::BoxI64(raw)))
                    }
                    _ => {
                        if let Some(slot) = self.function.reg_types.get_mut(raw.0) {
                            *slot = MirTy::IntU64;
                        }
                        Ok(self.instruction(Instruction::BoxU64(raw)))
                    }
                }
            }
            IndexElemTarget::Array => {
                let op = if proved {
                    RuntimeOp::ArrayGetProved
                } else {
                    RuntimeOp::ArrayGet
                };
                Ok(self.runtime(op, vec![base, key]))
            }
            IndexElemTarget::Generic => Ok(self.runtime(
                if safe {
                    RuntimeOp::SafeLoad
                } else {
                    RuntimeOp::Load
                },
                vec![base, key],
            )),
        }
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
                    let static_name: Option<String> = match member {
                        TirMember::Name(name) => Some(name.clone()),
                        TirMember::Computed(key_expr) => {
                            let key_span = self.tir().expr(*key_expr).span;
                            self.overlays
                                .iter()
                                .rev()
                                .find_map(|ov| ov.static_values.get(&key_span))
                                .and_then(|v| match v {
                                    Value::Str(s) => Some(s.clone()),
                                    _ => None,
                                })
                                .or_else(|| {
                                    self.global
                                        .typed
                                        .static_value(key_span, &self.statics, &self.types)
                                        .ok()
                                        .flatten()
                                        .and_then(|v| match v {
                                            Value::Str(s) => Some(s),
                                            _ => None,
                                        })
                                })
                                .or_else(|| {
                                    self.static_expr(*key_expr).and_then(|v| match v {
                                        Value::Str(s) => Some(s),
                                        _ => None,
                                    })
                                })
                        }
                        TirMember::Index(_) => None,
                    };
                    if !*safe
                        && let Some(name) = static_name
                        && let Some((slot, is_f64)) = self.record_field_info(receiver, &name)
                    {
                        let idx = self.instruction(Instruction::RawU64(slot as u64));
                        value = if is_f64 {
                            let raw = self.runtime(RuntimeOp::RecordGetF64, vec![value, idx]);
                            self.instruction(Instruction::BoxF64(raw))
                        } else {
                            let res = self.runtime(RuntimeOp::RecordGet, vec![value, idx]);
                            if let Some((fields, false)) =
                                receiver.and_then(|t| self.unwrap_record_ty(t))
                                && let Some(member) = fields.get(&name)
                            {
                                const SMALL_MIN: i128 = -(1i128 << 62);
                                const SMALL_MAX: i128 = (1i128 << 62) - 1;
                                if let Some((lo, hi)) = self.ty_int_bounds(Some(&member.ty))
                                    && lo >= SMALL_MIN
                                    && hi <= SMALL_MAX
                                    && let Some(slot) = self.function.reg_types.get_mut(res.0)
                                {
                                    *slot = MirTy::SmallInt;
                                }
                            }
                            res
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
                    if step_ty
                        .as_ref()
                        .and_then(|t| self.unwrap_record_ty(t))
                        .is_some()
                    {
                        receiver = step_ty.as_ref();
                    }
                }
                TirNavStep::Index {
                    safe,
                    index,
                    ty: step_ty,
                    span: step_span,
                } => {
                    let sys_buf = self.sys_buf_elem_kind_ty(receiver);
                    let is_f64_arr = self.is_f64_array_ty(receiver);
                    let raw64_arr = self.raw64_array_elem_ty(receiver);
                    let is_arr = self.is_generic_array_ty(receiver);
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
                    let elem_ty = step_ty.as_ref().map(|ty| self.concrete(ty));
                    value = self.index_elem(
                        value,
                        *index,
                        IndexElemTarget::from_flags(sys_buf, is_f64_arr, raw64_arr, is_arr),
                        *safe,
                        proved,
                        elem_ty,
                    )?;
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
            let payload_ty = receiver.map(|ty| self.concrete(ty));
            value = self.tag_in_typed("Some", vec![value], &[payload_ty], self.arena_depth > 0);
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
            TirExpr::Transparent(inner) => self.static_expr(*inner),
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

pub(super) enum SysBufElemKind {
    Scalar,
    F64,
    RawU64,
    RawI64,
    FlatRecord(Vec<(String, bool)>),
}

#[derive(Clone, Copy)]
enum SysBufStoreMode {
    Value,
    F64,
    RawU64,
    RawI64,
}

enum Destination {
    Local(lang_hir::DefinitionId),
    RecordField(Register, usize, bool),
    SysBufElement(Register, Register, SysBufStoreMode),
    FloatArrayElement(Register, Register, bool),
    Raw64ArrayElement(Register, Register, crate::StackArrayElem, bool),
    ArrayElement(Register, Register, bool),
    Object(Register, Register),
}
