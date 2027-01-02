use super::*;

impl<'a> Builder<'_, 'a> {
    pub(super) fn expr(&mut self, id: TirExprId) -> Result<Register> {
        self.expr_at(id, false)
    }

    // Like the access pass, finish each returning branch with the set of
    // cleanups live on that path. A join would lose which arm handed off a
    // linear result. Only propagate tail position through transparent nodes.
    pub(super) fn expr_at(&mut self, id: TirExprId, tail: bool) -> Result<Register> {
        let node = self.tir().expr(id);
        let depth = node.narrowing_depth;
        let is_never = node
            .ty
            .as_ref()
            .is_some_and(|ty| self.concrete(ty) == Ty::Never);
        let first_new_reg = self.function.registers;
        let return_here = tail
            && self.scopes.iter().any(|action| {
                matches!(
                    action,
                    ScopeAction::Defer {
                        disarm_target: Some(_),
                        ..
                    }
                )
            });
        let mut value = self.expr_impl(id, tail && depth == 0)?;
        if is_never {
            self.terminate(Terminator::Unreachable);
            return Ok(value);
        }
        for _ in 0..depth {
            let zero = self.integer("0");
            value = self.runtime(RuntimeOp::Load, vec![value, zero]);
        }
        if depth == 0 {
            let bounds = self
                .global
                .typed
                .proofs
                .expr_int_bounds
                .get(&node.span)
                .copied()
                .or_else(|| self.ty_int_bounds(node.ty.as_ref()));
            if Self::fits_small_int(bounds)
                && matches!(
                    self.function.reg_types.get(value.0),
                    Some(MirTy::Any | MirTy::Int)
                )
            {
                // A use inside a guard can have tighter bounds than its defining
                // register. Changing that register would also change the guard.
                if value.0 < first_new_reg {
                    value = self.instruction(Instruction::RefineSmallInt(value));
                } else if let Some(slot) = self.function.reg_types.get_mut(value.0) {
                    *slot = MirTy::SmallInt;
                }
            } else if self.global.target.is_c()
                && self.function.reg_types.get(value.0) == Some(&MirTy::Any)
                && let Some(ty) = &node.ty
            {
                // Unit constructors and every case of a payload-free sum use
                // the same immediate representation as Instruction::Handle.
                let immediate = match self.concrete(ty).base_ty() {
                    Ty::Bool => Some(MirTy::Bool),
                    Ty::Unit => Some(MirTy::Unit),
                    Ty::Adt(adt)
                        if adt.kind == lang_ty::AdtKind::Sum
                            && self.global.typed.is_pure_tag_sum_adt(adt) =>
                    {
                        Some(MirTy::Unit)
                    }
                    _ => None,
                };
                if let Some(ty) = immediate
                    && let Some(slot) = self.function.reg_types.get_mut(value.0)
                {
                    *slot = ty;
                }
            }
        }
        if return_here && self.current.is_some() {
            self.disarm_consumed_expr(id);
            self.return_value(value)?;
        }
        Ok(value)
    }

    fn expr_impl(&mut self, id: TirExprId, tail: bool) -> Result<Register> {
        if self.current.is_none() {
            return Ok(self.register());
        }
        let node = self.tir().expr(id);
        let span = node.span;
        if let Some(constant) = self
            .overlays
            .iter()
            .rev()
            .find_map(|ov| ov.static_values.get(&span))
            .cloned()
            && !matches!(constant, Value::Type(_))
        {
            return self.constant(&constant, span);
        }
        if let Some(constant) = self
            .global
            .typed
            .static_value(span, &self.statics, &self.types)?
            && !matches!(constant, Value::Type(_))
        {
            return self.constant(&constant, span);
        }
        match &node.kind {
            TirExpr::Unit => Ok(self.unit()),
            TirExpr::Closure { .. } | TirExpr::Accessor(_) => self.lift(id, None),
            TirExpr::Lit(Value::F64(bits))
                if node
                    .ty
                    .as_ref()
                    .is_some_and(|t| self.concrete(t).erased_base() == Ty::F32) =>
            {
                let f32_val = Value::F32((f64::from_bits(*bits) as f32).to_bits());
                self.constant(&f32_val, span)
            }
            TirExpr::Lit(value) => self.constant(value, span),
            TirExpr::Path { def, path_span } => {
                if let Some(def) = def {
                    self.read(*def, span)
                } else if let Some((tag, is_unit)) = self
                    .global
                    .typed
                    .adts
                    .resolved_sum_variants
                    .get(path_span)
                    .cloned()
                {
                    if is_unit {
                        Ok(self.tag(&tag, Vec::new()))
                    } else if let Some(Ty::Callable(signature)) = self.global.typed.types.get(&span)
                    {
                        let arity = signature.parameters.len();
                        let function = self
                            .global
                            .queue(Work::TagConstructor(tag, arity, *path_span));
                        let environment = self.unit();
                        Ok(self.box_closure(function, arity, environment))
                    } else {
                        Ok(self.tag(&tag, Vec::new()))
                    }
                } else {
                    Err(self.unsupported(span, "namespace as a value"))
                }
            }
            TirExpr::Block { stmts, .. } => self.lower_statements(stmts, tail),
            TirExpr::Derive {
                base,
                draft_def,
                body,
            } => {
                let base_val = self.expr(*base)?;
                let flat_bytes = if self.use_stack_flat() {
                    node.ty
                        .as_ref()
                        .and_then(|t| self.global.typed.strict_flat_sret_bytes(&self.concrete(t)))
                        .filter(|&b| b > 0)
                } else {
                    None
                };
                if let Some(bytes) = flat_bytes {
                    let sbuf = self.instruction(Instruction::StackSretBuf(bytes as u32));
                    let copy = self.runtime(RuntimeOp::SretCopy, vec![sbuf, base_val]);
                    let names: Vec<_> = self.locals.keys().copied().collect();
                    if let Some(id) = *draft_def {
                        self.locals.insert(id, copy);
                    }
                    let _ = self.expr(*body)?;
                    let result = draft_def
                        .and_then(|id| self.locals.get(&id).copied())
                        .unwrap_or(copy);
                    self.locals
                        .retain(|&name, _| names.binary_search(&name).is_ok());
                    return Ok(result);
                }
                let token = self.draft(DraftOp::Begin, vec![base_val]);
                let root_shape = node.ty.as_ref().and_then(|t| {
                    let concrete = self.concrete(t);
                    let unwrapped = self.unwrap_nominal_ty(&concrete);
                    match unwrapped.base_ty() {
                        Ty::Record(fields, false) if !fields.is_empty() => {
                            let spec: Vec<(String, bool)> = fields
                                .iter()
                                .map(|(k, m)| (k.clone(), m.ty.erased_base() == Ty::F64))
                                .collect();
                            let shape_id = self.global.intern_record_shape(spec);
                            Some(crate::DraftRootShape::Record { shape_id })
                        }
                        Ty::Tuple(items) if !items.is_empty() => {
                            Some(crate::DraftRootShape::Tuple { len: items.len() })
                        }
                        _ => None,
                    }
                });
                if let Some(shape) = root_shape {
                    self.function.draft_root_shapes.push((token, shape));
                }
                let copy = self.draft(DraftOp::Read, vec![token]);
                let scope_depth = self.scopes.len();
                let names: Vec<_> = self.locals.keys().copied().collect();
                if let Some(id) = *draft_def {
                    self.bind_def(id, copy);
                }
                self.scopes.push(ScopeAction::AbortDraft(token));
                let _ = self.expr(*body)?;
                self.scopes.truncate(scope_depth);
                self.locals
                    .retain(|&name, _| names.binary_search(&name).is_ok());
                if self.current.is_some() {
                    Ok(self.draft(DraftOp::Commit, vec![token]))
                } else {
                    Ok(self.unit())
                }
            }
            TirExpr::Transparent(inner) => self.expr_at(*inner, tail),
            TirExpr::Unary {
                op: TirUnaryOp::Neg,
                value: val_id,
            } if let TirExpr::Lit(Value::Int(n)) = &self.tir().expr(*val_id).kind => {
                let negated = (-n).to_string();
                Ok(self.integer(&negated))
            }
            TirExpr::Unary { op, value: val_id } => {
                let is_f32 = self.is_f32_expr(*val_id);
                let is_f64 = self.is_f64_expr(*val_id);
                let val_bounds = self.expr_int_bounds_of(*val_id);
                let res_bounds = self.global.typed.proofs.expr_int_bounds.get(&span).copied();
                let value = self.expr(*val_id)?;
                const SMALL_MIN: i128 = -(1i128 << 62);
                const SMALL_MAX: i128 = (1i128 << 62) - 1;
                let fits_smi = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= SMALL_MIN && hi <= SMALL_MAX)
                };
                let fits_i32 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= i32::MIN as i128 && hi <= i32::MAX as i128)
                };
                let fits_i64 = |b: Option<(i128, i128)>| {
                    b.is_some_and(|(lo, hi)| lo >= i64::MIN as i128 && hi <= i64::MAX as i128)
                };
                let is_c = self.global.target.is_c();
                match op {
                    TirUnaryOp::Propagate => self.propagate(value),
                    TirUnaryOp::Not => Ok(self.instruction(Instruction::BoolNot(value))),
                    TirUnaryOp::Neg if is_f32 => {
                        let raw = self.instruction(Instruction::UnboxF32(value));
                        let neg = self.instruction(Instruction::F32UnaryOp {
                            op: FloatUnaryOp::Neg,
                            value: raw,
                        });
                        Ok(self.instruction(Instruction::BoxF32(neg)))
                    }
                    TirUnaryOp::Neg if is_f64 => {
                        let raw = self.instruction(Instruction::UnboxF64(value));
                        let neg = self.instruction(Instruction::FloatUnaryOp {
                            op: FloatUnaryOp::Neg,
                            value: raw,
                        });
                        Ok(self.instruction(Instruction::BoxF64(neg)))
                    }
                    TirUnaryOp::Neg if is_c && fits_i32(val_bounds) && fits_i32(res_bounds) => {
                        let raw = self.instruction(Instruction::UnboxI32(value));
                        let neg = self.instruction(Instruction::I32Neg(raw));
                        Ok(self.instruction(Instruction::I32ToSmallInt(neg)))
                    }
                    TirUnaryOp::BitNot if is_c && fits_i32(val_bounds) && fits_i32(res_bounds) => {
                        let raw = self.instruction(Instruction::UnboxI32(value));
                        let all_ones = self.instruction(Instruction::ConstI32(-1));
                        let not = self.instruction(Instruction::I32BinOp {
                            op: IntBinOp::BitXor,
                            left: raw,
                            right: all_ones,
                        });
                        Ok(self.instruction(Instruction::I32ToSmallInt(not)))
                    }
                    TirUnaryOp::Neg
                        if !(fits_smi(val_bounds) && fits_smi(res_bounds))
                            && fits_i64(val_bounds)
                            && fits_i64(res_bounds) =>
                    {
                        let raw = self.instruction(Instruction::UnboxI64(value));
                        let neg = self.instruction(Instruction::I64Neg(raw));
                        if fits_smi(res_bounds) {
                            Ok(self.instruction(Instruction::I64ToSmallInt(neg)))
                        } else {
                            Ok(self.instruction(Instruction::BoxI64(neg)))
                        }
                    }
                    TirUnaryOp::BitNot
                        if !(fits_smi(val_bounds) && fits_smi(res_bounds))
                            && fits_i64(val_bounds)
                            && fits_i64(res_bounds) =>
                    {
                        let raw = self.instruction(Instruction::UnboxI64(value));
                        let all_ones = self.instruction(Instruction::ConstI64(-1));
                        let not = self.instruction(Instruction::I64BinOp {
                            op: IntBinOp::BitXor,
                            left: raw,
                            right: all_ones,
                        });
                        if fits_smi(res_bounds) {
                            Ok(self.instruction(Instruction::I64ToSmallInt(not)))
                        } else {
                            Ok(self.instruction(Instruction::BoxI64(not)))
                        }
                    }
                    TirUnaryOp::Neg => Ok(self.instruction(Instruction::IntUnaryOp {
                        op: IntUnaryOp::Neg,
                        value,
                    })),
                    TirUnaryOp::BitNot => Ok(self.instruction(Instruction::IntUnaryOp {
                        op: IntUnaryOp::BitNot,
                        value,
                    })),
                }
            }
            TirExpr::Binary {
                op,
                left,
                right,
                proved_small_shift,
            } => self.binary(*op, *left, *right, *proved_small_shift, span),
            TirExpr::Assign {
                target,
                op,
                value,
                proved_small_shift,
            } => self.assign(*target, *op, *value, *proved_small_shift, span),
            TirExpr::InRange {
                value,
                start,
                end,
                inclusive,
            } => self.in_range(*value, *start, *end, *inclusive),
            TirExpr::InExpr { value, target } => self.in_expr(*value, *target),
            TirExpr::Call { callee, args } => self.call(*callee, args, span),
            TirExpr::Wrap { args } => self.wrap(args, span),
            TirExpr::If {
                is_meta,
                cond,
                yes,
                no,
                ..
            } => self.conditional(*is_meta, cond, *yes, *no, span, tail),
            TirExpr::Per {
                source,
                pattern,
                state,
                body,
                exit,
            } => self.per_loop(source, *pattern, state.as_deref(), *body, *exit),
            TirExpr::RecurLoop { inits, body, exit } => self.recur_loop(inits, *body, *exit),
            TirExpr::MetaRecur { body } => {
                let items =
                    self.global
                        .typed
                        .eval_mapped_items(span, &self.statics, &self.types)?;
                for item in items {
                    if self.current.is_none() {
                        break;
                    }
                    let overlay = self.global.typed.specialize_mapped_iteration(
                        span,
                        &item,
                        &self.statics,
                        &self.types,
                    );
                    let old_statics = self.statics.clone();
                    self.statics.extend(overlay.bound_statics.clone());
                    self.overlays.push(overlay);
                    let lowered = self.expr(*body);
                    self.overlays.pop();
                    self.statics = old_statics;
                    let _ = lowered?;
                }
                if self.current.is_some() {
                    Ok(self.unit())
                } else {
                    Ok(self.register())
                }
            }
            TirExpr::RecurJump { args } => {
                self.recur_jump(args, span)?;
                Ok(self.register())
            }
            TirExpr::Match {
                is_meta,
                mode,
                value,
                arms,
            } => self.match_expr(*is_meta, *mode, *value, arms, span, tail),
            TirExpr::GuardMatch { is_meta, arms } => self.guard_match(*is_meta, arms, span, tail),
            TirExpr::Return(value) => {
                let reg = if let Some(val_expr) = value {
                    let reg = self.expr_at(*val_expr, true)?;
                    if self.current.is_none() {
                        return Ok(reg);
                    }
                    self.disarm_consumed_expr(*val_expr);
                    reg
                } else {
                    self.unit()
                };
                self.return_value(reg)?;
                Ok(self.register())
            }
            TirExpr::Leave(value) => {
                self.loop_break(*value, span)?;
                Ok(self.register())
            }
            TirExpr::Onward(value) => {
                self.loop_continue(*value, span)?;
                Ok(self.register())
            }
            TirExpr::TailJump { target, args, .. } => {
                self.lower_tail_jump(*target, args, span)?;
                Ok(self.register())
            }
            TirExpr::Record {
                defaults_def,
                fields,
                spread,
            } => self.lower_record_literal(fields, *spread, *defaults_def, span),
            TirExpr::MappedRecord {
                defaults_def,
                value,
            } => {
                let items =
                    self.global
                        .typed
                        .eval_mapped_record_items(span, &self.statics, &self.types)?;
                let mut provided = BTreeMap::new();
                let mut f64_fields = self.record_f64_fields(node.ty.as_ref());
                for (key_str, item) in items {
                    let overlay = self.global.typed.specialize_mapped_iteration(
                        span,
                        &item,
                        &self.statics,
                        &self.types,
                    );
                    if overlay
                        .body_ty
                        .as_ref()
                        .is_some_and(|t| t.erased_base() == Ty::F64)
                    {
                        f64_fields.insert(key_str.clone());
                    }
                    let old_statics = self.statics.clone();
                    self.statics.extend(overlay.bound_statics.clone());
                    self.overlays.push(overlay);
                    let lowered = self.expr(*value);
                    self.overlays.pop();
                    self.statics = old_statics;
                    let lowered = lowered?;
                    provided.insert(key_str, lowered);
                }
                if let Some(def) = *defaults_def {
                    self.defaults(def, &mut provided)?;
                }
                let concrete_rec_ty = node.ty.as_ref().map(|t| self.concrete(t));
                let field_tys: Option<BTreeMap<String, Ty>> =
                    concrete_rec_ty.as_ref().and_then(|t| {
                        self.unwrap_record_ty(t)
                            .map(|(fs, _)| fs.into_iter().map(|(k, m)| (k, m.ty)).collect())
                    });
                let use_arena = self.arena_depth > 0
                    && concrete_rec_ty
                        .as_ref()
                        .and_then(|t| self.global.typed.is_flat_arena_layout(t))
                        == Some(true);
                Ok(
                    self.build_record_in_typed(
                        provided,
                        &f64_fields,
                        field_tys.as_ref(),
                        use_arena,
                    ),
                )
            }
            TirExpr::MappedTuple { value } => {
                let items =
                    self.global
                        .typed
                        .eval_mapped_items(span, &self.statics, &self.types)?;
                if items.is_empty() {
                    return Ok(self.unit());
                }
                let mut elems = Vec::with_capacity(items.len());
                for item in items {
                    let overlay = self.global.typed.specialize_mapped_iteration(
                        span,
                        &item,
                        &self.statics,
                        &self.types,
                    );
                    let old_statics = self.statics.clone();
                    self.statics.extend(overlay.bound_statics.clone());
                    self.overlays.push(overlay);
                    let lowered = self.expr(*value);
                    self.overlays.pop();
                    self.statics = old_statics;
                    elems.push(lowered?);
                }
                Ok(self.build_tuple(elems))
            }
            TirExpr::DynamicMember { args } => {
                if let Some(target_id) = self.lookup_dynamic_target(span) {
                    if let Some(args) = args {
                        let callee_reg = self.read(target_id, span)?;
                        let lowered: Vec<_> =
                            args.iter().map(|&a| self.expr(a)).collect::<Result<_>>()?;
                        return Ok(self.invoke_closure(callee_reg, lowered));
                    }
                    return self.read(target_id, span);
                }
                let (tag_name, arity) = self.global.typed.eval_dynamic_variant_info(
                    span,
                    &self.statics,
                    &self.types,
                )?;
                match args.as_deref() {
                    None => Ok(self.tag(&tag_name, Vec::new())),
                    Some([]) => {
                        let payload = if arity == 1 {
                            vec![self.unit()]
                        } else {
                            Vec::new()
                        };
                        Ok(self.tag(&tag_name, payload))
                    }
                    Some([single]) => {
                        let val = self.expr(*single)?;
                        if arity == 0 {
                            Ok(self.tag(&tag_name, Vec::new()))
                        } else if arity == 1 {
                            Ok(self.tag(&tag_name, vec![val]))
                        } else {
                            let unpacked: Vec<_> = (0..arity)
                                .map(|i| {
                                    let idx = self.integer(&i.to_string());
                                    self.runtime(RuntimeOp::Load, vec![val, idx])
                                })
                                .collect();
                            Ok(self.tag(&tag_name, unpacked))
                        }
                    }
                    Some(many) => {
                        let vals: Vec<_> =
                            many.iter().map(|&a| self.expr(a)).collect::<Result<_>>()?;
                        Ok(self.tag(&tag_name, vals))
                    }
                }
            }
            TirExpr::Array(items) if self.is_f64_array_ty(node.ty.as_ref()) => {
                if let Some(&count) = self.global.stack_arrays.init_len.get(&span) {
                    let list = self.instruction(Instruction::StackArrayInit {
                        count,
                        elem: crate::StackArrayElem::F64,
                    });
                    for (idx, &item) in items.iter().enumerate() {
                        let value = self.expr(item)?;
                        let raw = self.instruction(Instruction::UnboxF64(value));
                        let key = self.integer(&idx.to_string());
                        self.runtime(RuntimeOp::F64ArraySetProved, vec![list, key, raw]);
                    }
                    return Ok(list);
                }
                let op = if self.arena_depth > 0 {
                    RuntimeOp::ArenaF64ArrayNew
                } else {
                    RuntimeOp::F64ArrayNew
                };
                let list = self.runtime(op, Vec::new());
                for &item in items {
                    let value = self.expr(item)?;
                    let raw = self.instruction(Instruction::UnboxF64(value));
                    self.runtime(RuntimeOp::F64ArrayPush, vec![list, raw]);
                }
                Ok(list)
            }
            TirExpr::Array(items)
                if let Some(elem) = self.raw64_array_elem_ty(node.ty.as_ref()) =>
            {
                let kind_tag = match elem {
                    crate::StackArrayElem::I64 => u64::from(lang_abi::heap::PACKED_I64),
                    _ => u64::from(lang_abi::heap::PACKED_U64),
                };
                if let Some(&count) = self.global.stack_arrays.init_len.get(&span) {
                    let list = self.instruction(Instruction::StackArrayInit { count, elem });
                    for (idx, &item) in items.iter().enumerate() {
                        let value = self.expr(item)?;
                        let raw = match elem {
                            crate::StackArrayElem::I64 => {
                                self.instruction(Instruction::UnboxI64(value))
                            }
                            _ => self.instruction(Instruction::UnboxU64(value)),
                        };
                        let key = self.integer(&idx.to_string());
                        self.runtime(RuntimeOp::Raw64ArraySetProved, vec![list, key, raw]);
                    }
                    return Ok(list);
                }
                let kind_reg = self.instruction(Instruction::RawU64(kind_tag));
                let op = if self.arena_depth > 0 {
                    RuntimeOp::ArenaRaw64ArrayNew
                } else {
                    RuntimeOp::Raw64ArrayNew
                };
                let list = self.runtime(op, vec![kind_reg]);
                for &item in items {
                    let value = self.expr(item)?;
                    let raw = match elem {
                        crate::StackArrayElem::I64 => {
                            self.instruction(Instruction::UnboxI64(value))
                        }
                        _ => self.instruction(Instruction::UnboxU64(value)),
                    };
                    self.runtime(RuntimeOp::Raw64ArrayPush, vec![list, raw]);
                }
                Ok(list)
            }
            TirExpr::Array(items) => {
                let packed_small = self.packed_small_int_elem_ty(node.ty.as_ref());
                if let Some(&count) = self.global.stack_arrays.init_len.get(&span) {
                    let list = self.instruction(Instruction::StackArrayInit {
                        count,
                        elem: packed_small.unwrap_or(crate::StackArrayElem::Value),
                    });
                    for (idx, &item) in items.iter().enumerate() {
                        let value = self.expr(item)?;
                        let key = self.integer(&idx.to_string());
                        self.runtime(RuntimeOp::ArraySetProved, vec![list, key, value]);
                    }
                    return Ok(list);
                }
                if let Some(elem) = packed_small
                    && let Some(kind_tag) = elem.packed_kind()
                {
                    let kind_reg = self.instruction(Instruction::RawU64(u64::from(kind_tag)));
                    let op = if self.arena_depth > 0 {
                        RuntimeOp::ArenaRaw64ArrayNew
                    } else {
                        RuntimeOp::Raw64ArrayNew
                    };
                    let list = self.runtime(op, vec![kind_reg]);
                    for &item in items {
                        let value = self.expr(item)?;
                        self.runtime(RuntimeOp::Append, vec![list, value]);
                    }
                    return Ok(list);
                }
                let elem_flat = node
                    .ty
                    .as_ref()
                    .and_then(|ty| match self.concrete(ty).base_ty() {
                        Ty::Array(m) => self.global.typed.is_flat_arena_layout(&m.ty),
                        _ => None,
                    })
                    == Some(true);
                let op = if self.arena_depth > 0 && elem_flat {
                    RuntimeOp::ArenaArrayNew
                } else {
                    RuntimeOp::ArrayNew
                };
                let list = self.runtime(op, Vec::new());
                let mut vals = Vec::with_capacity(items.len());
                for &item in items {
                    vals.push(self.expr(item)?);
                }
                for &item in items {
                    self.disarm_consumed_expr(item);
                }
                for value in vals {
                    self.runtime(RuntimeOp::Append, vec![list, value]);
                }
                Ok(list)
            }
            TirExpr::ArrayComp {
                source,
                pattern,
                body,
                elem_is_f64,
            } => {
                let elem = if *elem_is_f64 || self.is_f64_array_ty(node.ty.as_ref()) {
                    crate::StackArrayElem::F64
                } else if let Some(raw64) = self.raw64_array_elem_ty(node.ty.as_ref()) {
                    raw64
                } else if let Some(packed) = self.packed_small_int_elem_ty(node.ty.as_ref()) {
                    packed
                } else {
                    crate::StackArrayElem::Value
                };
                let elem_flat = elem != crate::StackArrayElem::Value
                    || node
                        .ty
                        .as_ref()
                        .and_then(|ty| match self.concrete(ty).base_ty() {
                            Ty::Array(m) => self.global.typed.is_flat_arena_layout(&m.ty),
                            _ => None,
                        })
                        == Some(true);
                let alloc_kind = if let Some(&count) = self.global.stack_arrays.init_len.get(&span)
                {
                    super::loops::ArrayAllocKind::Stack(count)
                } else if self.arena_depth > 0 && elem_flat {
                    super::loops::ArrayAllocKind::Arena
                } else {
                    super::loops::ArrayAllocKind::Gc
                };
                self.in_loop(
                    source,
                    *pattern,
                    super::loops::InLoopKind::Array {
                        body: *body,
                        elem,
                        alloc_kind,
                    },
                )
            }
            TirExpr::MapComp {
                source,
                pattern,
                key,
                value,
            } => self.in_loop(
                source,
                *pattern,
                super::loops::InLoopKind::Map {
                    key: *key,
                    value: *value,
                },
            ),
            TirExpr::Tuple(items) => {
                let mut elems = Vec::with_capacity(items.len());
                let mut elem_tys = Vec::with_capacity(items.len());
                for &item in items {
                    elem_tys.push(self.expr_ty(item));
                    elems.push(self.expr(item)?);
                }
                for &item in items {
                    self.disarm_consumed_expr(item);
                }
                let use_arena = self.arena_depth > 0
                    && node
                        .ty
                        .as_ref()
                        .and_then(|t| self.global.typed.is_flat_nogc_layout(&self.concrete(t)))
                        == Some(true);
                Ok(self.build_tuple_in_typed(elems, &elem_tys, use_arena))
            }
            TirExpr::Map(entries) => {
                let map = self.runtime(RuntimeOp::MapNew, Vec::new());
                let mut evaluated = Vec::with_capacity(entries.len());
                for &(key, value) in entries {
                    let k = self.expr(key)?;
                    let v = self.expr(value)?;
                    evaluated.push((k, v));
                }
                for &(key, value) in entries {
                    self.disarm_consumed_expr(key);
                    self.disarm_consumed_expr(value);
                }
                for (key, value) in evaluated {
                    self.runtime(RuntimeOp::Store, vec![map, key, value]);
                }
                Ok(map)
            }
            TirExpr::Member { base, member } => {
                let static_field_name: Option<String> = match member {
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
                // Direct field projection on `Sys::Buffer<FlatRecord>` (`buf[i].x`, `buf[i]._.x`,
                // and `buf[i].(f.key)`) loads only the requested word with zero record allocation.
                if let Some(ref name) = static_field_name {
                    let direct_index = match &self.tir().expr(self.peel_transparent(*base)).kind {
                        TirExpr::Index {
                            base: buf_expr,
                            index,
                        } => Some((*buf_expr, *index)),
                        TirExpr::Navigate { base: inner, steps }
                            if steps
                                .iter()
                                .all(|s| matches!(s, lang_ty::tir::TirNavStep::Raw { .. })) =>
                        {
                            match &self.tir().expr(self.peel_transparent(*inner)).kind {
                                TirExpr::Index {
                                    base: buf_expr,
                                    index,
                                } => Some((*buf_expr, *index)),
                                _ => None,
                            }
                        }
                        _ => None,
                    };
                    if let Some((buf_expr, index)) = direct_index
                        && let Some(ops::SysBufElemKind::FlatRecord(fields)) =
                            self.sys_buf_elem_kind_expr(buf_expr)
                        && let Some((slot, (_, is_f64))) =
                            fields.iter().enumerate().find(|(_, (k, _))| k == name)
                    {
                        let buf_reg = self.collection(buf_expr)?;
                        let idx_reg = self.expr(index)?;
                        let word_idx = self.instruction(Instruction::RawU64(slot as u64));
                        if *is_f64 {
                            let raw = self.runtime(
                                RuntimeOp::SysBufGetWordF64,
                                vec![buf_reg, idx_reg, word_idx],
                            );
                            return Ok(self.instruction(Instruction::BoxF64(raw)));
                        }
                        return Ok(self
                            .runtime(RuntimeOp::SysBufGetWord, vec![buf_reg, idx_reg, word_idx]));
                    }
                }
                let base_ty = self.expr_ty(*base);
                let resolved_base_ty = if base_ty
                    .as_ref()
                    .and_then(|t| self.unwrap_record_ty(t))
                    .is_some()
                {
                    base_ty
                } else if let TirExpr::Navigate { base: inner, steps } =
                    &self.tir().expr(self.peel_transparent(*base)).kind
                    && steps
                        .iter()
                        .all(|s| matches!(s, lang_ty::tir::TirNavStep::Raw { .. }))
                {
                    self.expr_ty(*inner)
                } else {
                    base_ty
                };
                let base_reg = self.collection(*base)?;
                if let Some(name) = static_field_name
                    && let Some((slot, is_f64)) =
                        self.record_field_info(resolved_base_ty.as_ref(), &name)
                {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    if is_f64 {
                        let raw = self.runtime(RuntimeOp::RecordGetF64, vec![base_reg, idx]);
                        return Ok(self.instruction(Instruction::BoxF64(raw)));
                    }
                    let res = self.runtime(RuntimeOp::RecordGet, vec![base_reg, idx]);
                    if let Some((fields, false)) = resolved_base_ty
                        .as_ref()
                        .and_then(|t| self.unwrap_record_ty(t))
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
                    return Ok(res);
                }
                let key = self.member_key(member)?;
                Ok(self.runtime(RuntimeOp::Load, vec![base_reg, key]))
            }
            TirExpr::Index { base, index } => {
                let sys_buf = self.sys_buf_elem_kind_expr(*base);
                let is_f64_arr = self.is_f64_array_expr(*base);
                let raw64_arr = self.raw64_array_elem_expr(*base);
                let is_arr = self.is_generic_array_expr(*base);
                let proved = self.global.typed.proofs.proved_ops.contains(&span);
                let base_reg = self.collection(*base)?;
                self.index_elem(
                    base_reg,
                    *index,
                    ops::IndexElemTarget::from_flags(sys_buf, is_f64_arr, raw64_arr, is_arr),
                    false,
                    proved,
                    None,
                )
            }
            TirExpr::Slice {
                base,
                start,
                end,
                inclusive,
            } => {
                let base_reg = self.collection(*base)?;
                self.slice_range(base_reg, *start, *end, *inclusive, false)
            }
            TirExpr::Navigate { base, steps } => self.navigation(*base, steps, span),
            TirExpr::Interpolated(parts) => {
                if parts.is_empty() {
                    return Ok(self.string(""));
                }
                let mut rendered = Vec::with_capacity(parts.len());
                for part in parts {
                    let value = match part {
                        TirStringPart::Text(text) => self.string(text),
                        TirStringPart::Interpolation(expr) => {
                            let value = self.expr(*expr)?;
                            self.runtime(RuntimeOp::Text, vec![value])
                        }
                    };
                    rendered.push(value);
                }
                match rendered.as_slice() {
                    [only] => Ok(*only),
                    [a, b] => Ok(self.runtime(RuntimeOp::Concat, vec![*a, *b])),
                    _ => {
                        let array = self.runtime(RuntimeOp::ArrayNew, Vec::new());
                        for part in rendered {
                            self.runtime(RuntimeOp::Append, vec![array, part]);
                        }
                        Ok(self.runtime(RuntimeOp::ConcatMany, vec![array]))
                    }
                }
            }
            TirExpr::Range { .. } | TirExpr::Quote(_) | TirExpr::Unsupported => {
                Err(self.unsupported(span, "this expression form"))
            }
        }
    }

    pub(super) fn lower_statements(
        &mut self,
        statements: &[TirStmtId],
        tail: bool,
    ) -> Result<Register> {
        let scope_depth = self.scopes.len();
        let names: Vec<_> = self.locals.keys().copied().collect();
        let mut result = self.unit();
        for (index, &stmt_id) in statements.iter().enumerate() {
            if self.current.is_none() {
                break;
            }
            let stmt_node = self.tir().stmt(stmt_id);
            if let TirStmt::With(handlers) = &stmt_node.kind
                && handlers.iter().any(|h| h.is_ctl)
            {
                let rest = statements.get(index + 1..).unwrap_or_default();
                result = self.lower_with_ctl(handlers, rest, stmt_node.span)?;
                break;
            }
            result = if tail
                && index + 1 == statements.len()
                && let TirStmt::Expr(expr) = stmt_node.kind
            {
                self.expr_at(expr, true)?
            } else {
                self.statement(stmt_id)?
            };
        }
        if self.current.is_some()
            && let Some(&last_stmt) = statements.last()
            && let TirStmt::Expr(tail_expr) = self.tir().stmt(last_stmt).kind
        {
            self.disarm_consumed_expr(tail_expr);
        }
        self.unwind_scopes_to(scope_depth);
        self.locals
            .retain(|&name, _| names.binary_search(&name).is_ok());
        Ok(result)
    }

    pub(super) fn statement(&mut self, id: TirStmtId) -> Result<Register> {
        let node = self.tir().stmt(id);
        match &node.kind {
            TirStmt::Expr(expr) => self.expr(*expr),
            TirStmt::Binding {
                pattern,
                value,
                fallback,
                is_meta,
                input_handoff,
            } => {
                if *is_meta {
                    return Ok(self.unit());
                }
                let val_ty = self.expr_ty(*value);
                let value_reg = self.expr(*value)?;
                if let Some(inputs) = input_handoff {
                    for &input in inputs {
                        self.disarm_consumed_expr(input);
                    }
                } else {
                    self.disarm_consumed_expr(*value);
                }
                if let Some(fallback) = *fallback {
                    if let Some(ref ty) = val_ty
                        && !self.pat_is_gadt_reachable(*pattern, ty)
                    {
                        self.expr(fallback)?;
                        self.terminate(Terminator::Unreachable);
                        return Ok(self.unit());
                    }
                    let good = self.block(0);
                    let bad = self.block(0);
                    self.test_pattern(*pattern, value_reg, good, bad)?;
                    let prior = self.locals.clone();
                    let scopes = self.scopes.clone();
                    self.current = Some(bad);
                    self.expr(fallback)?;
                    self.terminate(Terminator::Unreachable);
                    self.locals = prior;
                    self.scopes = scopes;
                    self.current = Some(good);
                }
                self.bind(*pattern, value_reg)?;
                Ok(self.unit())
            }
            TirStmt::Defer {
                expr: defer_expr,
                disarm_target,
            } => {
                let defer_span = self.tir().expr(*defer_expr).span;
                let captures = self.collect_captures_in_spans(std::iter::once(defer_span));
                let capture_args: Vec<Register> = captures
                    .iter()
                    .map(|id| self.locals.get(id).copied().unwrap_or_else(|| self.unit()))
                    .collect();
                let function = self.global.queue_inherited(
                    Work::DeferThunk {
                        expr: *defer_expr,
                        captures,
                        types: self.types.clone(),
                        statics: self.statics.clone(),
                        alloc_mode: self.alloc_mode,
                    },
                    &self.mono_chain,
                );
                self.scopes.push(ScopeAction::Defer {
                    function,
                    capture_args,
                    disarm_target: *disarm_target,
                });
                Ok(self.unit())
            }
            TirStmt::With(handlers) => {
                self.lower_with_fn_frame(handlers, node.span)?;
                Ok(self.unit())
            }
            TirStmt::WithCall {
                callee,
                call_span,
                args,
                try_span,
                binding,
                ..
            } => {
                let args = args.clone();
                self.lower_with_call(*callee, *call_span, &args, *try_span, *binding, node.span)
            }
            TirStmt::Noop => Ok(self.unit()),
        }
    }

    pub(super) fn lower_with_fn_frame(
        &mut self,
        handlers: &[lang_ty::tir::TirHandler],
        span: Span,
    ) -> Result<()> {
        if let [handler] = handlers
            && !handler.is_ctl
        {
            if let Some(ops) = self
                .global
                .typed
                .whole_effect_evidence(handler.op_span, &self.types)
            {
                match ops.as_slice() {
                    [] => {
                        if self
                            .eval_inline_whole_effect_record(handler.value)?
                            .is_none()
                        {
                            let _ = self.expr(handler.value)?;
                        }
                    }
                    [(op_name, op_label)] => {
                        let op_id = self.global.effect_op_id(op_label);
                        let key = self.instruction(Instruction::RawU64(op_id));
                        let field_val = if let Some(mut provided) =
                            self.eval_inline_whole_effect_record(handler.value)?
                        {
                            provided.remove(op_name).unwrap_or_else(|| self.unit())
                        } else {
                            let rec_ty = self
                                .tir()
                                .expr(handler.value)
                                .ty
                                .as_ref()
                                .map(|ty| self.concrete(ty));
                            let rec_val = self.expr(handler.value)?;
                            self.read_record_field(rec_val, rec_ty.as_ref(), op_name)
                        };
                        let push_blk = self.current;
                        if let Some(cur) = push_blk {
                            let loc_id = self.global.record_source_loc(span);
                            if let Some(blk) = self.function.blocks.get_mut(cur.0) {
                                blk.source_loc = loc_id;
                            }
                        }
                        self.runtime(RuntimeOp::HandlerPushFn, vec![key, field_val]);
                        self.scopes.push(ScopeAction::PopHandler(push_blk));
                    }
                    _ => {
                        let entries = self.runtime(RuntimeOp::ArrayNew, Vec::new());
                        self.append_whole_effect_entries(handler, entries, false)?;
                        let push_blk = self.current;
                        if let Some(cur) = push_blk {
                            let loc_id = self.global.record_source_loc(span);
                            if let Some(blk) = self.function.blocks.get_mut(cur.0) {
                                blk.source_loc = loc_id;
                            }
                        }
                        self.runtime(RuntimeOp::HandlerPushFnFrame, vec![entries]);
                        self.scopes.push(ScopeAction::PopHandler(push_blk));
                    }
                }
                return Ok(());
            }
            let operation = handler
                .op_def
                .ok_or_else(|| self.unsupported(span, "unresolved handler"))?;
            let label = self
                .global
                .typed
                .operation_evidence(operation, handler.op_span, &self.types)
                .ok_or_else(|| self.unsupported(span, "invalid handler operation"))?;
            let op_id = self.global.effect_op_id(&label);
            let key = self.instruction(Instruction::RawU64(op_id));
            let value = self.expr(handler.value)?;
            let push_blk = self.current;
            if let Some(cur) = push_blk {
                let loc_id = self.global.record_source_loc(span);
                if let Some(blk) = self.function.blocks.get_mut(cur.0) {
                    blk.source_loc = loc_id;
                }
            }
            self.runtime(RuntimeOp::HandlerPushFn, vec![key, value]);
            self.scopes.push(ScopeAction::PopHandler(push_blk));
            return Ok(());
        }
        if let Some(entries) = self.encode_fn_frame(handlers, span)? {
            let push_blk = self.current;
            if let Some(cur) = push_blk {
                let loc_id = self.global.record_source_loc(span);
                if let Some(blk) = self.function.blocks.get_mut(cur.0) {
                    blk.source_loc = loc_id;
                }
            }
            self.runtime(RuntimeOp::HandlerPushFnFrame, vec![entries]);
            self.scopes.push(ScopeAction::PopHandler(push_blk));
        }
        Ok(())
    }

    fn lower_with_call(
        &mut self,
        callee: DefinitionId,
        call_span: Span,
        args: &[lang_ty::tir::TirArg],
        try_span: Option<Span>,
        binding: Option<TirPatId>,
        stmt_span: Span,
    ) -> Result<Register> {
        let function = self
            .global
            .declaration(callee)
            .ok_or_else(|| self.unsupported(stmt_span, "missing with fn declaration"))?;
        let params = function.params.clone();
        let body_expr = function.body.ok_or_else(|| {
            self.unsupported(
                stmt_span,
                &format!(
                    "with fn '{}' from interface (.rili) requires full source to inline",
                    self.global.typed.hir.definition(callee).name.value
                ),
            )
        })?;
        let metadata = self
            .global
            .typed
            .static_arguments(call_span, &self.statics, &self.types)?;
        let arg_values = self.arguments(&params, args, &metadata, call_span)?;
        self.disarm_consumed_args(args);
        let (callee_types, callee_statics) = self.project_callee_env(callee, call_span, metadata);

        let entry_scope_depth = self.scopes.len();
        let saved_locals = self.locals.clone();
        let saved_types = std::mem::replace(&mut self.types, callee_types);
        let saved_statics = std::mem::replace(&mut self.statics, callee_statics);
        let saved_inline_return = self.inline_return.take();

        let mut val_iter = arg_values.into_iter();
        for param in &params {
            if param.is_meta {
                continue;
            }
            if let Some(val) = val_iter.next() {
                if let Some(pat) = param.pattern {
                    self.bind(pat, val)?;
                } else if let Some(def) = param.def {
                    self.bind_param_def(def, val);
                }
            }
        }

        let end = self.block(1);
        let early_try = try_span.map(|_| self.block(1));

        let lower_res: Result<()> = (|| {
            if let TirExpr::Block { stmts, .. } = &self.tir().expr(body_expr).kind {
                let stmts = stmts.clone();
                let last_scope_idx = stmts.iter().rposition(|&sid| {
                    matches!(
                        self.tir().stmt(sid).kind,
                        TirStmt::Defer { .. } | TirStmt::With(_) | TirStmt::WithCall { .. }
                    )
                });
                let mut result = self.unit();
                for (idx, &stmt_id) in stmts.iter().enumerate() {
                    if self.current.is_none() {
                        break;
                    }
                    let before_last_scope = last_scope_idx.is_some_and(|last| idx < last);
                    if before_last_scope && let Some(early_block) = early_try {
                        self.inline_return = Some((early_block, entry_scope_depth, Vec::new()));
                    } else {
                        self.inline_return = Some((end, self.scopes.len(), Vec::new()));
                    }
                    let stmt_node = self.tir().stmt(stmt_id);
                    result = match &stmt_node.kind {
                        TirStmt::With(handlers) => {
                            let handlers = handlers.clone();
                            self.lower_with_fn_frame(&handlers, stmt_node.span)?;
                            self.unit()
                        }
                        _ => self.statement(stmt_id)?,
                    };
                }
                if self.current.is_some() {
                    if let Some(&last_stmt) = stmts.last()
                        && let TirStmt::Expr(tail_expr) = self.tir().stmt(last_stmt).kind
                    {
                        self.disarm_consumed_expr(tail_expr);
                    }
                    self.terminate(Terminator::Jump(end, vec![result]));
                }
            } else {
                self.inline_return = Some((end, self.scopes.len(), Vec::new()));
                let result = self.expr(body_expr)?;
                if self.current.is_some() {
                    self.disarm_consumed_expr(body_expr);
                    self.terminate(Terminator::Jump(end, vec![result]));
                }
            }
            Ok(())
        })();

        self.locals = saved_locals;
        self.types = saved_types;
        self.statics = saved_statics;
        self.inline_return = saved_inline_return;
        lower_res?;

        if let (Some(early_block), Some(_)) = (early_try, try_span) {
            let early_used = self.function.blocks.iter().any(|b| {
                b.terminator
                    .as_ref()
                    .is_some_and(|t| t.successors().contains(&early_block))
            });
            if early_used {
                let post_scopes = self.scopes.clone();
                self.scopes.truncate(entry_scope_depth);
                self.current = Some(early_block);
                let early_val = self
                    .params(early_block)
                    .first()
                    .copied()
                    .unwrap_or_else(|| self.unit());
                let _ = self.propagate(early_val)?;
                if self.current.is_some() {
                    self.terminate(Terminator::Unreachable);
                }
                self.scopes = post_scopes;
            }
        }

        let end_used = self.function.blocks.iter().any(|b| {
            b.terminator
                .as_ref()
                .is_some_and(|t| t.successors().contains(&end))
        });
        if !end_used {
            self.current = None;
            return Ok(self.unit());
        }

        self.current = Some(end);
        let mut ret_reg = self
            .params(end)
            .first()
            .copied()
            .unwrap_or_else(|| self.unit());
        if try_span.is_some() {
            ret_reg = self.propagate(ret_reg)?;
        }
        if self.current.is_some()
            && let Some(pat) = binding
        {
            self.bind(pat, ret_reg)?;
        }
        Ok(self.unit())
    }

    pub(super) fn defaults(
        &mut self,
        mut id: DefinitionId,
        provided: &mut BTreeMap<String, Register>,
    ) -> Result<()> {
        if self.global.typed.hir.definition(id).kind == DefinitionKind::Generic {
            if let Some(Ty::Adt(adt)) = self.types.get(&id) {
                id = adt.definition;
            } else {
                return Ok(());
            }
        }
        let Some(declared) = self.tir().record_defaults(id) else {
            return Ok(());
        };
        let old = self.locals.clone();
        let result = (|| {
            for field in declared {
                if let Some(&value) = provided.get(&field.name) {
                    if let Some(def) = field.def {
                        self.bind_def(def, value);
                    }
                } else if let Some(default) = field.default {
                    let value = self.expr(default)?;
                    if let Some(def) = field.def {
                        self.bind_def(def, value);
                    }
                    provided.insert(field.name.clone(), value);
                }
            }
            Ok(())
        })();
        self.locals = old;
        result
    }

    pub(super) fn unwrap_nominal_ty(&self, ty: &Ty) -> Ty {
        let mut current = self.concrete(ty);
        for _ in 0..16 {
            let base = current.base_ty().clone();
            match base {
                Ty::Adt(adt) if adt.kind == lang_ty::AdtKind::Nominal => {
                    if self.global.typed.hir.unit_constructor(adt.definition) {
                        return Ty::Unit;
                    }
                    let Some(inner) = self.global.typed.nominal_layout(&adt) else {
                        break;
                    };
                    current = self.concrete(&inner);
                }
                _ => break,
            }
        }
        current
    }

    pub(super) fn unwrap_record_ty(
        &self,
        ty: &Ty,
    ) -> Option<(BTreeMap<String, lang_ty::Member>, bool)> {
        match self.unwrap_nominal_ty(ty).base_ty().clone() {
            Ty::Record(fields, open) => Some((fields, open)),
            _ => None,
        }
    }

    pub(super) fn record_f64_fields(&self, ty: Option<&Ty>) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        let Some(ty) = ty else {
            return out;
        };
        if let Some((fields, false)) = self.unwrap_record_ty(ty) {
            for (name, member) in fields {
                if member.ty.erased_base() == Ty::F64 {
                    out.insert(name);
                }
            }
        }
        out
    }

    pub(super) fn read_record_field(
        &mut self,
        record: Register,
        record_ty: Option<&Ty>,
        field: &str,
    ) -> Register {
        if let Some((slot, is_f64)) = self.record_field_info(record_ty, field) {
            let idx = self.instruction(Instruction::RawU64(slot as u64));
            if is_f64 {
                let raw = self.runtime(RuntimeOp::RecordGetF64, vec![record, idx]);
                self.instruction(Instruction::BoxF64(raw))
            } else {
                self.runtime(RuntimeOp::RecordGet, vec![record, idx])
            }
        } else {
            let key = self.string(field);
            self.runtime(RuntimeOp::Load, vec![record, key])
        }
    }

    pub(super) fn lower_record_literal(
        &mut self,
        fields: &[TirRecordField],
        spread: Option<TirExprId>,
        defaults_def: Option<DefinitionId>,
        span: Span,
    ) -> Result<Register> {
        let mut provided = BTreeMap::new();
        for field in fields {
            let value = self.expr(field.value)?;
            provided.insert(field.name.clone(), value);
        }
        let spread_val = if let Some(spread_id) = spread {
            let raw_ty = self.tir().expr(spread_id).ty.clone();
            let base = self.expr(spread_id)?;
            Some((spread_id, raw_ty, base))
        } else {
            None
        };
        for field in fields {
            self.disarm_consumed_expr(field.value);
        }
        if let Some((spread_id, raw_ty, base)) = spread_val {
            self.disarm_consumed_expr(spread_id);
            if let Some(ref ty) = raw_ty
                && let Some((spread_fields, _)) = self.unwrap_record_ty(ty)
            {
                for fname in spread_fields.keys() {
                    if provided.contains_key(fname) {
                        continue;
                    }
                    let val = self.read_record_field(base, raw_ty.as_ref(), fname);
                    provided.insert(fname.clone(), val);
                }
            }
        }
        if let Some(def) = defaults_def {
            self.defaults(def, &mut provided)?;
        }
        let concrete_rec_ty = self.global.typed.types.get(&span).map(|t| self.concrete(t));
        let field_tys: Option<BTreeMap<String, Ty>> = concrete_rec_ty.as_ref().and_then(|t| {
            self.unwrap_record_ty(t)
                .map(|(fs, _)| fs.into_iter().map(|(k, m)| (k, m.ty)).collect())
        });
        let f64_fields = self.record_f64_fields(self.global.typed.types.get(&span));
        let use_arena = self.arena_depth > 0
            && (self.function.mem_policy.is_strict()
                || concrete_rec_ty
                    .as_ref()
                    .and_then(|t| self.global.typed.is_flat_arena_layout(t))
                    == Some(true));
        Ok(self.build_record_in_typed(provided, &f64_fields, field_tys.as_ref(), use_arena))
    }

    pub(super) fn build_record(
        &mut self,
        provided: BTreeMap<String, Register>,
        f64_fields: &BTreeSet<String>,
    ) -> Register {
        self.build_record_in_typed(provided, f64_fields, None, false)
    }

    pub(super) fn build_record_in(
        &mut self,
        provided: BTreeMap<String, Register>,
        f64_fields: &BTreeSet<String>,
        use_arena: bool,
    ) -> Register {
        self.build_record_in_typed(provided, f64_fields, None, use_arena)
    }

    pub(super) fn build_record_in_typed(
        &mut self,
        provided: BTreeMap<String, Register>,
        f64_fields: &BTreeSet<String>,
        field_tys: Option<&BTreeMap<String, Ty>>,
        use_arena: bool,
    ) -> Register {
        let shape_spec: Vec<(String, bool)> = provided
            .keys()
            .map(|k| (k.clone(), f64_fields.contains(k)))
            .collect();
        let values: Vec<(Register, bool, Option<&Ty>)> = provided
            .into_iter()
            .map(|(k, v)| {
                let is_f64 = f64_fields.contains(&k);
                let fty = field_tys.and_then(|m| m.get(&k));
                (v, is_f64, fty)
            })
            .collect();
        let shape_id = self.global.intern_record_shape(shape_spec);
        let shape = self.instruction(Instruction::RawU64(u64::from(shape_id)));
        if use_arena {
            let len = self.instruction(Instruction::RawU64(values.len() as u64));
            let record = self.runtime(RuntimeOp::ArenaRecordNew, vec![shape, len]);
            for (i, (val, is_f64, _)) in values.into_iter().enumerate() {
                let idx = self.instruction(Instruction::RawU64(i as u64));
                if is_f64 {
                    let raw = self.instruction(Instruction::UnboxF64(val));
                    self.runtime(RuntimeOp::RecordSetF64, vec![record, idx, raw]);
                } else {
                    self.runtime(RuntimeOp::RecordSet, vec![record, idx, val]);
                }
            }
            return record;
        }
        if self.use_stack_flat() && values.len() <= 64 {
            let mut ptr_mask = 0u64;
            for (i, &(val, is_f64, fty)) in values.iter().enumerate() {
                if !is_f64 && self.field_may_be_nested_ptr(val, fty, true) {
                    ptr_mask |= 1u64 << i;
                }
            }
            let record = self.instruction(Instruction::StackCompositeInit {
                kind: crate::StackCompositeKind::Record,
                len: values.len(),
                aux: shape_id,
                ptr_mask,
            });
            for (i, (val, is_f64, _)) in values.into_iter().enumerate() {
                let idx = self.instruction(Instruction::RawU64(i as u64));
                if is_f64 {
                    let raw = self.instruction(Instruction::UnboxF64(val));
                    self.runtime(RuntimeOp::RecordSetF64, vec![record, idx, raw]);
                } else {
                    self.runtime(RuntimeOp::RecordSet, vec![record, idx, val]);
                }
            }
            return record;
        }
        // On managed high-level targets (JS/Python), records store native float
        // values (`number` / `float`) directly rather than raw IEEE-754 `u64`
        // bit patterns, so `Record1..4`'s `BitcastF64ToU64` packing would store
        // an integer bit pattern instead of a float. Fall through to
        // `RecordNew` + `RecordSetF64` whenever a short record has `f64` fields.
        let is_high_level_target = matches!(
            self.global.target,
            lang_source::target::CompileTarget::JsNode
                | lang_source::target::CompileTarget::JsBrowser
                | lang_source::target::CompileTarget::Py
        );
        if values.len() <= 4
            && (!is_high_level_target || values.iter().all(|(_, is_f64, _)| !*is_f64))
        {
            let mut args = Vec::with_capacity(values.len() + 1);
            args.push(shape);
            for (v, is_f64, _) in values {
                if is_f64 {
                    let raw = self.instruction(Instruction::UnboxF64(v));
                    let bits = self.instruction(Instruction::BitcastF64ToU64(raw));
                    args.push(bits);
                } else {
                    args.push(v);
                }
            }
            let op = match args.len() - 1 {
                0 => RuntimeOp::Record0,
                1 => RuntimeOp::Record1,
                2 => RuntimeOp::Record2,
                3 => RuntimeOp::Record3,
                _ => RuntimeOp::Record4,
            };
            return self.runtime(op, args);
        }
        let len = self.instruction(Instruction::RawU64(values.len() as u64));
        let record = self.runtime(RuntimeOp::RecordNew, vec![shape, len]);
        for (i, (val, is_f64, _)) in values.into_iter().enumerate() {
            let idx = self.instruction(Instruction::RawU64(i as u64));
            if is_f64 {
                let raw = self.instruction(Instruction::UnboxF64(val));
                self.runtime(RuntimeOp::RecordSetF64, vec![record, idx, raw]);
            } else {
                self.runtime(RuntimeOp::RecordSet, vec![record, idx, val]);
            }
        }
        record
    }

    pub(super) fn record_field_info(&self, ty: Option<&Ty>, field: &str) -> Option<(usize, bool)> {
        let (fields, false) = self.unwrap_record_ty(ty?)? else {
            return None;
        };
        let (idx, (_, member)) = fields
            .iter()
            .enumerate()
            .find(|(_, (k, _))| k.as_str() == field)?;
        if member.ty.erased_base() == Ty::Unknown {
            return None;
        }
        Some((idx, member.ty.erased_base() == Ty::F64))
    }

    pub(super) fn constant(&mut self, value: &Value, span: Span) -> Result<Register> {
        Ok(match value {
            Value::Unit => self.unit(),
            Value::Bool(value) => self.boolean(*value),
            Value::Int(value) => self.integer(&value.to_string()),
            Value::F32(bits) => {
                let raw = self.instruction(Instruction::F32Const(*bits));
                self.instruction(Instruction::BoxF32(raw))
            }
            Value::F64(bits) => {
                let raw = self.instruction(Instruction::FloatConst(*bits));
                self.instruction(Instruction::BoxF64(raw))
            }
            Value::Str(text) => self.string(text),
            Value::Bytes(bytes) => {
                self.instruction(Instruction::Bytes(bytes.clone().into_boxed_slice()))
            }
            Value::Array(items)
                if self.is_f64_array_ty(self.global.typed.types.get(&span))
                    || (!items.is_empty()
                        && items.iter().all(|v| matches!(v.as_ref(), Value::F64(_)))) =>
            {
                let op = if self.arena_depth > 0 {
                    RuntimeOp::ArenaF64ArrayNew
                } else {
                    RuntimeOp::F64ArrayNew
                };
                let array = self.runtime(op, Vec::new());
                for item in items.iter() {
                    let item = self.constant(&item, span)?;
                    let raw = self.instruction(Instruction::UnboxF64(item));
                    self.runtime(RuntimeOp::F64ArrayPush, vec![array, raw]);
                }
                array
            }
            Value::Array(items) => {
                let op = if self.arena_depth > 0 {
                    RuntimeOp::ArenaArrayNew
                } else {
                    RuntimeOp::ArrayNew
                };
                let array = self.runtime(op, Vec::new());
                for item in items.iter() {
                    let item = self.constant(&item, span)?;
                    self.runtime(RuntimeOp::Append, vec![array, item]);
                }
                array
            }
            Value::Tuple(items) => {
                let mut elems = Vec::with_capacity(items.len());
                for item in items {
                    elems.push(self.constant(item, span)?);
                }
                self.build_tuple(elems)
            }
            Value::Record(fields) => {
                let mut provided = BTreeMap::new();
                let mut f64_fields = BTreeSet::new();
                for (key, item) in fields {
                    if matches!(item, Value::F64(_)) {
                        f64_fields.insert(key.clone());
                    }
                    let item = self.constant(item, span)?;
                    provided.insert(key.clone(), item);
                }
                self.build_record(provided, &f64_fields)
            }
            Value::Map(fields) => {
                let map = self.runtime(RuntimeOp::MapNew, Vec::new());
                for (key, item) in fields {
                    let key = self.constant(key, span)?;
                    let item = self.constant(item, span)?;
                    self.runtime(RuntimeOp::Store, vec![map, key, item]);
                }
                map
            }
            Value::Tag(tag, items) => {
                let items = items
                    .iter()
                    .map(|item| self.constant(item, span))
                    .collect::<Result<Vec<_>>>()?;
                self.tag(tag, items)
            }
            Value::Type(_)
            | Value::Entity(_)
            | Value::Observation(..)
            | Value::Closure(_)
            | Value::Range { .. }
            | Value::TypeFnRef(_) => {
                return Err(self.unsupported(span, "static-only value in runtime code"));
            }
        })
    }

    pub(super) fn read(&mut self, source: DefinitionId, span: Span) -> Result<Register> {
        if let Some(value) = self.statics.get(&source).cloned() {
            return self.constant(&value, span);
        }
        if let Some(&value) = self.locals.get(&source) {
            if self.global.is_boxed(source) {
                let key = self.integer("0");
                return Ok(self.runtime(RuntimeOp::Load, vec![value, key]));
            }
            return Ok(value);
        }
        let def = self.global.typed.hir.definition(source);
        if matches!(def.kind, DefinitionKind::Variant(_) | DefinitionKind::Type)
            && let Some(Ty::Callable(signature)) = self.global.typed.types.get(&span)
        {
            let arity = signature.parameters.len();
            let function = self.global.queue(Work::Constructor(source, arity));
            let environment = self.unit();
            return Ok(self.box_closure(function, arity, environment));
        }
        match def.kind {
            DefinitionKind::Constant => match self.tir().constant(source) {
                Some(TirConst::Expr(expr)) => {
                    if let Some(slot_idx) = self.try_lower_static_slot(source, *expr, span)? {
                        return Ok(self.instruction(Instruction::StaticSlotAddr(slot_idx)));
                    }
                    self.expr(*expr)
                }
                Some(TirConst::Resource { kind, bytes }) => {
                    let blob_id = self.global.intern_rodata(bytes.clone());
                    Ok(self.instruction(match kind {
                        TirResourceKind::Str => Instruction::StaticText(blob_id),
                        TirResourceKind::Bytes => Instruction::StaticBytes(blob_id),
                    }))
                }
                None => Err(self.unsupported(span, "uninitialized constant")),
            },
            DefinitionKind::Variant(_) => Ok(self.tag(&def.name.value, Vec::new())),
            DefinitionKind::Type if self.global.typed.hir.unit_constructor(source) => {
                Ok(self.unit())
            }
            DefinitionKind::Function
                if self
                    .global
                    .typed
                    .operation_evidence(source, span, &self.types)
                    .is_some() =>
            {
                let label = self
                    .global
                    .typed
                    .operation_evidence(source, span, &self.types)
                    .unwrap_or_else(|| lang_source::ice!("checked effect operation evidence"));
                let arity = self
                    .global
                    .declaration(source)
                    .map_or(0, |f| f.params.iter().filter(|p| !p.is_meta).count());
                let id = self.global.queue(Work::EffectOp {
                    id: source,
                    label,
                    arity,
                });
                let environment = self.unit();
                Ok(self.box_closure(id, arity, environment))
            }
            DefinitionKind::Function if self.global.declaration(source).is_some() => {
                let captures = self.named_tail_captures(source);
                let environment = self.environment(&captures);
                let metadata =
                    self.global
                        .typed
                        .static_arguments(span, &self.statics, &self.types)?;
                let (types, statics) = self.project_callee_env(source, span, metadata);
                // A managed caller can supply this function to a strict
                // callback parameter. Lower the declared contract even
                // when the function is taken by value.
                let caller_strict_flat = self.function.mem_policy.is_strict();
                let alloc_mode =
                    if caller_strict_flat || self.global.fn_is_nogc(source, self.alloc_mode) {
                        super::AllocMode::Stack
                    } else {
                        super::AllocMode::Gc
                    };
                let id = self.global.queue_named_checked(
                    Work::Named {
                        id: source,
                        types,
                        captures,
                        statics,
                        alloc_mode,
                        for_addr_taken: true,
                        caller_strict_flat,
                    },
                    &self.mono_chain,
                    span,
                )?;
                let arity = self
                    .global
                    .declaration(source)
                    .map_or(0, |f| f.params.iter().filter(|p| !p.is_meta).count());
                Ok(self.box_closure(id, arity, environment))
            }
            DefinitionKind::Primitive(_)
                if self.global.typed.hir.runtime_op(source).is_some()
                    || self.global.typed.hir.intrinsic(source)
                        == Some(lang_hir::Intrinsic::StringRepr) =>
            {
                let op = self
                    .global
                    .typed
                    .hir
                    .runtime_op(source)
                    .unwrap_or(RuntimeOp::Inspect);
                let arity = self
                    .global
                    .declaration(source)
                    .map_or(0, |f| f.params.iter().filter(|p| !p.is_meta).count());
                let id = self.global.queue(Work::Primitive(source, op, arity));
                let environment = self.unit();
                Ok(self.box_closure(id, arity, environment))
            }
            DefinitionKind::Primitive(_)
                if self
                    .global
                    .typed
                    .hir
                    .intrinsic(source)
                    .is_some_and(Self::is_float_intrinsic) =>
            {
                let intr = self
                    .global
                    .typed
                    .hir
                    .intrinsic(source)
                    .unwrap_or_else(|| lang_source::ice!("checked float intrinsic"));
                let is_f32 = self
                    .global
                    .typed
                    .types
                    .get(&span)
                    .and_then(|t| match self.concrete(t) {
                        Ty::Callable(c) => Some(c),
                        _ => None,
                    })
                    .is_some_and(|c| match intr {
                        lang_hir::Intrinsic::NumericToFloat => {
                            self.concrete(&c.result).erased_base() == Ty::F32
                        }
                        _ => c
                            .parameters
                            .first()
                            .is_some_and(|p| self.concrete(&p.ty).erased_base() == Ty::F32),
                    });
                let arity = self
                    .global
                    .declaration(source)
                    .map_or(0, |f| f.params.iter().filter(|p| !p.is_meta).count());
                let id = self
                    .global
                    .queue(Work::FloatIntrinsic(source, intr, is_f32, arity));
                let environment = self.unit();
                Ok(self.box_closure(id, arity, environment))
            }
            _ => Err(self.unsupported(span, "first-class callable or uninitialized local")),
        }
    }

    pub(super) fn lower_tail_jump(
        &mut self,
        target: Option<DefinitionId>,
        args: &[lang_ty::tir::TirArg],
        span: Span,
    ) -> Result<()> {
        let tid = target.ok_or_else(|| self.unsupported(span, "unresolved tail jump"))?;
        let target_fn = self
            .global
            .declaration(tid)
            .ok_or_else(|| self.unsupported(span, "missing tail jump target declaration"))?;
        let mut values = self.arguments(&target_fn.params, args, &BTreeMap::new(), span)?;
        if self.current.is_none() {
            return Ok(());
        }
        let (target_types, target_statics) = self.project_callee_env(tid, span, BTreeMap::new());
        let target_node = (tid, target_types.clone());
        let in_scc = self
            .tail_targets
            .iter()
            .find_map(|(k, v)| (k == &target_node).then(|| v.clone()));
        self.disarm_consumed_args(args);
        self.unwind_scopes_to(0);
        if self.current.is_none() {
            return Ok(());
        }
        if let Some(tinfo) = in_scc {
            let mut staged = Vec::new();
            for (idx, buf_opt) in tinfo.flat_bufs.iter().enumerate() {
                if let Some((canon_buf, b)) = *buf_opt
                    && let Some(&val) = values.get(idx)
                {
                    let tmp = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                    let tmp_val = self.runtime(RuntimeOp::SretCopy, vec![tmp, val]);
                    staged.push((idx, canon_buf, tmp_val));
                }
            }
            for (idx, canon_buf, tmp_val) in staged {
                let final_val = self.runtime(RuntimeOp::SretCopy, vec![canon_buf, tmp_val]);
                if let Some(cell) = values.get_mut(idx) {
                    *cell = final_val;
                }
            }
            self.terminate(Terminator::Jump(tinfo.entry, values));
        } else {
            // Acyclic (DAG-exit) tail jump to a target outside the current SCC.
            let captures = self.named_tail_captures(tid);
            let environment = (!captures.is_empty()).then(|| self.environment(&captures));
            let alloc_mode = if self.arena_depth > 0 {
                super::AllocMode::Arena
            } else if self.global.fn_is_nogc(tid, self.alloc_mode) {
                super::AllocMode::Stack
            } else {
                super::AllocMode::Gc
            };
            let callee_sret = self.global.named_sret_bytes(tid, &target_types, alloc_mode);
            let mut reused_sret = false;
            if callee_sret > 0 {
                if let Some(sret_reg) = self.sret_param
                    && callee_sret == self.function.sret_bytes
                {
                    values.push(sret_reg);
                    reused_sret = true;
                } else {
                    let sbuf = self.instruction(Instruction::StackSretBuf(callee_sret));
                    values.push(sbuf);
                }
            }
            let callee_fn = self.global.queue_named_checked(
                Work::Named {
                    id: tid,
                    types: target_types,
                    captures,
                    statics: target_statics,
                    alloc_mode,
                    for_addr_taken: false,
                    caller_strict_flat: self.function.mem_policy.is_strict(),
                },
                &self.mono_chain,
                span,
            )?;
            let call_target = environment.map_or(Target::Function(callee_fn), |environment| {
                Target::FunctionWithEnv {
                    function: callee_fn,
                    environment,
                }
            });
            let mut ret = self.invoke(call_target, values, false);
            if callee_sret > 0
                && !reused_sret
                && self.alloc_mode == super::AllocMode::Gc
                && self.arena_depth == 0
            {
                ret = self.runtime(RuntimeOp::PromoteToGc, vec![ret]);
            }
            if reused_sret {
                self.terminate(Terminator::Return(ret));
            } else {
                self.return_value(ret)?;
            }
        }
        Ok(())
    }

    pub(super) fn member_key(&mut self, member: &TirMember) -> Result<Register> {
        Ok(match member {
            TirMember::Name(name) => self.string(name),
            TirMember::Index(index) => self.integer(index),
            TirMember::Computed(value) => self.expr(*value)?,
        })
    }

    pub(super) fn project_path(
        &mut self,
        path: &[(bool, lang_ty::tir::TirAccessorStep)],
        mut value: Register,
    ) -> Result<Register> {
        let mut optional = false;
        for (safe, step) in path {
            optional |= *safe;
            match step {
                lang_ty::tir::TirAccessorStep::Member(member) => {
                    let key = self.member_key(member)?;
                    value = self.runtime(
                        if optional {
                            RuntimeOp::SafeMember
                        } else {
                            RuntimeOp::Load
                        },
                        vec![value, key],
                    );
                }
                lang_ty::tir::TirAccessorStep::Raw { flattens_option } => {
                    if optional && *flattens_option {
                        let names: Vec<_> = self.locals.keys().copied().collect();
                        let join = self.block(1 + names.len());
                        let unwrapped = self.navigation_payload(value, join, &names);
                        self.join_with(join, &names, unwrapped);
                        value = self.join_result(join, &names);
                    }
                }
            }
        }
        Ok(value)
    }

    pub(super) fn build_tuple(&mut self, items: Vec<Register>) -> Register {
        self.build_tuple_in(items, false)
    }

    pub(super) fn reg_may_be_nested_ptr(&self, reg: Register) -> bool {
        let ty = self
            .function
            .reg_types
            .get(reg.0)
            .copied()
            .unwrap_or(MirTy::Any);
        !matches!(
            ty,
            MirTy::Unit
                | MirTy::Bool
                | MirTy::SmallInt
                | MirTy::Int
                | MirTy::F32
                | MirTy::RawF32
                | MirTy::RawF64
                | MirTy::RawU64
                | MirTy::IntU64
                | MirTy::IntI64
                | MirTy::RawFnPtr
                | MirTy::Never
        )
    }

    pub(super) fn field_may_be_nested_ptr(
        &self,
        reg: Register,
        ty: Option<&Ty>,
        allow_unboxed_f64: bool,
    ) -> bool {
        if let Some(ty) = ty
            && let Some(nested) = self
                .global
                .typed
                .flat_field_may_be_nested_ptr(ty, allow_unboxed_f64)
        {
            return nested;
        }
        self.reg_may_be_nested_ptr(reg)
    }

    pub(super) fn build_tuple_in(&mut self, items: Vec<Register>, use_arena: bool) -> Register {
        self.build_tuple_in_typed(items, &[], use_arena)
    }

    pub(super) fn build_tuple_in_typed(
        &mut self,
        items: Vec<Register>,
        item_tys: &[Option<Ty>],
        use_arena: bool,
    ) -> Register {
        if use_arena {
            let len = self.instruction(Instruction::RawU64(items.len() as u64));
            let tuple = self.runtime(RuntimeOp::ArenaTupleNew, vec![len]);
            for (idx, item) in items.into_iter().enumerate() {
                let key = self.integer(&idx.to_string());
                self.runtime(RuntimeOp::Store, vec![tuple, key, item]);
            }
            return tuple;
        }
        if self.use_stack_flat() && !items.is_empty() && items.len() <= 64 {
            let mut ptr_mask = 0u64;
            for (i, &item) in items.iter().enumerate() {
                let ty = item_tys.get(i).and_then(|t| t.as_ref());
                if self.field_may_be_nested_ptr(item, ty, false) {
                    ptr_mask |= 1u64 << i;
                }
            }
            let tuple = self.instruction(Instruction::StackCompositeInit {
                kind: crate::StackCompositeKind::Tuple,
                len: items.len(),
                aux: 0,
                ptr_mask,
            });
            for (idx, item) in items.into_iter().enumerate() {
                let key = self.integer(&idx.to_string());
                self.runtime(RuntimeOp::Store, vec![tuple, key, item]);
            }
            return tuple;
        }
        match items.as_slice() {
            [v0] => self.runtime(RuntimeOp::Tuple1, vec![*v0]),
            [v0, v1] => self.runtime(RuntimeOp::Tuple2, vec![*v0, *v1]),
            [v0, v1, v2] => self.runtime(RuntimeOp::Tuple3, vec![*v0, *v1, *v2]),
            [v0, v1, v2, v3] => self.runtime(RuntimeOp::Tuple4, vec![*v0, *v1, *v2, *v3]),
            _ => {
                let len = self.instruction(Instruction::RawU64(items.len() as u64));
                let tuple = self.runtime(RuntimeOp::TupleNew, vec![len]);
                for (idx, item) in items.into_iter().enumerate() {
                    let key = self.integer(&idx.to_string());
                    self.runtime(RuntimeOp::Store, vec![tuple, key, item]);
                }
                tuple
            }
        }
    }

    pub(super) fn tag(&mut self, name: &str, args: Vec<Register>) -> Register {
        self.tag_in(name, args, false)
    }

    pub(super) fn tag_in(&mut self, name: &str, args: Vec<Register>, use_arena: bool) -> Register {
        self.tag_in_typed(name, args, &[], use_arena)
    }

    pub(super) fn tag_in_typed(
        &mut self,
        name: &str,
        args: Vec<Register>,
        arg_tys: &[Option<Ty>],
        use_arena: bool,
    ) -> Register {
        let tag_id = self.global.intern_tag(name);
        if use_arena && !args.is_empty() {
            let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
            let len = self.instruction(Instruction::RawU64(args.len() as u64));
            let tag = self.runtime(RuntimeOp::ArenaTagNew, vec![id, len]);
            for (idx, arg) in args.into_iter().enumerate() {
                let key = self.integer(&idx.to_string());
                self.runtime(RuntimeOp::Store, vec![tag, key, arg]);
            }
            return tag;
        }
        if self.use_stack_flat() && !args.is_empty() && args.len() <= 64 {
            let mut ptr_mask = 0u64;
            for (i, &arg) in args.iter().enumerate() {
                let ty = arg_tys.get(i).and_then(|t| t.as_ref());
                if self.field_may_be_nested_ptr(arg, ty, false) {
                    ptr_mask |= 1u64 << i;
                }
            }
            let tag = self.instruction(Instruction::StackCompositeInit {
                kind: crate::StackCompositeKind::Tag,
                len: args.len(),
                aux: tag_id,
                ptr_mask,
            });
            for (idx, arg) in args.into_iter().enumerate() {
                let key = self.integer(&idx.to_string());
                self.runtime(RuntimeOp::Store, vec![tag, key, arg]);
            }
            return tag;
        }
        match args.as_slice() {
            [] => self.instruction(Instruction::Handle((u64::from(tag_id) << 3) | 4)),
            [v0] => {
                let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
                self.runtime(RuntimeOp::Tag1, vec![id, *v0])
            }
            [v0, v1] => {
                let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
                self.runtime(RuntimeOp::Tag2, vec![id, *v0, *v1])
            }
            [v0, v1, v2] => {
                let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
                self.runtime(RuntimeOp::Tag3, vec![id, *v0, *v1, *v2])
            }
            [v0, v1, v2, v3] => {
                let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
                self.runtime(RuntimeOp::Tag4, vec![id, *v0, *v1, *v2, *v3])
            }
            _ => {
                let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
                let len = self.instruction(Instruction::RawU64(args.len() as u64));
                let tag = self.runtime(RuntimeOp::TagNNew, vec![id, len]);
                for (idx, arg) in args.into_iter().enumerate() {
                    let key = self.integer(&idx.to_string());
                    self.runtime(RuntimeOp::Store, vec![tag, key, arg]);
                }
                tag
            }
        }
    }

    pub(super) fn is_tag(&mut self, value: Register, name: &str, inline_unit_ok: bool) -> Register {
        let tag_id = self.global.intern_tag(name);
        if inline_unit_ok {
            return self.instruction(Instruction::EqConst {
                value,
                constant: (u64::from(tag_id) << 3) | 4,
            });
        }
        let id = self.instruction(Instruction::RawU64(u64::from(tag_id)));
        self.runtime(RuntimeOp::IsTagId, vec![value, id])
    }
}
