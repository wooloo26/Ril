use super::*;

impl Builder<'_, '_> {
    pub(super) fn per_loop(
        &mut self,
        source: &TirInSource,
        pattern: TirPatId,
        state: Option<&TirRecurInit>,
        body: TirExprId,
        exit: Option<TirExprId>,
    ) -> Result<Register> {
        enum IterSourceKind {
            Range { inclusive: bool },
            Array(Register),
            FloatArray(Register),
            Raw64Array(Register, crate::StackArrayElem),
            Bytes(Register),
            Map(Register),
            Set(Register),
        }
        let (start_reg, end_reg, kind) = match source {
            TirInSource::Range {
                start,
                end,
                inclusive,
            } => {
                let lo = self.expr(*start)?;
                let hi = self.expr(*end)?;
                (
                    lo,
                    hi,
                    IterSourceKind::Range {
                        inclusive: *inclusive,
                    },
                )
            }
            TirInSource::Array(src) => {
                let is_f64 = self.is_f64_array_expr(*src);
                let raw64 = self.raw64_array_elem_expr(*src);
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (
                    zero,
                    len_reg,
                    if is_f64 {
                        IterSourceKind::FloatArray(coll)
                    } else if let Some(elem) = raw64 {
                        IterSourceKind::Raw64Array(coll, elem)
                    } else {
                        IterSourceKind::Array(coll)
                    },
                )
            }
            TirInSource::FloatArray(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, IterSourceKind::FloatArray(coll))
            }
            TirInSource::Bytes(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, IterSourceKind::Bytes(coll))
            }
            TirInSource::Map(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, IterSourceKind::Map(coll))
            }
            TirInSource::Set(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, IterSourceKind::Set(coll))
            }
        };

        let mut init_regs = vec![start_reg];
        let mut fold_sret_buf: Option<(Register, u32)> = None;
        if let Some(st) = state {
            let mut val = self.expr(st.value)?;
            let flat_b = if self.use_stack_flat() {
                self.tir()
                    .expr(st.value)
                    .ty
                    .as_ref()
                    .or(self.tir().pat(st.pattern).ty.as_ref())
                    .and_then(|t| self.global.typed.strict_flat_sret_bytes(&self.concrete(t)))
                    .filter(|&b| b > 0)
                    .map(|b| b as u32)
            } else {
                None
            };
            if let Some(b) = flat_b {
                let buf = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                val = self.runtime(RuntimeOp::SretCopy, vec![buf, val]);
                fold_sret_buf = Some((buf, b));
            }
            init_regs.push(val);
            self.disarm_consumed_expr(st.value);
        }

        let before = self.locals.clone();
        let names: Vec<_> = before.keys().copied().collect();
        let state_count = init_regs.len();
        let header = self.block(state_count + names.len());
        let prior_scopes = self.scopes.clone();
        let scopes = prior_scopes.len();
        self.terminate(Terminator::Jump(
            header,
            init_regs
                .into_iter()
                .chain(before.values().copied())
                .collect(),
        ));
        self.current = Some(header);
        let mut incoming = self.params(header).into_iter();
        let state_params: Vec<Register> = incoming.by_ref().take(state_count).collect();
        for (&name, value) in names.iter().zip(incoming) {
            self.locals.insert(name, value);
        }

        let idx_reg = state_params.first().copied().unwrap_or(start_reg);
        let acc_reg = state.and_then(|_| state_params.get(1).copied());
        let start_small = self.function.reg_types.get(start_reg.0) == Some(&MirTy::SmallInt);
        let end_small = self.function.reg_types.get(end_reg.0) == Some(&MirTy::SmallInt);
        let (inclusive, idx_is_small) = match kind {
            IterSourceKind::Range { inclusive: false } => (false, start_small && end_small),
            IterSourceKind::Range { inclusive: true } => {
                let safe_hi = start_small
                    && end_small
                    && self
                        .function
                        .blocks
                        .iter()
                        .flat_map(|b| b.instructions.iter())
                        .find_map(|(r, i)| {
                            (*r == end_reg).then_some(i).and_then(|inst| match inst {
                                Instruction::ConstSmallInt(v) => Some(*v),
                                _ => None,
                            })
                        })
                        .is_some_and(|v| v < lang_abi::value::SMALL_INT_MAX);
                (true, safe_hi)
            }
            IterSourceKind::Array(_)
            | IterSourceKind::FloatArray(_)
            | IterSourceKind::Raw64Array(_, _)
            | IterSourceKind::Bytes(_)
            | IterSourceKind::Map(_)
            | IterSourceKind::Set(_) => {
                if let Some(slot) = self.function.reg_types.get_mut(end_reg.0) {
                    *slot = MirTy::SmallInt;
                }
                (false, true)
            }
        };
        if idx_is_small && let Some(slot) = self.function.reg_types.get_mut(idx_reg.0) {
            *slot = MirTy::SmallInt;
        }

        let header_locals = self.locals.clone();
        let guard_exit_block = self.block(0);
        let body_block = self.block(0);
        let join = self.block(1 + names.len());
        let cond = self.instruction(Instruction::IntBinOp {
            op: if inclusive {
                IntBinOp::Le
            } else {
                IntBinOp::Lt
            },
            left: idx_reg,
            right: end_reg,
        });
        self.terminate(Terminator::Branch {
            condition: cond,
            yes: body_block,
            no: guard_exit_block,
        });

        self.current = Some(body_block);
        if let (Some(st), Some(acc)) = (state, acc_reg) {
            self.bind(st.pattern, acc)?;
        }
        let elem_reg = match kind {
            IterSourceKind::Range { .. } => idx_reg,
            IterSourceKind::Array(coll) => self.runtime(RuntimeOp::ArrayGet, vec![coll, idx_reg]),
            IterSourceKind::FloatArray(coll) => {
                let raw = self.runtime(RuntimeOp::F64ArrayGet, vec![coll, idx_reg]);
                self.instruction(Instruction::BoxF64(raw))
            }
            IterSourceKind::Raw64Array(coll, elem) => {
                let raw = self.runtime(RuntimeOp::Raw64ArrayGet, vec![coll, idx_reg]);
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
            IterSourceKind::Bytes(coll) => self.runtime(RuntimeOp::Load, vec![coll, idx_reg]),
            IterSourceKind::Map(coll) => self.runtime(RuntimeOp::IterAt, vec![coll, idx_reg]),
            IterSourceKind::Set(coll) => self.runtime(RuntimeOp::MapKeyAt, vec![coll, idx_reg]),
        };
        self.bind(pattern, elem_reg)?;

        self.recurs.push(super::RecurFrame {
            header,
            slots: Vec::new(),
            names: names.clone(),
            scopes,
            break_target: join,
            break_reachable: false,
            for_continue: Some(super::ForContinueInfo {
                idx_reg,
                idx_is_small,
                fold_sret_buf,
                is_fold: state.is_some(),
            }),
        });
        let body_result = self.expr(body)?;
        let frame = self.recurs.pop();
        let break_reachable = frame.is_some_and(|f| f.break_reachable);
        if self.current.is_some() {
            if state.is_some() {
                self.disarm_consumed_expr(body);
            }
            self.unwind_scopes_to(scopes);
            let mut next_acc = body_result;
            if let Some((buf, b)) = fold_sret_buf {
                // Stage through a disjoint temp buffer before copying into canonical `buf`
                // so sliding-window/self-referential folds never overwrite live child pointers.
                let tmp = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                let staged = self.runtime(RuntimeOp::SretCopy, vec![tmp, next_acc]);
                next_acc = self.runtime(RuntimeOp::SretCopy, vec![buf, staged]);
            }
            let one = self.integer("1");
            let next_idx = self.instruction(Instruction::IntBinOp {
                op: IntBinOp::Add,
                left: idx_reg,
                right: one,
            });
            if idx_is_small && let Some(rty) = self.function.reg_types.get_mut(next_idx.0) {
                *rty = MirTy::SmallInt;
            }
            let mut jump_args = Vec::with_capacity(state_count + names.len());
            jump_args.push(next_idx);
            if state.is_some() {
                jump_args.push(next_acc);
            }
            jump_args.extend(names.iter().filter_map(|id| self.locals.get(id).copied()));
            self.terminate(Terminator::Jump(header, jump_args));
        }

        self.current = Some(guard_exit_block);
        self.locals = header_locals;
        self.scopes = prior_scopes.clone();
        let exit_result = if let Some(acc) = acc_reg {
            acc
        } else if let Some(exit_expr) = exit {
            self.expr(exit_expr)?
        } else {
            self.unit()
        };
        let exit_normal = self.current.is_some();
        if exit_normal {
            self.join_with(join, &names, exit_result);
        }

        self.scopes = prior_scopes;
        self.locals = before;
        if exit_normal || break_reachable {
            self.current = Some(join);
            for (id, parameter) in names.into_iter().zip(self.params(join).into_iter().skip(1)) {
                self.locals.insert(id, parameter);
            }
            Ok(self.result_param(join))
        } else {
            self.current = None;
            Ok(self.register())
        }
    }

    pub(super) fn loop_break(&mut self, value: Option<TirExprId>, span: Span) -> Result<()> {
        let Some(target) = self.recurs.last().cloned() else {
            return Err(self.unsupported(span, "leave without enclosing loop"));
        };
        if self.current.is_none() {
            return Ok(());
        }
        let val = if let Some(v) = value {
            let reg = self.expr(v)?;
            self.disarm_consumed_expr(v);
            reg
        } else {
            self.unit()
        };
        if self.current.is_none() {
            return Ok(());
        }
        self.unwind_scopes_to(target.scopes);
        self.join_with(target.break_target, &target.names, val);
        if let Some(frame) = self.recurs.last_mut() {
            frame.break_reachable = true;
        }
        self.current = None;
        Ok(())
    }

    pub(super) fn loop_continue(&mut self, value: Option<TirExprId>, span: Span) -> Result<()> {
        let Some(target) = self.recurs.last().cloned() else {
            return Err(self.unsupported(span, "onward without enclosing loop"));
        };
        let Some(info) = target.for_continue else {
            return Err(self.unsupported(span, "onward without enclosing per loop"));
        };
        if self.current.is_none() {
            return Ok(());
        }
        let next_acc = if info.is_fold {
            let reg = if let Some(v) = value {
                let reg = self.expr(v)?;
                self.disarm_consumed_expr(v);
                reg
            } else {
                self.unit()
            };
            if self.current.is_none() {
                return Ok(());
            }
            Some(reg)
        } else {
            if let Some(v) = value {
                let _ = self.expr(v)?;
                if self.current.is_none() {
                    return Ok(());
                }
            }
            None
        };
        self.unwind_scopes_to(target.scopes);
        let one = self.integer("1");
        let next_idx = self.instruction(Instruction::IntBinOp {
            op: IntBinOp::Add,
            left: info.idx_reg,
            right: one,
        });
        if info.idx_is_small
            && let Some(rty) = self.function.reg_types.get_mut(next_idx.0)
        {
            *rty = MirTy::SmallInt;
        }
        let mut jump_args = Vec::with_capacity(2 + target.names.len());
        jump_args.push(next_idx);
        if let Some(mut acc) = next_acc {
            if let Some((buf, b)) = info.fold_sret_buf {
                let tmp = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                let staged = self.runtime(RuntimeOp::SretCopy, vec![tmp, acc]);
                acc = self.runtime(RuntimeOp::SretCopy, vec![buf, staged]);
            }
            jump_args.push(acc);
        }
        jump_args.extend(
            target
                .names
                .iter()
                .filter_map(|id| self.locals.get(id).copied()),
        );
        self.terminate(Terminator::Jump(target.header, jump_args));
        self.current = None;
        Ok(())
    }

    pub(super) fn recur_loop(
        &mut self,
        inits: &[TirRecurInit],
        body: TirExprId,
        exit: Option<TirExprId>,
    ) -> Result<Register> {
        enum IterSourceKind {
            Range { inclusive: bool },
            Array(Register),
            FloatArray(Register),
            Raw64Array(Register, crate::StackArrayElem),
            Bytes(Register),
            Map(Register),
            Set(Register),
        }
        enum InitShape {
            Value {
                name: Option<String>,
                sret_buf: Option<(Register, u32)>,
            },
            Tuple {
                items: Vec<TirPatId>,
                sret_bufs: Vec<Option<(Register, u32)>>,
            },
            Range {
                single_cursor: bool,
                inclusive: bool,
                lo_name: Option<String>,
                hi_name: Option<String>,
                const_hi: Option<Register>,
            },
            Iter {
                start_reg: Register,
                end_reg: Register,
                kind: IterSourceKind,
            },
        }

        let has_iters = inits.iter().any(|init| init.iter_source.is_some());
        let has_state_inits = inits.iter().any(|init| init.iter_source.is_none());
        let auto_step_unit = has_iters && !has_state_inits && exit.is_none();

        let mut init_regs = Vec::with_capacity(inits.len());
        let mut shapes = Vec::with_capacity(inits.len());
        for init in inits {
            if let Some(iter_source) = &init.iter_source {
                let (start_reg, end_reg, kind) = match iter_source {
                    TirInSource::Range {
                        start,
                        end,
                        inclusive,
                    } => {
                        let lo = self.expr(*start)?;
                        let hi = self.expr(*end)?;
                        (
                            lo,
                            hi,
                            IterSourceKind::Range {
                                inclusive: *inclusive,
                            },
                        )
                    }
                    TirInSource::Array(src) => {
                        let is_f64 = self.is_f64_array_expr(*src);
                        let raw64 = self.raw64_array_elem_expr(*src);
                        let coll = self.collection(*src)?;
                        let zero = self.integer("0");
                        let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                        (
                            zero,
                            len_reg,
                            if is_f64 {
                                IterSourceKind::FloatArray(coll)
                            } else if let Some(elem) = raw64 {
                                IterSourceKind::Raw64Array(coll, elem)
                            } else {
                                IterSourceKind::Array(coll)
                            },
                        )
                    }
                    TirInSource::FloatArray(src) => {
                        let coll = self.collection(*src)?;
                        let zero = self.integer("0");
                        let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                        (zero, len_reg, IterSourceKind::FloatArray(coll))
                    }
                    TirInSource::Bytes(src) => {
                        let coll = self.collection(*src)?;
                        let zero = self.integer("0");
                        let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                        (zero, len_reg, IterSourceKind::Bytes(coll))
                    }
                    TirInSource::Map(src) => {
                        let coll = self.collection(*src)?;
                        let zero = self.integer("0");
                        let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                        (zero, len_reg, IterSourceKind::Map(coll))
                    }
                    TirInSource::Set(src) => {
                        let coll = self.collection(*src)?;
                        let zero = self.integer("0");
                        let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                        (zero, len_reg, IterSourceKind::Set(coll))
                    }
                };
                init_regs.push(start_reg);
                shapes.push(InitShape::Iter {
                    start_reg,
                    end_reg,
                    kind,
                });
                continue;
            }
            let pat_kind = self.tir().pat(init.pattern).kind.clone();
            let init_expr_kind = self.tir().expr(init.value).kind.clone();
            match (&pat_kind, &init_expr_kind) {
                (
                    TirPat::RangeBind {
                        lo_name,
                        hi_name,
                        inclusive: pat_inc,
                        ..
                    },
                    TirExpr::Range {
                        start: Some(start),
                        end: Some(end),
                        ..
                    },
                ) => {
                    let lo_reg = self.expr(*start)?;
                    let hi_reg = self.expr(*end)?;
                    init_regs.push(lo_reg);
                    init_regs.push(hi_reg);
                    shapes.push(InitShape::Range {
                        single_cursor: false,
                        inclusive: *pat_inc,
                        lo_name: Some(lo_name.clone()),
                        hi_name: Some(hi_name.clone()),
                        const_hi: None,
                    });
                }
                (
                    TirPat::Binding { name, .. },
                    TirExpr::Range {
                        start: Some(start),
                        end: Some(end),
                        inclusive,
                    },
                ) => {
                    let lo_reg = self.expr(*start)?;
                    let hi_reg = self.expr(*end)?;
                    init_regs.push(lo_reg);
                    shapes.push(InitShape::Range {
                        single_cursor: true,
                        inclusive: *inclusive,
                        lo_name: Some(name.clone()),
                        hi_name: None,
                        const_hi: Some(hi_reg),
                    });
                }
                (TirPat::Tuple(items), _) if items.len() >= 2 => {
                    let mut raw_regs = Vec::with_capacity(items.len());
                    if let TirExpr::Tuple(exprs) = &init_expr_kind
                        && exprs.len() == items.len()
                    {
                        for &e in exprs {
                            raw_regs.push(self.expr(e)?);
                        }
                    } else {
                        let tup = self.expr(init.value)?;
                        for idx in 0..items.len() {
                            let key = self.integer(&idx.to_string());
                            let elem = self.runtime(RuntimeOp::Load, vec![tup, key]);
                            raw_regs.push(elem);
                        }
                    }
                    let mut sret_bufs = Vec::with_capacity(items.len());
                    for (&item_pat, reg) in items.iter().zip(raw_regs) {
                        let flat_b = if self.use_stack_flat() {
                            self.tir()
                                .pat(item_pat)
                                .ty
                                .as_ref()
                                .and_then(|t| {
                                    self.global.typed.strict_flat_sret_bytes(&self.concrete(t))
                                })
                                .filter(|&b| b > 0)
                                .map(|b| b as u32)
                        } else {
                            None
                        };
                        if let Some(b) = flat_b {
                            let buf = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                            let copied = self.runtime(RuntimeOp::SretCopy, vec![buf, reg]);
                            init_regs.push(copied);
                            sret_bufs.push(Some((buf, b)));
                        } else {
                            init_regs.push(reg);
                            sret_bufs.push(None);
                        }
                    }
                    shapes.push(InitShape::Tuple {
                        items: items.clone(),
                        sret_bufs,
                    });
                }
                _ => {
                    let mut val = self.expr(init.value)?;
                    let flat_b = if self.use_stack_flat() {
                        self.tir()
                            .expr(init.value)
                            .ty
                            .as_ref()
                            .or(self.tir().pat(init.pattern).ty.as_ref())
                            .and_then(|t| {
                                self.global.typed.strict_flat_sret_bytes(&self.concrete(t))
                            })
                            .filter(|&b| b > 0)
                            .map(|b| b as u32)
                    } else {
                        None
                    };
                    let sret_buf = if let Some(b) = flat_b {
                        let buf = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                        val = self.runtime(RuntimeOp::SretCopy, vec![buf, val]);
                        Some((buf, b))
                    } else {
                        None
                    };
                    init_regs.push(val);
                    let name = if let TirPat::Binding { name, .. } = &pat_kind {
                        Some(name.clone())
                    } else {
                        None
                    };
                    shapes.push(InitShape::Value { name, sret_buf });
                }
            }
        }

        // Transfer guarded linear inputs only after every initializer has
        // completed. A later initializer may still exit through the guards.
        for init in inits.iter().filter(|init| init.iter_source.is_none()) {
            if let TirExpr::Tuple(items) = &self.tir().expr(init.value).kind {
                let items = items.clone();
                // Tuple state may have been lowered directly into separate registers.
                for item in items {
                    self.disarm_consumed_expr(item);
                }
            } else {
                self.disarm_consumed_expr(init.value);
            }
        }
        let before = self.locals.clone();
        let names: Vec<_> = before.keys().copied().collect();
        let state_count = init_regs.len();
        let header = self.block(state_count + names.len());
        let prior_scopes = self.scopes.clone();
        let scopes = prior_scopes.len();
        self.terminate(Terminator::Jump(
            header,
            init_regs
                .into_iter()
                .chain(before.values().copied())
                .collect(),
        ));
        self.current = Some(header);
        let mut incoming = self.params(header).into_iter();
        let state_params: Vec<Register> = incoming.by_ref().take(state_count).collect();
        for (&name, value) in names.iter().zip(incoming) {
            self.locals.insert(name, value);
        }

        let mut state_iter = state_params.into_iter();
        let mut frame_slots = Vec::with_capacity(inits.len());
        let mut single_cursor_guards: Vec<(Register, Register, bool)> = Vec::new();
        let mut iter_bindings: Vec<(TirPatId, Register, IterSourceKind)> = Vec::new();
        for (init, shape) in inits.iter().zip(shapes) {
            match shape {
                InitShape::Iter {
                    start_reg,
                    end_reg,
                    kind,
                } => {
                    let Some(idx_reg) = state_iter.next() else {
                        break;
                    };
                    let start_small =
                        self.function.reg_types.get(start_reg.0) == Some(&MirTy::SmallInt);
                    let end_small =
                        self.function.reg_types.get(end_reg.0) == Some(&MirTy::SmallInt);
                    let (inclusive, idx_is_small) = match kind {
                        IterSourceKind::Range { inclusive: false } => {
                            (false, start_small && end_small)
                        }
                        IterSourceKind::Range { inclusive: true } => {
                            let safe_hi = start_small
                                && end_small
                                && self
                                    .function
                                    .blocks
                                    .iter()
                                    .flat_map(|b| b.instructions.iter())
                                    .find_map(|(r, i)| {
                                        (*r == end_reg).then_some(i).and_then(|inst| match inst {
                                            Instruction::ConstSmallInt(v) => Some(*v),
                                            _ => None,
                                        })
                                    })
                                    .is_some_and(|v| v < lang_abi::value::SMALL_INT_MAX);
                            (true, safe_hi)
                        }
                        IterSourceKind::Array(_)
                        | IterSourceKind::FloatArray(_)
                        | IterSourceKind::Raw64Array(_, _)
                        | IterSourceKind::Bytes(_)
                        | IterSourceKind::Map(_)
                        | IterSourceKind::Set(_) => {
                            if let Some(slot) = self.function.reg_types.get_mut(end_reg.0) {
                                *slot = MirTy::SmallInt;
                            }
                            (false, true)
                        }
                    };
                    if idx_is_small && let Some(slot) = self.function.reg_types.get_mut(idx_reg.0) {
                        *slot = MirTy::SmallInt;
                    }
                    single_cursor_guards.push((idx_reg, end_reg, inclusive));
                    iter_bindings.push((init.pattern, idx_reg, kind));
                    frame_slots.push(super::RecurSlotKind::Iter {
                        idx_reg,
                        idx_is_small,
                    });
                }
                InitShape::Range {
                    single_cursor: false,
                    inclusive,
                    lo_name,
                    hi_name,
                    ..
                } => {
                    let Some(lo_reg) = state_iter.next() else {
                        break;
                    };
                    let Some(hi_reg) = state_iter.next() else {
                        break;
                    };
                    if let TirPat::RangeBind { lo, hi, .. } = &self.tir().pat(init.pattern).kind {
                        if let Some(def) = *lo {
                            self.locals.insert(def, lo_reg);
                        }
                        if let Some(def) = *hi {
                            self.locals.insert(def, hi_reg);
                        }
                    }
                    single_cursor_guards.push((lo_reg, hi_reg, inclusive));
                    frame_slots.push(super::RecurSlotKind::Range {
                        single_cursor: false,
                        lo_name,
                        hi_name,
                        lo_reg,
                        hi_reg,
                    });
                }
                InitShape::Range {
                    single_cursor: true,
                    inclusive,
                    lo_name,
                    const_hi,
                    ..
                } => {
                    let Some(lo_reg) = state_iter.next() else {
                        break;
                    };
                    let hi_reg = const_hi.unwrap_or(lo_reg);
                    if let TirPat::Binding { def: Some(def), .. } =
                        &self.tir().pat(init.pattern).kind
                    {
                        self.locals.insert(*def, lo_reg);
                    }
                    single_cursor_guards.push((lo_reg, hi_reg, inclusive));
                    frame_slots.push(super::RecurSlotKind::Range {
                        single_cursor: true,
                        lo_name,
                        hi_name: None,
                        lo_reg,
                        hi_reg,
                    });
                }
                InitShape::Tuple { items, sret_bufs } => {
                    let mut regs = Vec::with_capacity(items.len());
                    for item_pat in items {
                        let Some(reg) = state_iter.next() else {
                            break;
                        };
                        self.bind(item_pat, reg)?;
                        regs.push(reg);
                    }
                    frame_slots.push(super::RecurSlotKind::Tuple { regs, sret_bufs });
                }
                InitShape::Value { name, sret_buf } => {
                    if let Some(reg) = state_iter.next() {
                        self.bind(init.pattern, reg)?;
                        frame_slots.push(super::RecurSlotKind::Value {
                            name,
                            reg,
                            sret_buf,
                        });
                    }
                }
            }
        }

        if single_cursor_guards.is_empty() {
            let join = self.block(1 + names.len());
            self.recurs.push(super::RecurFrame {
                header,
                slots: frame_slots,
                names: names.clone(),
                scopes,
                break_target: join,
                break_reachable: false,
                for_continue: None,
            });
            let result = self.expr(body)?;
            let frame = self.recurs.pop();
            let break_reachable = frame.is_some_and(|f| f.break_reachable);
            let body_normal = self.current.is_some();
            if !break_reachable {
                if !body_normal {
                    self.scopes = prior_scopes;
                    self.locals = before;
                } else {
                    self.locals.retain(|k, _| before.contains_key(k));
                }
                return Ok(result);
            }
            if body_normal {
                self.join_with(join, &names, result);
            }
            self.scopes = prior_scopes;
            self.locals = before;
            self.current = Some(join);
            for (id, parameter) in names.into_iter().zip(self.params(join).into_iter().skip(1)) {
                self.locals.insert(id, parameter);
            }
            return Ok(self.result_param(join));
        }

        let header_locals = self.locals.clone();
        let guard_exit_block = self.block(0);
        let join = self.block(1 + names.len());
        for &(lo_reg, hi_reg, inclusive) in &single_cursor_guards {
            let op = if inclusive {
                IntBinOp::Le
            } else {
                IntBinOp::Lt
            };
            let cond = self.instruction(Instruction::IntBinOp {
                op,
                left: lo_reg,
                right: hi_reg,
            });
            let next_block = self.block(0);
            self.terminate(Terminator::Branch {
                condition: cond,
                yes: next_block,
                no: guard_exit_block,
            });
            self.current = Some(next_block);
        }

        self.recurs.push(super::RecurFrame {
            header,
            slots: frame_slots.clone(),
            names: names.clone(),
            scopes,
            break_target: join,
            break_reachable: false,
            for_continue: None,
        });
        for (pat, idx_reg, kind) in iter_bindings {
            let elem_reg = match kind {
                IterSourceKind::Range { .. } => idx_reg,
                IterSourceKind::Array(coll) => {
                    self.runtime(RuntimeOp::ArrayGet, vec![coll, idx_reg])
                }
                IterSourceKind::FloatArray(coll) => {
                    let raw = self.runtime(RuntimeOp::F64ArrayGet, vec![coll, idx_reg]);
                    self.instruction(Instruction::BoxF64(raw))
                }
                IterSourceKind::Raw64Array(coll, elem) => {
                    let raw = self.runtime(RuntimeOp::Raw64ArrayGet, vec![coll, idx_reg]);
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
                IterSourceKind::Bytes(coll) => self.runtime(RuntimeOp::Load, vec![coll, idx_reg]),
                IterSourceKind::Map(coll) => self.runtime(RuntimeOp::IterAt, vec![coll, idx_reg]),
                IterSourceKind::Set(coll) => self.runtime(RuntimeOp::MapKeyAt, vec![coll, idx_reg]),
            };
            self.bind(pat, elem_reg)?;
        }
        let body_result = self.expr(body)?;
        let popped_frame = self.recurs.pop();
        let break_reachable = popped_frame.is_some_and(|f| f.break_reachable);
        let body_normal = self.current.is_some();

        if auto_step_unit {
            if body_normal {
                self.unwind_scopes_to(scopes);
                let mut jump_args = Vec::with_capacity(frame_slots.len() + names.len());
                for slot in &frame_slots {
                    if let super::RecurSlotKind::Iter {
                        idx_reg,
                        idx_is_small,
                    } = *slot
                    {
                        let one = self.integer("1");
                        let next_idx = self.instruction(Instruction::IntBinOp {
                            op: IntBinOp::Add,
                            left: idx_reg,
                            right: one,
                        });
                        if idx_is_small
                            && let Some(rty) = self.function.reg_types.get_mut(next_idx.0)
                        {
                            *rty = MirTy::SmallInt;
                        }
                        jump_args.push(next_idx);
                    }
                }
                jump_args.extend(names.iter().filter_map(|id| self.locals.get(id).copied()));
                self.terminate(Terminator::Jump(header, jump_args));
            }
            self.current = Some(guard_exit_block);
            self.locals = header_locals;
            self.scopes = prior_scopes;
            return Ok(self.unit());
        }

        if body_normal {
            self.join_with(join, &names, body_result);
        }

        self.current = Some(guard_exit_block);
        self.locals = header_locals;
        self.scopes = prior_scopes.clone();
        let exit_result = if let Some(exit_expr) = exit {
            self.expr(exit_expr)?
        } else {
            self.unit()
        };
        let exit_normal = self.current.is_some();
        if exit_normal {
            self.join_with(join, &names, exit_result);
        }

        self.scopes = prior_scopes;
        self.locals = before;
        if body_normal || exit_normal || break_reachable {
            self.current = Some(join);
            for (id, parameter) in names.into_iter().zip(self.params(join).into_iter().skip(1)) {
                self.locals.insert(id, parameter);
            }
            Ok(self.result_param(join))
        } else {
            Ok(self.register())
        }
    }

    pub(super) fn recur_jump(&mut self, args: &[TirRecurArg], span: Span) -> Result<()> {
        let Some(target) = self.recurs.last().cloned() else {
            return Err(self.unsupported(span, "recur jump without target"));
        };
        if self.current.is_none() {
            return Ok(());
        }

        let mut slot_regs: Vec<Vec<Register>> = target
            .slots
            .iter()
            .map(|slot| match slot {
                super::RecurSlotKind::Value { reg, .. } => vec![*reg],
                super::RecurSlotKind::Tuple { regs, .. } => regs.clone(),
                super::RecurSlotKind::Range {
                    single_cursor: true,
                    lo_reg,
                    ..
                } => vec![*lo_reg],
                super::RecurSlotKind::Range {
                    single_cursor: false,
                    lo_reg,
                    hi_reg,
                    ..
                } => vec![*lo_reg, *hi_reg],
                super::RecurSlotKind::Iter {
                    idx_reg,
                    idx_is_small,
                } => {
                    let one = self.integer("1");
                    let next_idx = self.instruction(Instruction::IntBinOp {
                        op: IntBinOp::Add,
                        left: *idx_reg,
                        right: one,
                    });
                    if *idx_is_small && let Some(rty) = self.function.reg_types.get_mut(next_idx.0)
                    {
                        *rty = MirTy::SmallInt;
                    }
                    vec![next_idx]
                }
            })
            .collect();

        let has_named = args.iter().any(|a| a.name.is_some());
        if has_named {
            for arg in args {
                let val = self.expr(arg.value)?;
                if self.current.is_none() {
                    return Ok(());
                }
                let Some(name) = &arg.name else { continue };
                for (slot_idx, slot) in target.slots.iter().enumerate() {
                    match slot {
                        super::RecurSlotKind::Value { name: Some(sn), .. } if sn == name => {
                            if let Some(out) = slot_regs.get_mut(slot_idx) {
                                *out = vec![val];
                            }
                            break;
                        }
                        super::RecurSlotKind::Range {
                            single_cursor,
                            lo_name,
                            hi_name,
                            ..
                        } => {
                            if lo_name.as_deref() == Some(name.as_str()) {
                                if let Some(out) = slot_regs.get_mut(slot_idx)
                                    && let Some(first) = out.first_mut()
                                {
                                    *first = val;
                                }
                                break;
                            }
                            if !*single_cursor && hi_name.as_deref() == Some(name.as_str()) {
                                if let Some(out) = slot_regs.get_mut(slot_idx)
                                    && let Some(second) = out.get_mut(1)
                                {
                                    *second = val;
                                }
                                break;
                            }
                        }
                        _ => {}
                    }
                }
            }
        } else {
            let state_slots: Vec<(usize, &super::RecurSlotKind)> = target
                .slots
                .iter()
                .enumerate()
                .filter(|(_, s)| !matches!(s, super::RecurSlotKind::Iter { .. }))
                .collect();
            for (arg, (slot_idx, slot)) in args.iter().zip(state_slots) {
                let arg_kind = self.tir().expr(arg.value).kind.clone();
                match slot {
                    super::RecurSlotKind::Range {
                        single_cursor: false,
                        ..
                    } => {
                        if let TirExpr::Range {
                            start: Some(start),
                            end: Some(end),
                            ..
                        } = arg_kind
                        {
                            let lo = self.expr(start)?;
                            if let Some(out) = slot_regs.get_mut(slot_idx)
                                && let Some(first) = out.first_mut()
                            {
                                *first = lo;
                            }
                            let hi = self.expr(end)?;
                            if let Some(out) = slot_regs.get_mut(slot_idx)
                                && let Some(second) = out.get_mut(1)
                            {
                                *second = hi;
                            }
                        }
                    }
                    super::RecurSlotKind::Tuple { regs, .. } => {
                        let arity = regs.len();
                        let mut elem_regs = Vec::with_capacity(arity);
                        if let TirExpr::Tuple(exprs) = &arg_kind
                            && exprs.len() == arity
                        {
                            for &e in exprs {
                                elem_regs.push(self.expr(e)?);
                            }
                        } else {
                            let tup = self.expr(arg.value)?;
                            for idx in 0..arity {
                                let key = self.integer(&idx.to_string());
                                elem_regs.push(self.runtime(RuntimeOp::Load, vec![tup, key]));
                            }
                        }
                        if let Some(out) = slot_regs.get_mut(slot_idx) {
                            *out = elem_regs;
                        }
                    }
                    _ => {
                        let val = self.expr(arg.value)?;
                        if let Some(out) = slot_regs.get_mut(slot_idx) {
                            *out = vec![val];
                        }
                    }
                }
                if self.current.is_none() {
                    return Ok(());
                }
            }
        }

        if self.current.is_none() {
            return Ok(());
        }
        for arg in args {
            self.disarm_consumed_expr(arg.value);
        }
        self.unwind_scopes_to(target.scopes);
        // Double-buffer flat composite `recur` slots (stage -> canonical slot_buf) so
        // simultaneous swaps like `recur(b, a)` never clobber live slot buffers.
        let mut flat_targets: Vec<(usize, usize, Register, u32)> = Vec::new();
        for (slot_idx, slot) in target.slots.iter().enumerate() {
            match slot {
                super::RecurSlotKind::Value {
                    sret_buf: Some((slot_buf, b)),
                    ..
                } => {
                    flat_targets.push((slot_idx, 0, *slot_buf, *b));
                }
                super::RecurSlotKind::Tuple { sret_bufs, .. } => {
                    for (sub_idx, buf_opt) in sret_bufs.iter().enumerate() {
                        if let Some((slot_buf, b)) = *buf_opt {
                            flat_targets.push((slot_idx, sub_idx, slot_buf, b));
                        }
                    }
                }
                _ => {}
            }
        }
        if !flat_targets.is_empty() {
            let mut staged = Vec::with_capacity(flat_targets.len());
            for &(slot_idx, sub_idx, slot_buf, b) in &flat_targets {
                if let Some(val) = slot_regs
                    .get(slot_idx)
                    .and_then(|v| v.get(sub_idx))
                    .copied()
                {
                    let tmp = self.instruction_at(BlockId(0), Instruction::StackSretBuf(b));
                    let tmp_val = self.runtime(RuntimeOp::SretCopy, vec![tmp, val]);
                    staged.push((slot_idx, sub_idx, slot_buf, tmp_val));
                }
            }
            for (slot_idx, sub_idx, slot_buf, tmp_val) in staged {
                let final_val = self.runtime(RuntimeOp::SretCopy, vec![slot_buf, tmp_val]);
                if let Some(slot_vec) = slot_regs.get_mut(slot_idx)
                    && let Some(cell) = slot_vec.get_mut(sub_idx)
                {
                    *cell = final_val;
                }
            }
        }
        let mut jump_args: Vec<Register> = slot_regs.into_iter().flatten().collect();
        jump_args.extend(
            target
                .names
                .iter()
                .filter_map(|id| self.locals.get(id).copied()),
        );
        self.terminate(Terminator::Jump(target.header, jump_args));
        Ok(())
    }

    pub(super) fn in_loop(
        &mut self,
        source: &TirInSource,
        pattern: TirPatId,
        loop_kind: InLoopKind,
    ) -> Result<Register> {
        enum SourceKind {
            Range { inclusive: bool },
            Array(Register),
            FloatArray(Register),
            Raw64Array(Register, crate::StackArrayElem),
            Bytes(Register),
            Map(Register),
            Set(Register),
        }

        let (start_reg, end_reg, kind) = match source {
            TirInSource::Range {
                start,
                end,
                inclusive,
            } => {
                let lo = self.expr(*start)?;
                let hi = self.expr(*end)?;
                (
                    lo,
                    hi,
                    SourceKind::Range {
                        inclusive: *inclusive,
                    },
                )
            }
            TirInSource::Array(src) => {
                let is_f64 = self.is_f64_array_expr(*src);
                let raw64 = self.raw64_array_elem_expr(*src);
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (
                    zero,
                    len_reg,
                    if is_f64 {
                        SourceKind::FloatArray(coll)
                    } else if let Some(elem) = raw64 {
                        SourceKind::Raw64Array(coll, elem)
                    } else {
                        SourceKind::Array(coll)
                    },
                )
            }
            TirInSource::FloatArray(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, SourceKind::FloatArray(coll))
            }
            TirInSource::Bytes(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, SourceKind::Bytes(coll))
            }
            TirInSource::Map(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, SourceKind::Map(coll))
            }
            TirInSource::Set(src) => {
                let coll = self.collection(*src)?;
                let zero = self.integer("0");
                let len_reg = self.runtime(RuntimeOp::Len, vec![coll]);
                (zero, len_reg, SourceKind::Set(coll))
            }
        };

        let out_reg = match loop_kind {
            InLoopKind::Array {
                elem, alloc_kind, ..
            } => match alloc_kind {
                ArrayAllocKind::Stack(count) => {
                    Some(self.instruction(Instruction::StackArrayInit { count, elem }))
                }
                ArrayAllocKind::Arena => Some(match elem {
                    crate::StackArrayElem::F64 => {
                        self.runtime(RuntimeOp::ArenaF64ArrayNew, Vec::new())
                    }
                    crate::StackArrayElem::Value => {
                        self.runtime(RuntimeOp::ArenaArrayNew, Vec::new())
                    }
                    other => {
                        let k = self.instruction(Instruction::RawU64(u64::from(
                            other.packed_kind().unwrap_or(lang_abi::heap::PACKED_U64),
                        )));
                        self.runtime(RuntimeOp::ArenaRaw64ArrayNew, vec![k])
                    }
                }),
                ArrayAllocKind::Gc => Some(match elem {
                    crate::StackArrayElem::F64 => self.runtime(RuntimeOp::F64ArrayNew, Vec::new()),
                    crate::StackArrayElem::Value => self.runtime(RuntimeOp::ArrayNew, Vec::new()),
                    other => {
                        let k = self.instruction(Instruction::RawU64(u64::from(
                            other.packed_kind().unwrap_or(lang_abi::heap::PACKED_U64),
                        )));
                        self.runtime(RuntimeOp::Raw64ArrayNew, vec![k])
                    }
                }),
            },
            InLoopKind::Map { .. } => Some(self.runtime(RuntimeOp::MapNew, Vec::new())),
        };

        let before = self.locals.clone();
        let names: Vec<_> = before.keys().copied().collect();
        let header = self.block(1 + names.len());
        self.terminate(Terminator::Jump(
            header,
            std::iter::once(start_reg)
                .chain(before.values().copied())
                .collect(),
        ));
        self.current = Some(header);
        let mut incoming = self.params(header).into_iter();
        let idx_reg = incoming
            .next()
            .unwrap_or_else(|| lang_source::ice!("missing loop index parameter"));
        let start_small = self.function.reg_types.get(start_reg.0) == Some(&MirTy::SmallInt);
        let end_small = self.function.reg_types.get(end_reg.0) == Some(&MirTy::SmallInt);
        let idx_is_small = match kind {
            SourceKind::Range { inclusive: false } => start_small && end_small,
            SourceKind::Range { inclusive: true } => {
                start_small
                    && end_small
                    && self
                        .function
                        .blocks
                        .iter()
                        .flat_map(|b| b.instructions.iter())
                        .find_map(|(r, i)| {
                            (*r == end_reg).then_some(i).and_then(|inst| match inst {
                                Instruction::ConstSmallInt(v) => Some(*v),
                                _ => None,
                            })
                        })
                        .is_some_and(|v| v < lang_abi::value::SMALL_INT_MAX)
            }
            SourceKind::Array(_)
            | SourceKind::FloatArray(_)
            | SourceKind::Raw64Array(_, _)
            | SourceKind::Bytes(_)
            | SourceKind::Map(_)
            | SourceKind::Set(_) => {
                if let Some(slot) = self.function.reg_types.get_mut(end_reg.0) {
                    *slot = MirTy::SmallInt;
                }
                true
            }
        };
        if idx_is_small && let Some(slot) = self.function.reg_types.get_mut(idx_reg.0) {
            *slot = MirTy::SmallInt;
        }
        for (&name, value) in names.iter().zip(incoming) {
            self.locals.insert(name, value);
        }
        let header_locals = self.locals.clone();

        let cmp_op = match kind {
            SourceKind::Range { inclusive: true } => IntBinOp::Le,
            _ => IntBinOp::Lt,
        };
        let cond = self.instruction(Instruction::IntBinOp {
            op: cmp_op,
            left: idx_reg,
            right: end_reg,
        });
        let body_block = self.block(0);
        let exit_block = self.block(0);
        self.terminate(Terminator::Branch {
            condition: cond,
            yes: body_block,
            no: exit_block,
        });

        self.current = Some(body_block);
        let elem_reg = match kind {
            SourceKind::Range { .. } => idx_reg,
            SourceKind::Array(coll) => self.runtime(RuntimeOp::ArrayGet, vec![coll, idx_reg]),
            SourceKind::FloatArray(coll) => {
                let raw = self.runtime(RuntimeOp::F64ArrayGet, vec![coll, idx_reg]);
                self.instruction(Instruction::BoxF64(raw))
            }
            SourceKind::Raw64Array(coll, elem) => {
                let raw = self.runtime(RuntimeOp::Raw64ArrayGet, vec![coll, idx_reg]);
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
            SourceKind::Bytes(coll) => self.runtime(RuntimeOp::Load, vec![coll, idx_reg]),
            SourceKind::Map(coll) => self.runtime(RuntimeOp::IterAt, vec![coll, idx_reg]),
            SourceKind::Set(coll) => self.runtime(RuntimeOp::MapKeyAt, vec![coll, idx_reg]),
        };
        self.bind(pattern, elem_reg)?;
        match loop_kind {
            InLoopKind::Array {
                body,
                elem,
                alloc_kind,
            } => {
                let val_reg = self.expr(body)?;
                if self.current.is_some()
                    && let Some(out) = out_reg
                {
                    if let ArrayAllocKind::Stack(_) = alloc_kind {
                        let slot_idx = {
                            let start_is_zero = self
                                .function
                                .blocks
                                .iter()
                                .flat_map(|b| b.instructions.iter())
                                .any(|(r, i)| {
                                    *r == start_reg && matches!(i, Instruction::ConstSmallInt(0))
                                });
                            if start_is_zero {
                                idx_reg
                            } else {
                                let sub = self.instruction(Instruction::IntBinOp {
                                    op: IntBinOp::Sub,
                                    left: idx_reg,
                                    right: start_reg,
                                });
                                if idx_is_small
                                    && let Some(slot) = self.function.reg_types.get_mut(sub.0)
                                {
                                    *slot = MirTy::SmallInt;
                                }
                                sub
                            }
                        };
                        match elem {
                            crate::StackArrayElem::F64 => {
                                let raw = self.instruction(Instruction::UnboxF64(val_reg));
                                self.runtime(
                                    RuntimeOp::F64ArraySetProved,
                                    vec![out, slot_idx, raw],
                                );
                            }
                            crate::StackArrayElem::U64 => {
                                let raw = self.instruction(Instruction::UnboxU64(val_reg));
                                self.runtime(
                                    RuntimeOp::Raw64ArraySetProved,
                                    vec![out, slot_idx, raw],
                                );
                            }
                            crate::StackArrayElem::I64 => {
                                let raw = self.instruction(Instruction::UnboxI64(val_reg));
                                self.runtime(
                                    RuntimeOp::Raw64ArraySetProved,
                                    vec![out, slot_idx, raw],
                                );
                            }
                            _ => {
                                self.runtime(
                                    RuntimeOp::ArraySetProved,
                                    vec![out, slot_idx, val_reg],
                                );
                            }
                        }
                    } else {
                        match elem {
                            crate::StackArrayElem::F64 => {
                                let raw = self.instruction(Instruction::UnboxF64(val_reg));
                                self.runtime(RuntimeOp::F64ArrayPush, vec![out, raw]);
                            }
                            crate::StackArrayElem::U64 => {
                                let raw = self.instruction(Instruction::UnboxU64(val_reg));
                                self.runtime(RuntimeOp::Raw64ArrayPush, vec![out, raw]);
                            }
                            crate::StackArrayElem::I64 => {
                                let raw = self.instruction(Instruction::UnboxI64(val_reg));
                                self.runtime(RuntimeOp::Raw64ArrayPush, vec![out, raw]);
                            }
                            _ => {
                                self.runtime(RuntimeOp::Append, vec![out, val_reg]);
                            }
                        }
                    }
                }
            }
            InLoopKind::Map { key, value } => {
                let key_reg = self.expr(key)?;
                if self.current.is_some() {
                    let val_reg = self.expr(value)?;
                    if self.current.is_some()
                        && let Some(out) = out_reg
                    {
                        self.runtime(RuntimeOp::Store, vec![out, key_reg, val_reg]);
                    }
                }
            }
        }
        if self.current.is_some() {
            let one = self.integer("1");
            let next_idx = self.instruction(Instruction::IntBinOp {
                op: IntBinOp::Add,
                left: idx_reg,
                right: one,
            });
            if idx_is_small && let Some(slot) = self.function.reg_types.get_mut(next_idx.0) {
                *slot = MirTy::SmallInt;
            }
            let jump_args: Vec<Register> = std::iter::once(next_idx)
                .chain(names.iter().filter_map(|id| self.locals.get(id).copied()))
                .collect();
            self.terminate(Terminator::Jump(header, jump_args));
        }

        self.current = Some(exit_block);
        self.locals = header_locals;
        Ok(out_reg.unwrap_or_else(|| self.unit()))
    }
}

#[derive(Clone, Copy)]
pub(super) enum ArrayAllocKind {
    Gc,
    Stack(usize),
    Arena,
}

#[derive(Clone, Copy)]
pub(super) enum InLoopKind {
    Array {
        body: TirExprId,
        elem: crate::StackArrayElem,
        alloc_kind: ArrayAllocKind,
    },
    Map {
        key: TirExprId,
        value: TirExprId,
    },
}
