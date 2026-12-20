use super::*;

impl Builder<'_, '_> {
    pub(super) fn recur_loop(
        &mut self,
        inits: &[lang_syntax::syntax::RecurInit],
        body: ExprId,
        exit: Option<ExprId>,
    ) -> Result<Register> {
        enum InitShape {
            Value {
                name: Option<String>,
            },
            Tuple {
                items: Vec<PatternId>,
            },
            Range {
                single_cursor: bool,
                inclusive: bool,
                lo_name: Option<String>,
                hi_name: Option<String>,
                const_hi: Option<Register>,
            },
        }

        let mut init_regs = Vec::with_capacity(inits.len());
        let mut shapes = Vec::with_capacity(inits.len());
        for init in inits {
            let pat_id = match &self.ast().pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => *pattern,
                _ => init.pattern,
            };
            let pat_val = self.ast().pattern(pat_id).value.clone();
            let init_expr_val = self.ast().expr(init.value).value.clone();
            match (&pat_val, &init_expr_val) {
                (
                    Pattern::RangeBind {
                        lo,
                        hi,
                        inclusive: pat_inc,
                    },
                    Expr::Range {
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
                        lo_name: Some(lo.value.clone()),
                        hi_name: Some(hi.value.clone()),
                        const_hi: None,
                    });
                }
                (
                    Pattern::Binding(_, name),
                    Expr::Range {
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
                        lo_name: Some(name.value.clone()),
                        hi_name: None,
                        const_hi: Some(hi_reg),
                    });
                }
                (Pattern::Tuple(items), _) if items.len() >= 2 => {
                    if let Expr::Tuple(exprs) = &init_expr_val
                        && exprs.len() == items.len()
                    {
                        for &e in exprs {
                            init_regs.push(self.expr(e)?);
                        }
                    } else {
                        let tup = self.expr(init.value)?;
                        for idx in 0..items.len() {
                            let key = self.integer(&idx.to_string());
                            let elem = self.runtime(RuntimeOp::Load, vec![tup, key]);
                            init_regs.push(elem);
                        }
                    }
                    shapes.push(InitShape::Tuple {
                        items: items.clone(),
                    });
                }
                _ => {
                    let val = self.expr(init.value)?;
                    init_regs.push(val);
                    let name = if let Pattern::Binding(_, n) = &pat_val {
                        Some(n.value.clone())
                    } else {
                        None
                    };
                    shapes.push(InitShape::Value { name });
                }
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
        for (init, shape) in inits.iter().zip(shapes) {
            let pat_id = match &self.ast().pattern(init.pattern).value {
                Pattern::Typed { pattern, .. } => *pattern,
                _ => init.pattern,
            };
            match shape {
                InitShape::Range {
                    single_cursor: false,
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
                    if let Pattern::RangeBind { lo, hi, .. } = &self.ast().pattern(pat_id).value {
                        if let Some(def) = self.global.resolve(lo.span) {
                            self.locals.insert(def, lo_reg);
                        }
                        if let Some(def) = self.global.resolve(hi.span) {
                            self.locals.insert(def, hi_reg);
                        }
                    }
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
                    if let Pattern::Binding(_, name) = &self.ast().pattern(pat_id).value
                        && let Some(def) = self.global.resolve(name.span)
                    {
                        self.locals.insert(def, lo_reg);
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
                InitShape::Tuple { items } => {
                    let mut regs = Vec::with_capacity(items.len());
                    for item_pat in items {
                        let Some(reg) = state_iter.next() else {
                            break;
                        };
                        self.bind(item_pat, reg)?;
                        regs.push(reg);
                    }
                    frame_slots.push(super::RecurSlotKind::Tuple { regs });
                }
                InitShape::Value { name } => {
                    if let Some(reg) = state_iter.next() {
                        self.bind(init.pattern, reg)?;
                        frame_slots.push(super::RecurSlotKind::Value { name, reg });
                    }
                }
            }
        }

        if single_cursor_guards.is_empty() {
            self.recurs.push(super::RecurFrame {
                header,
                slots: frame_slots,
                names: names.clone(),
                scopes,
            });
            let result = self.expr(body)?;
            self.recurs.pop();
            if self.current.is_none() {
                self.scopes = prior_scopes;
                self.locals = before;
            } else {
                self.locals.retain(|k, _| before.contains_key(k));
            }
            return Ok(result);
        }

        // Single-cursor guarded header: check `lo < hi` (or `<=`) for each cursor before entering body.
        let header_locals = self.locals.clone();
        let guard_exit_block = self.block(0);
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
            slots: frame_slots,
            names: names.clone(),
            scopes,
        });
        let body_result = self.expr(body)?;
        self.recurs.pop();
        let body_normal = self.current.is_some();

        let join = self.block(1 + names.len());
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
        if body_normal || exit_normal {
            self.current = Some(join);
            for (id, parameter) in names.into_iter().zip(self.params(join).into_iter().skip(1)) {
                self.locals.insert(id, parameter);
            }
            Ok(self.result_param(join))
        } else {
            Ok(self.register())
        }
    }

    pub(super) fn recur_jump(
        &mut self,
        args: &[lang_syntax::syntax::RecurArg],
        span: Span,
    ) -> Result<()> {
        let Some(target) = self.recurs.last().cloned() else {
            return Err(self.unsupported(span, "recur jump without target"));
        };
        if self.current.is_none() {
            return Ok(());
        }

        // Pre-fill each slot's jump registers with its current header registers (carry-through default).
        let mut slot_regs: Vec<Vec<Register>> = target
            .slots
            .iter()
            .map(|slot| match slot {
                super::RecurSlotKind::Value { reg, .. } => vec![*reg],
                super::RecurSlotKind::Tuple { regs } => regs.clone(),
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
                        super::RecurSlotKind::Value { name: Some(sn), .. } if *sn == name.value => {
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
                            if lo_name.as_deref() == Some(name.value.as_str()) {
                                if let Some(out) = slot_regs.get_mut(slot_idx)
                                    && let Some(first) = out.first_mut()
                                {
                                    *first = val;
                                }
                                break;
                            }
                            if !*single_cursor && hi_name.as_deref() == Some(name.value.as_str()) {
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
            for (slot_idx, (arg, slot)) in args.iter().zip(target.slots.iter()).enumerate() {
                let arg_val = self.ast().expr(arg.value).value.clone();
                match slot {
                    super::RecurSlotKind::Range {
                        single_cursor: false,
                        ..
                    } => {
                        if let Expr::Range {
                            start: Some(start),
                            end: Some(end),
                            ..
                        } = arg_val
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
                    super::RecurSlotKind::Tuple { regs } => {
                        let arity = regs.len();
                        let mut elem_regs = Vec::with_capacity(arity);
                        if let Expr::Tuple(exprs) = &arg_val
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
        self.unwind_scopes_to(target.scopes);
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
}
