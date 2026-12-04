use lang_sema::{
    hir::DefinitionId,
    syntax::{Condition, Expr, ExprId, GuardArm, MatchArm, Name, Pattern, PatternId, StmtId},
    ty::{self, CheckOperand, DecidableCheck, Ty, Value},
};
use lang_source::span::Span;

use super::{
    BlockId, Builder, DraftOp, Instruction, IntBinOp, IntLowering, ManagedInt, Register, Result,
    Terminator,
};

impl Builder<'_, '_> {
    pub(super) fn binary(
        &mut self,
        operator: &Name,
        left: ExprId,
        right: ExprId,
    ) -> Result<Register> {
        let token = operator.value.as_str();
        if matches!(token, "==" | "!=")
            && let (Some(Value::Type(left)), Some(Value::Type(right))) =
                (self.static_expr(left), self.static_expr(right))
        {
            return Ok(self.boolean((left == right) == (token == "==")));
        }
        if matches!(token, "&&" | "||" | "??") {
            return self.short_circuit(left, right, token);
        }
        let assignment = matches!(
            token,
            "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "&=" | "|=" | "^=" | ">>=" | "<<="
        );
        if assignment {
            let node = self.ast().expr(left);
            let target = match &node.value {
                Expr::Path(path) => {
                    let slot = self.global.resolve(path.span).ok_or_else(|| {
                        self.unsupported(node.span, "unresolved local assignment")
                    })?;
                    Destination::Local(slot)
                }
                Expr::Member {
                    base,
                    member,
                    safe: false,
                } => Destination::Object(
                    self.expr(*base)?,
                    self.member_key(member)?,
                    self.is_draft(*base),
                ),
                Expr::Index {
                    base,
                    index,
                    safe: false,
                } => {
                    Destination::Object(self.expr(*base)?, self.expr(*index)?, self.is_draft(*base))
                }
                _ => return Err(self.unsupported(node.span, "non-addressable assignment")),
            };
            let current = if token == "=" {
                None
            } else {
                Some(match target {
                    Destination::Local(slot) => self.read(slot, node.span)?,
                    Destination::Object(base, key, draft) => {
                        let base = if draft {
                            self.draft(DraftOp::Read, vec![base])
                        } else {
                            base
                        };
                        self.runtime("lrt_load", vec![base, key])
                    }
                })
            };
            let mut right = self.expr(right)?;
            if let Some(current) = current {
                let token = token.strip_suffix('=').unwrap_or_default();
                right = if let Some(op) = IntBinOp::from_token(token) {
                    self.instruction(Instruction::IntBinOp {
                        op,
                        left: current,
                        right,
                    })
                } else {
                    let op = ManagedInt
                        .binary(token)
                        .ok_or_else(|| self.unsupported(operator.span, "compound operator"))?;
                    self.runtime(op, vec![current, right])
                };
            }
            match target {
                Destination::Local(slot) => {
                    if self.global.boxed.contains(&slot)
                        && let Some(&cell) = self.locals.get(&slot)
                    {
                        let key = self.integer("0");
                        self.runtime("lrt_store", vec![cell, key, right]);
                    } else {
                        self.locals.insert(slot, right);
                    }
                }
                Destination::Object(base, key, true) => {
                    self.draft(DraftOp::Write, vec![base, key, right]);
                }
                Destination::Object(base, key, false) => {
                    self.runtime("lrt_store", vec![base, key, right]);
                }
            }
            return Ok(self.unit());
        }
        let left = self.expr(left)?;
        let right = self.expr(right)?;
        if let Some(op) = IntBinOp::from_token(token) {
            return Ok(self.instruction(Instruction::IntBinOp { op, left, right }));
        }
        let name = ManagedInt
            .binary(token)
            .ok_or_else(|| self.unsupported(operator.span, "binary operator"))?;
        Ok(self.runtime(name, vec![left, right]))
    }

    pub(super) fn in_expr(
        &mut self,
        value: ExprId,
        target: &lang_sema::syntax::InTarget,
        _span: Span,
    ) -> Result<Register> {
        match target {
            lang_sema::syntax::InTarget::Range {
                start,
                end,
                inclusive,
                ..
            } => {
                let lhs = self.expr(value)?;
                match (*start, *end) {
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
                            op: if *inclusive {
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
                            op: if *inclusive {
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
            lang_sema::syntax::InTarget::Expr(target_expr) => {
                if let (Some(Value::Type(lhs)), Some(Value::Type(rhs))) =
                    (self.static_expr(value), self.static_expr(*target_expr))
                {
                    let matched = match rhs.as_ref() {
                        ty::Ty::Domain(members) => members.iter().any(|m| m == lhs.as_ref()),
                        other => lhs.as_ref() == other,
                    };
                    return Ok(self.boolean(matched));
                }
                let key = self.expr(value)?;
                let container = self.expr(*target_expr)?;
                Ok(self.runtime("lrt_map_contains", vec![container, key]))
            }
        }
    }

    fn short_circuit(&mut self, left: ExprId, right: ExprId, op: &str) -> Result<Register> {
        if matches!(op, "&&" | "||")
            && let Some(Value::Bool(value)) = self.static_expr(left)
        {
            return if value == (op == "&&") {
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
            "??" => {
                let tag = self.string("None");
                (self.runtime("lrt_is_tag", vec![value, tag]), rhs, early)
            }
            "&&" => (value, rhs, early),
            _ => (value, early, rhs),
        };
        self.terminate(Terminator::Branch { condition, yes, no });
        self.current = Some(early);
        let early_value = if op == "??" {
            let zero = self.integer("0");
            self.runtime("lrt_load", vec![value, zero])
        } else {
            value
        };
        self.join_with(join, &names, early_value);
        self.current = Some(rhs);
        let right = self.expr(right)?;
        self.join_with(join, &names, right);
        Ok(self.join_result(join, &names))
    }

    pub(super) fn index(&mut self, base: Register, index: ExprId, safe: bool) -> Result<Register> {
        if let Expr::Range {
            start,
            end,
            inclusive,
        } = self.ast().expr(index).value
        {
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
                if safe { "lrt_safe_slice" } else { "lrt_slice" },
                vec![base, start, end, inclusive],
            ))
        } else {
            let key = self.expr(index)?;
            Ok(self.runtime(
                if safe { "lrt_safe_load" } else { "lrt_load" },
                vec![base, key],
            ))
        }
    }

    pub(super) fn navigation(
        &mut self,
        base: ExprId,
        steps: &[ExprId],
        span: Span,
    ) -> Result<Register> {
        let mut receiver = self.global.typed.types.get(&self.ast().expr(base).span);
        let mut value = self.collection(base)?;
        let names: Vec<_> = self.locals.keys().copied().collect();
        let join = self.block(1 + names.len());
        let mut last_was_safe_index_on_non_option = false;
        for &step in steps {
            let node = self.ast().expr(step);
            last_was_safe_index_on_non_option = false;
            match &node.value {
                Expr::Member { member, safe, .. } => {
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                    let key = self.member_key(member)?;
                    value = self.runtime("lrt_load", vec![value, key]);
                }
                Expr::Index { index, safe, .. } => {
                    if *safe {
                        if receiver
                            .is_some_and(|ty| self.concrete(ty).is_option(&self.global.typed.hir))
                        {
                            value = self.navigation_payload(value, join, &names);
                        } else {
                            last_was_safe_index_on_non_option = true;
                        }
                    }
                    value = self.index(value, *index, *safe)?;
                    if *safe {
                        value = self.navigation_payload(value, join, &names);
                    }
                }
                _ => lang_source::ice!("unexpected navigation step"),
            }
            receiver = self.global.typed.navigation_values.get(&node.span);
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

    fn navigation_payload(
        &mut self,
        option: Register,
        join: BlockId,
        names: &[DefinitionId],
    ) -> Register {
        let none = self.string("None");
        let condition = self.runtime("lrt_is_tag", vec![option, none]);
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
        self.runtime("lrt_load", vec![option, zero])
    }

    fn join_result(&mut self, join: BlockId, names: &[DefinitionId]) -> Register {
        self.current = Some(join);
        for (&name, parameter) in names.iter().zip(self.params(join).into_iter().skip(1)) {
            self.locals.insert(name, parameter);
        }
        self.result_param(join)
    }

    pub(super) fn result_param(&self, block: BlockId) -> Register {
        self.params(block)
            .first()
            .copied()
            .unwrap_or_else(|| lang_source::ice!("expected MIR block result parameter"))
    }

    pub(super) fn conditional(
        &mut self,
        is_meta: bool,
        condition: &Condition,
        yes: ExprId,
        no: Option<ExprId>,
        span: Span,
    ) -> Result<Register> {
        if is_meta {
            let decision = self
                .global
                .typed
                .meta_if_decisions
                .get(&span)
                .copied()
                .or_else(|| {
                    condition.as_single_expr().and_then(|test| {
                        let test_span = self.ast().expr(test).span;
                        self.global
                            .typed
                            .static_condition(test_span, &self.statics, &self.types)
                            .or_else(|| match self.static_expr(test) {
                                Some(Value::Bool(v)) => Some(v),
                                _ => None,
                            })
                    })
                });
            if let Some(value) = decision {
                return if value {
                    let prior = self.locals.clone();
                    for item in &condition.items {
                        if let lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } = item
                        {
                            let evaluated = self.expr(*value)?;
                            self.bind(*pattern, evaluated)?;
                        }
                    }
                    let res = self.expr(yes);
                    self.locals.retain(|name, _| prior.contains_key(name));
                    res
                } else if let Some(no) = no {
                    self.expr(no)
                } else {
                    Ok(self.unit())
                };
            }
            return Err(self.unsupported(span, "unresolved meta if condition"));
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let yes_block = self.block(0);
        let no_block = self.block(names.len());
        let join = self.block(1 + names.len());
        self.lower_condition_chain(condition, &names, yes_block, no_block)?;
        let result = if self.current.is_some() {
            self.expr(yes)?
        } else {
            self.register()
        };
        let yes_normal = self.current.is_some();
        if yes_normal {
            self.join_with(join, &names, result);
        }
        self.locals.clear();
        for (id, param) in names.iter().copied().zip(self.params(no_block)) {
            self.locals.insert(id, param);
        }
        self.scopes.clone_from(&scopes);
        self.current = Some(no_block);
        let result = if let Some(no) = no {
            self.expr(no)?
        } else if self
            .global
            .typed
            .types
            .get(&span)
            .is_some_and(|t| *t != Ty::Unit)
        {
            self.terminate(Terminator::Unreachable);
            self.register()
        } else {
            self.unit()
        };
        let no_normal = self.current.is_some();
        if no_normal {
            self.join_with(join, &names, result);
        }
        self.scopes = scopes;
        self.locals = saved;
        if yes_normal || no_normal {
            self.current = Some(join);
            for (id, parameter) in names.into_iter().zip(self.params(join).into_iter().skip(1)) {
                self.locals.insert(id, parameter);
            }
            Ok(self.result_param(join))
        } else {
            Ok(self.register())
        }
    }

    fn join_with(
        &mut self,
        block: BlockId,
        names: &[lang_sema::hir::DefinitionId],
        value: Register,
    ) {
        let args = std::iter::once(value)
            .chain(names.iter().filter_map(|id| self.locals.get(id).copied()))
            .collect();
        self.terminate(Terminator::Jump(block, args));
    }

    fn lower_condition_chain(
        &mut self,
        condition: &Condition,
        outer_names: &[lang_sema::hir::DefinitionId],
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        for (idx, item) in condition.items.iter().enumerate() {
            if self.current.is_none() {
                return Ok(());
            }
            let is_last = idx + 1 == condition.items.len();
            let next_block = if is_last { yes } else { self.block(0) };
            let fail_trampoline = self.block(0);
            match item {
                lang_syntax::syntax::ConditionItem::Expr(expr) => {
                    let cond_reg = self.expr(*expr)?;
                    if self.current.is_none() {
                        return Ok(());
                    }
                    let after_locals = self.locals.clone();
                    self.terminate(Terminator::Branch {
                        condition: cond_reg,
                        yes: next_block,
                        no: fail_trampoline,
                    });
                    self.current = Some(fail_trampoline);
                    let args: Vec<_> = outer_names
                        .iter()
                        .filter_map(|id| after_locals.get(id).copied())
                        .collect();
                    self.terminate(Terminator::Jump(no, args));
                    self.locals = after_locals;
                    self.current = Some(next_block);
                }
                lang_syntax::syntax::ConditionItem::Let { value, pattern, .. } => {
                    let val_reg = self.expr(*value)?;
                    if self.current.is_none() {
                        return Ok(());
                    }
                    let after_locals = self.locals.clone();
                    self.test_pattern(*pattern, val_reg, next_block, fail_trampoline)?;
                    self.current = Some(fail_trampoline);
                    let args: Vec<_> = outer_names
                        .iter()
                        .filter_map(|id| after_locals.get(id).copied())
                        .collect();
                    self.terminate(Terminator::Jump(no, args));
                    self.locals = after_locals;
                    self.current = Some(next_block);
                    self.bind(*pattern, val_reg)?;
                }
            }
        }
        Ok(())
    }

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
                            let elem = self.runtime("lrt_load", vec![tup, key]);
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
                                elem_regs.push(self.runtime("lrt_load", vec![tup, key]));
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

    pub(super) fn match_expr(
        &mut self,
        is_meta: bool,
        value: ExprId,
        arms: &[MatchArm],
        span: Span,
    ) -> Result<Register> {
        if is_meta {
            let chosen = self
                .global
                .typed
                .meta_match_decisions
                .get(&span)
                .map(|&idx| (idx, std::collections::BTreeMap::new(), None))
                .or_else(|| {
                    self.global
                        .typed
                        .static_selected_arm_with_bindings(span, &self.statics, &self.types)
                        .map(|(idx, bound, val)| (idx, bound, Some(val)))
                });
            if let Some((index, bound_types, folded_value)) = chosen
                && let Some(arm) = arms.get(index)
            {
                let old_types = self.types.clone();
                self.types.extend(bound_types);
                let is_type_value = matches!(
                    self.global.typed.types.get(&self.ast().expr(value).span),
                    Some(Ty::TypeValue(_))
                );
                let result = if is_type_value {
                    self.expr(arm.body)
                } else {
                    let evaluated = if let Some(val) = folded_value {
                        self.constant(&val, self.ast().expr(value).span)?
                    } else {
                        self.expr(value)?
                    };
                    let prior = self.locals.clone();
                    self.bind(arm.pattern, evaluated)?;
                    if let Some(guard) = &arm.guard {
                        for item in &guard.items {
                            if let lang_syntax::syntax::ConditionItem::Let {
                                pattern, value, ..
                            } = item
                            {
                                let val = self.expr(*value)?;
                                self.bind(*pattern, val)?;
                            }
                        }
                    }
                    let res = self.expr(arm.body);
                    self.locals.retain(|name, _| prior.contains_key(name));
                    res
                };
                self.types = old_types;
                return result;
            }
            return Err(self.unsupported(span, "unresolved meta match without a selected arm"));
        }
        let value = self.expr(value)?;
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let end = self.block(names.len() + 1);
        let mut active = false;
        for arm in arms {
            let success = self.block(0);
            let pat_fail = self.block(0);
            let failure = self.block(names.len());
            let before_arm_locals = self.locals.clone();
            self.test_pattern(arm.pattern, value, success, pat_fail)?;
            self.current = Some(pat_fail);
            let pat_fail_args: Vec<_> = names
                .iter()
                .filter_map(|id| before_arm_locals.get(id).copied())
                .collect();
            self.terminate(Terminator::Jump(failure, pat_fail_args));
            self.locals = before_arm_locals;
            self.current = Some(success);
            self.bind(arm.pattern, value)?;
            if let Some(guard) = &arm.guard {
                let passed = self.block(0);
                self.lower_condition_chain(guard, &names, passed, failure)?;
            }
            if self.current.is_some() {
                let result = self.expr(arm.body)?;
                active |= self.current.is_some();
                if self.current.is_some() {
                    self.join_with(end, &names, result);
                }
            }
            self.locals.clear();
            for (id, param) in names.iter().copied().zip(self.params(failure)) {
                self.locals.insert(id, param);
            }
            self.scopes.clone_from(&scopes);
            self.current = Some(failure);
        }
        let message = self.string("non-exhaustive match reached");
        self.runtime("lrt_panic", vec![message]);
        self.terminate(Terminator::Unreachable);
        self.scopes = scopes;
        if active {
            self.current = Some(end);
            for (id, register) in names.into_iter().zip(self.params(end).into_iter().skip(1)) {
                self.locals.insert(id, register);
            }
            Ok(self.result_param(end))
        } else {
            Ok(self.register())
        }
    }

    pub(super) fn guard_match(
        &mut self,
        is_meta: bool,
        arms: &[GuardArm],
        helpers: &[StmtId],
        span: Span,
    ) -> Result<Register> {
        let outer_keys: Vec<_> = self.locals.keys().copied().collect();
        for &helper in helpers {
            self.statement(helper)?;
        }
        if is_meta
            && let Some(&chosen) = self.global.typed.meta_match_decisions.get(&span)
            && let Some(arm) = arms.get(chosen)
        {
            let result = match arm {
                GuardArm::Wildcard(body) => self.expr(*body)?,
                GuardArm::Cond { condition, body } => {
                    for item in &condition.items {
                        if let lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } = item
                        {
                            let val = self.expr(*value)?;
                            self.bind(*pattern, val)?;
                        }
                    }
                    self.expr(*body)?
                }
            };
            self.locals.retain(|k, _| outer_keys.contains(k));
            return Ok(result);
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let end = self.block(names.len() + 1);
        let mut active = false;
        for arm in arms {
            match arm {
                GuardArm::Wildcard(body) => {
                    let result = self.expr(*body)?;
                    active |= self.current.is_some();
                    if self.current.is_some() {
                        self.join_with(end, &names, result);
                    }
                    self.locals.clone_from(&saved);
                    self.scopes.clone_from(&scopes);
                    break;
                }
                GuardArm::Cond { condition, body } => {
                    let success = self.block(0);
                    let failure = self.block(names.len());
                    self.lower_condition_chain(condition, &names, success, failure)?;
                    if self.current.is_some() {
                        let result = self.expr(*body)?;
                        active |= self.current.is_some();
                        if self.current.is_some() {
                            self.join_with(end, &names, result);
                        }
                    }
                    self.locals.clear();
                    for (id, param) in names.iter().copied().zip(self.params(failure)) {
                        self.locals.insert(id, param);
                    }
                    self.scopes.clone_from(&scopes);
                    self.current = Some(failure);
                }
            }
        }
        if self.current.is_some() {
            let message = self.string("non-exhaustive match reached");
            self.runtime("lrt_panic", vec![message]);
            self.terminate(Terminator::Unreachable);
        }
        self.scopes = scopes;
        if active {
            self.current = Some(end);
            for (id, register) in names.into_iter().zip(self.params(end).into_iter().skip(1)) {
                self.locals.insert(id, register);
            }
            self.locals.retain(|k, _| outer_keys.contains(k));
            Ok(self.result_param(end))
        } else {
            Ok(self.register())
        }
    }

    fn eval_check_operand(&mut self, op: &CheckOperand, span: Span) -> Result<Register> {
        match op {
            CheckOperand::Const(c) => Ok(self.integer(&c.to_string())),
            CheckOperand::Local(id, off) => {
                let mut v = self.read(*id, span)?;
                if *off != 0 {
                    let delta = self.integer(&off.to_string());
                    v = self.runtime("lrt_int_add", vec![v, delta]);
                }
                Ok(v)
            }
            CheckOperand::Place(place, off) => {
                let mut v = self.read(place.root, span)?;
                for seg in &place.path {
                    let key = if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
                        self.integer(seg)
                    } else {
                        self.string(seg)
                    };
                    v = self.runtime("lrt_load", vec![v, key]);
                }
                if *off != 0 {
                    let delta = self.integer(&off.to_string());
                    v = self.runtime("lrt_int_add", vec![v, delta]);
                }
                Ok(v)
            }
            CheckOperand::LenLocal(id, off) => {
                let base = self.read(*id, span)?;
                let mut len = self.runtime("lrt_len", vec![base]);
                if *off != 0 {
                    let delta = self.integer(&off.to_string());
                    len = self.runtime("lrt_int_add", vec![len, delta]);
                }
                Ok(len)
            }
            CheckOperand::LenPlace(place, off) => {
                let mut base = self.read(place.root, span)?;
                for seg in &place.path {
                    let key = if !seg.is_empty() && seg.bytes().all(|b| b.is_ascii_digit()) {
                        self.integer(seg)
                    } else {
                        self.string(seg)
                    };
                    base = self.runtime("lrt_load", vec![base, key]);
                }
                let mut len = self.runtime("lrt_len", vec![base]);
                if *off != 0 {
                    let delta = self.integer(&off.to_string());
                    len = self.runtime("lrt_int_add", vec![len, delta]);
                }
                Ok(len)
            }
            CheckOperand::Expr(file, expr_id) => {
                let prev_file = std::mem::replace(&mut self.file, *file);
                let res = self.expr(*expr_id);
                self.file = prev_file;
                res
            }
        }
    }

    pub(super) fn test_decidable_check(
        &mut self,
        check: &DecidableCheck,
        value: Register,
        yes: BlockId,
        no: BlockId,
        span: Span,
    ) -> Result<()> {
        match check {
            DecidableCheck::True => {
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            DecidableCheck::False => {
                self.terminate(Terminator::Jump(no, Vec::new()));
            }
            DecidableCheck::EqLit(lit) => {
                let expected = self.constant(lit, span)?;
                let cond = self.runtime("lrt_equal", vec![value, expected]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::IntEq(op) => {
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_equal", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::IntGe(op) => {
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_ge", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::IntLe(op) => {
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_le", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::IntLt(op) => {
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_lt", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::IntGt(op) => {
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_gt", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatNotNan => {
                let cond = self.runtime("lrt_equal", vec![value, value]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatFinite => {
                let diff = self.runtime("lrt_int_sub", vec![value, value]);
                let zero = self.constant(&Value::F64(0.0_f64.to_bits()), span)?;
                let cond = self.runtime("lrt_equal", vec![diff, zero]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatGe(bits) => {
                let rhs = self.constant(&Value::F64(*bits), span)?;
                let cond = self.runtime("lrt_ge", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatLe(bits) => {
                let rhs = self.constant(&Value::F64(*bits), span)?;
                let cond = self.runtime("lrt_le", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatLt(bits) => {
                let rhs = self.constant(&Value::F64(*bits), span)?;
                let cond = self.runtime("lrt_lt", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::FloatGt(bits) => {
                let rhs = self.constant(&Value::F64(*bits), span)?;
                let cond = self.runtime("lrt_gt", vec![value, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::LenEq(op) => {
                let len = self.runtime("lrt_len", vec![value]);
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_equal", vec![len, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::LenGe(op) => {
                let len = self.runtime("lrt_len", vec![value]);
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_ge", vec![len, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::LenLe(op) => {
                let len = self.runtime("lrt_len", vec![value]);
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_le", vec![len, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::LenLt(op) => {
                let len = self.runtime("lrt_len", vec![value]);
                let rhs = self.eval_check_operand(op, span)?;
                let cond = self.runtime("lrt_lt", vec![len, rhs]);
                self.terminate(Terminator::Branch {
                    condition: cond,
                    yes,
                    no,
                });
            }
            DecidableCheck::Not(inner) => {
                self.test_decidable_check(inner, value, no, yes, span)?;
            }
            DecidableCheck::And(items) => {
                for item in items {
                    let next = self.block(0);
                    self.test_decidable_check(item, value, next, no, span)?;
                    self.current = Some(next);
                }
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            DecidableCheck::Or(items) => {
                if items.is_empty() {
                    self.terminate(Terminator::Jump(no, Vec::new()));
                    return Ok(());
                }
                for (index, item) in items.iter().enumerate() {
                    let last = index + 1 == items.len();
                    let next = if last { no } else { self.block(0) };
                    self.test_decidable_check(item, value, yes, next, span)?;
                    if !last {
                        self.current = Some(next);
                    }
                }
            }
        }
        Ok(())
    }

    fn test_subset_tags(
        &mut self,
        span: Span,
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let tags =
            self.global.typed.subset_tags.get(&span).ok_or_else(|| {
                self.unsupported(span, "subset pattern requires resolved sum tags")
            })?;
        if tags.is_empty() {
            self.terminate(Terminator::Jump(no, Vec::new()));
            return Ok(());
        }
        for (index, tag) in tags.iter().enumerate() {
            let key = self.string(tag);
            let condition = self.runtime("lrt_is_tag", vec![value, key]);
            let last = index + 1 == tags.len();
            let fallback = if last { no } else { self.block(0) };
            self.terminate(Terminator::Branch {
                condition,
                yes,
                no: fallback,
            });
            if !last {
                self.current = Some(fallback);
            }
        }
        Ok(())
    }

    pub(super) fn test_pattern(
        &mut self,
        id: PatternId,
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let node = self.ast().pattern(id);
        match &node.value {
            Pattern::Binding(..) | Pattern::Wildcard | Pattern::Unit => {
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            Pattern::Literal(syntax) => {
                let expected = ty::literal(syntax)
                    .map_err(|_| self.unsupported(node.span, "invalid pattern literal"))?;
                let expected = self.constant(&expected, node.span)?;
                let equal = self.runtime("lrt_equal", vec![value, expected]);
                self.terminate(Terminator::Branch {
                    condition: equal,
                    yes,
                    no,
                });
            }
            Pattern::Wrap(_, items) => match items.as_slice() {
                [] => self.terminate(Terminator::Jump(yes, Vec::new())),
                [inner] => self.test_pattern(*inner, value, yes, no)?,
                many => self.test_parts(many, value, yes, no)?,
            },
            Pattern::Constructor(path, payload) => {
                if payload.is_none() && self.global.typed.subset_tags.contains_key(&node.span) {
                    return self.test_subset_tags(node.span, value, yes, no);
                }
                let resolved = self.global.resolve(path.span);
                if resolved.is_some_and(|id| self.global.typed.hir.unit_constructor(id)) {
                    self.terminate(Terminator::Jump(yes, Vec::new()));
                    return Ok(());
                }
                let tag = resolved
                    .map(|id| self.global.typed.hir.definition(id).name.value.as_str())
                    .or_else(|| path.segments.last().map(|part| part.name.value.as_str()))
                    .ok_or_else(|| self.unsupported(node.span, "invalid constructor pattern"))?;
                let tag = self.string(tag);
                let test = self.runtime("lrt_is_tag", vec![value, tag]);
                let Some(items) = payload.as_ref().filter(|items| !items.is_empty()) else {
                    self.terminate(Terminator::Branch {
                        condition: test,
                        yes,
                        no,
                    });
                    return Ok(());
                };
                let entry = self.block(0);
                self.terminate(Terminator::Branch {
                    condition: test,
                    yes: entry,
                    no,
                });
                self.current = Some(entry);
                self.test_parts(items, value, yes, no)?;
            }
            Pattern::Tuple(items) => self.test_parts(items, value, yes, no)?,
            Pattern::Slice { text, elements } => {
                self.test_slice(*text, elements, value, yes, no)?;
            }
            Pattern::Record { fields, .. } => {
                for item in fields.iter().filter(|item| item.pattern.is_some()) {
                    if let Some(pattern) = item.pattern {
                        let key = self.string(&item.name.value);
                        let field = self.runtime("lrt_load", vec![value, key]);
                        let next = self.block(0);
                        self.test_pattern(pattern, field, next, no)?;
                        self.current = Some(next);
                    }
                }
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            Pattern::Or(items) => {
                for (index, &item) in items.iter().enumerate() {
                    let last = index + 1 == items.len();
                    let next = if last { no } else { self.block(0) };
                    self.test_pattern(item, value, yes, next)?;
                    if !last {
                        self.current = Some(next);
                    }
                }
            }
            Pattern::Subset { .. } => self.test_subset_tags(node.span, value, yes, no)?,
            Pattern::Typed { pattern, .. } => {
                if let Some(check) = self.global.typed.pattern_checks.get(&node.span).cloned() {
                    let mid = self.block(0);
                    self.test_decidable_check(&check, value, mid, no, node.span)?;
                    self.current = Some(mid);
                }
                self.test_pattern(*pattern, value, yes, no)?;
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => match (*start, *end) {
                (Some(lo), Some(hi)) => {
                    let lower = self.expr(lo)?;
                    let low = self.instruction(Instruction::IntBinOp {
                        op: IntBinOp::Ge,
                        left: value,
                        right: lower,
                    });
                    let next = self.block(0);
                    self.terminate(Terminator::Branch {
                        condition: low,
                        yes: next,
                        no,
                    });
                    self.current = Some(next);
                    let upper = self.expr(hi)?;
                    let high = self.instruction(Instruction::IntBinOp {
                        op: if *inclusive {
                            IntBinOp::Le
                        } else {
                            IntBinOp::Lt
                        },
                        left: value,
                        right: upper,
                    });
                    self.terminate(Terminator::Branch {
                        condition: high,
                        yes,
                        no,
                    });
                }
                (Some(lo), None) => {
                    let lower = self.expr(lo)?;
                    let low = self.instruction(Instruction::IntBinOp {
                        op: IntBinOp::Ge,
                        left: value,
                        right: lower,
                    });
                    self.terminate(Terminator::Branch {
                        condition: low,
                        yes,
                        no,
                    });
                }
                (None, Some(hi)) => {
                    let upper = self.expr(hi)?;
                    let high = self.instruction(Instruction::IntBinOp {
                        op: if *inclusive {
                            IntBinOp::Le
                        } else {
                            IntBinOp::Lt
                        },
                        left: value,
                        right: upper,
                    });
                    self.terminate(Terminator::Branch {
                        condition: high,
                        yes,
                        no,
                    });
                }
                (None, None) => {
                    self.terminate(Terminator::Jump(yes, Vec::new()));
                }
            },
            _ => return Err(self.unsupported(node.span, "this match pattern")),
        }
        Ok(())
    }

    fn test_parts(
        &mut self,
        items: &[PatternId],
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        for (index, &item) in items.iter().enumerate() {
            let key = self.integer(&index.to_string());
            let value = self.runtime("lrt_load", vec![value, key]);
            let next = self.block(0);
            self.test_pattern(item, value, next, no)?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Jump(yes, Vec::new()));
        Ok(())
    }

    pub(super) fn bind_alternatives(
        &mut self,
        span: Span,
        items: &[PatternId],
        value: Register,
    ) -> Result<()> {
        let names = self.global.typed.hir.bindings_within(span);
        if names.is_empty() {
            return Ok(());
        }
        let prior = self.locals.clone();
        let merge = self.block(names.len());
        for &item in items {
            let selected = self.block(0);
            let retry = self.block(0);
            self.test_pattern(item, value, selected, retry)?;
            self.current = Some(selected);
            self.bind(item, value)?;
            let arguments = names
                .iter()
                .map(|id| {
                    self.locals
                        .get(id)
                        .copied()
                        .ok_or_else(|| self.unsupported(span, "missing alternative binding"))
                })
                .collect::<Result<Vec<_>>>()?;
            self.terminate(Terminator::Jump(merge, arguments));
            self.current = Some(retry);
            self.locals.clone_from(&prior);
        }
        self.terminate(Terminator::Unreachable);
        self.current = Some(merge);
        self.locals
            .extend(names.into_iter().zip(self.params(merge)));
        Ok(())
    }

    pub(super) fn propagate(&mut self, value: Register) -> Result<Register> {
        let err = self.string("Err");
        let none = self.string("None");
        let check_none = self.block(0);
        let fail = self.block(0);
        let continue_ = self.block(0);
        let is_err = self.runtime("lrt_is_tag", vec![value, err]);
        self.terminate(Terminator::Branch {
            condition: is_err,
            yes: fail,
            no: check_none,
        });
        self.current = Some(check_none);
        let is_none = self.runtime("lrt_is_tag", vec![value, none]);
        self.terminate(Terminator::Branch {
            condition: is_none,
            yes: fail,
            no: continue_,
        });
        self.current = Some(fail);
        let prior = self.scopes.clone();
        self.return_value(value)?;
        self.scopes = prior;
        self.current = Some(continue_);
        let key = self.integer("0");
        Ok(self.runtime("lrt_load", vec![value, key]))
    }

    pub(super) fn return_value(&mut self, value: Register) -> Result<()> {
        self.unwind_scopes_to(0);
        self.terminate(Terminator::Return(value));
        Ok(())
    }

    fn static_expr(&self, expr: ExprId) -> Option<Value> {
        let node = self.ast().expr(expr);
        if let Ok(Some(value)) =
            self.global
                .typed
                .static_value(node.span, &self.statics, &self.types)
        {
            return Some(value);
        }
        match &node.value {
            Expr::Literal(literal) => ty::literal(literal).ok(),
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "==" | "!=") => {
                let (Value::Type(left), Value::Type(right)) =
                    (self.static_expr(*left)?, self.static_expr(*right)?)
                else {
                    return None;
                };
                Some(Value::Bool((left == right) == (op.value == "==")))
            }
            Expr::In {
                value,
                target: lang_sema::syntax::InTarget::Expr(target_expr),
                ..
            } => {
                let (Value::Type(lhs), Value::Type(rhs)) =
                    (self.static_expr(*value)?, self.static_expr(*target_expr)?)
                else {
                    return None;
                };
                let matched = match rhs.as_ref() {
                    ty::Ty::Domain(members) => members.iter().any(|m| m == lhs.as_ref()),
                    other => lhs.as_ref() == other,
                };
                Some(Value::Bool(matched))
            }
            Expr::Quote(id) => self
                .global
                .typed
                .types
                .get(&self.ast().ty(*id).span)
                .map(|ty| Value::Type(Box::new(self.concrete(ty)))),
            Expr::Path(path) => {
                let id = self.global.resolve(path.span)?;
                if let Some(value) = self.statics.get(&id) {
                    return Some(value.clone());
                }
                let def = self.global.typed.hir.definition(id);
                let decl = def.stmt?;
                let ast = &self.global.typed.hir.file(def.name.span.file).ast;
                let lang_sema::syntax::StmtKind::Binding {
                    value: Some(value),
                    is_meta: true,
                    ..
                } = ast.stmt(decl).value.kind
                else {
                    return None;
                };
                self.global
                    .typed
                    .static_values
                    .get(&ast.expr(value).span)
                    .cloned()
            }
            Expr::Binary { op, left, right } => {
                let left = self.static_expr(*left)?;
                let right = self.static_expr(*right)?;
                ty::arithmetic(&op.value, left, right).ok()
            }
            Expr::Unary { op, value } if op.value == "!" => match self.static_expr(*value)? {
                Value::Bool(value) => Some(Value::Bool(!value)),
                _ => None,
            },
            _ => None,
        }
    }
}

enum Destination {
    Local(lang_sema::hir::DefinitionId),
    Object(Register, Register, bool),
}
