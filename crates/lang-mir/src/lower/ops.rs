use super::*;

impl Builder<'_, '_> {
    pub(super) fn binary(
        &mut self,
        operator: &Name,
        left: ExprId,
        right: ExprId,
        span: Span,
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
                } => {
                    let is_draft = self.is_draft(*base);
                    let base_ty = self.global.typed.types.get(&self.ast().expr(*base).span);
                    let base_reg = self.expr(*base)?;
                    if !is_draft
                        && let Member::Name(name) = member
                        && let Some((slot, is_f64)) = self.record_field_info(base_ty, &name.value)
                    {
                        Destination::RecordField(base_reg, slot, is_f64)
                    } else {
                        Destination::Object(base_reg, self.member_key(member)?, is_draft)
                    }
                }
                Expr::Index {
                    base,
                    index,
                    safe: false,
                } => {
                    let is_draft = self.is_draft(*base);
                    let is_f64_arr = !is_draft && self.is_f64_array_expr(*base);
                    let is_arr = !is_draft && self.is_generic_array_expr(*base);
                    let base_reg = self.expr(*base)?;
                    let idx_reg = self.expr(*index)?;
                    if is_f64_arr {
                        Destination::FloatArrayElement(base_reg, idx_reg)
                    } else if is_arr {
                        Destination::ArrayElement(base_reg, idx_reg)
                    } else {
                        Destination::Object(base_reg, idx_reg, is_draft)
                    }
                }
                _ => return Err(self.unsupported(node.span, "non-addressable assignment")),
            };
            let current = if token == "=" {
                None
            } else {
                Some(match target {
                    Destination::Local(slot) => self.read(slot, node.span)?,
                    Destination::RecordField(base, slot, true) => {
                        let idx = self.instruction(Instruction::RawU64(slot as u64));
                        let raw = self.runtime("lrt_record_get_f64", vec![base, idx]);
                        self.instruction(Instruction::BoxF64(raw))
                    }
                    Destination::RecordField(base, slot, false) => {
                        let idx = self.instruction(Instruction::RawU64(slot as u64));
                        self.runtime("lrt_record_get", vec![base, idx])
                    }
                    Destination::FloatArrayElement(base, idx) => {
                        let raw = self.runtime("lrt_f64_array_get", vec![base, idx]);
                        self.instruction(Instruction::BoxF64(raw))
                    }
                    Destination::ArrayElement(base, idx) => {
                        self.runtime("lrt_array_get", vec![base, idx])
                    }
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
            let lhs_is_f64 = self.is_f64_expr(left);
            let mut right = self.expr(right)?;
            if let Some(current) = current {
                let token = token.strip_suffix('=').unwrap_or_default();
                right = if lhs_is_f64 && let Some(op) = FloatBinOp::from_token(token) {
                    let a = self.instruction(Instruction::UnboxF64(current));
                    let b = self.instruction(Instruction::UnboxF64(right));
                    let res = self.instruction(Instruction::FloatBinOp {
                        op,
                        left: a,
                        right: b,
                    });
                    self.instruction(Instruction::BoxF64(res))
                } else if lhs_is_f64 && token == "%" {
                    let a = self.instruction(Instruction::UnboxF64(current));
                    let b = self.instruction(Instruction::UnboxF64(right));
                    let res = self.runtime("lrt_f64_rem_raw", vec![a, b]);
                    self.instruction(Instruction::BoxF64(res))
                } else if let Some(op) = IntBinOp::from_token(token)
                    && (op != IntBinOp::Shl
                        || self.global.typed.proofs.proved_small_shifts.contains(&span))
                {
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
                Destination::RecordField(base, slot, true) => {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    let raw = self.instruction(Instruction::UnboxF64(right));
                    self.runtime("lrt_record_set_f64", vec![base, idx, raw]);
                }
                Destination::RecordField(base, slot, false) => {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    self.runtime("lrt_record_set", vec![base, idx, right]);
                }
                Destination::FloatArrayElement(base, idx) => {
                    let raw = self.instruction(Instruction::UnboxF64(right));
                    self.runtime("lrt_f64_array_set", vec![base, idx, raw]);
                }
                Destination::ArrayElement(base, idx) => {
                    self.runtime("lrt_array_set", vec![base, idx, right]);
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
            if token == "%" {
                let a = self.instruction(Instruction::UnboxF64(left));
                let b = self.instruction(Instruction::UnboxF64(right));
                let res = self.runtime("lrt_f64_rem_raw", vec![a, b]);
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
            && (op != IntBinOp::Shl || self.global.typed.proofs.proved_small_shifts.contains(&span))
        {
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
        target: &lang_syntax::syntax::InTarget,
        _span: Span,
    ) -> Result<Register> {
        match target {
            lang_syntax::syntax::InTarget::Range {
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
            lang_syntax::syntax::InTarget::Expr(target_expr) => {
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
            "??" => (self.is_tag(value, "None", true), rhs, early),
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

    pub(super) fn index(
        &mut self,
        base: Register,
        index: ExprId,
        safe: bool,
        is_f64_arr: bool,
        is_arr: bool,
    ) -> Result<Register> {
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
            if !safe && is_f64_arr {
                let raw = self.runtime("lrt_f64_array_get", vec![base, key]);
                return Ok(self.instruction(Instruction::BoxF64(raw)));
            }
            if !safe && is_arr {
                return Ok(self.runtime("lrt_array_get", vec![base, key]));
            }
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
                    if !*safe
                        && let Member::Name(name) = member
                        && let Some((slot, is_f64)) = self.record_field_info(receiver, &name.value)
                    {
                        let idx = self.instruction(Instruction::RawU64(slot as u64));
                        value = if is_f64 {
                            let raw = self.runtime("lrt_record_get_f64", vec![value, idx]);
                            self.instruction(Instruction::BoxF64(raw))
                        } else {
                            self.runtime("lrt_record_get", vec![value, idx])
                        };
                    } else {
                        let key = self.member_key(member)?;
                        value = self.runtime("lrt_load", vec![value, key]);
                    }
                }
                Expr::Index { index, safe, .. } => {
                    let is_f64_arr = !*safe && self.is_f64_array_ty(receiver);
                    let is_arr = !*safe && self.is_generic_array_ty(receiver);
                    if *safe {
                        if receiver
                            .is_some_and(|ty| self.concrete(ty).is_option(&self.global.typed.hir))
                        {
                            value = self.navigation_payload(value, join, &names);
                        } else {
                            last_was_safe_index_on_non_option = true;
                        }
                    }
                    value = self.index(value, *index, *safe, is_f64_arr, is_arr)?;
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
        self.runtime("lrt_load", vec![option, zero])
    }

    pub(super) fn static_expr(&self, expr: ExprId) -> Option<Value> {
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
                target: lang_syntax::syntax::InTarget::Expr(target_expr),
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
                let lang_syntax::syntax::StmtKind::Binding(binding) = &ast.stmt(decl).value.kind
                else {
                    return None;
                };
                if !binding.is_meta {
                    return None;
                }
                let value = binding.value?;
                self.global
                    .typed
                    .staging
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
    Local(lang_hir::DefinitionId),
    RecordField(Register, usize, bool),
    FloatArrayElement(Register, Register),
    ArrayElement(Register, Register),
    Object(Register, Register, bool),
}
