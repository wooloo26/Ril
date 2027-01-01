use super::*;

impl Builder<'_, '_> {
    pub(super) fn join_result(&mut self, join: BlockId, names: &[DefinitionId]) -> Register {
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
        cond: &[TirCondItem],
        yes: TirExprId,
        no: Option<TirExprId>,
        span: Span,
        tail: bool,
    ) -> Result<Register> {
        let single_expr = match cond {
            [TirCondItem::Expr(e)] => Some(*e),
            _ => None,
        };
        if is_meta {
            let decision = self.lookup_meta_if(span).or_else(|| {
                single_expr.and_then(|test| {
                    let test_span = self.tir().expr(test).span;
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
                    for item in cond {
                        if let TirCondItem::Let { pattern, value, .. } = item {
                            let evaluated = self.expr(*value)?;
                            self.bind(*pattern, evaluated)?;
                        }
                    }
                    let res = self.expr_at(yes, tail);
                    self.locals.retain(|name, _| prior.contains_key(name));
                    res
                } else if let Some(no) = no {
                    self.expr_at(no, tail)
                } else {
                    Ok(self.unit())
                };
            }
            return Err(self.unsupported(span, "unresolved meta if condition"));
        }
        if !is_meta
            && let Some(test) = single_expr
            && let Some(&proved) = self
                .global
                .typed
                .proofs
                .proved_conditions
                .get(&self.tir().expr(test).span)
        {
            return if proved {
                self.expr_at(yes, tail)
            } else if let Some(no) = no {
                self.expr_at(no, tail)
            } else {
                Ok(self.unit())
            };
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let yes_block = self.block(0);
        let no_block = self.block(names.len());
        let join = self.block(1 + names.len());
        self.lower_condition_chain(cond, &names, yes_block, no_block)?;
        let result = if self.current.is_some() {
            self.expr_at(yes, tail)?
        } else {
            self.register()
        };
        let yes_normal = self.current.is_some();
        let mut reaching_scopes = Vec::new();
        if yes_normal {
            reaching_scopes.push(self.scopes.clone());
            self.join_with(join, &names, result);
        }
        self.locals.clear();
        for (id, param) in names.iter().copied().zip(self.params(no_block)) {
            self.locals.insert(id, param);
        }
        self.scopes.clone_from(&scopes);
        self.current = Some(no_block);
        let result = if let Some(no) = no {
            self.expr_at(no, tail)?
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
            reaching_scopes.push(self.scopes.clone());
            self.join_with(join, &names, result);
        }
        self.merge_branch_scopes(scopes, &reaching_scopes);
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

    pub(super) fn join_with(
        &mut self,
        block: BlockId,
        names: &[lang_hir::DefinitionId],
        value: Register,
    ) {
        let args = std::iter::once(value)
            .chain(names.iter().filter_map(|id| self.locals.get(id).copied()))
            .collect();
        self.terminate(Terminator::Jump(block, args));
    }

    fn lower_condition_chain(
        &mut self,
        items: &[TirCondItem],
        outer_names: &[lang_hir::DefinitionId],
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        for (idx, item) in items.iter().enumerate() {
            if self.current.is_none() {
                return Ok(());
            }
            let is_last = idx + 1 == items.len();
            let next_block = if is_last { yes } else { self.block(0) };
            let fail_trampoline = self.block(0);
            match item {
                TirCondItem::Expr(expr) => {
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
                TirCondItem::Let {
                    mode,
                    value,
                    pattern,
                } => {
                    let val_ty = self.expr_ty(*value);
                    let val_reg = self.expr(*value)?;
                    if self.current.is_none() {
                        return Ok(());
                    }
                    let after_locals = self.locals.clone();
                    if let Some(ref ty) = val_ty
                        && !self.pat_is_gadt_reachable(*pattern, ty)
                    {
                        let args: Vec<_> = outer_names
                            .iter()
                            .filter_map(|id| after_locals.get(id).copied())
                            .collect();
                        self.terminate(Terminator::Jump(no, args));
                        return Ok(());
                    }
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
                    if *mode == lang_syntax::syntax::Mode::Plain {
                        self.disarm_consumed_expr(*value);
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn match_expr(
        &mut self,
        is_meta: bool,
        mode: lang_syntax::syntax::Mode,
        value: TirExprId,
        arms: &[TirMatchArm],
        span: Span,
        tail: bool,
    ) -> Result<Register> {
        if is_meta {
            let chosen = self
                .lookup_meta_match(span)
                .map(|(idx, bound)| (idx, bound, None))
                .or_else(|| {
                    self.global
                        .typed
                        .static_selected_arm_with_bindings(span, &self.statics, &self.types)
                        .map(|(idx, bound, val)| (idx, bound, Some(val)))
                });
            if let Some((index, bound_types, folded_value)) = chosen
                && let Some(TirMatchArm::Case {
                    pattern,
                    guard,
                    body,
                    ..
                }) = arms.get(index)
            {
                let old_types = self.types.clone();
                self.types.extend(bound_types);
                let val_node = self.tir().expr(value);
                let is_type_value = matches!(val_node.ty, Some(Ty::TypeValue(_)));
                let result = if is_type_value {
                    self.expr_at(*body, tail)
                } else {
                    let evaluated = if let Some(val) = folded_value {
                        self.constant(&val, val_node.span)?
                    } else {
                        self.expr(value)?
                    };
                    let prior = self.locals.clone();
                    self.bind(*pattern, evaluated)?;
                    if let Some(guard) = guard {
                        for item in guard {
                            if let TirCondItem::Let { pattern, value, .. } = item {
                                let val = self.expr(*value)?;
                                self.bind(*pattern, val)?;
                            }
                        }
                    }
                    let res = self.expr_at(*body, tail);
                    self.locals.retain(|name, _| prior.contains_key(name));
                    res
                };
                self.types = old_types;
                return result;
            }
            return Err(self.unsupported(span, "unresolved meta match without a selected arm"));
        }
        let value_expr = value;
        let scrut_ty = self.expr_ty(value_expr);
        let value = self.expr(value_expr)?;
        if mode == lang_syntax::syntax::Mode::Plain {
            self.disarm_consumed_expr(value_expr);
        }
        let saved = self.locals.clone();
        let names: Vec<_> = saved.keys().copied().collect();
        let scopes = self.scopes.clone();
        let end = self.block(names.len() + 1);
        let mut active = false;
        let mut reaching_scopes = Vec::new();
        self.lower_match_arms(
            arms,
            value,
            scrut_ty.as_ref(),
            &names,
            &scopes,
            end,
            &mut active,
            &mut reaching_scopes,
            tail,
        )?;
        let message = self.string("non-exhaustive match reached");
        self.runtime(RuntimeOp::Panic, vec![message]);
        self.terminate(Terminator::Unreachable);
        self.merge_branch_scopes(scopes, &reaching_scopes);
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

    #[allow(clippy::too_many_arguments)]
    fn lower_match_arms(
        &mut self,
        arms: &[TirMatchArm],
        value: Register,
        scrut_ty: Option<&Ty>,
        names: &[DefinitionId],
        scopes: &[ScopeAction],
        end: BlockId,
        active: &mut bool,
        reaching_scopes: &mut Vec<Vec<ScopeAction>>,
        tail: bool,
    ) -> Result<()> {
        for arm in arms {
            match arm {
                TirMatchArm::Case {
                    pattern,
                    guard,
                    body,
                    ..
                } => {
                    if let Some(st) = scrut_ty
                        && !self.pat_is_gadt_reachable(*pattern, st)
                    {
                        continue;
                    }
                    let success = self.block(0);
                    let pat_fail = self.block(0);
                    let failure = self.block(names.len());
                    let before_arm_locals = self.locals.clone();
                    self.test_pattern(*pattern, value, success, pat_fail)?;
                    self.current = Some(pat_fail);
                    let pat_fail_args: Vec<_> = names
                        .iter()
                        .filter_map(|id| before_arm_locals.get(id).copied())
                        .collect();
                    self.terminate(Terminator::Jump(failure, pat_fail_args));
                    self.locals = before_arm_locals;
                    self.current = Some(success);
                    self.bind(*pattern, value)?;
                    if let Some(guard) = guard {
                        let passed = self.block(0);
                        self.lower_condition_chain(guard, names, passed, failure)?;
                    }
                    if self.current.is_some() {
                        let result = self.expr_at(*body, tail)?;
                        *active |= self.current.is_some();
                        if self.current.is_some() {
                            reaching_scopes.push(self.scopes.clone());
                            self.join_with(end, names, result);
                        }
                    }
                    self.locals.clear();
                    for (id, param) in names.iter().copied().zip(self.params(failure)) {
                        self.locals.insert(id, param);
                    }
                    self.scopes = scopes.to_vec();
                    self.current = Some(failure);
                }
                TirMatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Select {
                    span,
                    condition,
                    yes,
                    no,
                }) => {
                    let taken = self
                        .lookup_meta_if(*span)
                        .or_else(|| {
                            self.global.typed.static_condition(
                                condition.span,
                                &self.statics,
                                &self.types,
                            )
                        })
                        .ok_or_else(|| self.unsupported(*span, "unresolved meta if in match"))?;
                    let branch = if taken { yes } else { no };
                    self.lower_match_arms(
                        branch,
                        value,
                        scrut_ty,
                        names,
                        scopes,
                        end,
                        active,
                        reaching_scopes,
                        tail,
                    )?;
                }
                TirMatchArm::Expansion(lang_syntax::syntax::TemplateExpansion::Each {
                    span,
                    items: inner,
                    ..
                }) => {
                    let items =
                        self.global
                            .typed
                            .eval_mapped_items(*span, &self.statics, &self.types)?;
                    for item in items {
                        let overlay = self.global.typed.specialize_match_recur_item(
                            *span,
                            &item,
                            &self.statics,
                            &self.types,
                        )?;
                        let old_statics = self.statics.clone();
                        self.statics.extend(overlay.bound_statics.clone());
                        self.overlays.push(overlay);
                        let res = self.lower_match_arms(
                            inner,
                            value,
                            scrut_ty,
                            names,
                            scopes,
                            end,
                            active,
                            reaching_scopes,
                            tail,
                        );
                        self.overlays.pop();
                        self.statics = old_statics;
                        res?;
                    }
                }
            }
        }
        Ok(())
    }

    pub(super) fn guard_match(
        &mut self,
        is_meta: bool,
        arms: &[TirGuardArm],
        span: Span,
        tail: bool,
    ) -> Result<Register> {
        let outer_keys: Vec<_> = self.locals.keys().copied().collect();
        if is_meta
            && let Some(&chosen) = self.global.typed.staging.meta_match_decisions.get(&span)
            && let Some(arm) = arms.get(chosen)
        {
            let result = match arm {
                TirGuardArm::Wildcard(body) => self.expr_at(*body, tail)?,
                TirGuardArm::Cond { cond, body, .. } => {
                    for item in cond {
                        if let TirCondItem::Let { pattern, value, .. } = item {
                            let val = self.expr(*value)?;
                            self.bind(*pattern, val)?;
                        }
                    }
                    self.expr_at(*body, tail)?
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
        let mut reaching_scopes = Vec::new();
        for arm in arms {
            match arm {
                TirGuardArm::Wildcard(body) => {
                    let result = self.expr_at(*body, tail)?;
                    active |= self.current.is_some();
                    if self.current.is_some() {
                        reaching_scopes.push(self.scopes.clone());
                        self.join_with(end, &names, result);
                    }
                    self.locals.clone_from(&saved);
                    self.scopes.clone_from(&scopes);
                    break;
                }
                TirGuardArm::Cond { cond, body, .. } => {
                    let success = self.block(0);
                    let failure = self.block(names.len());
                    self.lower_condition_chain(cond, &names, success, failure)?;
                    if self.current.is_some() {
                        let result = self.expr_at(*body, tail)?;
                        active |= self.current.is_some();
                        if self.current.is_some() {
                            reaching_scopes.push(self.scopes.clone());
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
            self.runtime(RuntimeOp::Panic, vec![message]);
            self.terminate(Terminator::Unreachable);
        }
        self.merge_branch_scopes(scopes, &reaching_scopes);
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

    pub(super) fn propagate(&mut self, value: Register) -> Result<Register> {
        let check_none = self.block(0);
        let fail = self.block(0);
        let continue_ = self.block(0);
        let is_err = self.is_tag(value, "Err", false);
        self.terminate(Terminator::Branch {
            condition: is_err,
            yes: fail,
            no: check_none,
        });
        self.current = Some(check_none);
        let is_none = self.is_tag(value, "None", true);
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
        Ok(self.runtime(RuntimeOp::Load, vec![value, key]))
    }

    pub(super) fn return_value(&mut self, value: Register) -> Result<()> {
        if let Some((target, base_scopes, names)) = self.inline_return.clone() {
            self.unwind_scopes_to(base_scopes);
            self.join_with(target, &names, value);
            return Ok(());
        }
        let value = if let Some(sret_param) = self.sret_param {
            self.runtime(RuntimeOp::SretCopy, vec![sret_param, value])
        } else {
            value
        };
        self.unwind_scopes_to(0);
        self.terminate(Terminator::Return(value));
        Ok(())
    }
}
