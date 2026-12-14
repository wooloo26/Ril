use super::*;

impl<'a> Builder<'_, 'a> {
    pub(super) fn append_whole_effect_entries(
        &mut self,
        handler: &Handler,
        entries: Register,
        tag_is_bool: bool,
    ) -> Result<bool> {
        let Some(ops) = self
            .global
            .typed
            .whole_effect_evidence(handler.operation.span, &self.types)
        else {
            return Ok(false);
        };
        let rec_span = self.ast().expr(handler.value).span;
        let rec_ty = self
            .global
            .typed
            .types
            .get(&rec_span)
            .map(|ty| self.concrete(ty));
        let rec_val = self.expr(handler.value)?;
        for (op_name, op_label) in ops {
            let op_id = self.global.effect_op_id(&op_label);
            let op_key = self.integer(&op_id.to_string());
            let tag = if tag_is_bool {
                self.boolean(false)
            } else {
                self.integer("0")
            };
            let field_val = self.read_record_field(rec_val, rec_ty.as_ref(), &op_name);
            self.runtime("lrt_append", vec![entries, op_key]);
            self.runtime("lrt_append", vec![entries, tag]);
            self.runtime("lrt_append", vec![entries, field_val]);
        }
        Ok(true)
    }

    pub(super) fn encode_fn_frame(&mut self, handlers: &[Handler], span: Span) -> Result<Register> {
        let entries = self.runtime("lrt_array", Vec::new());
        for handler in handlers {
            if self.append_whole_effect_entries(handler, entries, true)? {
                continue;
            }
            let operation = self
                .global
                .resolve(handler.operation.span)
                .ok_or_else(|| self.unsupported(span, "unresolved handler"))?;
            let label = self
                .global
                .typed
                .operation_evidence(operation, handler.operation.span, &self.types)
                .ok_or_else(|| self.unsupported(span, "invalid handler operation"))?;
            let op_id = self.global.effect_op_id(&label);
            let op_key = self.integer(&op_id.to_string());
            let is_ctl = self.boolean(false);
            let value = self.expr(handler.value)?;
            self.runtime("lrt_append", vec![entries, op_key]);
            self.runtime("lrt_append", vec![entries, is_ctl]);
            self.runtime("lrt_append", vec![entries, value]);
        }
        Ok(entries)
    }

    pub(super) fn is_tail_resumptive_ctl_arm(&self, expr_id: ExprId) -> Option<DefinitionId> {
        let ast = self.ast();
        let Expr::Closure { params, body, .. } = &ast.expr(expr_id).value else {
            return None;
        };
        let last_param = params.last()?;
        let k_span = if let Some(pat) = last_param.pattern {
            match &ast.pattern(pat).value {
                Pattern::Binding(_, name) if name.value != "_" => name.span,
                _ => return None,
            }
        } else if let Some(name) = &last_param.name
            && name.value != "_"
        {
            name.span
        } else {
            return None;
        };
        let k_id = self.global.resolve(k_span)?;
        self.expr_is_strictly_tail_resumptive(*body, k_id)
            .then_some(k_id)
    }

    pub(super) fn span_free_of(&self, span: Span, target: DefinitionId) -> bool {
        self.global
            .typed
            .hir
            .references_within(span)
            .all(|(_, def)| def != target)
    }

    pub(super) fn expr_is_strictly_tail_resumptive(
        &self,
        expr_id: ExprId,
        k_id: DefinitionId,
    ) -> bool {
        let ast = self.ast();
        let node = ast.expr(expr_id);
        match &node.value {
            Expr::Call { callee, args } => {
                if let Expr::Path(path) = &ast.expr(*callee).value
                    && self.global.resolve(path.span) == Some(k_id)
                {
                    return args
                        .iter()
                        .all(|a| self.span_free_of(ast.expr(a.value).span, k_id));
                }
                false
            }
            Expr::Pipeline {
                value,
                target,
                propagate: false,
                ..
            } => {
                if let Expr::Path(path) = &ast.expr(*target).value
                    && self.global.resolve(path.span) == Some(k_id)
                {
                    return self.span_free_of(ast.expr(*value).span, k_id);
                }
                false
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                if !helpers.is_empty() {
                    return false;
                }
                let Some((&last, init)) = statements.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = ast.stmt(stmt_id);
                    if matches!(
                        &stmt.value.kind,
                        StmtKind::Defer(_) | StmtKind::With(_) | StmtKind::WithExpr { .. }
                    ) || matches!(
                        &stmt.value.kind,
                        StmtKind::Binding(b) if b.fallback.is_some()
                    ) {
                        return false;
                    }
                    if !self.span_free_of(stmt.span, k_id) {
                        return false;
                    }
                }
                let StmtKind::Expr(tail) = ast.stmt(last).value.kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive(tail, k_id)
            }
            Expr::If {
                condition,
                yes,
                no: Some(no),
                ..
            } => {
                self.span_free_of(condition.span, k_id)
                    && self.expr_is_strictly_tail_resumptive(*yes, k_id)
                    && self.expr_is_strictly_tail_resumptive(*no, k_id)
            }
            Expr::Match { value, arms, .. } => {
                if !self.span_free_of(ast.expr(*value).span, k_id) || arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| {
                    arm.guard
                        .as_ref()
                        .is_none_or(|g| self.span_free_of(g.span, k_id))
                        && self.expr_is_strictly_tail_resumptive(arm.body, k_id)
                })
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                if !helpers.is_empty() || arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| match arm {
                    lang_syntax::syntax::GuardArm::Wildcard(body) => {
                        self.expr_is_strictly_tail_resumptive(*body, k_id)
                    }
                    lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                        self.span_free_of(condition.span, k_id)
                            && self.expr_is_strictly_tail_resumptive(*body, k_id)
                    }
                })
            }
            _ => false,
        }
    }

    pub(super) fn lower_with_ctl(
        &mut self,
        handlers: &[Handler],
        statements: &[StmtId],
        span: Span,
    ) -> Result<Register> {
        let entries = self.runtime("lrt_array", Vec::new());
        let mut needs_coro_stack = false;
        for handler in handlers {
            if !handler.is_ctl && self.append_whole_effect_entries(handler, entries, false)? {
                continue;
            }
            let operation = self
                .global
                .resolve(handler.operation.span)
                .ok_or_else(|| self.unsupported(span, "unresolved handler"))?;
            let label = self
                .global
                .typed
                .operation_evidence(operation, handler.operation.span, &self.types)
                .ok_or_else(|| self.unsupported(span, "invalid handler operation"))?;
            let op_id = self.global.effect_op_id(&label);
            let op_key = self.integer(&op_id.to_string());
            let (arm_kind_tag, stored) = if handler.is_ctl {
                let op_arity = self.global.declaration(operation).map_or(0, |decl| {
                    decl.signature.params.iter().filter(|p| !p.is_meta).count()
                });
                let omit_k = self.global.typed.hir.is_abort_only_ctl_operation(operation);
                let abort_k_first = omit_k
                    || matches!(
                        &self.ast().expr(handler.value).value,
                        Expr::Closure { params, .. }
                            if params.last().is_some_and(|p| {
                                p.name.as_ref().is_some_and(|n| n.value == "_")
                                    || p.pattern.is_some_and(|pat| {
                                        matches!(self.ast().pattern(pat).value, Pattern::Wildcard)
                                    })
                            })
                    );
                let tail_k = if !abort_k_first {
                    self.is_tail_resumptive_ctl_arm(handler.value)
                } else {
                    None
                };
                let value = if let Some(k_id) = tail_k {
                    self.lift_with_tail_resume(handler.value, None, Some(k_id))?
                } else {
                    self.expr(handler.value)?
                };
                if tail_k.is_some() && op_arity <= 2 {
                    let direct_tag = match op_arity {
                        0 => "4",
                        1 => "5",
                        _ => "6",
                    };
                    (self.integer(direct_tag), value)
                } else {
                    let kind_tag = if tail_k.is_some() {
                        self.integer("2")
                    } else if abort_k_first {
                        self.integer("3")
                    } else {
                        needs_coro_stack = true;
                        self.integer("1")
                    };
                    let env = self.runtime("lrt_tuple", Vec::new());
                    self.runtime("lrt_append", vec![env, value]);
                    let adapter_fn = self.global.queue(Work::CtlArmAdapter {
                        op_arity,
                        abort_k_first,
                        omit_k,
                    });
                    (kind_tag, self.box_closure(adapter_fn, 2, env))
                }
            } else {
                let value = self.expr(handler.value)?;
                (self.integer("0"), value)
            };
            self.runtime("lrt_append", vec![entries, op_key]);
            self.runtime("lrt_append", vec![entries, arm_kind_tag]);
            self.runtime("lrt_append", vec![entries, stored]);
        }
        let body_spans: Vec<Span> = statements
            .iter()
            .map(|&stmt| self.ast().stmt(stmt).span)
            .collect();
        let captures = self.collect_captures_in_spans(body_spans);
        let body_env = self.environment(&captures);
        let body_fn = self.global.queue(Work::StmtThunk {
            file: self.file,
            statements: statements.to_vec(),
            span,
            captures,
            types: self.types.clone(),
            statics: self.statics.clone(),
        });
        let body_thunk = self.box_closure(body_fn, 0, body_env);
        let runtime_fn = if needs_coro_stack {
            "lrt_with_ctl"
        } else {
            "lrt_with_ctl_fast"
        };
        Ok(self.runtime(runtime_fn, vec![entries, body_thunk]))
    }
}
