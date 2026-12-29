use super::*;

impl<'a> Builder<'_, 'a> {
    pub(super) fn eval_inline_whole_effect_record(
        &mut self,
        expr_id: TirExprId,
    ) -> Result<Option<BTreeMap<String, Register>>> {
        let peeled = self.peel_transparent(expr_id);
        let TirExpr::Record {
            defaults_def,
            fields,
            spread: None,
        } = &self.tir().expr(peeled).kind
        else {
            return Ok(None);
        };
        let defaults_def = *defaults_def;
        let fields = fields.clone();
        let mut provided = BTreeMap::new();
        for field in &fields {
            let value = self.expr(field.value)?;
            provided.insert(field.name.clone(), value);
        }
        for field in &fields {
            self.disarm_consumed_expr(field.value);
        }
        if let Some(def) = defaults_def {
            self.defaults(def, &mut provided)?;
        }
        Ok(Some(provided))
    }

    pub(super) fn append_whole_effect_entries(
        &mut self,
        handler: &TirHandler,
        entries: Register,
        tag_is_bool: bool,
    ) -> Result<bool> {
        let Some(ops) = self
            .global
            .typed
            .whole_effect_evidence(handler.op_span, &self.types)
        else {
            return Ok(false);
        };
        if let Some(mut provided) = self.eval_inline_whole_effect_record(handler.value)? {
            for (op_name, op_label) in ops {
                let op_id = self.global.effect_op_id(&op_label);
                let op_key = self.integer(&op_id.to_string());
                let tag = if tag_is_bool {
                    self.boolean(false)
                } else {
                    self.integer("0")
                };
                let field_val = provided.remove(&op_name).unwrap_or_else(|| self.unit());
                self.runtime(RuntimeOp::Append, vec![entries, op_key]);
                self.runtime(RuntimeOp::Append, vec![entries, tag]);
                self.runtime(RuntimeOp::Append, vec![entries, field_val]);
            }
            return Ok(true);
        }
        let rec_ty = self
            .tir()
            .expr(handler.value)
            .ty
            .as_ref()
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
            self.runtime(RuntimeOp::Append, vec![entries, op_key]);
            self.runtime(RuntimeOp::Append, vec![entries, tag]);
            self.runtime(RuntimeOp::Append, vec![entries, field_val]);
        }
        Ok(true)
    }

    pub(super) fn encode_fn_frame(
        &mut self,
        handlers: &[TirHandler],
        span: Span,
    ) -> Result<Option<Register>> {
        let mut entries: Option<Register> = None;
        for handler in handlers {
            if let Some(ops) = self
                .global
                .typed
                .whole_effect_evidence(handler.op_span, &self.types)
            {
                if ops.is_empty() {
                    let _ = self.expr(handler.value)?;
                    continue;
                }
                let arr =
                    *entries.get_or_insert_with(|| self.runtime(RuntimeOp::ArrayNew, Vec::new()));
                self.append_whole_effect_entries(handler, arr, false)?;
                continue;
            }
            let arr = *entries.get_or_insert_with(|| self.runtime(RuntimeOp::ArrayNew, Vec::new()));
            let operation = handler
                .op_def
                .ok_or_else(|| self.unsupported(span, "unresolved handler"))?;
            let label = self
                .global
                .typed
                .operation_evidence(operation, handler.op_span, &self.types)
                .ok_or_else(|| self.unsupported(span, "invalid handler operation"))?;
            let op_id = self.global.effect_op_id(&label);
            let op_key = self.integer(&op_id.to_string());
            let (kind_tag, stored) = if handler.is_ctl {
                let op_arity = self
                    .global
                    .declaration(operation)
                    .map_or(0, |decl| decl.params.iter().filter(|p| !p.is_meta).count());
                let tail_k = self
                    .is_tail_resumptive_ctl_arm(handler.value)
                    .ok_or_else(|| {
                        self.unsupported(span, "non-tail-resumptive ctl arm in fn handler frame")
                    })?;
                let value = self.lift_with_tail_resume(handler.value, None, Some(tail_k))?;
                if op_arity <= 2 {
                    let direct_tag = match op_arity {
                        0 => "4",
                        1 => "5",
                        _ => "6",
                    };
                    (self.integer(direct_tag), value)
                } else {
                    let env = self.build_tuple(vec![value]);
                    let adapter_fn = self.global.queue(Work::CtlArmAdapter {
                        op_arity,
                        abort_k_first: false,
                        omit_k: false,
                    });
                    (self.integer("2"), self.box_closure(adapter_fn, 2, env))
                }
            } else {
                let value = self.expr(handler.value)?;
                (self.integer("0"), value)
            };
            self.runtime(RuntimeOp::Append, vec![arr, op_key]);
            self.runtime(RuntimeOp::Append, vec![arr, kind_tag]);
            self.runtime(RuntimeOp::Append, vec![arr, stored]);
        }
        Ok(entries)
    }

    pub(super) fn is_tail_resumptive_ctl_arm(&self, expr_id: TirExprId) -> Option<DefinitionId> {
        let tir = self.tir();
        let TirExpr::Closure { params, body } = &tir.expr(expr_id).kind else {
            return None;
        };
        let last_param = params.last()?;
        let k_id = if let Some(pat) = last_param.pattern {
            match &tir.pat(pat).kind {
                TirPat::Binding { def, name } if name != "_" => (*def)?,
                _ => return None,
            }
        } else if last_param.name.as_deref().is_some_and(|n| n != "_") {
            last_param.def?
        } else {
            return None;
        };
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
        expr_id: TirExprId,
        k_id: DefinitionId,
    ) -> bool {
        let tir = self.tir();
        let node = tir.expr(expr_id);
        match &node.kind {
            TirExpr::Transparent(inner) => self.expr_is_strictly_tail_resumptive(*inner, k_id),
            TirExpr::Call { callee, args } => {
                if let TirExpr::Path { def: Some(def), .. } = &tir.expr(*callee).kind
                    && self.global.typed.hir.intrinsic(*def) == Some(lang_hir::Intrinsic::ResumeCtl)
                    && let Some(first_arg) = args.first()
                    && let TirExpr::Path {
                        def: Some(arg_def), ..
                    } = &tir.expr(first_arg.value).kind
                    && *arg_def == k_id
                {
                    return args
                        .iter()
                        .skip(1)
                        .all(|a| self.span_free_of(tir.expr(a.value).span, k_id));
                }
                false
            }
            TirExpr::Block {
                stmts,
                helper_spans,
            } => {
                if helper_spans.iter().any(|&s| !self.span_free_of(s, k_id)) {
                    return false;
                }
                let Some((&last, init)) = stmts.split_last() else {
                    return false;
                };
                for &stmt_id in init {
                    let stmt = tir.stmt(stmt_id);
                    if matches!(
                        &stmt.kind,
                        TirStmt::Defer { .. } | TirStmt::With(_) | TirStmt::WithCall { .. }
                    ) || matches!(
                        &stmt.kind,
                        TirStmt::Binding {
                            fallback: Some(_),
                            ..
                        }
                    ) {
                        return false;
                    }
                    if !self.span_free_of(stmt.span, k_id) {
                        return false;
                    }
                }
                let TirStmt::Expr(tail) = tir.stmt(last).kind else {
                    return false;
                };
                self.expr_is_strictly_tail_resumptive(tail, k_id)
            }
            TirExpr::If {
                cond_span,
                yes,
                no: Some(no),
                ..
            } => {
                self.span_free_of(*cond_span, k_id)
                    && self.expr_is_strictly_tail_resumptive(*yes, k_id)
                    && self.expr_is_strictly_tail_resumptive(*no, k_id)
            }
            TirExpr::Match { value, arms, .. } => {
                if !self.span_free_of(tir.expr(*value).span, k_id) || arms.is_empty() {
                    return false;
                }
                self.match_arms_strictly_tail_resumptive(arms, k_id)
            }
            TirExpr::GuardMatch { arms, .. } => {
                if arms.is_empty() {
                    return false;
                }
                arms.iter().all(|arm| match arm {
                    TirGuardArm::Wildcard(body) => {
                        self.expr_is_strictly_tail_resumptive(*body, k_id)
                    }
                    TirGuardArm::Cond {
                        cond_span, body, ..
                    } => {
                        self.span_free_of(*cond_span, k_id)
                            && self.expr_is_strictly_tail_resumptive(*body, k_id)
                    }
                })
            }
            _ => false,
        }
    }

    fn match_arms_strictly_tail_resumptive(
        &self,
        arms: &[TirMatchArm],
        k_id: DefinitionId,
    ) -> bool {
        !arms.is_empty()
            && arms.iter().all(|arm| match arm {
                TirMatchArm::Case {
                    guard_span, body, ..
                } => {
                    guard_span.is_none_or(|s| self.span_free_of(s, k_id))
                        && self.expr_is_strictly_tail_resumptive(*body, k_id)
                }
                TirMatchArm::MetaRecur { arms, .. } => {
                    self.match_arms_strictly_tail_resumptive(arms, k_id)
                }
                TirMatchArm::MetaIf {
                    cond_span, yes, no, ..
                } => {
                    self.span_free_of(*cond_span, k_id)
                        && (yes.is_empty() || self.match_arms_strictly_tail_resumptive(yes, k_id))
                        && (no.is_empty() || self.match_arms_strictly_tail_resumptive(no, k_id))
                }
            })
    }

    pub(super) fn lower_with_ctl(
        &mut self,
        handlers: &[TirHandler],
        statements: &[TirStmtId],
        span: Span,
    ) -> Result<Register> {
        let entries = self.runtime(RuntimeOp::ArrayNew, Vec::new());
        let mut needs_coro_stack = false;
        for handler in handlers {
            if !handler.is_ctl && self.append_whole_effect_entries(handler, entries, false)? {
                continue;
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
            let op_key = self.integer(&op_id.to_string());
            let (arm_kind_tag, stored) = if handler.is_ctl {
                let op_arity = self
                    .global
                    .declaration(operation)
                    .map_or(0, |decl| decl.params.iter().filter(|p| !p.is_meta).count());
                let omit_k = self.global.typed.hir.is_abort_only_ctl_operation(operation);
                let abort_k_first = omit_k
                    || matches!(
                        &self.tir().expr(handler.value).kind,
                        TirExpr::Closure { params, .. }
                            if params.last().is_some_and(|p| {
                                p.name.as_deref() == Some("_")
                                    || p.pattern.is_some_and(|pat| {
                                        matches!(self.tir().pat(pat).kind, TirPat::Wildcard)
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
                    let env = self.build_tuple(vec![value]);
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
            self.runtime(RuntimeOp::Append, vec![entries, op_key]);
            self.runtime(RuntimeOp::Append, vec![entries, arm_kind_tag]);
            self.runtime(RuntimeOp::Append, vec![entries, stored]);
        }
        let body_spans: Vec<Span> = statements
            .iter()
            .map(|&stmt| self.tir().stmt(stmt).span)
            .collect();
        let captures = self.collect_captures_in_spans(body_spans);
        let body_env = self.environment(&captures);
        let body_fn = self.global.queue_inherited(
            Work::StmtThunk {
                statements: statements.to_vec(),
                span,
                captures,
                types: self.types.clone(),
                statics: self.statics.clone(),
                alloc_mode: self.alloc_mode,
            },
            &self.mono_chain,
        );
        let body_thunk = self.box_closure(body_fn, 0, body_env);
        let runtime_fn = if needs_coro_stack {
            RuntimeOp::WithCtl
        } else {
            RuntimeOp::WithCtlFast
        };
        Ok(self.runtime(runtime_fn, vec![entries, body_thunk]))
    }
}
