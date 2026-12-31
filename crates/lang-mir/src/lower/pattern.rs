use super::*;

impl Builder<'_, '_> {
    /// Returns `false` when `pat_id` matches a GADT sum variant that is statically unreachable
    /// for the monomorphized concrete scrutinee type `scrut_ty`.
    pub(super) fn pat_is_gadt_reachable(&self, pat_id: TirPatId, scrut_ty: &Ty) -> bool {
        let concrete = self.concrete(scrut_ty);
        let base = concrete.base_ty();
        let node = self.tir().pat(pat_id);
        match &node.kind {
            TirPat::Constructor {
                tag,
                is_unit_ctor: false,
                is_subset: false,
                packed_tuple,
                payload,
                ..
            } => {
                if let Ty::Adt(adt) = base
                    && adt.kind == lang_ty::AdtKind::Sum
                    && self.global.typed.adts.gadt_sums.contains(&adt.definition)
                {
                    let Some(variants) = self.global.typed.sum_variants_ref(adt) else {
                        return true;
                    };
                    let Some(payload_tys) = variants.get(tag) else {
                        return false;
                    };
                    if *packed_tuple || self.lookup_packed_tuple_pattern(node.span) {
                        if let Some(first_ty) = payload_tys.first()
                            && let Ty::Tuple(elems) = self.concrete(first_ty).base_ty()
                        {
                            return payload
                                .iter()
                                .zip(elems)
                                .all(|(&p, m)| self.pat_is_gadt_reachable(p, &m.ty));
                        }
                        return true;
                    }
                    return payload
                        .iter()
                        .zip(payload_tys)
                        .all(|(&p, pty)| self.pat_is_gadt_reachable(p, pty));
                }
                true
            }
            TirPat::DynamicConstructor { payload } => {
                if let Ty::Adt(adt) = base
                    && adt.kind == lang_ty::AdtKind::Sum
                    && self.global.typed.adts.gadt_sums.contains(&adt.definition)
                    && let Ok((tag, _)) = self.global.typed.eval_dynamic_variant_info(
                        node.span,
                        &self.statics,
                        &self.types,
                    )
                {
                    let Some(variants) = self.global.typed.sum_variants_ref(adt) else {
                        return true;
                    };
                    let Some(payload_tys) = variants.get(&tag) else {
                        return false;
                    };
                    if let Some(pat) = *payload {
                        return match payload_tys.as_slice() {
                            [] => true,
                            [one] => self.pat_is_gadt_reachable(pat, one),
                            many => {
                                let tup = Ty::Tuple(
                                    many.iter().cloned().map(lang_ty::Member::plain).collect(),
                                );
                                self.pat_is_gadt_reachable(pat, &tup)
                            }
                        };
                    }
                }
                true
            }
            TirPat::Tuple(items) => {
                if let Ty::Tuple(elems) = base {
                    return items
                        .iter()
                        .zip(elems)
                        .all(|(&p, m)| self.pat_is_gadt_reachable(p, &m.ty));
                }
                true
            }
            TirPat::Record { fields, .. } => {
                if let Ty::Record(rec_fields, _) = base {
                    for (name, _, sub) in fields {
                        if let Some(p) = *sub
                            && let Some(m) = rec_fields.get(name)
                            && !self.pat_is_gadt_reachable(p, &m.ty)
                        {
                            return false;
                        }
                    }
                }
                true
            }
            TirPat::Wrap { before, after, .. } => {
                if let Ty::Adt(adt) = base
                    && adt.kind == lang_ty::AdtKind::Nominal
                    && let Some(rep) = self.global.typed.nominal_layout_ref(adt)
                {
                    let slots: Vec<Ty> = match self.concrete(&rep).erased_base() {
                        Ty::Tuple(elems) => elems.into_iter().map(|m| m.ty).collect(),
                        inner => vec![inner],
                    };
                    for (&p, slot_ty) in before.iter().zip(slots.iter()) {
                        if !self.pat_is_gadt_reachable(p, slot_ty) {
                            return false;
                        }
                    }
                    let tail_start = slots.len().saturating_sub(after.len());
                    for (&p, slot_ty) in after.iter().zip(slots.get(tail_start..).unwrap_or(&[])) {
                        if !self.pat_is_gadt_reachable(p, slot_ty) {
                            return false;
                        }
                    }
                }
                true
            }
            TirPat::Or(items) => items
                .iter()
                .any(|&item| self.pat_is_gadt_reachable(item, &concrete)),
            _ => true,
        }
    }

    pub(super) fn test_subset_tags(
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
            let condition = self.is_tag(value, tag, false);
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
        id: TirPatId,
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let node = self.tir().pat(id);
        match &node.kind {
            TirPat::Binding { .. } | TirPat::Wildcard | TirPat::Unit | TirPat::Rest(None) => {
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            TirPat::Lit(lit) => {
                let equal = match lit {
                    Value::Unit => self.instruction(Instruction::EqConst { value, constant: 0 }),
                    Value::Bool(b) => self.instruction(Instruction::EqConst {
                        value,
                        constant: if *b { 6 } else { 2 },
                    }),
                    Value::Int(big) => {
                        if let Some(n) = num_traits::ToPrimitive::to_i128(big)
                            && (-(1i128 << 62)..(1i128 << 62)).contains(&n)
                        {
                            let tagged = (((n as i64) as u64) << 1) | 1;
                            self.instruction(Instruction::EqConst {
                                value,
                                constant: tagged,
                            })
                        } else {
                            let expected = self.constant(lit, node.span)?;
                            self.runtime(RuntimeOp::Equal, vec![value, expected])
                        }
                    }
                    Value::Str(_) | Value::Bytes(_) => {
                        let expected = self.constant(lit, node.span)?;
                        self.runtime(RuntimeOp::BytesEq, vec![value, expected])
                    }
                    _ => {
                        let expected = self.constant(lit, node.span)?;
                        self.runtime(RuntimeOp::Equal, vec![value, expected])
                    }
                };
                self.terminate(Terminator::Branch {
                    condition: equal,
                    yes,
                    no,
                });
            }
            TirPat::Wrap {
                before,
                rest,
                after,
            } => {
                let skipped = rest
                    .and_then(|r| self.lookup_rest_pattern_skipped_len(self.tir().pat(r).span))
                    .unwrap_or(0);
                let total_arity = before.len() + skipped + after.len();
                match total_arity {
                    0 => self.terminate(Terminator::Jump(yes, Vec::new())),
                    1 => {
                        if let Some(&inner) = before.first().or_else(|| after.first()) {
                            self.test_pattern(inner, value, yes, no)?;
                        } else {
                            self.terminate(Terminator::Jump(yes, Vec::new()));
                        }
                    }
                    _ => self.test_parts_split(before, *rest, after, value, yes, no)?,
                }
            }
            TirPat::DynamicConstructor { payload } => {
                let (tag, arity) = self.global.typed.eval_dynamic_variant_info(
                    node.span,
                    &self.statics,
                    &self.types,
                )?;
                let test = self.is_tag(value, &tag, arity == 0);
                let Some(pat) = *payload else {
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
                let payload_reg = self.load_canonical_sum_payload(value, arity);
                self.test_pattern(pat, payload_reg, yes, no)?;
            }
            TirPat::Constructor {
                tag,
                is_unit_ctor,
                is_unit_variant,
                is_subset,
                packed_tuple,
                payload,
            } => {
                if *is_subset {
                    return self.test_subset_tags(node.span, value, yes, no);
                }
                if *is_unit_ctor {
                    self.terminate(Terminator::Jump(yes, Vec::new()));
                    return Ok(());
                }
                let test = self.is_tag(value, tag, *is_unit_variant);
                if payload.is_empty() {
                    self.terminate(Terminator::Branch {
                        condition: test,
                        yes,
                        no,
                    });
                    return Ok(());
                }
                let entry = self.block(0);
                self.terminate(Terminator::Branch {
                    condition: test,
                    yes: entry,
                    no,
                });
                self.current = Some(entry);
                let target = if *packed_tuple || self.lookup_packed_tuple_pattern(node.span) {
                    let key = self.integer("0");
                    self.runtime(RuntimeOp::Load, vec![value, key])
                } else {
                    value
                };
                self.test_parts(payload, target, yes, no)?;
            }
            TirPat::Tuple(items) => self.test_parts(items, value, yes, no)?,
            TirPat::Slice {
                text,
                before,
                rest,
                after,
                text_before,
                text_after,
            } => {
                self.test_slice(
                    *text,
                    before,
                    *rest,
                    after,
                    text_before.as_deref(),
                    text_after.as_deref(),
                    node.span,
                    value,
                    yes,
                    no,
                )?;
            }
            TirPat::Record { fields, .. } => {
                let pat_ty = node.ty.as_ref();
                for (name, _, pattern) in fields {
                    if let Some(pattern) = *pattern {
                        let field = if let Some((slot, is_f64)) =
                            self.record_field_info(pat_ty, name)
                        {
                            let idx = self.instruction(Instruction::RawU64(slot as u64));
                            if is_f64 {
                                let raw = self.runtime(RuntimeOp::RecordGetF64, vec![value, idx]);
                                self.instruction(Instruction::BoxF64(raw))
                            } else {
                                self.runtime(RuntimeOp::RecordGet, vec![value, idx])
                            }
                        } else {
                            let key = self.string(name);
                            self.runtime(RuntimeOp::Load, vec![value, key])
                        };
                        let next = self.block(0);
                        self.test_pattern(pattern, field, next, no)?;
                        self.current = Some(next);
                    }
                }
                self.terminate(Terminator::Jump(yes, Vec::new()));
            }
            TirPat::Or(items) => {
                for (index, &item) in items.iter().enumerate() {
                    let last = index + 1 == items.len();
                    let next = if last { no } else { self.block(0) };
                    self.test_pattern(item, value, yes, next)?;
                    if !last {
                        self.current = Some(next);
                    }
                }
            }
            TirPat::Subset { .. } => self.test_subset_tags(node.span, value, yes, no)?,
            TirPat::Range {
                start,
                end,
                inclusive,
            } => match (*start, *end) {
                (Some(lo), Some(hi)) => {
                    let lower = self.expr(lo)?;
                    let low = self.range_cmp(lo, value, lower, IntBinOp::Ge);
                    let next = self.block(0);
                    self.terminate(Terminator::Branch {
                        condition: low,
                        yes: next,
                        no,
                    });
                    self.current = Some(next);
                    let upper = self.expr(hi)?;
                    let high = self.range_cmp(
                        hi,
                        value,
                        upper,
                        if *inclusive {
                            IntBinOp::Le
                        } else {
                            IntBinOp::Lt
                        },
                    );
                    self.terminate(Terminator::Branch {
                        condition: high,
                        yes,
                        no,
                    });
                }
                (Some(lo), None) => {
                    let lower = self.expr(lo)?;
                    let low = self.range_cmp(lo, value, lower, IntBinOp::Ge);
                    self.terminate(Terminator::Branch {
                        condition: low,
                        yes,
                        no,
                    });
                }
                (None, Some(hi)) => {
                    let upper = self.expr(hi)?;
                    let high = self.range_cmp(
                        hi,
                        value,
                        upper,
                        if *inclusive {
                            IntBinOp::Le
                        } else {
                            IntBinOp::Lt
                        },
                    );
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

    pub(super) fn load_canonical_sum_payload(&mut self, value: Register, arity: usize) -> Register {
        if arity == 0 {
            self.unit()
        } else if arity == 1 {
            let key = self.integer("0");
            self.runtime(RuntimeOp::Load, vec![value, key])
        } else {
            let mut elems = Vec::with_capacity(arity);
            for index in 0..arity {
                let key = self.integer(&index.to_string());
                elems.push(self.runtime(RuntimeOp::Load, vec![value, key]));
            }
            self.build_tuple(elems)
        }
    }

    pub(super) fn test_parts(
        &mut self,
        items: &[TirPatId],
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let (before, rest, after) = self.tir().slice_parts(items);
        self.test_parts_split(before, rest, after, value, yes, no)
    }

    fn test_parts_split(
        &mut self,
        before: &[TirPatId],
        rest: Option<TirPatId>,
        after: &[TirPatId],
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let skipped = rest
            .and_then(|r| self.lookup_rest_pattern_skipped_len(self.tir().pat(r).span))
            .unwrap_or(0);
        for (index, &item) in before.iter().enumerate() {
            let key = self.integer(&index.to_string());
            let slot = self.runtime(RuntimeOp::Load, vec![value, key]);
            let next = self.block(0);
            self.test_pattern(item, slot, next, no)?;
            self.current = Some(next);
        }
        let tail_start = before.len() + skipped;
        for (j, &item) in after.iter().enumerate() {
            let key = self.integer(&(tail_start + j).to_string());
            let slot = self.runtime(RuntimeOp::Load, vec![value, key]);
            let next = self.block(0);
            self.test_pattern(item, slot, next, no)?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Jump(yes, Vec::new()));
        Ok(())
    }

    pub(super) fn bind_parts(&mut self, items: &[TirPatId], value: Register) -> Result<()> {
        let (before, rest, after) = self.tir().slice_parts(items);
        self.bind_parts_split(before, rest, after, value)
    }

    fn bind_parts_split(
        &mut self,
        before: &[TirPatId],
        rest: Option<TirPatId>,
        after: &[TirPatId],
        value: Register,
    ) -> Result<()> {
        let skipped = rest
            .and_then(|r| self.lookup_rest_pattern_skipped_len(self.tir().pat(r).span))
            .unwrap_or(0);
        for (index, &item) in before.iter().enumerate() {
            let key = self.integer(&index.to_string());
            let next = self.runtime(RuntimeOp::Load, vec![value, key]);
            self.bind(item, next)?;
        }
        let tail_start = before.len() + skipped;
        for (j, &item) in after.iter().enumerate() {
            let key = self.integer(&(tail_start + j).to_string());
            let next = self.runtime(RuntimeOp::Load, vec![value, key]);
            self.bind(item, next)?;
        }
        Ok(())
    }

    pub(super) fn bind_alternatives(
        &mut self,
        span: Span,
        items: &[TirPatId],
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

    pub(super) fn flat_def_sret_bytes(&self, id: DefinitionId) -> Option<u32> {
        let ty = self.global.typed.bindings.get(&id)?;
        let concrete = self.concrete(ty);
        self.global
            .typed
            .flat_sret_bytes(&concrete)
            .filter(|&b| b > 0)
            .map(|b| b as u32)
    }

    pub(super) fn is_fresh_stack_composite(&self, reg: Register) -> bool {
        let Some(cur) = self.current else {
            return false;
        };
        self.function.blocks.get(cur.0).is_some_and(|block| {
            block.instructions.iter().any(|(r, inst)| {
                *r == reg && matches!(inst, Instruction::StackCompositeInit { .. })
            })
        })
    }

    pub(super) fn is_aliasing_local_def(&self, id: DefinitionId) -> bool {
        let def = self.global.typed.hir.definition(id);
        let Some(stmt_id) = def.stmt else {
            return false;
        };
        let ast = &self.global.typed.hir.file(def.name.span.file).ast;
        match &ast.stmt(stmt_id).value.kind {
            lang_syntax::syntax::StmtKind::Binding(b) => {
                b.storage.mode != lang_syntax::syntax::Mode::Plain
            }
            _ => false,
        }
    }

    fn binding_value(&mut self, id: DefinitionId, value: Register) -> Register {
        if matches!(
            self.function.reg_types.get(value.0),
            Some(MirTy::Any | MirTy::Int)
        ) && self.def_is_small_int(id)
        {
            return self.instruction(Instruction::RefineSmallInt(value));
        }
        value
    }

    pub(super) fn bind_def(&mut self, id: DefinitionId, value: Register) {
        let value = self.binding_value(id, value);
        let value = if self.global.is_boxed(id) {
            self.build_tuple(vec![value])
        } else if self.use_stack_flat()
            && !self.is_aliasing_local_def(id)
            && !self.is_fresh_stack_composite(value)
            && let Some(bytes) = self.flat_def_sret_bytes(id)
        {
            let buf = self.instruction_at(BlockId(0), Instruction::StackSretBuf(bytes));
            self.flat_var_bufs.insert(id, (buf, bytes));
            self.runtime(RuntimeOp::SretCopy, vec![buf, value])
        } else {
            value
        };
        self.locals.insert(id, value);
    }

    pub(super) fn bind_param_def(&mut self, id: DefinitionId, value: Register) {
        let value = self.binding_value(id, value);
        let value = if self.global.is_boxed(id) {
            self.build_tuple(vec![value])
        } else {
            value
        };
        self.locals.insert(id, value);
    }

    pub(super) fn bind(&mut self, id: TirPatId, value: Register) -> Result<()> {
        let node = self.tir().pat(id);
        match &node.kind {
            TirPat::Binding { def, .. } => {
                if let Some(def) = *def {
                    self.bind_def(def, value);
                }
            }
            TirPat::Rest(Some(def)) => self.bind_def(*def, value),
            TirPat::Slice {
                text,
                before,
                rest,
                after,
                text_before,
                text_after,
            } => self.bind_slice(
                *text,
                before,
                *rest,
                after,
                text_before.as_deref(),
                text_after.as_deref(),
                node.span,
                value,
            )?,
            TirPat::Or(items) => self.bind_alternatives(node.span, items, value)?,
            TirPat::Tuple(items) => self.bind_parts(items, value)?,
            TirPat::Wrap {
                before,
                rest,
                after,
            } => {
                let skipped = rest
                    .and_then(|r| self.lookup_rest_pattern_skipped_len(self.tir().pat(r).span))
                    .unwrap_or(0);
                let total_arity = before.len() + skipped + after.len();
                match total_arity {
                    0 => {}
                    1 => {
                        if let Some(&inner) = before.first().or_else(|| after.first()) {
                            self.bind(inner, value)?;
                        }
                    }
                    _ => self.bind_parts_split(before, *rest, after, value)?,
                }
            }
            TirPat::DynamicConstructor { payload: Some(pat) } => {
                let (_, arity) = self.global.typed.eval_dynamic_variant_info(
                    node.span,
                    &self.statics,
                    &self.types,
                )?;
                let payload_reg = self.load_canonical_sum_payload(value, arity);
                self.bind(*pat, payload_reg)?;
            }
            TirPat::DynamicConstructor { payload: None } => {}
            TirPat::Constructor {
                packed_tuple,
                payload,
                ..
            } if !payload.is_empty() => {
                let target = if *packed_tuple || self.lookup_packed_tuple_pattern(node.span) {
                    let key = self.integer("0");
                    self.runtime(RuntimeOp::Load, vec![value, key])
                } else {
                    value
                };
                self.bind_parts(payload, target)?;
            }
            TirPat::Record {
                fields,
                rest_binding,
            } => {
                let pat_ty = node.ty.clone();
                let mut matched = std::collections::HashSet::new();
                for (name, def, pattern) in fields {
                    matched.insert(name.as_str());
                    let next = self.read_record_field(value, pat_ty.as_ref(), name);
                    if let Some(item) = *pattern {
                        self.bind(item, next)?;
                    } else if let Some(def) = *def {
                        self.bind_def(def, next);
                    }
                }
                if let Some((rest_def, rest_span)) = *rest_binding {
                    let mut provided = std::collections::BTreeMap::new();
                    let peeled = pat_ty.as_ref().map(|t| self.concrete(t).erased_base());
                    if let Some(Ty::Record(all_fields, _)) = peeled {
                        for fname in all_fields.keys() {
                            if matched.contains(fname.as_str()) {
                                continue;
                            }
                            let next = self.read_record_field(value, pat_ty.as_ref(), fname);
                            provided.insert(fname.clone(), next);
                        }
                    }
                    let f64_fields =
                        self.record_f64_fields(self.global.typed.types.get(&rest_span));
                    let rest_reg = self.build_record(provided, &f64_fields);
                    if let Some(def) = rest_def {
                        self.bind_def(def, rest_reg);
                    }
                }
            }
            TirPat::Subset { binding } => {
                self.bind(*binding, value)?;
            }
            TirPat::Wildcard
            | TirPat::Rest(None)
            | TirPat::Unit
            | TirPat::Lit(_)
            | TirPat::Constructor { .. }
            | TirPat::Range { .. } => {}
            TirPat::RangeBind { .. } => {
                return Err(self.unsupported(node.span, "this binding pattern"));
            }
        }
        Ok(())
    }
}
