use super::*;

impl Builder<'_, '_> {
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
        id: PatternId,
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let node = self.ast().pattern(id);
        match &node.value {
            Pattern::Binding(..) | Pattern::Wildcard | Pattern::Unit | Pattern::Rest(None) => {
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
            Pattern::Wrap(_, items) => {
                let (before, rest, after) = self.ast().slice_parts(items);
                let skipped = rest
                    .and_then(|r| self.lookup_rest_pattern_skipped_len(self.ast().pattern(r).span))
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
                    _ => self.test_parts(items, value, yes, no)?,
                }
            }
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
                let is_unit_variant = payload.as_ref().is_none_or(Vec::is_empty)
                    && resolved.is_some_and(|id| self.global.typed.is_unit_variant(id));
                let test = self.is_tag(value, tag, is_unit_variant);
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
                let target = if self.lookup_packed_tuple_pattern(node.span) {
                    let key = self.integer("0");
                    self.runtime("lrt_load", vec![value, key])
                } else {
                    value
                };
                self.test_parts(items, target, yes, no)?;
            }
            Pattern::Tuple(items) => self.test_parts(items, value, yes, no)?,
            Pattern::Slice { text, elements } => {
                self.test_slice(*text, elements, value, yes, no)?;
            }
            Pattern::Record { fields, .. } => {
                let pat_ty = self.global.typed.types.get(&node.span);
                for item in fields.iter().filter(|item| item.pattern.is_some()) {
                    if let Some(pattern) = item.pattern {
                        let field = if let Some((slot, is_f64)) =
                            self.record_field_info(pat_ty, &item.name.value)
                        {
                            let idx = self.instruction(Instruction::RawU64(slot as u64));
                            if is_f64 {
                                let raw = self.runtime("lrt_record_get_f64", vec![value, idx]);
                                self.instruction(Instruction::BoxF64(raw))
                            } else {
                                self.runtime("lrt_record_get", vec![value, idx])
                            }
                        } else {
                            let key = self.string(&item.name.value);
                            self.runtime("lrt_load", vec![value, key])
                        };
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

    pub(super) fn test_parts(
        &mut self,
        items: &[PatternId],
        value: Register,
        yes: BlockId,
        no: BlockId,
    ) -> Result<()> {
        let (before, rest, after) = self.ast().slice_parts(items);
        let skipped = rest
            .and_then(|r| self.lookup_rest_pattern_skipped_len(self.ast().pattern(r).span))
            .unwrap_or(0);
        for (index, &item) in before.iter().enumerate() {
            let key = self.integer(&index.to_string());
            let slot = self.runtime("lrt_load", vec![value, key]);
            let next = self.block(0);
            self.test_pattern(item, slot, next, no)?;
            self.current = Some(next);
        }
        let tail_start = before.len() + skipped;
        for (j, &item) in after.iter().enumerate() {
            let key = self.integer(&(tail_start + j).to_string());
            let slot = self.runtime("lrt_load", vec![value, key]);
            let next = self.block(0);
            self.test_pattern(item, slot, next, no)?;
            self.current = Some(next);
        }
        self.terminate(Terminator::Jump(yes, Vec::new()));
        Ok(())
    }

    pub(super) fn bind_parts(&mut self, items: &[PatternId], value: Register) -> Result<()> {
        let (before, rest, after) = self.ast().slice_parts(items);
        let skipped = rest
            .and_then(|r| self.lookup_rest_pattern_skipped_len(self.ast().pattern(r).span))
            .unwrap_or(0);
        for (index, &item) in before.iter().enumerate() {
            let key = self.integer(&index.to_string());
            let next = self.runtime("lrt_load", vec![value, key]);
            self.bind(item, next)?;
        }
        let tail_start = before.len() + skipped;
        for (j, &item) in after.iter().enumerate() {
            let key = self.integer(&(tail_start + j).to_string());
            let next = self.runtime("lrt_load", vec![value, key]);
            self.bind(item, next)?;
        }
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

    pub(super) fn bind_name(&mut self, name: &Name, value: Register) {
        if let Some(id) = self.global.resolve(name.span) {
            let value = if self.global.boxed.contains(&id) {
                let cell = self.runtime("lrt_tuple", Vec::new());
                self.runtime("lrt_append", vec![cell, value]);
                cell
            } else {
                value
            };
            self.locals.insert(id, value);
        }
    }

    pub(super) fn bind(&mut self, id: PatternId, value: Register) -> Result<()> {
        let node = self.ast().pattern(id);
        match &node.value {
            Pattern::Binding(_, name) => self.bind_name(name, value),
            Pattern::Rest(Some(name)) => self.bind_name(name, value),
            Pattern::Slice { text, elements } => self.bind_slice(*text, elements, value)?,
            Pattern::Or(items) => self.bind_alternatives(node.span, items, value)?,
            Pattern::Tuple(items) => self.bind_parts(items, value)?,
            Pattern::Wrap(_, items) => {
                let (before, rest, after) = self.ast().slice_parts(items);
                let skipped = rest
                    .and_then(|r| self.lookup_rest_pattern_skipped_len(self.ast().pattern(r).span))
                    .unwrap_or(0);
                let total_arity = before.len() + skipped + after.len();
                match total_arity {
                    0 => {}
                    1 => {
                        if let Some(&inner) = before.first().or_else(|| after.first()) {
                            self.bind(inner, value)?;
                        }
                    }
                    _ => self.bind_parts(items, value)?,
                }
            }
            Pattern::Constructor(_, Some(items)) => {
                let target = if self.lookup_packed_tuple_pattern(node.span) {
                    let key = self.integer("0");
                    self.runtime("lrt_load", vec![value, key])
                } else {
                    value
                };
                self.bind_parts(items, target)?;
            }
            Pattern::Record { fields, rest } => {
                let pat_ty = self.global.typed.types.get(&node.span).cloned();
                let mut matched = std::collections::HashSet::new();
                for field in fields {
                    matched.insert(field.name.value.as_str());
                    let next = self.read_record_field(value, pat_ty.as_ref(), &field.name.value);
                    if let Some(item) = field.pattern {
                        self.bind(item, next)?;
                    } else {
                        self.bind_name(&field.name, next);
                    }
                }
                if let Some(rest_name) = rest.binding() {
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
                        self.record_f64_fields(self.global.typed.types.get(&rest_name.span));
                    let rest_reg = self.build_record(provided, &f64_fields);
                    self.bind_name(rest_name, rest_reg);
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                self.bind(*binding, value)?;
            }
            Pattern::Wildcard
            | Pattern::Rest(None)
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Constructor(_, None)
            | Pattern::Range { .. } => {}
            _ => return Err(self.unsupported(node.span, "this binding pattern")),
        }
        Ok(())
    }
}
