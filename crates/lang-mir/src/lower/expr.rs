use super::*;

impl<'a> Builder<'_, 'a> {
    pub(super) fn expr(&mut self, id: ExprId) -> Result<Register> {
        let span = self.ast().expr(id).span;
        let depth = self
            .global
            .typed
            .proofs
            .narrowings
            .get(&span)
            .copied()
            .unwrap_or_default();
        let mut value = self.expr_impl(id)?;
        if self
            .global
            .typed
            .types
            .get(&span)
            .is_some_and(|ty| self.concrete(ty) == Ty::Never)
        {
            self.terminate(Terminator::Unreachable);
            return Ok(value);
        }
        for _ in 0..depth {
            let zero = self.integer("0");
            value = self.runtime(RuntimeOp::Load, vec![value, zero]);
        }
        Ok(value)
    }

    pub(super) fn expr_impl(&mut self, id: ExprId) -> Result<Register> {
        if self.current.is_none() {
            return Ok(self.register());
        }
        let node = self.ast().expr(id);
        let span = node.span;
        if let Some(constant) = self
            .global
            .typed
            .static_value(span, &self.statics, &self.types)?
            && !matches!(constant, Value::Type(_))
        {
            return self.constant(&constant, span);
        }
        if let Some((base, steps)) = self.ast().navigation_chain(id) {
            return self.navigation(base, &steps, span);
        }
        match &node.value {
            Expr::Unit => Ok(self.unit()),
            Expr::Closure { .. } | Expr::Accessor(_) => self.lift(id, None),
            Expr::Literal(literal) => self.constant(
                &ty::literal(literal).map_err(|_| self.unsupported(span, "malformed literal"))?,
                span,
            ),
            Expr::Path(path) => {
                let def = self
                    .global
                    .resolve(path.span)
                    .ok_or_else(|| self.unsupported(span, "namespace as a value"))?;
                self.read(def, span)
            }
            Expr::Block { statements, .. } => self.lower_statements(statements),
            Expr::Derive {
                base, draft, body, ..
            } => {
                let base_val = self.expr(*base)?;
                let token = self.draft(DraftOp::Begin, vec![base_val]);
                let copy = self.draft(DraftOp::Read, vec![token]);
                let scope_depth = self.scopes.len();
                let names: Vec<_> = self.locals.keys().copied().collect();
                if draft.value != "_"
                    && let Some(id) = self.global.typed.hir.def_by_name_span(draft.span)
                {
                    let bound = if self.global.boxed.contains(&id) {
                        self.build_tuple(vec![copy])
                    } else {
                        copy
                    };
                    self.locals.insert(id, bound);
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
            Expr::With {
                handlers,
                statements,
                ..
            } => {
                if handlers.iter().any(|h| h.is_ctl) {
                    self.lower_with_ctl(handlers, statements, span)
                } else {
                    let entries = self.encode_fn_frame(handlers, span)?;
                    let scope_depth = self.scopes.len();
                    let names: Vec<_> = self.locals.keys().copied().collect();
                    self.runtime(RuntimeOp::HandlerPushFnFrame, vec![entries]);
                    self.scopes.push(ScopeAction::PopHandler);
                    let result = self.lower_statements(statements)?;
                    self.unwind_scopes_to(scope_depth);
                    self.locals
                        .retain(|&name, _| names.binary_search(&name).is_ok());
                    Ok(result)
                }
            }
            Expr::Unary { op, value } => {
                let is_f64 = self.is_f64_expr(*value);
                let value = self.expr(*value)?;
                match op.value.as_str() {
                    "new" | "ref" | "^mut" => Ok(value),
                    "?" => self.propagate(value),
                    "!" => Ok(self.instruction(Instruction::BoolNot(value))),
                    "-" if is_f64 => {
                        let raw = self.instruction(Instruction::UnboxF64(value));
                        let neg = self.instruction(Instruction::FloatUnaryOp {
                            op: FloatUnaryOp::Neg,
                            value: raw,
                        });
                        Ok(self.instruction(Instruction::BoxF64(neg)))
                    }
                    "-" => Ok(self.instruction(Instruction::IntUnaryOp {
                        op: IntUnaryOp::Neg,
                        value,
                    })),
                    "~" => Ok(self.instruction(Instruction::IntUnaryOp {
                        op: IntUnaryOp::BitNot,
                        value,
                    })),
                    op => ManagedInt
                        .unary(op)
                        .map(|symbol| self.runtime(symbol, vec![value]))
                        .ok_or_else(|| self.unsupported(span, "unary operator")),
                }
            }
            Expr::Binary { op, left, right } => self.binary(op, *left, *right, span),
            Expr::In { value, target, .. } => self.in_expr(*value, target, span),
            Expr::Call { callee, args } => self.call(*callee, args, span),
            Expr::Wrap { path, args } => self.wrap(path, args, span),
            Expr::Pipeline {
                value,
                pipe_span,
                mode,
                mode_span,
                target,
                propagate,
            } => {
                let mut arguments = vec![Argument {
                    value: *value,
                    mode: *mode,
                    mode_span: *mode_span,
                    pipe_span: Some(*pipe_span),
                    name: None,
                }];
                let callee = if let Expr::Call { callee, args } = &self.ast().expr(*target).value {
                    arguments.extend(args.iter().cloned());
                    *callee
                } else {
                    *target
                };
                let value = self.call(callee, &arguments, span)?;
                if *propagate {
                    self.propagate(value)
                } else {
                    Ok(value)
                }
            }
            Expr::Cast { value, .. } => self.expr(*value),
            Expr::If {
                is_meta,
                condition,
                yes,
                no,
            } => self.conditional(*is_meta, condition, *yes, *no, span),
            Expr::RecurLoop {
                inits, body, exit, ..
            } => self.recur_loop(inits, *body, *exit),
            Expr::RecurJump { args } => {
                self.recur_jump(args, span)?;
                Ok(self.register())
            }
            Expr::Match {
                is_meta,
                value,
                arms,
                ..
            } => self.match_expr(*is_meta, *value, arms, span),
            Expr::GuardMatch {
                is_meta,
                arms,
                helpers,
            } => self.guard_match(*is_meta, arms, helpers, span),
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => {
                let value = if let Some(value) = value {
                    self.expr(*value)?
                } else {
                    self.unit()
                };
                self.return_value(value)?;
                Ok(self.register())
            }
            Expr::Record {
                name,
                fields,
                spread,
            } => self.lower_record_literal(fields, *spread, name.as_ref(), span),
            Expr::MappedRecord { name, value, .. } => {
                let items =
                    self.global
                        .typed
                        .eval_mapped_items(span, &self.statics, &self.types)?;
                let mut provided = BTreeMap::new();
                for item in items {
                    let key_str = match &item {
                        Value::Str(k) => k.clone(),
                        Value::Record(rec) => match rec.get("key") {
                            Some(Value::Str(k)) => k.clone(),
                            _ => {
                                return Err(self.unsupported(span, "mapped record coordinate"));
                            }
                        },
                        _ => return Err(self.unsupported(span, "mapped record coordinate")),
                    };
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
                    let lowered = lowered?;
                    provided.insert(key_str, lowered);
                }
                if let Some(name) = name {
                    self.defaults(name, &mut provided)?;
                }
                let f64_fields = self.record_f64_fields(self.global.typed.types.get(&span));
                Ok(self.build_record(provided, &f64_fields))
            }
            Expr::MappedTuple { value, .. } => {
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
            Expr::DynamicMember { args, .. } => {
                if let Some(target_id) = self.lookup_dynamic_target(span) {
                    if let Some(args) = args {
                        let callee_reg = self.read(target_id, span)?;
                        let lowered: Vec<_> = args
                            .iter()
                            .map(|a| self.expr(a.value))
                            .collect::<Result<_>>()?;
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
                        let val = self.expr(single.value)?;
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
                        let vals: Vec<_> = many
                            .iter()
                            .map(|a| self.expr(a.value))
                            .collect::<Result<_>>()?;
                        Ok(self.tag(&tag_name, vals))
                    }
                }
            }
            Expr::Array(items) if self.is_f64_array_ty(self.global.typed.types.get(&span)) => {
                let list = self.runtime(RuntimeOp::F64ArrayNew, Vec::new());
                for &item in items {
                    let value = self.expr(item)?;
                    let raw = self.instruction(Instruction::UnboxF64(value));
                    self.runtime(RuntimeOp::F64ArrayPush, vec![list, raw]);
                }
                Ok(list)
            }
            Expr::Array(items) => {
                let list = self.runtime(RuntimeOp::ArrayNew, Vec::new());
                for &item in items {
                    let value = self.expr(item)?;
                    self.runtime(RuntimeOp::Append, vec![list, value]);
                }
                Ok(list)
            }
            Expr::Tuple(items) => {
                let mut elems = Vec::with_capacity(items.len());
                for &item in items {
                    elems.push(self.expr(item)?);
                }
                Ok(self.build_tuple(elems))
            }
            Expr::Map(entries) => {
                let map = self.runtime(RuntimeOp::MapNew, Vec::new());
                for &(key, value) in entries {
                    let key = self.expr(key)?;
                    let value = self.expr(value)?;
                    self.runtime(RuntimeOp::Store, vec![map, key, value]);
                }
                Ok(map)
            }
            Expr::Raw(base) => self.expr(*base),
            Expr::Member { base, member, .. } => {
                let base_ty = self.global.typed.types.get(&self.ast().expr(*base).span);
                let base = self.collection(*base)?;
                if let Member::Name(name) = member
                    && let Some((slot, is_f64)) = self.record_field_info(base_ty, &name.value)
                {
                    let idx = self.instruction(Instruction::RawU64(slot as u64));
                    if is_f64 {
                        let raw = self.runtime(RuntimeOp::RecordGetF64, vec![base, idx]);
                        return Ok(self.instruction(Instruction::BoxF64(raw)));
                    }
                    return Ok(self.runtime(RuntimeOp::RecordGet, vec![base, idx]));
                }
                let key = self.member_key(member)?;
                Ok(self.runtime(RuntimeOp::Load, vec![base, key]))
            }
            Expr::Index { base, index, .. } => {
                let is_f64_arr = self.is_f64_array_expr(*base);
                let is_arr = self.is_generic_array_expr(*base);
                let base = self.collection(*base)?;
                self.index(base, *index, false, is_f64_arr, is_arr)
            }
            Expr::Interpolated(parts) => {
                if parts.is_empty() {
                    return Ok(self.string(""));
                }
                let mut rendered = Vec::with_capacity(parts.len());
                for part in parts {
                    let value = match part {
                        StringPart::Text(text) => self.constant(
                            &ty::literal(&lang_syntax::syntax::Literal {
                                kind: lang_syntax::syntax::LiteralKind::String,
                                text: text.clone(),
                            })
                            .map_err(|_| self.unsupported(span, "string escape"))?,
                            span,
                        )?,
                        StringPart::Interpolation(expr) => {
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
            Expr::Meta(_) | Expr::MetaBlock { .. } => {
                Err(self.unsupported(span, "unresolved meta expression"))
            }
            _ => Err(self.unsupported(span, "this expression form")),
        }
    }

    pub(super) fn lower_statements(&mut self, statements: &[StmtId]) -> Result<Register> {
        let scope_depth = self.scopes.len();
        let names: Vec<_> = self.locals.keys().copied().collect();
        let mut result = self.unit();
        for (index, &stmt_id) in statements.iter().enumerate() {
            if self.current.is_none() {
                break;
            }
            let stmt_node = self.ast().stmt(stmt_id);
            if let StmtKind::WithExpr { desugared, .. } = stmt_node.value.kind {
                result = self.expr(desugared)?;
                break;
            }
            if let StmtKind::With(handler) = &stmt_node.value.kind
                && handler.is_ctl
            {
                let rest = statements.get(index + 1..).unwrap_or_default();
                result =
                    self.lower_with_ctl(std::slice::from_ref(handler), rest, stmt_node.span)?;
                break;
            }
            result = self.statement(stmt_id)?;
        }
        self.unwind_scopes_to(scope_depth);
        self.locals
            .retain(|&name, _| names.binary_search(&name).is_ok());
        Ok(result)
    }

    pub(super) fn statement(&mut self, id: StmtId) -> Result<Register> {
        let node = self.ast().stmt(id);
        match &node.value.kind {
            StmtKind::Expr(id) => self.expr(*id),
            StmtKind::Binding(binding) if binding.value.is_some() => {
                if binding.is_meta {
                    return Ok(self.unit());
                }
                let expr = binding
                    .value
                    .unwrap_or_else(|| lang_source::ice!("checked binding value"));
                let value = self.expr(expr)?;
                if let Some(fallback) = binding.fallback {
                    let good = self.block(0);
                    let bad = self.block(0);
                    self.test_pattern(binding.pattern, value, good, bad)?;
                    let prior = self.locals.clone();
                    let scopes = self.scopes.clone();
                    self.current = Some(bad);
                    self.expr(fallback)?;
                    self.terminate(Terminator::Unreachable);
                    self.locals = prior;
                    self.scopes = scopes;
                    self.current = Some(good);
                }
                self.bind(binding.pattern, value)?;
                Ok(self.unit())
            }
            StmtKind::Defer(defer_expr) => {
                let defer_span = self.ast().expr(*defer_expr).span;
                let captures = self.collect_captures_in_spans(std::iter::once(defer_span));
                let environment = self.environment(&captures);
                let function = self.global.queue(Work::DeferThunk {
                    file: self.file,
                    syntax: *defer_expr,
                    captures,
                    types: self.types.clone(),
                    statics: self.statics.clone(),
                });
                self.scopes.push(ScopeAction::Defer {
                    function,
                    environment,
                });
                Ok(self.unit())
            }
            StmtKind::With(handler) => {
                if let Some(ops) = self
                    .global
                    .typed
                    .whole_effect_evidence(handler.operation.span, &self.types)
                {
                    match ops.as_slice() {
                        [] => {
                            let _ = self.expr(handler.value)?;
                        }
                        [(op_name, op_label)] => {
                            let rec_span = self.ast().expr(handler.value).span;
                            let rec_ty = self
                                .global
                                .typed
                                .types
                                .get(&rec_span)
                                .map(|ty| self.concrete(ty));
                            let rec_val = self.expr(handler.value)?;
                            let op_id = self.global.effect_op_id(op_label);
                            let key = self.instruction(Instruction::RawU64(op_id));
                            let field_val =
                                self.read_record_field(rec_val, rec_ty.as_ref(), op_name);
                            self.runtime(RuntimeOp::HandlerPushFn, vec![key, field_val]);
                            self.scopes.push(ScopeAction::PopHandler);
                        }
                        _ => {
                            let entries = self.runtime(RuntimeOp::ArrayNew, Vec::new());
                            self.append_whole_effect_entries(handler, entries, true)?;
                            self.runtime(RuntimeOp::HandlerPushFnFrame, vec![entries]);
                            self.scopes.push(ScopeAction::PopHandler);
                        }
                    }
                    return Ok(self.unit());
                }
                let operation = self
                    .global
                    .resolve(handler.operation.span)
                    .ok_or_else(|| self.unsupported(node.span, "unresolved handler"))?;
                let label = self
                    .global
                    .typed
                    .operation_evidence(operation, handler.operation.span, &self.types)
                    .ok_or_else(|| self.unsupported(node.span, "invalid handler operation"))?;
                let op_id = self.global.effect_op_id(&label);
                let key = self.instruction(Instruction::RawU64(op_id));
                let value = self.expr(handler.value)?;
                self.runtime(RuntimeOp::HandlerPushFn, vec![key, value]);
                self.scopes.push(ScopeAction::PopHandler);
                Ok(self.unit())
            }
            StmtKind::WithExpr { desugared, .. } => self.expr(*desugared),
            _ => Ok(self.unit()),
        }
    }

    pub(super) fn defaults(
        &mut self,
        name: &lang_syntax::syntax::Path,
        provided: &mut BTreeMap<String, Register>,
    ) -> Result<()> {
        use lang_syntax::syntax::{Type, TypeDefinition};
        let Some(mut id) = self.global.resolve(name.span) else {
            return Ok(());
        };
        if self.global.typed.hir.definition(id).kind == DefinitionKind::Generic {
            if let Some(Ty::Adt(adt)) = self.types.get(&id) {
                id = adt.definition;
            } else {
                return Ok(());
            }
        }
        let definition = self.global.typed.hir.definition(id);
        let Some(stmt) = definition.stmt else {
            return Ok(());
        };
        let ast = &self.global.typed.hir.file(definition.name.span.file).ast;
        let StmtKind::Type(declaration) = &ast.stmt(stmt).value.kind else {
            return Ok(());
        };
        let TypeDefinition::Data(repr) = declaration.definition else {
            return Ok(());
        };
        let repr = lang_hir::Program::peel_refined_ty(ast, repr);
        let Type::Record {
            fields: declared, ..
        } = &ast.ty(repr).value
        else {
            return Ok(());
        };
        let old = self.locals.clone();
        let file = std::mem::replace(&mut self.file, definition.name.span.file);
        let result = (|| {
            for field in declared {
                if let Some(&value) = provided.get(&field.name.value) {
                    self.bind_name(&field.name, value);
                } else if let Some(default) = field.default {
                    let value = self.expr(default)?;
                    self.bind_name(&field.name, value);
                    provided.insert(field.name.value.clone(), value);
                }
            }
            Ok(())
        })();
        self.file = file;
        self.locals = old;
        result
    }

    fn unwrap_record_ty(&self, ty: &Ty) -> Option<(BTreeMap<String, lang_ty::Member>, bool)> {
        let mut concrete = self.concrete(ty).erased_base();
        let mut depth = 0usize;
        loop {
            match concrete {
                Ty::Adt(adt) if adt.kind == lang_ty::AdtKind::Nominal && depth < 16 => {
                    depth += 1;
                    concrete = self.global.typed.nominal_layout(&adt)?.erased_base();
                }
                Ty::Record(fields, open) => return Some((fields, open)),
                _ => return None,
            }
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
        fields: &[lang_syntax::syntax::ValueField],
        spread: Option<ExprId>,
        defaults_path: Option<&lang_syntax::syntax::Path>,
        span: Span,
    ) -> Result<Register> {
        let mut provided = BTreeMap::new();
        for field in fields {
            let value = if let Some(value) = field.value {
                self.expr(value)?
            } else {
                let def = self
                    .global
                    .resolve(field.name.span)
                    .ok_or_else(|| self.unsupported(field.name.span, "record shorthand"))?;
                self.read(def, field.name.span)?
            };
            provided.insert(field.name.value.clone(), value);
        }
        if let Some(spread_id) = spread {
            let spread_span = self.ast().expr(spread_id).span;
            let base = self.expr(spread_id)?;
            let raw_ty = self.global.typed.types.get(&spread_span).cloned();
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
        if let Some(path) = defaults_path {
            self.defaults(path, &mut provided)?;
        }
        let f64_fields = self.record_f64_fields(self.global.typed.types.get(&span));
        Ok(self.build_record(provided, &f64_fields))
    }

    pub(super) fn build_record(
        &mut self,
        provided: BTreeMap<String, Register>,
        f64_fields: &BTreeSet<String>,
    ) -> Register {
        let shape_spec: Vec<(String, bool)> = provided
            .keys()
            .map(|k| (k.clone(), f64_fields.contains(k)))
            .collect();
        let values: Vec<(Register, bool)> = provided
            .into_iter()
            .map(|(k, v)| (v, f64_fields.contains(&k)))
            .collect();
        let shape_id = self.global.intern_record_shape(shape_spec);
        let shape = self.instruction(Instruction::RawU64(u64::from(shape_id)));
        if values.len() <= 4 {
            let mut args = Vec::with_capacity(values.len() + 1);
            args.push(shape);
            for (v, is_f64) in values {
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
        for (i, (val, is_f64)) in values.into_iter().enumerate() {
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
        Some((idx, member.ty.erased_base() == Ty::F64))
    }

    pub(super) fn constant(&mut self, value: &Value, span: Span) -> Result<Register> {
        Ok(match value {
            Value::Unit => self.unit(),
            Value::Bool(value) => self.boolean(*value),
            Value::Int(value) => self.integer(&value.to_string()),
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
                    || (!items.is_empty() && items.iter().all(|v| matches!(v, Value::F64(_)))) =>
            {
                let array = self.runtime(RuntimeOp::F64ArrayNew, Vec::new());
                for item in items {
                    let item = self.constant(item, span)?;
                    let raw = self.instruction(Instruction::UnboxF64(item));
                    self.runtime(RuntimeOp::F64ArrayPush, vec![array, raw]);
                }
                array
            }
            Value::Array(items) => {
                let array = self.runtime(RuntimeOp::ArrayNew, Vec::new());
                for item in items {
                    let item = self.constant(item, span)?;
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
            Value::Type(_) | Value::Closure(_) | Value::Range { .. } | Value::TypeFnRef(_) => {
                return Err(self.unsupported(span, "static-only value in runtime code"));
            }
        })
    }

    pub(super) fn read(&mut self, source: DefinitionId, span: Span) -> Result<Register> {
        if let Some(value) = self.statics.get(&source).cloned() {
            return self.constant(&value, span);
        }
        if let Some(&value) = self.locals.get(&source) {
            if self.global.boxed.contains(&source) {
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
            DefinitionKind::Constant => {
                let prev_file = self.file;
                self.file = def.name.span.file;
                let result = match def.stmt.map(|stmt| &self.ast().stmt(stmt).value.kind) {
                    Some(StmtKind::Binding(binding)) if binding.value.is_some() => {
                        let expr = binding
                            .value
                            .unwrap_or_else(|| lang_source::ice!("checked constant value"));
                        self.expr(expr)
                    }
                    Some(StmtKind::Resource(decl)) => {
                        let path_span = decl.path_span;
                        let kind = decl.kind;
                        let Some(bytes) = self.global.typed.hir.resource_bytes(path_span).cloned()
                        else {
                            return Err(self.unsupported(span, "missing embedded resource bytes"));
                        };
                        let blob_id = self.global.intern_rodata(bytes);
                        Ok(self.instruction(match kind {
                            lang_syntax::syntax::ResourceKind::Str => {
                                Instruction::StaticText(blob_id)
                            }
                            lang_syntax::syntax::ResourceKind::Bytes => {
                                Instruction::StaticBytes(blob_id)
                            }
                        }))
                    }
                    _ => Err(self.unsupported(span, "uninitialized constant")),
                };
                self.file = prev_file;
                result
            }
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
                let arity = self.global.declaration(source).map_or(0, |f| {
                    f.signature.params.iter().filter(|p| !p.is_meta).count()
                });
                let id = self.global.queue(Work::EffectOp {
                    id: source,
                    label,
                    arity,
                });
                let environment = self.unit();
                Ok(self.box_closure(id, arity, environment))
            }
            DefinitionKind::Function if self.global.declaration(source).is_some() => {
                let captures = self.named_captures(source);
                let environment = self.environment(&captures);
                let (types, statics) = self.project_callee_env(source, span, BTreeMap::new());
                let id = self
                    .global
                    .queue(Work::Named(source, types, captures, statics));
                let arity = self
                    .global
                    .declaration(source)
                    .map_or(0, |f| f.signature.params.len());
                Ok(self.box_closure(id, arity, environment))
            }
            DefinitionKind::Primitive(_)
                if self.global.typed.hir.runtime_symbol(source).is_some()
                    || self.global.typed.hir.intrinsic(source)
                        == Some(lang_hir::Intrinsic::StringRepr) =>
            {
                let op = self
                    .global
                    .typed
                    .hir
                    .runtime_symbol(source)
                    .and_then(RuntimeOp::from_symbol)
                    .unwrap_or(RuntimeOp::Inspect);
                let arity = self.global.declaration(source).map_or(0, |f| {
                    f.signature.params.iter().filter(|p| !p.is_meta).count()
                });
                let id = self.global.queue(Work::Primitive(source, op, arity));
                let environment = self.unit();
                Ok(self.box_closure(id, arity, environment))
            }
            _ => Err(self.unsupported(span, "first-class callable or uninitialized local")),
        }
    }

    pub(super) fn member_key(&mut self, member: &Member) -> Result<Register> {
        Ok(match member {
            Member::Name(name) => self.string(&name.value),
            Member::Index(index) => self.integer(&index.value),
            Member::Computed(value) => self.expr(*value)?,
        })
    }

    pub(super) fn project_path(
        &mut self,
        path: &[(bool, Member)],
        mut value: Register,
    ) -> Result<Register> {
        let mut optional = false;
        for (safe, member) in path {
            optional |= *safe;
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
        Ok(value)
    }

    pub(super) fn build_tuple(&mut self, items: Vec<Register>) -> Register {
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
        let tag_id = self.global.intern_tag(name);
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
