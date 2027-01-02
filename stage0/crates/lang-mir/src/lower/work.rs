use super::*;

pub(super) fn build_test_dispatch(test_fns: &[FunctionId], is_nogc: bool) -> Function {
    let mut reg_types: Vec<MirTy> = Vec::new();
    let mut next_reg = |ty: MirTy| -> Register {
        let r = Register(reg_types.len());
        reg_types.push(ty);
        r
    };

    let mut blocks: Vec<Block> = Vec::new();
    let new_block = |blocks: &mut Vec<Block>, params: Vec<Register>| -> BlockId {
        let id = BlockId(blocks.len());
        blocks.push(Block {
            params,
            instructions: Vec::new(),
            terminator: None,
            source_loc: None,
        });
        id
    };

    let entry_block = new_block(&mut blocks, Vec::new());
    let unwind_block = new_block(&mut blocks, Vec::new());
    let default_block = new_block(&mut blocks, Vec::new());

    let unwind_unit = next_reg(MirTy::Unit);
    if let Some(b) = blocks.get_mut(unwind_block.0) {
        b.instructions.push((unwind_unit, Instruction::Handle(0)));
        b.terminator = Some(Terminator::Return(unwind_unit));
    }

    let default_unit = next_reg(MirTy::Unit);
    if let Some(b) = blocks.get_mut(default_block.0) {
        b.instructions.push((default_unit, Instruction::Handle(0)));
        b.terminator = Some(Terminator::Return(default_unit));
    }

    if test_fns.is_empty() {
        if let Some(b) = blocks.get_mut(entry_block.0) {
            b.terminator = Some(Terminator::Jump(default_block, Vec::new()));
        }
    } else {
        let idx_reg = next_reg(if is_nogc { MirTy::SmallInt } else { MirTy::Int });
        let first_check = new_block(&mut blocks, vec![idx_reg]);
        if let Some(b) = blocks.get_mut(entry_block.0) {
            b.terminator = Some(Terminator::Invoke {
                target: Target::Runtime(RuntimeOp::TestIndex),
                arguments: Vec::new(),
                normal: first_check,
                unwind: unwind_block,
                cleanup: false,
                keep_result: true,
            });
        }

        let mut cur_check = first_check;
        for (i, &fn_id) in test_fns.iter().enumerate() {
            let call_block = new_block(&mut blocks, Vec::new());
            let res_reg = next_reg(MirTy::Any);
            let ret_block = new_block(&mut blocks, vec![res_reg]);
            let next_check = if i + 1 < test_fns.len() {
                new_block(&mut blocks, Vec::new())
            } else {
                default_block
            };

            let const_i = next_reg(MirTy::SmallInt);
            let cmp_i = next_reg(MirTy::Bool);
            let idx_val = i64::try_from(i).unwrap_or(0);
            if let Some(b) = blocks.get_mut(cur_check.0) {
                b.instructions
                    .push((const_i, Instruction::ConstSmallInt(idx_val)));
                b.instructions.push((
                    cmp_i,
                    Instruction::IntBinOp {
                        op: IntBinOp::Eq,
                        left: idx_reg,
                        right: const_i,
                    },
                ));
                b.terminator = Some(Terminator::Branch {
                    condition: cmp_i,
                    yes: call_block,
                    no: next_check,
                });
            }

            if let Some(b) = blocks.get_mut(call_block.0) {
                b.terminator = Some(Terminator::Invoke {
                    target: Target::Function(fn_id),
                    arguments: Vec::new(),
                    normal: ret_block,
                    unwind: unwind_block,
                    cleanup: false,
                    keep_result: true,
                });
            }
            if let Some(b) = blocks.get_mut(ret_block.0) {
                b.terminator = Some(Terminator::Return(res_reg));
            }
            cur_check = next_check;
        }
    }

    Function {
        name: "__test_dispatch".to_owned(),
        symbol: "__test_dispatch".to_owned(),
        source_loc: None,
        arity: 0,
        param_abi: Vec::new(),
        wide_int_params: Vec::new(),
        ret_abi: crate::ScalarAbi::Value,
        registers: reg_types.len(),
        reg_types,
        reg_domains: Vec::new(),
        stack_slots: Vec::new(),
        inline_always: false,
        nounwind: false,
        sret_bytes: 0,
        pending_sret_bytes: 0,
        mem_policy: if is_nogc {
            crate::MemPolicy::StrictFlat
        } else {
            crate::MemPolicy::Managed
        },
        draft_root_shapes: Vec::new(),
        blocks,
    }
}

impl<'a> Lowering<'a> {
    pub(super) fn intern_rodata(&mut self, bytes: std::sync::Arc<[u8]>) -> usize {
        use sha2::{Digest as _, Sha256};
        let digest: [u8; 32] = Sha256::digest(bytes.as_ref()).into();
        if let Some(&id) = self.rodata_index.get(&digest) {
            return id;
        }
        let id = self.rodata.len();
        self.rodata.push(crate::ConstBlob {
            sha256: digest,
            bytes,
        });
        self.rodata_index.insert(digest, id);
        id
    }

    pub(super) fn intern_tag(&mut self, name: &str) -> u32 {
        if let Some(&id) = self.tag_index.get(name) {
            return id;
        }
        let id = u32::try_from(self.tag_names.len())
            .unwrap_or_else(|_| lang_source::ice!("tag table overflow"));
        self.tag_names.push(name.to_owned());
        self.tag_index.insert(name.to_owned(), id);
        id
    }

    pub(super) fn intern_record_shape(&mut self, fields: Vec<(String, bool)>) -> u32 {
        if let Some(&id) = self.record_shape_index.get(&fields) {
            return id;
        }
        let id = u32::try_from(self.record_shapes.len())
            .unwrap_or_else(|_| lang_source::ice!("record shape table overflow"));
        self.record_shapes.push(fields.clone());
        self.record_shape_index.insert(fields, id);
        id
    }

    pub(super) fn effect_op_id(&mut self, label: &str) -> u64 {
        if let Some(&id) = self.effect_ops.get(label) {
            return id;
        }
        let id = (self.effect_ops.len() as u64) + 1;
        self.effect_ops.insert(label.to_owned(), id);
        id
    }

    pub(super) fn queue(&mut self, work: Work) -> FunctionId {
        self.queue_inherited(work, &[])
    }

    pub(super) fn queue_named_checked(
        &mut self,
        work: Work,
        caller_chain: &[DefinitionId],
        call_span: Span,
    ) -> Result<FunctionId> {
        fn ty_nodes_exceed(ty: &Ty, limit: usize, count: &mut usize) -> bool {
            *count += 1;
            if *count > limit {
                return true;
            }
            match ty {
                Ty::Refined(b, _) | Ty::Set(b) => ty_nodes_exceed(b, limit, count),
                Ty::Array(m) => ty_nodes_exceed(&m.ty, limit, count),
                Ty::Map(k, v) => {
                    ty_nodes_exceed(k, limit, count) || ty_nodes_exceed(&v.ty, limit, count)
                }
                Ty::Tuple(ms) => ms.iter().any(|m| ty_nodes_exceed(&m.ty, limit, count)),
                Ty::Record(fs, _) => fs.values().any(|m| ty_nodes_exceed(&m.ty, limit, count)),
                Ty::Adt(a) => a.arguments.iter().any(|arg| match arg {
                    lang_ty::GenericValue::Type(t) => ty_nodes_exceed(t, limit, count),
                    _ => false,
                }),
                Ty::Callable(c) => {
                    c.parameters
                        .iter()
                        .any(|p| ty_nodes_exceed(&p.ty, limit, count))
                        || ty_nodes_exceed(&c.result, limit, count)
                }
                Ty::TypeValue(Some(t)) => ty_nodes_exceed(t, limit, count),
                _ => false,
            }
        }
        let Work::Named { id, ref types, .. } = work else {
            return Ok(self.queue_inherited(work, caller_chain));
        };
        if let Some(bucket) = self.named_index.get(&id)
            && let Some(&func) = bucket
                .iter()
                .find(|&&f| self.queued.get(f.0) == Some(&work))
        {
            return Ok(func);
        }
        const MAX_MONO_DEPTH: usize = 64;
        const MAX_MONO_TYPE_NODES: usize = 256;
        let depth = caller_chain.iter().filter(|&&d| d == id).count();
        let type_too_large = depth > 0
            && types
                .values()
                .any(|t| ty_nodes_exceed(t, MAX_MONO_TYPE_NODES, &mut 0));
        if depth >= MAX_MONO_DEPTH || type_too_large {
            let name = &self.typed.hir.definition(id).name.value;
            return Err(Diagnostic::error(
                lang_source::diag::Code::E0819,
                call_span,
                format!(
                    "monomorphization depth limit ({MAX_MONO_DEPTH}) exceeded while specializing '{name}' (possible infinite polymorphic recursion)"
                ),
            ));
        }
        let mut next_chain = caller_chain.to_vec();
        next_chain.push(id);
        let function = FunctionId(self.queued.len());
        self.queued.push(work);
        self.work_mono_chains.push(next_chain);
        self.named_index.entry(id).or_default().push(function);
        Ok(function)
    }

    pub(super) fn queue_inherited(
        &mut self,
        work: Work,
        caller_chain: &[DefinitionId],
    ) -> FunctionId {
        match &work {
            Work::Constructor(id, arity) => {
                if let Some(&func) = self.ctor_index.get(&(*id, *arity)) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.ctor_index.insert((*id, *arity), function);
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                function
            }
            Work::TagConstructor(tag, arity, _) => {
                let key = (tag.clone(), *arity);
                if let Some(&func) = self.tag_ctor_index.get(&key) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.tag_ctor_index.insert(key, function);
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                function
            }
            Work::Primitive(id, _, _) => {
                if let Some(&func) = self.prim_index.get(id) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.prim_index.insert(*id, function);
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                function
            }
            Work::FloatIntrinsic(id, _, is_f32, _) => {
                let key = (*id, *is_f32);
                if let Some(&func) = self.float_intr_index.get(&key) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.float_intr_index.insert(key, function);
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                function
            }
            Work::EffectOp { id, label, .. } => {
                let key = (*id, label.clone());
                if let Some(&func) = self.effect_op_index.get(&key) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.effect_op_index.insert(key, function);
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                function
            }
            Work::Named { id, .. } => {
                let id = *id;
                if let Some(bucket) = self.named_index.get(&id)
                    && let Some(&func) = bucket
                        .iter()
                        .find(|&&f| self.queued.get(f.0) == Some(&work))
                {
                    return func;
                }
                let mut next_chain = caller_chain.to_vec();
                next_chain.push(id);
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(next_chain);
                self.named_index.entry(id).or_default().push(function);
                function
            }
            Work::ParFork(fork) => {
                let function = FunctionId(self.queued.len());
                if let Some(&id) = self.fork_index.get(fork) {
                    return id;
                }
                self.fork_index.insert(*fork, function);
                self.queued.push(work);
                self.work_mono_chains.push(caller_chain.to_vec());
                function
            }
            Work::Closure { expr, .. } | Work::ParThunk { expr, .. } => {
                let key = *expr;
                if let Some(bucket) = self.closure_index.get(&key)
                    && let Some(&func) = bucket
                        .iter()
                        .find(|&&f| self.queued.get(f.0) == Some(&work))
                {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(caller_chain.to_vec());
                self.closure_index.entry(key).or_default().push(function);
                function
            }
            Work::DeferThunk { expr, .. } => {
                let key = *expr;
                if let Some(bucket) = self.defer_index.get(&key)
                    && let Some(&func) = bucket
                        .iter()
                        .find(|&&f| self.queued.get(f.0) == Some(&work))
                {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(caller_chain.to_vec());
                self.defer_index.entry(key).or_default().push(function);
                function
            }
            Work::StmtThunk { span, .. } => {
                let key = *span;
                if let Some(bucket) = self.stmt_thunk_index.get(&key)
                    && let Some(&func) = bucket
                        .iter()
                        .find(|&&f| self.queued.get(f.0) == Some(&work))
                {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(caller_chain.to_vec());
                self.stmt_thunk_index.entry(key).or_default().push(function);
                function
            }
            Work::CtlArmAdapter {
                op_arity,
                abort_k_first,
                omit_k,
            } => {
                let key = (*op_arity, *abort_k_first, *omit_k);
                if let Some(&func) = self.adapter_index.get(&key) {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(Vec::new());
                self.adapter_index.insert(key, function);
                function
            }
            Work::TailSccDispatcher { members, .. } => {
                let key = members
                    .first()
                    .map_or(DefinitionId::SYNTHETIC, |(id, _)| *id);
                if let Some(bucket) = self.tail_scc_index.get(&key)
                    && let Some(&func) = bucket
                        .iter()
                        .find(|&&f| self.queued.get(f.0) == Some(&work))
                {
                    return func;
                }
                let function = FunctionId(self.queued.len());
                self.queued.push(work);
                self.work_mono_chains.push(caller_chain.to_vec());
                self.tail_scc_index.entry(key).or_default().push(function);
                function
            }
        }
    }

    pub(super) fn declaration(&self, id: DefinitionId) -> Option<&'a TirFn> {
        self.tir.function(id)
    }

    pub(super) fn mangle_symbol(
        &mut self,
        kind: &str,
        name: &str,
        arity: usize,
        types: &BTreeMap<DefinitionId, Ty>,
        statics: &BTreeMap<DefinitionId, Value>,
        captures: &[DefinitionId],
    ) -> String {
        use std::fmt::Write as _;
        let mut canonical = String::new();
        let _ = write!(canonical, "{kind}\0{name}\0arity={arity}");
        for (def, ty) in types {
            let _ = write!(
                canonical,
                "\0T:{}={}",
                self.typed.hir.definition(*def).name.value,
                ty.qualified_display(&self.typed.hir)
            );
        }
        for (def, val) in statics {
            let _ = write!(
                canonical,
                "\0S:{}={val:?}",
                self.typed.hir.definition(*def).name.value
            );
        }
        for cap in captures {
            let def = self.typed.hir.definition(*cap);
            let _ = write!(canonical, "\0C:{}@{}", def.name.value, def.name.span.start);
        }
        let mut h1: u64 = 0xcbf2_9ce4_8422_2325;
        let mut h2: u64 = 0x8422_2325_cbf2_9ce4;
        for &byte in canonical.as_bytes() {
            h1 ^= u64::from(byte);
            h1 = h1.wrapping_mul(0x0100_0000_01b3);
            h2 = h2.wrapping_mul(0x0100_0000_01b3);
            h2 ^= u64::from(byte).wrapping_add(0x9e37_79b9);
        }
        let mut sanitized = String::new();
        let mut prev_underscore = false;
        for ch in name.chars() {
            if ch.is_ascii_alphanumeric() {
                sanitized.push(ch);
                prev_underscore = false;
            } else if !prev_underscore && !sanitized.is_empty() {
                sanitized.push('_');
                prev_underscore = true;
            }
            if sanitized.len() >= 48 {
                break;
            }
        }
        let trimmed = sanitized.trim_matches('_');
        let stem = if trimmed.is_empty() { "fn" } else { trimmed };
        let base = format!("fn_{stem}_{h1:08x}{h2:08x}");
        if self.used_symbols.insert(base.clone()) {
            return base;
        }
        let mut suffix = 2usize;
        loop {
            let candidate = format!("{base}__{suffix}");
            if self.used_symbols.insert(candidate.clone()) {
                return candidate;
            }
            suffix += 1;
        }
    }

    pub(super) fn record_source_loc(&mut self, span: Span) -> Option<u32> {
        if span.file == FileId::BUILTIN {
            return None;
        }
        let file = self.typed.hir.file(span.file);
        let loc = file.source().location(span.start)?;
        let id = u32::try_from(self.source_locs.len() + 1).ok()?;
        self.source_locs.push(SourceLocEntry {
            id,
            file: file.path.display().to_string(),
            line: u32::try_from(loc.line).unwrap_or(u32::MAX),
            column: u32::try_from(loc.column).unwrap_or(u32::MAX),
        });
        Some(id)
    }

    pub(super) fn function(
        &mut self,
        work: Work,
        mono_chain: Vec<DefinitionId>,
    ) -> Result<Function> {
        let mut tail_resume_k = None;
        let mut named_def: Option<DefinitionId> = None;
        let mut closure_expr_id: Option<TirExprId> = None;
        let mut explicit_alloc_mode: Option<AllocMode> = None;
        let mut par_thunk_sret: Option<u32> = None;
        let mut named_for_addr_taken = false;
        let mut named_caller_strict_flat = false;
        let (kind_tag, fn_span, name, body, params, captures, types, statics) = match work {
            Work::Constructor(id, arity) => {
                let def = self.typed.hir.definition(id);
                (
                    "ctor",
                    def.name.span,
                    self.typed.hir.export_name(id),
                    NativeBody::Constructor(&def.name.value, arity),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::TagConstructor(tag, arity, span) => {
                let export_name = format!("tag_ctor::{tag}#{arity}");
                (
                    "ctor",
                    span,
                    export_name,
                    NativeBody::TagConstructor(tag, arity),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::Primitive(id, symbol, arity) => {
                let def = self.typed.hir.definition(id);
                (
                    "prim",
                    def.name.span,
                    self.typed.hir.export_name(id),
                    NativeBody::Primitive(symbol, arity),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::FloatIntrinsic(id, intr, is_f32, arity) => {
                let def = self.typed.hir.definition(id);
                (
                    if is_f32 { "prim_f32" } else { "prim_f64" },
                    def.name.span,
                    self.typed.hir.export_name(id),
                    NativeBody::FloatIntrinsic(intr, is_f32, arity),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::EffectOp { id, label, arity } => {
                let def = self.typed.hir.definition(id);
                (
                    "eff_op",
                    def.name.span,
                    label.clone(),
                    NativeBody::EffectOp(id, label, arity),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::Named {
                id,
                types,
                captures,
                statics,
                alloc_mode,
                for_addr_taken,
                caller_strict_flat,
            } => {
                named_def = Some(id);
                named_for_addr_taken = for_addr_taken;
                named_caller_strict_flat = caller_strict_flat;
                let f = self
                    .declaration(id)
                    .ok_or_else(|| Diagnostic::unsupported("missing native function definition"))?;
                let body = if let Some(body) = f.body {
                    NativeBody::Expression(body)
                } else {
                    return Err(Diagnostic::unsupported(format!(
                        "native code for {} is required",
                        self.typed.hir.export_name(id)
                    )));
                };
                let tag = match (alloc_mode, for_addr_taken) {
                    (AllocMode::Gc, _) => "fn",
                    (AllocMode::Arena, _) => "fn_arena",
                    (AllocMode::Stack, true) => "fn_stack_addr",
                    (AllocMode::Stack, false) => "fn_stack",
                };
                (
                    tag,
                    f.name_span,
                    self.typed.hir.export_name(id),
                    body,
                    f.params.as_slice(),
                    captures,
                    types,
                    statics,
                )
            }
            Work::Closure {
                expr,
                captures,
                types,
                statics,
                tail_resume_k: tr_k,
                alloc_mode,
            } => {
                tail_resume_k = tr_k;
                closure_expr_id = Some(expr);
                explicit_alloc_mode = Some(alloc_mode);
                let node = self.tir.expr(expr);
                let (body, params) = match &node.kind {
                    TirExpr::Closure { params, body } => {
                        (NativeBody::Expression(*body), params.as_slice())
                    }
                    TirExpr::Accessor(path) => (NativeBody::Accessor(path), &[][..]),
                    _ => return Err(Diagnostic::unsupported("invalid closure body")),
                };
                let tag = match (tr_k.is_some(), alloc_mode) {
                    (true, AllocMode::Stack) => "tail_ctl_closure_stack",
                    (true, _) => "tail_ctl_closure",
                    (false, AllocMode::Stack) => "closure_stack",
                    (false, AllocMode::Arena) => "closure_arena",
                    (false, AllocMode::Gc) => "closure",
                };
                (
                    tag,
                    node.span,
                    format!(
                        "{}:{tag}@{}",
                        self.typed.hir.file(node.span.file).path.display(),
                        node.span.start
                    ),
                    body,
                    params,
                    captures,
                    types,
                    statics,
                )
            }
            Work::ParFork(fork) => {
                explicit_alloc_mode = Some(fork.mode);
                par_thunk_sret = Some(0);
                let name = format!(
                    "{}:par_fork@{}[{},{}]({},{})",
                    self.typed.hir.file(fork.span.file).path.display(),
                    fork.span.start,
                    fork.start,
                    fork.len,
                    fork.left.0,
                    fork.right.0
                );
                (
                    "par_fork",
                    fork.span,
                    name,
                    NativeBody::ParFork(fork),
                    &[][..],
                    Vec::new(),
                    BTreeMap::new(),
                    BTreeMap::new(),
                )
            }
            Work::ParThunk {
                expr,
                stored_slot,
                captures,
                types,
                statics,
                alloc_mode,
                sret_bytes,
            } => {
                closure_expr_id = Some(expr);
                explicit_alloc_mode = Some(alloc_mode);
                par_thunk_sret = Some(sret_bytes);
                let node = self.tir.expr(expr);
                let body = match (&node.kind, stored_slot) {
                    (_, Some(_)) => NativeBody::ParStored,
                    (TirExpr::Closure { body, .. }, _) => NativeBody::Expression(*body),
                    (TirExpr::Path { def: Some(_), .. }, _) => NativeBody::ParCall(expr),
                    _ => return Err(Diagnostic::unsupported("invalid Parallel::join thunk body")),
                };
                let tag = if alloc_mode == AllocMode::Stack {
                    "par_thunk_stack"
                } else {
                    "par_thunk"
                };
                (
                    tag,
                    node.span,
                    format!(
                        "{}:{tag}@{}[{:?}]",
                        self.typed.hir.file(node.span.file).path.display(),
                        node.span.start,
                        stored_slot
                    ),
                    body,
                    &[][..],
                    captures,
                    types,
                    statics,
                )
            }
            Work::DeferThunk {
                expr,
                captures,
                types,
                statics,
                alloc_mode,
            } => {
                explicit_alloc_mode = Some(alloc_mode);
                let span = self.tir.expr(expr).span;
                (
                    if alloc_mode == AllocMode::Stack {
                        "defer_stack"
                    } else {
                        "defer"
                    },
                    span,
                    format!(
                        "{}:defer@{}",
                        self.typed.hir.file(span.file).path.display(),
                        span.start
                    ),
                    NativeBody::Expression(expr),
                    &[][..],
                    captures,
                    types,
                    statics,
                )
            }
            Work::StmtThunk {
                statements,
                span,
                captures,
                types,
                statics,
                alloc_mode,
            } => {
                explicit_alloc_mode = Some(alloc_mode);
                (
                    if alloc_mode == AllocMode::Stack {
                        "ctl_body_stack"
                    } else {
                        "ctl_body"
                    },
                    span,
                    format!(
                        "{}:ctl_body@{}",
                        self.typed.hir.file(span.file).path.display(),
                        span.start
                    ),
                    NativeBody::Statements(statements),
                    &[][..],
                    captures,
                    types,
                    statics,
                )
            }
            Work::CtlArmAdapter {
                op_arity,
                abort_k_first,
                omit_k,
            } => (
                "ctl_arm",
                Span::new(FileId::BUILTIN, 0, 0),
                format!("ctl_arm_adapter_{op_arity}_{abort_k_first}_{omit_k}"),
                NativeBody::CtlArmAdapter {
                    op_arity,
                    abort_k_first,
                    omit_k,
                },
                &[][..],
                Vec::new(),
                BTreeMap::new(),
                BTreeMap::new(),
            ),
            Work::TailSccDispatcher {
                members,
                alloc_mode,
                sret_bytes,
                caller_strict_flat,
            } => {
                return self.lower_tail_scc_dispatcher(
                    members,
                    alloc_mode,
                    sret_bytes,
                    caller_strict_flat,
                    mono_chain,
                );
            }
        };
        let params: Vec<_> = params.iter().filter(|param| !param.is_meta).collect();
        let is_defer_thunk = matches!(kind_tag, "defer" | "defer_stack");
        let arity = match body {
            NativeBody::Accessor(_) => 1,
            NativeBody::CtlArmAdapter { .. } => 2,
            NativeBody::Constructor(_, arity)
            | NativeBody::TagConstructor(_, arity)
            | NativeBody::Primitive(_, arity)
            | NativeBody::FloatIntrinsic(_, _, arity)
            | NativeBody::EffectOp(_, _, arity) => arity,
            _ if is_defer_thunk => captures.len(),
            _ => params.len(),
        };
        let symbol = self.mangle_symbol(kind_tag, &name, arity, &types, &statics, &captures);
        let source_loc = self.record_source_loc(fn_span);
        let inline_always = matches!(
            kind_tag,
            "closure" | "closure_stack" | "closure_arena" | "ctl_arm"
        );
        let fn_alloc_mode = match kind_tag {
            "fn_arena" => AllocMode::Arena,
            "fn_stack" | "fn_stack_addr" if self.supports_stack_flat() => AllocMode::Stack,
            _ => match explicit_alloc_mode {
                Some(AllocMode::Stack) if self.supports_stack_flat() => AllocMode::Stack,
                Some(AllocMode::Arena) => AllocMode::Arena,
                _ if matches!(
                    kind_tag,
                    "closure"
                        | "closure_stack"
                        | "tail_ctl_closure"
                        | "tail_ctl_closure_stack"
                        | "defer"
                        | "defer_stack"
                        | "ctl_body"
                        | "ctl_body_stack"
                ) && self.supports_stack_flat()
                    && (self.no.is_nogc() || self.target.is_c()) =>
                {
                    AllocMode::Stack
                }
                _ => AllocMode::Gc,
            },
        };
        let initial_arena_depth = usize::from(fn_alloc_mode == AllocMode::Arena);
        let tail_scc = named_def.map(|id| self.monomorphic_tail_scc(id, &types));
        let mem_policy = if !self.supports_stack_flat() {
            crate::MemPolicy::Managed
        } else {
            let all_unmanaged = |this: &Self| match &tail_scc {
                Some((members, has_self)) if members.len() > 1 || *has_self => members
                    .iter()
                    .all(|(m, _)| this.fn_is_inferred_unmanaged(*m)),
                _ => named_def.is_some_and(|id| this.fn_is_inferred_unmanaged(id)),
            };
            let def_strict_flat = named_def.is_some_and(|id| self.fn_is_nogc(id, AllocMode::Gc))
                || named_caller_strict_flat
                || self.no.is_nogc()
                || self.target.is_c();
            match fn_alloc_mode {
                AllocMode::Stack => crate::MemPolicy::StrictFlat,
                AllocMode::Arena => {
                    if def_strict_flat {
                        crate::MemPolicy::StrictArena
                    } else if all_unmanaged(self) {
                        crate::MemPolicy::InferredUnmanaged
                    } else {
                        crate::MemPolicy::Managed
                    }
                }
                AllocMode::Gc => {
                    if kind_tag == "ctl_arm" || all_unmanaged(self) {
                        crate::MemPolicy::InferredUnmanaged
                    } else {
                        crate::MemPolicy::Managed
                    }
                }
            }
        };
        let sret_bytes = par_thunk_sret.unwrap_or_else(|| {
            if named_for_addr_taken {
                0
            } else {
                named_def
                    .map(|id| self.named_sret_bytes(id, &types, fn_alloc_mode))
                    .unwrap_or(0)
            }
        });
        let pending_sret_bytes = if par_thunk_sret.is_none() && fn_alloc_mode == AllocMode::Stack {
            if let Some(id) = named_def {
                if named_for_addr_taken {
                    self.named_sret_bytes(id, &types, fn_alloc_mode)
                } else {
                    0
                }
            } else {
                closure_expr_id
                    .and_then(|eid| self.tir.expr(eid).ty.as_ref())
                    .and_then(|ty| match self.typed.specialize_ty(ty, &statics, &types) {
                        Ty::Callable(c) => self.typed.flat_sret_bytes(&c.result),
                        _ => None,
                    })
                    .filter(|&b| b > 0)
                    .map_or(0, |b| b as u32)
            }
        } else {
            0
        };
        let total_arity = if par_thunk_sret.is_some() {
            1
        } else {
            arity + usize::from(sret_bytes > 0)
        };
        let mut builder = Builder {
            global: self,
            function: Function {
                name,
                symbol,
                source_loc,
                arity: total_arity,
                param_abi: vec![crate::ScalarAbi::Value; total_arity],
                wide_int_params: Vec::new(),
                ret_abi: crate::ScalarAbi::Value,
                registers: 0,
                reg_types: Vec::new(),
                reg_domains: Vec::new(),
                stack_slots: Vec::new(),
                inline_always,
                nounwind: false,
                sret_bytes,
                pending_sret_bytes,
                mem_policy,
                draft_root_shapes: Vec::new(),
                blocks: Vec::new(),
            },
            current: None,
            locals: BTreeMap::new(),
            scopes: Vec::new(),
            pads: HashMap::new(),
            traps: Vec::new(),
            recurs: Vec::new(),
            tail_targets: Vec::new(),
            types,
            statics,
            tail_resume_k,
            overlays: Vec::new(),
            inline_return: None,
            arena_depth: initial_arena_depth,
            alloc_mode: fn_alloc_mode,
            sret_param: None,
            flat_var_bufs: HashMap::new(),
            mono_chain,
        };
        let entry = builder.block(total_arity);
        if par_thunk_sret.is_some()
            && let Some(&sret_reg) = builder.params(entry).first()
        {
            if let Some(slot) = builder.function.reg_types.get_mut(sret_reg.0) {
                *slot = MirTy::RawU64;
            }
            if sret_bytes > 0 {
                builder.sret_param = Some(sret_reg);
            }
        } else if sret_bytes > 0
            && let Some(&sret_reg) = builder.params(entry).get(arity)
        {
            if let Some(slot) = builder.function.reg_types.get_mut(sret_reg.0) {
                *slot = MirTy::RawU64;
            }
            builder.sret_param = Some(sret_reg);
        }
        if let Some(def_id) = named_def
            && let Some(call) = builder.global.typed.callables.get(&def_id)
        {
            for (param, reg) in call
                .parameters
                .iter()
                .filter(|p| !p.is_meta)
                .zip(builder.params(entry))
            {
                let abi = match builder.raw64_int_kind(&param.ty) {
                    Some(crate::StackArrayElem::U64) => crate::ScalarAbi::IntU64,
                    Some(crate::StackArrayElem::I64) => crate::ScalarAbi::IntI64,
                    _ => continue,
                };
                builder.function.wide_int_params.push((reg, abi));
            }
        }
        builder.current = Some(entry);
        let fail = builder.block(0);
        let fail_value = builder.instruction_at(fail, Instruction::Handle(0));
        builder.term_at(fail, Terminator::Return(fail_value));
        builder.traps.push((0, fail));
        let has_captures = !captures.is_empty();
        if is_defer_thunk {
            for (id, value) in captures.into_iter().zip(builder.params(entry)) {
                builder.mark_def_small_int(id, value);
                builder.locals.insert(id, value);
            }
        } else if !captures.is_empty() {
            let environment = builder.instruction(Instruction::Environment);
            for (index, id) in captures.into_iter().enumerate() {
                let index = builder.integer(&index.to_string());
                let value = builder.runtime(RuntimeOp::Load, vec![environment, index]);
                builder.mark_def_small_int(id, value);
                builder.locals.insert(id, value);
            }
        }
        if let Some(entry_id) = named_def
            && let Some((scc_members, has_self_loop)) = tail_scc
            && matches!(body, NativeBody::Expression(_))
            && (scc_members.len() > 1 || has_self_loop)
        {
            if !has_captures && scc_members.len() > 1 {
                let entry_node = (entry_id, builder.types.clone());
                let tag_idx = scc_members
                    .iter()
                    .position(|m| m == &entry_node)
                    .unwrap_or(0);
                let max_arity = scc_members
                    .iter()
                    .filter_map(|(m_id, _)| builder.global.declaration(*m_id))
                    .map(|f| f.params.iter().filter(|p| !p.is_meta).count())
                    .max()
                    .unwrap_or(0);
                let disp_sret_bytes = if sret_bytes > 0 {
                    sret_bytes
                } else if named_for_addr_taken {
                    pending_sret_bytes
                } else {
                    0
                };
                let disp_fn = builder.global.queue_inherited(
                    Work::TailSccDispatcher {
                        members: scc_members,
                        alloc_mode: fn_alloc_mode,
                        sret_bytes: disp_sret_bytes,
                        caller_strict_flat: builder.function.mem_policy.is_strict(),
                    },
                    &builder.mono_chain,
                );
                let tag_reg = builder.integer(&tag_idx.to_string());
                let mut call_args =
                    Vec::with_capacity(1 + max_arity + usize::from(disp_sret_bytes > 0));
                call_args.push(tag_reg);
                call_args.extend(builder.params(entry).into_iter().take(arity));
                while call_args.len() < 1 + max_arity {
                    let unit = builder.instruction(Instruction::Handle(0));
                    call_args.push(unit);
                }
                if disp_sret_bytes > 0 {
                    let sbuf = builder.sret_param.unwrap_or_else(|| {
                        builder.instruction(Instruction::StackSretBuf(disp_sret_bytes))
                    });
                    call_args.push(sbuf);
                }
                let res = builder.invoke(Target::Function(disp_fn), call_args, false);
                builder.terminate(Terminator::Return(res));
            } else {
                let base_locals = builder.locals.clone();
                let entry_node = (entry_id, builder.types.clone());
                for member in &scc_members {
                    let (member_id, member_types) = member;
                    let member_fn = builder.global.declaration(*member_id).ok_or_else(|| {
                        Diagnostic::unsupported("missing tail-jump clique member definition")
                    })?;
                    let member_params: Vec<_> =
                        member_fn.params.iter().filter(|p| !p.is_meta).collect();
                    let m_entry = builder.block(member_params.len());
                    let callable_params = builder
                        .global
                        .typed
                        .callables
                        .get(member_id)
                        .map(|c| {
                            c.parameters
                                .iter()
                                .filter(|p| !p.is_meta)
                                .cloned()
                                .collect::<Vec<_>>()
                        })
                        .unwrap_or_default();
                    let mut flat_bufs = Vec::with_capacity(member_params.len());
                    let saved_types = std::mem::replace(&mut builder.types, member_types.clone());
                    for idx in 0..member_params.len() {
                        let buf = if builder.use_stack_flat()
                            && let Some(cp) = callable_params.get(idx)
                            && matches!(
                                cp.mode,
                                lang_syntax::syntax::Mode::Plain | lang_syntax::syntax::Mode::New
                            )
                            && let concrete_ty = builder.concrete(&cp.ty)
                            && let Some(b) = builder.global.typed.flat_sret_bytes(&concrete_ty)
                            && b > 0
                        {
                            let b32 = b as u32;
                            let reg = builder.instruction_at(entry, Instruction::StackSretBuf(b32));
                            Some((reg, b32))
                        } else {
                            None
                        };
                        flat_bufs.push(buf);
                    }
                    builder.types = saved_types;
                    builder.tail_targets.push((
                        member.clone(),
                        TailJumpTarget {
                            entry: m_entry,
                            flat_bufs,
                        },
                    ));
                }
                let entry_tinfo = builder
                    .tail_targets
                    .iter()
                    .find_map(|(k, v)| (k == &entry_node).then(|| v.clone()))
                    .unwrap_or_else(|| lang_source::ice!("missing entry tail target"));
                let mut initial_args: Vec<Register> =
                    builder.params(entry).into_iter().take(arity).collect();
                for (idx, buf_opt) in entry_tinfo.flat_bufs.iter().enumerate() {
                    if let Some((canon_buf, _)) = *buf_opt
                        && let Some(&val) = initial_args.get(idx)
                    {
                        let copied = builder.runtime(RuntimeOp::SretCopy, vec![canon_buf, val]);
                        if let Some(cell) = initial_args.get_mut(idx) {
                            *cell = copied;
                        }
                    }
                }
                builder.terminate(Terminator::Jump(entry_tinfo.entry, initial_args));

                for member in &scc_members {
                    let (member_id, member_types) = member;
                    let member_fn = builder.global.declaration(*member_id).ok_or_else(|| {
                        Diagnostic::unsupported("missing tail-jump clique member definition")
                    })?;
                    let member_body = member_fn.body.ok_or_else(|| {
                        Diagnostic::unsupported("tail-jump clique member requires a body")
                    })?;
                    let member_params: Vec<_> =
                        member_fn.params.iter().filter(|p| !p.is_meta).collect();
                    let m_entry = builder
                        .tail_targets
                        .iter()
                        .find_map(|(k, v)| (k == member).then_some(v.entry))
                        .unwrap_or_else(|| lang_source::ice!("missing member tail entry"));
                    builder.locals = base_locals.clone();
                    builder.types = member_types.clone();
                    builder.scopes.clear();
                    builder.recurs.clear();
                    builder.flat_var_bufs.clear();
                    builder.current = Some(m_entry);
                    for (param, value) in member_params.iter().zip(builder.params(m_entry)) {
                        let param_def = param.def.or_else(|| {
                            let pat = param.pattern?;
                            match &builder.tir().pat(pat).kind {
                                lang_ty::tir::TirPat::Binding { def, .. } => *def,
                                _ => None,
                            }
                        });
                        if let Some(def) = param_def {
                            builder.mark_def_small_int(def, value);
                        }
                        if let Some(pattern) = param.pattern {
                            if let lang_ty::tir::TirPat::Binding { def: Some(def), .. } =
                                &builder.tir().pat(pattern).kind
                            {
                                builder.bind_param_def(*def, value);
                            } else {
                                builder.bind(pattern, value)?;
                            }
                        } else if let Some(def) = param.def {
                            builder.bind_param_def(def, value);
                        }
                    }
                    let result = builder.expr_at(member_body, true)?;
                    if builder.current.is_some() {
                        builder.return_value(result)?;
                    }
                }
            }
        } else {
            for (param, value) in params.iter().zip(builder.params(entry)) {
                let param_def = param.def.or_else(|| {
                    let pat = param.pattern?;
                    match &builder.tir().pat(pat).kind {
                        lang_ty::tir::TirPat::Binding { def, .. } => *def,
                        _ => None,
                    }
                });
                if let Some(def) = param_def {
                    builder.mark_def_small_int(def, value);
                }
                if let Some(pattern) = param.pattern {
                    if let lang_ty::tir::TirPat::Binding { def: Some(def), .. } =
                        &builder.tir().pat(pattern).kind
                    {
                        builder.bind_param_def(*def, value);
                    } else {
                        builder.bind(pattern, value)?;
                    }
                } else if let Some(def) = param.def {
                    builder.bind_param_def(def, value);
                }
            }
            let result = match body {
                NativeBody::Expression(body) => builder.expr_at(body, true)?,
                NativeBody::ParFork(fork) => builder.lower_fork(fork),
                NativeBody::ParCall(callee) => builder.call(callee, &[], fn_span)?,
                NativeBody::ParStored => {
                    let env = builder.instruction(Instruction::Environment);
                    let key = builder.integer("0");
                    let closure = builder.runtime(RuntimeOp::Load, vec![env, key]);
                    builder.invoke_closure(closure, Vec::new())
                }
                NativeBody::Statements(statements) => {
                    builder.lower_statements(&statements, true)?
                }
                NativeBody::CtlArmAdapter {
                    op_arity,
                    abort_k_first,
                    omit_k,
                } => {
                    let entry_params = builder.params(entry);
                    let args_tuple = entry_params
                        .first()
                        .copied()
                        .unwrap_or_else(|| builder.unit());
                    let k = entry_params
                        .get(1)
                        .copied()
                        .unwrap_or_else(|| builder.unit());
                    let env = builder.instruction(Instruction::Environment);
                    let zero = builder.integer("0");
                    let handler = builder.runtime(RuntimeOp::Load, vec![env, zero]);
                    let mut call_args = Vec::with_capacity(op_arity + usize::from(!omit_k));
                    for index in 0..op_arity {
                        let idx = builder.integer(&index.to_string());
                        call_args.push(builder.runtime(RuntimeOp::Load, vec![args_tuple, idx]));
                    }
                    if !omit_k {
                        call_args.push(if abort_k_first { builder.unit() } else { k });
                    }
                    builder.invoke_closure(handler, call_args)
                }
                NativeBody::Accessor(path) => {
                    let value = builder.result_param(entry);
                    builder.project_path(path, value)?
                }
                NativeBody::Constructor(tag, _) => builder.tag(tag, builder.params(entry)),
                NativeBody::TagConstructor(ref tag, _) => builder.tag(tag, builder.params(entry)),
                NativeBody::Primitive(symbol, _) => builder.runtime(symbol, builder.params(entry)),
                NativeBody::FloatIntrinsic(intr, is_f32, _) => {
                    let args = builder.params(entry);
                    builder.emit_float_intrinsic(intr, is_f32, &args)
                }
                NativeBody::EffectOp(id, ref label, _) => {
                    builder.perform_effect_op(id, label, builder.params(entry))
                }
            };
            if builder.current.is_some() {
                builder.return_value(result)?;
            }
        }
        if let Some(def_id) = named_def
            && let Some(call) = builder.global.typed.callables.get(&def_id)
            && Builder::fits_small_int(builder.ty_int_bounds(Some(&call.result)))
        {
            for idx in 0..builder.function.blocks.len() {
                if let Some(Terminator::Return(r)) = builder
                    .function
                    .blocks
                    .get(idx)
                    .and_then(|block| block.terminator.as_ref())
                    && matches!(
                        builder.function.reg_types.get(r.0),
                        Some(MirTy::Any | MirTy::Int)
                    )
                {
                    let block = BlockId(idx);
                    let narrowed = builder.instruction_at(block, Instruction::RefineSmallInt(*r));
                    builder.term_at(block, Terminator::Return(narrowed));
                }
            }
        }
        Ok(builder.function)
    }

    fn lower_tail_scc_dispatcher(
        &mut self,
        members: Vec<TailNode>,
        alloc_mode: AllocMode,
        sret_bytes: u32,
        caller_strict_flat: bool,
        mono_chain: Vec<DefinitionId>,
    ) -> Result<Function> {
        let Some((first_id, first_types)) = members.first().cloned() else {
            return Err(Diagnostic::unsupported("empty tail-jump SCC"));
        };
        let first_fn = self
            .declaration(first_id)
            .ok_or_else(|| Diagnostic::unsupported("missing tail-jump SCC entry definition"))?;
        let max_arity = members
            .iter()
            .filter_map(|(m_id, _)| self.declaration(*m_id))
            .map(|f| f.params.iter().filter(|p| !p.is_meta).count())
            .max()
            .unwrap_or(0);
        let arity = 1 + max_arity;
        let total_arity = arity + usize::from(sret_bytes > 0);
        let name = format!("{}::tail_scc", self.typed.hir.export_name(first_id));
        let tag = match alloc_mode {
            AllocMode::Stack => "tail_scc_stack",
            AllocMode::Arena => "tail_scc_arena",
            AllocMode::Gc => "tail_scc",
        };
        let symbol = self.mangle_symbol(tag, &name, arity, &first_types, &BTreeMap::new(), &[]);
        let source_loc = self.record_source_loc(first_fn.name_span);
        let mem_policy = if !self.supports_stack_flat() {
            crate::MemPolicy::Managed
        } else {
            let all_unmanaged = members
                .iter()
                .all(|(m, _)| self.fn_is_inferred_unmanaged(*m));
            let def_strict_flat = caller_strict_flat
                || members
                    .iter()
                    .any(|(m, _)| self.fn_is_nogc(*m, AllocMode::Gc))
                || self.no.is_nogc()
                || self.target.is_c();
            match alloc_mode {
                AllocMode::Stack => crate::MemPolicy::StrictFlat,
                AllocMode::Arena => {
                    if def_strict_flat {
                        crate::MemPolicy::StrictArena
                    } else if all_unmanaged {
                        crate::MemPolicy::InferredUnmanaged
                    } else {
                        crate::MemPolicy::Managed
                    }
                }
                AllocMode::Gc => {
                    if all_unmanaged {
                        crate::MemPolicy::InferredUnmanaged
                    } else {
                        crate::MemPolicy::Managed
                    }
                }
            }
        };
        let mut builder = Builder {
            global: self,
            function: Function {
                name,
                symbol,
                source_loc,
                arity: total_arity,
                param_abi: vec![crate::ScalarAbi::Value; total_arity],
                wide_int_params: Vec::new(),
                ret_abi: crate::ScalarAbi::Value,
                registers: 0,
                reg_types: Vec::new(),
                reg_domains: Vec::new(),
                stack_slots: Vec::new(),
                inline_always: false,
                nounwind: false,
                sret_bytes,
                pending_sret_bytes: 0,
                mem_policy,
                draft_root_shapes: Vec::new(),
                blocks: Vec::new(),
            },
            current: None,
            locals: BTreeMap::new(),
            scopes: Vec::new(),
            pads: HashMap::new(),
            traps: Vec::new(),
            recurs: Vec::new(),
            tail_targets: Vec::new(),
            types: BTreeMap::new(),
            statics: BTreeMap::new(),
            tail_resume_k: None,
            overlays: Vec::new(),
            inline_return: None,
            arena_depth: usize::from(alloc_mode == AllocMode::Arena),
            alloc_mode,
            sret_param: None,
            flat_var_bufs: HashMap::new(),
            mono_chain,
        };
        let entry = builder.block(total_arity);
        let entry_params = builder.params(entry);
        let tag_param = entry_params
            .first()
            .copied()
            .unwrap_or_else(|| lang_source::ice!("missing dispatcher tag param"));
        if let Some(slot) = builder.function.reg_types.get_mut(tag_param.0) {
            *slot = MirTy::SmallInt;
        }
        if sret_bytes > 0
            && let Some(&sret_reg) = entry_params.get(arity)
        {
            if let Some(slot) = builder.function.reg_types.get_mut(sret_reg.0) {
                *slot = MirTy::RawU64;
            }
            builder.sret_param = Some(sret_reg);
        }
        builder.current = Some(entry);
        let fail = builder.block(0);
        let fail_value = builder.instruction_at(fail, Instruction::Handle(0));
        builder.term_at(fail, Terminator::Return(fail_value));
        builder.traps.push((0, fail));

        // Allocate entry blocks and per-member stack flat_bufs in BlockId(0).
        let mut member_arities = Vec::with_capacity(members.len());
        for member in &members {
            let (member_id, member_types) = member;
            let member_fn = builder
                .global
                .declaration(*member_id)
                .ok_or_else(|| Diagnostic::unsupported("missing tail-jump SCC member"))?;
            let member_params: Vec<_> = member_fn.params.iter().filter(|p| !p.is_meta).collect();
            let m_arity = member_params.len();
            member_arities.push(m_arity);
            let m_entry = builder.block(m_arity);
            let callable_params = builder
                .global
                .typed
                .callables
                .get(member_id)
                .map(|c| {
                    c.parameters
                        .iter()
                        .filter(|p| !p.is_meta)
                        .cloned()
                        .collect::<Vec<_>>()
                })
                .unwrap_or_default();
            let mut flat_bufs = Vec::with_capacity(m_arity);
            builder.types = member_types.clone();
            for idx in 0..m_arity {
                let buf = if builder.use_stack_flat()
                    && let Some(cp) = callable_params.get(idx)
                    && matches!(
                        cp.mode,
                        lang_syntax::syntax::Mode::Plain | lang_syntax::syntax::Mode::New
                    )
                    && let concrete_ty = builder.concrete(&cp.ty)
                    && let Some(b) = builder.global.typed.flat_sret_bytes(&concrete_ty)
                    && b > 0
                {
                    let b32 = b as u32;
                    let reg = builder.instruction_at(entry, Instruction::StackSretBuf(b32));
                    Some((reg, b32))
                } else {
                    None
                };
                flat_bufs.push(buf);
            }
            builder.tail_targets.push((
                member.clone(),
                TailJumpTarget {
                    entry: m_entry,
                    flat_bufs,
                },
            ));
        }

        // Dispatch chain on `tag_param` -> per-member trampoline -> member entry block.
        let mut tramps = Vec::with_capacity(members.len());
        for (idx, &m_arity) in member_arities.iter().enumerate() {
            let tramp = builder.block(0);
            tramps.push((tramp, idx, m_arity));
        }
        builder.current = Some(entry);
        for (idx, &(tramp, _, _)) in tramps.iter().enumerate() {
            if idx + 1 == tramps.len() {
                builder.terminate(Terminator::Jump(tramp, Vec::new()));
            } else {
                let next_cmp = builder.block(0);
                let tagged = ((idx as u64) << 1) | 1;
                let cond = builder.instruction(Instruction::EqConst {
                    value: tag_param,
                    constant: tagged,
                });
                builder.terminate(Terminator::Branch {
                    condition: cond,
                    yes: tramp,
                    no: next_cmp,
                });
                builder.current = Some(next_cmp);
            }
        }
        for (tramp, idx, m_arity) in tramps {
            builder.current = Some(tramp);
            let tinfo = builder
                .tail_targets
                .get(idx)
                .map(|(_, t)| t.clone())
                .unwrap_or_else(|| lang_source::ice!("missing dispatcher target"));
            let mut initial_args: Vec<Register> =
                entry_params.iter().skip(1).take(m_arity).copied().collect();
            for (arg_idx, buf_opt) in tinfo.flat_bufs.iter().enumerate() {
                if let Some((canon_buf, _)) = *buf_opt
                    && let Some(&val) = initial_args.get(arg_idx)
                {
                    let copied = builder.runtime(RuntimeOp::SretCopy, vec![canon_buf, val]);
                    if let Some(cell) = initial_args.get_mut(arg_idx) {
                        *cell = copied;
                    }
                }
            }
            builder.terminate(Terminator::Jump(tinfo.entry, initial_args));
        }

        // Lower each SCC member body inside the shared dispatcher.
        for (idx, member) in members.iter().enumerate() {
            let (member_id, member_types) = member;
            let member_fn = builder
                .global
                .declaration(*member_id)
                .ok_or_else(|| Diagnostic::unsupported("missing tail-jump SCC member"))?;
            let member_body = member_fn
                .body
                .ok_or_else(|| Diagnostic::unsupported("tail-jump SCC member requires a body"))?;
            let member_params: Vec<_> = member_fn.params.iter().filter(|p| !p.is_meta).collect();
            let m_entry = builder
                .tail_targets
                .get(idx)
                .map(|(_, t)| t.entry)
                .unwrap_or_else(|| lang_source::ice!("missing SCC member entry"));
            builder.locals.clear();
            builder.types = member_types.clone();
            builder.scopes.clear();
            builder.recurs.clear();
            builder.flat_var_bufs.clear();
            builder.current = Some(m_entry);
            for (param, value) in member_params.iter().zip(builder.params(m_entry)) {
                let param_def = param.def.or_else(|| {
                    let pat = param.pattern?;
                    match &builder.tir().pat(pat).kind {
                        lang_ty::tir::TirPat::Binding { def, .. } => *def,
                        _ => None,
                    }
                });
                if let Some(def) = param_def {
                    builder.mark_def_small_int(def, value);
                }
                if let Some(pattern) = param.pattern {
                    if let lang_ty::tir::TirPat::Binding { def: Some(def), .. } =
                        &builder.tir().pat(pattern).kind
                    {
                        builder.bind_param_def(*def, value);
                    } else {
                        builder.bind(pattern, value)?;
                    }
                } else if let Some(def) = param.def {
                    builder.bind_param_def(def, value);
                }
            }
            let result = builder.expr_at(member_body, true)?;
            if builder.current.is_some() {
                builder.return_value(result)?;
            }
        }
        Ok(builder.function)
    }
}

impl Builder<'_, '_> {
    pub(super) fn fits_small_int(bounds: Option<(i128, i128)>) -> bool {
        bounds.is_some_and(|(lo, hi)| {
            lo <= hi
                && lo >= lang_abi::value::SMALL_INT_MIN as i128
                && hi <= lang_abi::value::SMALL_INT_MAX as i128
        })
    }

    pub(super) fn def_is_small_int(&self, def: DefinitionId) -> bool {
        Self::fits_small_int(self.global.typed.proofs.param_int_bounds.get(&def).copied())
            || Self::fits_small_int(self.ty_int_bounds(self.global.typed.bindings.get(&def)))
    }

    // Only fresh entry parameters and loads can be refined at their definition.
    pub(super) fn mark_def_small_int(&mut self, def: DefinitionId, value: Register) {
        if self.def_is_small_int(def)
            && let Some(slot) = self.function.reg_types.get_mut(value.0)
            && matches!(*slot, MirTy::Any | MirTy::Int)
        {
            *slot = MirTy::SmallInt;
        }
    }
}
