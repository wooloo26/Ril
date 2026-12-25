use std::collections::BTreeMap;

use cranelift_codegen::{
    ir::{self, AbiParam, InstBuilder as _, Value, types},
    verify_function,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{FuncId, Linkage, Module};
use lang_mir::{FunctionId, Register};

use super::{MirToClifTranslator, Result, TAG_UNIT, diagnostic};

impl<M: Module> MirToClifTranslator<'_, M> {
    pub(super) fn function_id(&self, id: FunctionId) -> Result<FuncId> {
        self.functions
            .get(id.0)
            .copied()
            .flatten()
            .ok_or_else(|| diagnostic("invalid MIR function ID"))
    }

    pub(super) fn signature(&self, count: usize, output: Option<ir::Type>) -> ir::Signature {
        let mut signature = self.module.make_signature();
        signature
            .params
            .extend((0..count).map(|_| AbiParam::new(types::I64)));
        signature.returns.extend(output.map(AbiParam::new));
        signature
    }

    pub(super) fn mir_function_signature(&self, function: &lang_mir::Function) -> ir::Signature {
        let mut signature = self.module.make_signature();
        signature.params.push(AbiParam::new(types::I64)); // rt
        signature.params.push(AbiParam::new(types::I64)); // env
        for i in 0..function.arity {
            let ty = if function
                .param_abi
                .get(i)
                .copied()
                .unwrap_or(lang_mir::ScalarAbi::Value)
                .is_f64()
            {
                types::F64
            } else {
                types::I64
            };
            signature.params.push(AbiParam::new(ty));
        }
        let ret_ty = if function.ret_abi.is_f64() {
            types::F64
        } else {
            types::I64
        };
        signature.returns.push(AbiParam::new(ret_ty));
        signature
    }

    pub(super) fn signature_typed(
        &self,
        params: &[ir::Type],
        output: Option<ir::Type>,
    ) -> ir::Signature {
        let mut signature = self.module.make_signature();
        signature
            .params
            .extend(params.iter().copied().map(AbiParam::new));
        signature.returns.extend(output.map(AbiParam::new));
        signature
    }

    pub(super) fn import(
        &mut self,
        name: &str,
        count: usize,
        output: Option<ir::Type>,
    ) -> Result<FuncId> {
        let signature = self.signature(count, output);
        self.module
            .declare_function(name, Linkage::Import, &signature)
            .map_err(diagnostic)
    }

    pub(super) fn native_typed(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        name: &str,
        param_types: &[ir::Type],
        params: &[Value],
        result: Option<ir::Type>,
    ) -> Result<Option<Value>> {
        let signature = self.signature_typed(param_types, result);
        let function = self
            .module
            .declare_function(name, Linkage::Import, &signature)
            .map_err(diagnostic)?;
        Ok(self.call(builder, function, params))
    }

    pub(super) fn call(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        id: FuncId,
        args: &[Value],
    ) -> Option<Value> {
        let reference = self.module.declare_func_in_func(id, builder.func);
        let call = builder.ins().call(reference, args);
        builder.inst_results(call).first().copied()
    }

    pub(super) fn native(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        name: &str,
        params: &[Value],
        result: Option<ir::Type>,
    ) -> Result<Option<Value>> {
        let function = self.import(name, params.len(), result)?;
        Ok(self.call(builder, function, params))
    }

    pub(super) fn handle(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        name: &str,
        args: &[Value],
    ) -> Result<Value> {
        self.native(builder, name, args, Some(types::I64))?
            .ok_or_else(|| diagnostic("runtime function has no return value"))
    }

    pub(super) fn wrapper(
        &mut self,
        entry: FunctionId,
        tag_names: &[String],
        record_shapes: &[Vec<(String, bool)>],
    ) -> Result<(FuncId, String)> {
        let mut context = self.module.make_context();
        context.func.signature = self.signature(0, Some(types::I32));
        let id = self
            .module
            .declare_function("main", Linkage::Export, &context.func.signature)
            .map_err(diagnostic)?;
        let mut scratch = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut scratch);
        let block = builder.create_block();
        builder.switch_to_block(block);
        let rt = self.handle(&mut builder, "lrt_create", &[])?;
        for (idx, name) in tag_names.iter().enumerate().skip(5) {
            let data = self
                .module
                .declare_anonymous_data(false, false)
                .map_err(diagnostic)?;
            let mut description = cranelift_module::DataDescription::new();
            description.define(if name.is_empty() {
                Box::new([0])
            } else {
                name.as_bytes().into()
            });
            self.module
                .define_data(data, &description)
                .map_err(diagnostic)?;
            let global = self.module.declare_data_in_func(data, builder.func);
            let ptr = builder.ins().symbol_value(types::I64, global);
            let len = number(&mut builder, name.len())?;
            let tag_id = number(&mut builder, idx)?;
            self.native(
                &mut builder,
                "lrt_register_tag",
                &[rt, tag_id, ptr, len],
                None,
            )?;
        }
        for (idx, fields) in record_shapes.iter().enumerate() {
            let encoded = fields
                .iter()
                .map(|(name, is_f64)| format!("{}{name}", if *is_f64 { 'F' } else { 'V' }))
                .collect::<Vec<_>>()
                .join("\0");
            let data = self
                .module
                .declare_anonymous_data(false, false)
                .map_err(diagnostic)?;
            let mut description = cranelift_module::DataDescription::new();
            description.define(if encoded.is_empty() {
                Box::new([0])
            } else {
                encoded.as_bytes().into()
            });
            self.module
                .define_data(data, &description)
                .map_err(diagnostic)?;
            let global = self.module.declare_data_in_func(data, builder.func);
            let ptr = builder.ins().symbol_value(types::I64, global);
            let len = number(&mut builder, encoded.len())?;
            let shape_id = number(&mut builder, idx)?;
            self.native(
                &mut builder,
                "lrt_register_shape",
                &[rt, shape_id, ptr, len],
                None,
            )?;
        }
        let null = builder.ins().iconst(types::I64, TAG_UNIT);
        let function = self.function_id(entry)?;
        let value = self
            .call(&mut builder, function, &[rt, null])
            .ok_or_else(|| diagnostic("entry has no return value"))?;
        let exit = self
            .native(&mut builder, "lrt_finish", &[rt, value], Some(types::I32))?
            .ok_or_else(|| diagnostic("runtime finish must return status"))?;
        builder.ins().return_(&[exit]);
        builder.seal_block(block);
        builder.finalize(self.module.target_config());
        if cfg!(debug_assertions) {
            verify_function(&context.func, self.module.isa()).map_err(diagnostic)?;
        }
        let text = if self.emit_text {
            context.func.display().to_string()
        } else {
            String::new()
        };
        self.module
            .define_function(id, &mut context)
            .map_err(diagnostic)?;
        Ok((id, text))
    }

    /// Minimal zero-GC `main` wrapper for `runtime = "nogc"` and auto-stripped `@no(gc)` AOT
    /// binaries: stack-allocates a zeroed 32-byte `NogcRuntime`, skips `lrt_create`/tag/shape
    /// registration, and links solely against `liblrt_nogc.a` (zero Immix/BigInt/corosensei).
    pub(super) fn wrapper_nogc(&mut self, entry: FunctionId) -> Result<(FuncId, String)> {
        let mut context = self.module.make_context();
        context.func.signature = self.signature(0, Some(types::I32));
        let id = self
            .module
            .declare_function("main", Linkage::Export, &context.func.signature)
            .map_err(diagnostic)?;
        let mut scratch = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut scratch);
        let block = builder.create_block();
        builder.switch_to_block(block);

        // Stack-allocate zeroed `NogcRuntime` (aligned to 8 bytes) matching `lang_abi::layout::NOGC_RT_SIZE`.
        let rt_size = lang_abi::layout::NOGC_RT_SIZE as u32;
        let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
            ir::StackSlotKind::ExplicitSlot,
            rt_size,
            3,
        ));
        let zero = builder.ins().iconst(types::I64, 0);
        let mut off = 0i32;
        while (off as u32) < rt_size {
            builder.ins().stack_store(types::I64, zero, slot, off);
            off += 8;
        }
        let rt = builder.ins().stack_addr(types::I64, slot, 0);
        let null = builder.ins().iconst(types::I64, TAG_UNIT);
        let function = self.function_id(entry)?;
        let value = self
            .call(&mut builder, function, &[rt, null])
            .ok_or_else(|| diagnostic("entry has no return value"))?;
        let exit = self
            .native(
                &mut builder,
                "lrt_nogc_finish",
                &[rt, value],
                Some(types::I32),
            )?
            .ok_or_else(|| diagnostic("nogc runtime finish must return status"))?;
        builder.ins().return_(&[exit]);
        builder.seal_block(block);
        builder.finalize(self.module.target_config());
        if cfg!(debug_assertions) {
            verify_function(&context.func, self.module.isa()).map_err(diagnostic)?;
        }
        let text = if self.emit_text {
            context.func.display().to_string()
        } else {
            String::new()
        };
        self.module
            .define_function(id, &mut context)
            .map_err(diagnostic)?;
        Ok((id, text))
    }
}

pub(super) fn reg(registers: &BTreeMap<Register, Value>, register: Register) -> Result<Value> {
    registers
        .get(&register)
        .copied()
        .ok_or_else(|| diagnostic(format!("undefined MIR register {}", register.0)))
}

pub(super) fn number(builder: &mut FunctionBuilder<'_>, value: usize) -> Result<Value> {
    let value = i64::try_from(value).map_err(diagnostic)?;
    Ok(builder.ins().iconst(types::I64, value))
}
