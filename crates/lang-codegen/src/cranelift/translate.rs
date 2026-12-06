use std::collections::BTreeMap;

use cranelift_codegen::{
    ir::{
        self, BlockArg, InstBuilder as _, Value,
        condcodes::{FloatCC, IntCC},
        types,
    },
    verify_function,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{DataDescription, FuncId, Module};
use lang_mir::{
    BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Instruction, IntBinOp, IntUnaryOp, MirTy,
    Target, Terminator,
};

use super::{
    MirToClifTranslator, Result, TAG_FALSE, TAG_TRUE, TAG_UNIT,
    abi::{number, reg},
    diagnostic,
    liveness::{RootLayout, reachable, store_root, target_can_unwind},
};

// Fixed `#[repr(C)]` layout constants verified by `const _` assertions in `lang-rt`.
const RT_HAS_DRAFTS_OFF: i32 = 16;
const HDR_KIND_OFF: i32 = 8;
const HDR_FLAGS_OFF: i32 = 9;
const HDR_AUX_OFF: i32 = 12;
const FLAG_YOUNG: i64 = 0x02;
const FLAG_REMEMBERED: i64 = 0x08;
const F64_BITS_OFF: i32 = 16;
const TAG_PAYLOAD_OFF: i32 = 16;
const REC_LEN_OFF: i32 = 16;
const REC_FIELDS_OFF: i32 = 24;
const ARR_PTR_OFF: i32 = 16;
const ARR_LEN_OFF: i32 = 24;

const KIND_TAG1: i64 = 1;
const KIND_TAG2: i64 = 2;
const KIND_F64: i64 = 3;
const KIND_RECORD: i64 = 4;
const KIND_ARRAY: i64 = 5;
const KIND_FLOAT_ARRAY: i64 = 6;

impl<M: Module> MirToClifTranslator<'_, M> {
    pub(super) fn translate(
        &mut self,
        id: FuncId,
        function: &lang_mir::Function,
    ) -> Result<String> {
        let mut context = self.module.make_context();
        context.func.signature = self.signature(function.arity + 2, Some(types::I64));
        let mut scratch = FunctionBuilderContext::new();
        let mut builder = FunctionBuilder::new(&mut context.func, &mut scratch);
        if let Some(loc_id) = function.source_loc {
            builder.set_srcloc(ir::SourceLoc::new(loc_id));
        }
        let order = reachable(function)?;
        let mut blocks = BTreeMap::new();
        for &source in &order {
            blocks.insert(source, builder.create_block());
        }
        let labels = |id| {
            blocks
                .get(&id)
                .copied()
                .ok_or_else(|| diagnostic("missing MIR successor"))
        };
        let entry = labels(BlockId(0))?;
        builder.append_block_params_for_function_params(entry);
        let root_layout = RootLayout::build(function, &order, &self.fn_nounwind);
        let mut small_consts = BTreeMap::new();
        for &bid in &order {
            if let Some(block) = function.blocks.get(bid.0) {
                for &(dst, ref inst) in &block.instructions {
                    if let Instruction::ConstSmallInt(v) = inst {
                        small_consts.insert(dst, *v);
                    }
                }
            }
        }
        let root_frame = if root_layout.total_slots > 0 {
            let bytes = u32::try_from(16 + root_layout.total_slots * 8).map_err(diagnostic)?;
            Some(builder.create_sized_stack_slot(ir::StackSlotData::new(
                ir::StackSlotKind::ExplicitSlot,
                bytes,
                3,
            )))
        } else {
            None
        };
        let abi = builder.block_params(entry).to_vec();
        let [rt, environment, rest @ ..] = abi.as_slice() else {
            return Err(diagnostic("missing Ril closure ABI parameters"));
        };
        let (rt, incoming_environment) = (*rt, *environment);
        let mut registers = BTreeMap::new();
        for &id in &order {
            let block = function
                .blocks
                .get(id.0)
                .ok_or_else(|| diagnostic("invalid MIR block"))?;
            for (index, &register) in block.params.iter().enumerate() {
                let value = if id == BlockId(0) {
                    rest.get(index)
                        .copied()
                        .ok_or_else(|| diagnostic("entry argument count"))?
                } else {
                    let param_ty = if function.reg_types.get(register.0) == Some(&MirTy::RawF64) {
                        types::F64
                    } else {
                        types::I64
                    };
                    builder.append_block_param(labels(id)?, param_ty)
                };
                registers.insert(register, value);
            }
        }
        for id in order {
            let source = function
                .blocks
                .get(id.0)
                .ok_or_else(|| diagnostic("invalid MIR block"))?;
            builder.switch_to_block(labels(id)?);
            if id == BlockId(0) {
                let zero = builder.ins().iconst(types::I64, TAG_UNIT);
                if let Some(frame) = root_frame {
                    // Prologue invariant: zero-initialize all root slots BEFORE linking
                    // the frame into `rt.gc.top_frame` (offset 8 of Runtime).
                    for idx in 0..root_layout.total_slots {
                        let offset = i32::try_from(16 + idx * 8).map_err(diagnostic)?;
                        builder.ins().stack_store(types::I64, zero, frame, offset);
                    }
                    let prev = builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), rt, 8);
                    builder.ins().stack_store(types::I64, prev, frame, 0);
                    let count = number(&mut builder, root_layout.total_slots)?;
                    builder.ins().stack_store(types::I64, count, frame, 8);
                    let frame_addr = builder.ins().stack_addr(types::I64, frame, 0);
                    builder
                        .ins()
                        .store(ir::MemFlagsData::trusted(), frame_addr, rt, 8);
                }
            }
            for &parameter in &source.params {
                let val = reg(&registers, parameter)?;
                store_root(&mut builder, root_frame, &root_layout, parameter, val);
            }
            for (result, instruction) in &source.instructions {
                match instruction {
                    Instruction::StackLoad(slot) => {
                        let frame = root_frame
                            .ok_or_else(|| diagnostic("missing root frame for MIR stack slot"))?;
                        let offset = root_layout.stack_offset(*slot)?;
                        let value = builder
                            .ins()
                            .stack_load(types::I64, types::I64, frame, offset);
                        registers.insert(*result, value);
                        store_root(&mut builder, root_frame, &root_layout, *result, value);
                    }
                    Instruction::StackStore { slot, value } => {
                        let frame = root_frame
                            .ok_or_else(|| diagnostic("missing root frame for MIR stack slot"))?;
                        let offset = root_layout.stack_offset(*slot)?;
                        let value = reg(&registers, *value)?;
                        builder.ins().stack_store(types::I64, value, frame, offset);
                        let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                        registers.insert(*result, unit);
                    }
                    Instruction::Environment => {
                        registers.insert(*result, incoming_environment);
                        store_root(
                            &mut builder,
                            root_frame,
                            &root_layout,
                            *result,
                            incoming_environment,
                        );
                    }
                    Instruction::IntBinOp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let both_known_small = function.reg_types.get(left.0)
                            == Some(&MirTy::SmallInt)
                            && function.reg_types.get(right.0) == Some(&MirTy::SmallInt);
                        let const_rhs = small_consts.get(right).copied();
                        let value = self.emit_int_binop(
                            &mut builder,
                            rt,
                            *op,
                            a,
                            b,
                            both_known_small,
                            const_rhs,
                        )?;
                        registers.insert(*result, value);
                        store_root(&mut builder, root_frame, &root_layout, *result, value);
                    }
                    Instruction::IntUnaryOp { op, value } => {
                        let a = reg(&registers, *value)?;
                        let out = self.emit_int_unaryop(&mut builder, rt, *op, a)?;
                        registers.insert(*result, out);
                        store_root(&mut builder, root_frame, &root_layout, *result, out);
                    }
                    Instruction::BoolNot(value) => {
                        let a = reg(&registers, *value)?;
                        // TAG_FALSE = 0b010 (2), TAG_TRUE = 0b110 (6); XOR 4 flips cleanly.
                        let mask = builder.ins().iconst(types::I64, 4);
                        let out = builder.ins().bxor(a, mask);
                        registers.insert(*result, out);
                    }
                    Instruction::EqConst { value, constant } => {
                        let a = reg(&registers, *value)?;
                        let expected = builder
                            .ins()
                            .iconst(types::I64, i64::from_ne_bytes(constant.to_ne_bytes()));
                        let cond = builder.ins().icmp(IntCC::Equal, a, expected);
                        let t_val = builder.ins().iconst(types::I64, TAG_TRUE);
                        let f_val = builder.ins().iconst(types::I64, TAG_FALSE);
                        let out = builder.ins().select(cond, t_val, f_val);
                        registers.insert(*result, out);
                    }
                    Instruction::FloatConst(bits) => {
                        let val = builder.ins().f64const(f64::from_bits(*bits));
                        registers.insert(*result, val);
                    }
                    Instruction::BoxF64(value) => {
                        let v = reg(&registers, *value)?;
                        let bits = builder
                            .ins()
                            .bitcast(types::I64, ir::MemFlagsData::new(), v);
                        let boxed = self.handle(&mut builder, "lrt_f64_literal", &[rt, bits])?;
                        registers.insert(*result, boxed);
                        store_root(&mut builder, root_frame, &root_layout, *result, boxed);
                    }
                    Instruction::UnboxF64(value) => {
                        let v = reg(&registers, *value)?;
                        let raw = self.emit_unbox_f64(&mut builder, rt, v)?;
                        registers.insert(*result, raw);
                    }
                    Instruction::BitcastF64ToU64(value) => {
                        let v = reg(&registers, *value)?;
                        let bits = builder
                            .ins()
                            .bitcast(types::I64, ir::MemFlagsData::new(), v);
                        registers.insert(*result, bits);
                    }
                    Instruction::FloatBinOp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let out = match op {
                            FloatBinOp::Add => builder.ins().fadd(a, b),
                            FloatBinOp::Sub => builder.ins().fsub(a, b),
                            FloatBinOp::Mul => builder.ins().fmul(a, b),
                            FloatBinOp::Div => builder.ins().fdiv(a, b),
                        };
                        registers.insert(*result, out);
                    }
                    Instruction::FloatCmp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let cc = match op {
                            FloatCmpOp::Eq => FloatCC::Equal,
                            FloatCmpOp::Ne => FloatCC::NotEqual,
                            FloatCmpOp::Lt => FloatCC::LessThan,
                            FloatCmpOp::Le => FloatCC::LessThanOrEqual,
                            FloatCmpOp::Gt => FloatCC::GreaterThan,
                            FloatCmpOp::Ge => FloatCC::GreaterThanOrEqual,
                        };
                        let cond = builder.ins().fcmp(cc, a, b);
                        let t_val = builder.ins().iconst(types::I64, TAG_TRUE);
                        let f_val = builder.ins().iconst(types::I64, TAG_FALSE);
                        let out = builder.ins().select(cond, t_val, f_val);
                        registers.insert(*result, out);
                    }
                    Instruction::FloatUnaryOp { op, value } => {
                        let a = reg(&registers, *value)?;
                        let out = match op {
                            FloatUnaryOp::Neg => builder.ins().fneg(a),
                            FloatUnaryOp::Sqrt => builder.ins().sqrt(a),
                            FloatUnaryOp::Floor => builder.ins().floor(a),
                            FloatUnaryOp::Ceil => builder.ins().ceil(a),
                            FloatUnaryOp::Trunc => builder.ins().trunc(a),
                        };
                        registers.insert(*result, out);
                    }
                    Instruction::IntToF64(value) => {
                        let a = reg(&registers, *value)?;
                        let out = self.emit_int_to_f64(&mut builder, rt, a)?;
                        registers.insert(*result, out);
                    }
                    _ => {
                        let value = self.instruction(&mut builder, rt, instruction)?;
                        registers.insert(*result, value);
                        store_root(&mut builder, root_frame, &root_layout, *result, value);
                    }
                }
            }
            match source
                .terminator
                .as_ref()
                .ok_or_else(|| diagnostic("unterminated reachable MIR block"))?
            {
                Terminator::Unreachable => {
                    builder
                        .ins()
                        .trap(cranelift_codegen::ir::TrapCode::unwrap_user(1));
                }
                Terminator::Jump(target, args) => {
                    let args = args
                        .iter()
                        .map(|r| reg(&registers, *r).map(BlockArg::Value))
                        .collect::<Result<Vec<_>>>()?;
                    builder.ins().jump(labels(*target)?, &args);
                }
                Terminator::Branch { condition, yes, no } => {
                    let value = reg(&registers, *condition)?;
                    let test = builder.ins().icmp_imm_s(IntCC::Equal, value, TAG_TRUE);
                    builder
                        .ins()
                        .brif(test, labels(*yes)?, &[], labels(*no)?, &[]);
                }
                Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    cleanup,
                    keep_result,
                } => {
                    let args = arguments
                        .iter()
                        .map(|arg| reg(&registers, *arg))
                        .collect::<Result<Vec<_>>>()?;
                    if !*cleanup
                        && let Target::Runtime(name) = target
                        && self.try_emit_inline_runtime(
                            &mut builder,
                            rt,
                            name,
                            &args,
                            labels(*normal)?,
                            labels(*unwind)?,
                            *keep_result,
                        )?
                    {
                        continue;
                    }
                    if *cleanup {
                        self.native(&mut builder, "lrt_cleanup_enter", &[rt], None)?;
                    }
                    let output = match target {
                        Target::Function(id) | Target::FunctionWithEnv { function: id, .. } => {
                            let environment =
                                if let Target::FunctionWithEnv { environment, .. } = target {
                                    reg(&registers, *environment)?
                                } else {
                                    builder.ins().iconst(types::I64, TAG_UNIT)
                                };
                            let args = [rt, environment]
                                .into_iter()
                                .chain(args)
                                .collect::<Vec<_>>();
                            self.call(&mut builder, self.function_id(*id)?, &args)
                                .ok_or_else(|| diagnostic("Ril callee has no return handle"))?
                        }
                        Target::Runtime(name) => {
                            let args = std::iter::once(rt).chain(args).collect::<Vec<_>>();
                            match *name {
                                "lrt_f64_rem_raw" => self
                                    .native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::F64, types::F64],
                                        &args,
                                        Some(types::F64),
                                    )?
                                    .ok_or_else(|| diagnostic("lrt_f64_rem_raw missing return"))?,
                                "lrt_f64_array_push" => self
                                    .native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::I64, types::F64],
                                        &args,
                                        Some(types::I64),
                                    )?
                                    .ok_or_else(|| {
                                        diagnostic("lrt_f64_array_push missing return")
                                    })?,
                                "lrt_f64_array_get" => {
                                    self.native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::I64, types::I64],
                                        &args,
                                        Some(types::F64),
                                    )?
                                    .ok_or_else(|| diagnostic("lrt_f64_array_get missing return"))?
                                }
                                "lrt_f64_array_set" => {
                                    self.native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::I64, types::I64, types::F64],
                                        &args,
                                        Some(types::I64),
                                    )?
                                    .ok_or_else(|| diagnostic("lrt_f64_array_set missing return"))?
                                }
                                "lrt_record_get_f64" => self
                                    .native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::I64, types::I64],
                                        &args,
                                        Some(types::F64),
                                    )?
                                    .ok_or_else(|| {
                                        diagnostic("lrt_record_get_f64 missing return")
                                    })?,
                                "lrt_record_set_f64" => self
                                    .native_typed(
                                        &mut builder,
                                        name,
                                        &[types::I64, types::I64, types::I64, types::F64],
                                        &args,
                                        Some(types::I64),
                                    )?
                                    .ok_or_else(|| {
                                        diagnostic("lrt_record_set_f64 missing return")
                                    })?,
                                _ => self.handle(&mut builder, name, &args)?,
                            }
                        }
                        Target::Draft(operation) => {
                            let args = std::iter::once(rt).chain(args).collect::<Vec<_>>();
                            self.handle(&mut builder, operation.symbol(), &args)?
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            let address = reg(&registers, *address)?;
                            let args = [rt, reg(&registers, *environment)?]
                                .into_iter()
                                .chain(args)
                                .collect::<Vec<_>>();
                            let sig = builder
                                .import_signature(self.signature(args.len(), Some(types::I64)));
                            let inst = builder.ins().call_indirect(sig, address, &args);
                            builder.inst_results(inst).first().copied().ok_or_else(|| {
                                diagnostic("indirect call did not produce an output")
                            })?
                        }
                    };
                    if *cleanup {
                        self.native(&mut builder, "lrt_cleanup_leave", &[rt], None)?;
                    }
                    let args = if *keep_result {
                        vec![BlockArg::Value(output)]
                    } else {
                        Vec::new()
                    };
                    if !*cleanup && !target_can_unwind(target, &self.fn_nounwind) {
                        builder.ins().jump(labels(*normal)?, &args);
                    } else {
                        let flag =
                            builder
                                .ins()
                                .load(types::I8, ir::MemFlagsData::trusted(), rt, 0);
                        let unwind_block = labels(*unwind)?;
                        builder.set_cold_block(unwind_block);
                        builder
                            .ins()
                            .brif(flag, unwind_block, &[], labels(*normal)?, &args);
                    }
                }
                Terminator::Return(value) => {
                    let value = reg(&registers, *value)?;
                    if let Some(frame) = root_frame {
                        let prev = builder.ins().stack_load(types::I64, types::I64, frame, 0);
                        builder
                            .ins()
                            .store(ir::MemFlagsData::trusted(), prev, rt, 8);
                    }
                    builder.ins().return_(&[value]);
                }
            }
        }
        builder.seal_all_blocks();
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
            .map_err(|err| {
                let dump = if text.is_empty() {
                    context.func.display().to_string()
                } else {
                    text.clone()
                };
                diagnostic(format!("{}: {err}\n{dump}", function.name))
            })?;
        Ok(text)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_int_binop(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: IntBinOp,
        a: Value,
        b: Value,
        both_known_small: bool,
        const_rhs: Option<i64>,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);

        // Zero-branch inline emission when both operands are statically known SmallInts
        // and the operation can never overflow or trap.
        if both_known_small {
            match op {
                IntBinOp::BitAnd => return Ok(builder.ins().band(a, b)),
                IntBinOp::BitOr => return Ok(builder.ins().bor(a, b)),
                IntBinOp::BitXor => {
                    let x = builder.ins().bxor(a, b);
                    return Ok(builder.ins().bor(x, one));
                }
                IntBinOp::Eq
                | IntBinOp::Ne
                | IntBinOp::Lt
                | IntBinOp::Le
                | IntBinOp::Gt
                | IntBinOp::Ge => {
                    let cc = match op {
                        IntBinOp::Eq => IntCC::Equal,
                        IntBinOp::Ne => IntCC::NotEqual,
                        IntBinOp::Lt => IntCC::SignedLessThan,
                        IntBinOp::Le => IntCC::SignedLessThanOrEqual,
                        IntBinOp::Gt => IntCC::SignedGreaterThan,
                        IntBinOp::Ge => IntCC::SignedGreaterThanOrEqual,
                        _ => unreachable!(),
                    };
                    let cmp = builder.ins().icmp(cc, a, b);
                    let t = builder.ins().iconst(types::I64, TAG_TRUE);
                    let f = builder.ins().iconst(types::I64, TAG_FALSE);
                    return Ok(builder.ins().select(cmp, t, f));
                }
                _ => {}
            }
        }

        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);

        if both_known_small {
            builder.ins().jump(fast_block, &[]);
        } else {
            let both_bits = builder.ins().band(a, b);
            let both_small = builder.ins().band(both_bits, one);
            builder
                .ins()
                .brif(both_small, fast_block, &[], slow_block, &[]);
        }

        builder.switch_to_block(fast_block);
        match op {
            IntBinOp::BitAnd => {
                let res = builder.ins().band(a, b);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::BitOr => {
                let res = builder.ins().bor(a, b);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::BitXor => {
                let x = builder.ins().bxor(a, b);
                let res = builder.ins().bor(x, one);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::Eq
            | IntBinOp::Ne
            | IntBinOp::Lt
            | IntBinOp::Le
            | IntBinOp::Gt
            | IntBinOp::Ge => {
                let cc = match op {
                    IntBinOp::Eq => IntCC::Equal,
                    IntBinOp::Ne => IntCC::NotEqual,
                    IntBinOp::Lt => IntCC::SignedLessThan,
                    IntBinOp::Le => IntCC::SignedLessThanOrEqual,
                    IntBinOp::Gt => IntCC::SignedGreaterThan,
                    IntBinOp::Ge => IntCC::SignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                // Tagged SmallInt `(n << 1) | 1` preserves signed two's-complement ordering.
                let cmp = builder.ins().icmp(cc, a, b);
                let t = builder.ins().iconst(types::I64, TAG_TRUE);
                let f = builder.ins().iconst(types::I64, TAG_FALSE);
                let res = builder.ins().select(cmp, t, f);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::Add => {
                let a_even = builder.ins().bxor(a, one);
                let (sum, overflow) = builder.ins().sadd_overflow(a_even, b);
                builder.ins().brif(
                    overflow,
                    slow_block,
                    &[],
                    merge_block,
                    &[BlockArg::Value(sum)],
                );
            }
            IntBinOp::Sub => {
                let b_even = builder.ins().bxor(b, one);
                let (diff, overflow) = builder.ins().ssub_overflow(a, b_even);
                builder.ins().brif(
                    overflow,
                    slow_block,
                    &[],
                    merge_block,
                    &[BlockArg::Value(diff)],
                );
            }
            IntBinOp::Mul => {
                let a_raw = builder.ins().sshr(a, one);
                let b_even = builder.ins().bxor(b, one);
                let (prod_even, overflow) = builder.ins().smul_overflow(a_raw, b_even);
                let ok_block = builder.create_block();
                builder.ins().brif(overflow, slow_block, &[], ok_block, &[]);
                builder.switch_to_block(ok_block);
                let res = builder.ins().bor(prod_even, one);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::Div => {
                if let Some(k) = const_rhs
                    && k > 0
                    && (k & (k - 1)) == 0
                {
                    if k == 1 {
                        builder.ins().jump(merge_block, &[BlockArg::Value(a)]);
                    } else {
                        let shift = i64::from(k.trailing_zeros());
                        let a_raw = builder.ins().sshr_imm_s(a, 1);
                        let sign = builder.ins().sshr_imm_s(a_raw, 63);
                        let bias = builder.ins().band_imm_s(sign, k - 1);
                        let adj = builder.ins().iadd(a_raw, bias);
                        let q = builder.ins().sshr_imm_s(adj, shift);
                        let q_even = builder.ins().ishl_imm_s(q, 1);
                        let res = builder.ins().bor_imm_s(q_even, 1);
                        builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
                    }
                } else {
                    let a_raw = builder.ins().sshr(a, one);
                    let b_raw = builder.ins().sshr(b, one);
                    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, b_raw, 0);
                    let div_block = builder.create_block();
                    builder.ins().brif(is_zero, slow_block, &[], div_block, &[]);
                    builder.switch_to_block(div_block);
                    let q = builder.ins().sdiv(a_raw, b_raw);
                    let (q_even, overflow) = builder.ins().sadd_overflow(q, q);
                    let ok_block = builder.create_block();
                    builder.ins().brif(overflow, slow_block, &[], ok_block, &[]);
                    builder.switch_to_block(ok_block);
                    let res = builder.ins().bor(q_even, one);
                    builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
                }
            }
            IntBinOp::Rem => {
                if let Some(k) = const_rhs
                    && k > 0
                    && (k & (k - 1)) == 0
                {
                    if k == 1 {
                        let zero = builder.ins().iconst(types::I64, 1);
                        builder.ins().jump(merge_block, &[BlockArg::Value(zero)]);
                    } else {
                        let shift = i64::from(k.trailing_zeros());
                        let a_raw = builder.ins().sshr_imm_s(a, 1);
                        let sign = builder.ins().sshr_imm_s(a_raw, 63);
                        let bias = builder.ins().band_imm_s(sign, k - 1);
                        let adj = builder.ins().iadd(a_raw, bias);
                        let q = builder.ins().sshr_imm_s(adj, shift);
                        let qk = builder.ins().ishl_imm_s(q, shift);
                        let r = builder.ins().isub(a_raw, qk);
                        let r_even = builder.ins().ishl_imm_s(r, 1);
                        let res = builder.ins().bor_imm_s(r_even, 1);
                        builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
                    }
                } else {
                    let a_raw = builder.ins().sshr(a, one);
                    let b_raw = builder.ins().sshr(b, one);
                    let is_zero = builder.ins().icmp_imm_s(IntCC::Equal, b_raw, 0);
                    let rem_block = builder.create_block();
                    builder.ins().brif(is_zero, slow_block, &[], rem_block, &[]);
                    builder.switch_to_block(rem_block);
                    let r = builder.ins().srem(a_raw, b_raw);
                    let r_even = builder.ins().ishl(r, one);
                    let res = builder.ins().bor(r_even, one);
                    builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
                }
            }
            IntBinOp::Shl => {
                let a_raw = builder.ins().sshr(a, one);
                let b_raw = builder.ins().sshr(b, one);
                let in_range = builder.ins().icmp_imm_s(IntCC::UnsignedLessThan, b_raw, 63);
                let shl_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_range, shl_block, &[], slow_block, &[]);
                builder.switch_to_block(shl_block);
                let shifted = builder.ins().ishl(a_raw, b_raw);
                let back = builder.ins().sshr(shifted, b_raw);
                let lossless = builder.ins().icmp(IntCC::Equal, back, a_raw);
                let check_tag_block = builder.create_block();
                builder
                    .ins()
                    .brif(lossless, check_tag_block, &[], slow_block, &[]);
                builder.switch_to_block(check_tag_block);
                let (sh_even, overflow) = builder.ins().sadd_overflow(shifted, shifted);
                let ok_block = builder.create_block();
                builder.ins().brif(overflow, slow_block, &[], ok_block, &[]);
                builder.switch_to_block(ok_block);
                let res = builder.ins().bor(sh_even, one);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntBinOp::Shr => {
                let a_raw = builder.ins().sshr(a, one);
                let b_raw = builder.ins().sshr(b, one);
                let neg = builder.ins().icmp_imm_s(IntCC::SignedLessThan, b_raw, 0);
                let shr_block = builder.create_block();
                builder.ins().brif(neg, slow_block, &[], shr_block, &[]);
                builder.switch_to_block(shr_block);
                let gt63 = builder
                    .ins()
                    .icmp_imm_s(IntCC::SignedGreaterThan, b_raw, 63);
                let c63 = builder.ins().iconst(types::I64, 63);
                let shift = builder.ins().select(gt63, c63, b_raw);
                let r = builder.ins().sshr(a_raw, shift);
                let r_even = builder.ins().ishl(r, one);
                let res = builder.ins().bor(r_even, one);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
        }

        builder.switch_to_block(slow_block);
        let fallback = self.handle(builder, op.slow_symbol(), &[rt, a, b])?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for IntBinOp"))
    }

    fn emit_int_unaryop(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: IntUnaryOp,
        a: Value,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);
        let is_small = builder.ins().band(a, one);

        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);

        builder
            .ins()
            .brif(is_small, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        match op {
            IntUnaryOp::BitNot => {
                let mask = builder.ins().iconst(types::I64, -2);
                let res = builder.ins().bxor(a, mask);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
            IntUnaryOp::Neg => {
                let zero = builder.ins().iconst(types::I64, 0);
                let a_even = builder.ins().bxor(a, one);
                let (neg_even, overflow) = builder.ins().ssub_overflow(zero, a_even);
                let ok_block = builder.create_block();
                builder.ins().brif(overflow, slow_block, &[], ok_block, &[]);
                builder.switch_to_block(ok_block);
                let res = builder.ins().bor(neg_even, one);
                builder.ins().jump(merge_block, &[BlockArg::Value(res)]);
            }
        }

        builder.switch_to_block(slow_block);
        let fallback = self.handle(builder, op.slow_symbol(), &[rt, a])?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for IntUnaryOp"))
    }

    fn emit_ptr_guard(builder: &mut FunctionBuilder<'_>, val: Value, slow_block: ir::Block) {
        let non_zero = builder.ins().icmp_imm_s(IntCC::NotEqual, val, 0);
        let low = builder.ins().band_imm_s(val, 7);
        let aligned = builder.ins().icmp_imm_s(IntCC::Equal, low, 0);
        let is_ptr = builder.ins().band(non_zero, aligned);
        let ok_block = builder.create_block();
        builder.ins().brif(is_ptr, ok_block, &[], slow_block, &[]);
        builder.switch_to_block(ok_block);
    }

    fn emit_write_barrier(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        parent: Value,
        child: Value,
    ) -> Result<()> {
        let done = builder.create_block();
        let check_child = builder.create_block();
        let check_child_young = builder.create_block();
        let slow_wb = builder.create_block();
        builder.set_cold_block(slow_wb);

        // Fast skip if parent is already young or already in the remembered set.
        let p_flags = builder.ins().load(
            types::I8,
            ir::MemFlagsData::trusted(),
            parent,
            HDR_FLAGS_OFF,
        );
        let skip_parent = builder
            .ins()
            .band_imm_s(p_flags, FLAG_YOUNG | FLAG_REMEMBERED);
        builder.ins().brif(skip_parent, done, &[], check_child, &[]);

        builder.switch_to_block(check_child);
        let non_zero = builder.ins().icmp_imm_s(IntCC::NotEqual, child, 0);
        let low = builder.ins().band_imm_s(child, 7);
        let aligned = builder.ins().icmp_imm_s(IntCC::Equal, low, 0);
        let is_ptr = builder.ins().band(non_zero, aligned);
        builder
            .ins()
            .brif(is_ptr, check_child_young, &[], done, &[]);

        builder.switch_to_block(check_child_young);
        let c_flags =
            builder
                .ins()
                .load(types::I8, ir::MemFlagsData::trusted(), child, HDR_FLAGS_OFF);
        let is_young = builder.ins().band_imm_s(c_flags, FLAG_YOUNG);
        builder.ins().brif(is_young, slow_wb, &[], done, &[]);

        builder.switch_to_block(slow_wb);
        self.native(builder, "lrt_write_barrier", &[rt, parent], None)?;
        builder.ins().jump(done, &[]);

        builder.switch_to_block(done);
        Ok(())
    }

    fn emit_unbox_f64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        val: Value,
    ) -> Result<Value> {
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::F64);
        builder.set_cold_block(slow_block);

        Self::emit_ptr_guard(builder, val, slow_block);
        let kind = builder
            .ins()
            .load(types::I8, ir::MemFlagsData::trusted(), val, HDR_KIND_OFF);
        let is_f64 = builder.ins().icmp_imm_s(IntCC::Equal, kind, KIND_F64);
        let fast_block = builder.create_block();
        builder.ins().brif(is_f64, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let loaded = builder
            .ins()
            .load(types::F64, ir::MemFlagsData::trusted(), val, F64_BITS_OFF);
        builder.ins().jump(merge_block, &[BlockArg::Value(loaded)]);

        builder.switch_to_block(slow_block);
        let fallback = self
            .native_typed(
                builder,
                "lrt_f64_unbox",
                &[types::I64, types::I64],
                &[rt, val],
                Some(types::F64),
            )?
            .ok_or_else(|| diagnostic("lrt_f64_unbox must return f64"))?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for UnboxF64"))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_inline_runtime(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        name: &str,
        args: &[Value],
        normal_block: ir::Block,
        unwind_block: ir::Block,
        keep_result: bool,
    ) -> Result<bool> {
        let emit_normal = |builder: &mut FunctionBuilder<'_>, val: Value| {
            let jump_args = if keep_result {
                vec![BlockArg::Value(val)]
            } else {
                Vec::new()
            };
            builder.ins().jump(normal_block, &jump_args);
        };
        let emit_slow_finish = |builder: &mut FunctionBuilder<'_>, out: Value| {
            let flag = builder
                .ins()
                .load(types::I8, ir::MemFlagsData::trusted(), rt, 0);
            let jump_args = if keep_result {
                vec![BlockArg::Value(out)]
            } else {
                Vec::new()
            };
            builder.set_cold_block(unwind_block);
            builder
                .ins()
                .brif(flag, unwind_block, &[], normal_block, &jump_args);
        };
        let guard_no_drafts = |builder: &mut FunctionBuilder<'_>, slow_block: ir::Block| {
            let has_drafts = builder.ins().load(
                types::I8,
                ir::MemFlagsData::trusted(),
                rt,
                RT_HAS_DRAFTS_OFF,
            );
            let ok = builder.create_block();
            builder.ins().brif(has_drafts, slow_block, &[], ok, &[]);
            builder.switch_to_block(ok);
        };
        let guard_kind = |builder: &mut FunctionBuilder<'_>,
                          obj: Value,
                          expected: i64,
                          slow_block: ir::Block| {
            let kind =
                builder
                    .ins()
                    .load(types::I8, ir::MemFlagsData::trusted(), obj, HDR_KIND_OFF);
            let is_kind = builder.ins().icmp_imm_s(IntCC::Equal, kind, expected);
            let ok = builder.create_block();
            builder.ins().brif(is_kind, ok, &[], slow_block, &[]);
            builder.switch_to_block(ok);
        };

        match (name, args) {
            ("lrt_record_get_f64", &[target, idx]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, target, slow_block);
                guard_kind(builder, target, KIND_RECORD, slow_block);
                let len = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    target,
                    REC_LEN_OFF,
                );
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let addr = builder.ins().iadd(target, byte_off);
                let loaded = builder.ins().load(
                    types::F64,
                    ir::MemFlagsData::trusted(),
                    addr,
                    REC_FIELDS_OFF,
                );
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                let out = self
                    .native_typed(
                        builder,
                        name,
                        &[types::I64, types::I64, types::I64],
                        &[rt, target, idx],
                        Some(types::F64),
                    )?
                    .ok_or_else(|| diagnostic("lrt_record_get_f64 missing return"))?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_record_set_f64", &[target, idx, val]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, target, slow_block);
                guard_kind(builder, target, KIND_RECORD, slow_block);
                let len = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    target,
                    REC_LEN_OFF,
                );
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let addr = builder.ins().iadd(target, byte_off);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, addr, REC_FIELDS_OFF);
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                let out = self
                    .native_typed(
                        builder,
                        name,
                        &[types::I64, types::I64, types::I64, types::F64],
                        &[rt, target, idx, val],
                        Some(types::I64),
                    )?
                    .ok_or_else(|| diagnostic("lrt_record_set_f64 missing return"))?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_record_get", &[target, idx]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, target, slow_block);
                guard_kind(builder, target, KIND_RECORD, slow_block);
                let len = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    target,
                    REC_LEN_OFF,
                );
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let addr = builder.ins().iadd(target, byte_off);
                let loaded = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    addr,
                    REC_FIELDS_OFF,
                );
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, target, idx])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_record_set", &[target, idx, val]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, target, slow_block);
                guard_kind(builder, target, KIND_RECORD, slow_block);
                let len = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    target,
                    REC_LEN_OFF,
                );
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let addr = builder.ins().iadd(target, byte_off);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, addr, REC_FIELDS_OFF);
                self.emit_write_barrier(builder, rt, target, val)?;
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, target, idx, val])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_f64_array_get", &[arr, key]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                let is_small = builder.ins().band_imm_s(key, 1);
                let check_arr = builder.create_block();
                builder
                    .ins()
                    .brif(is_small, check_arr, &[], slow_block, &[]);
                builder.switch_to_block(check_arr);
                Self::emit_ptr_guard(builder, arr, slow_block);
                guard_kind(builder, arr, KIND_FLOAT_ARRAY, slow_block);
                let idx = builder.ins().sshr_imm_s(key, 1);
                let len =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_LEN_OFF);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let ptr =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let elem_addr = builder.ins().iadd(ptr, byte_off);
                let loaded =
                    builder
                        .ins()
                        .load(types::F64, ir::MemFlagsData::trusted(), elem_addr, 0);
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                let out = self
                    .native_typed(
                        builder,
                        name,
                        &[types::I64, types::I64, types::I64],
                        &[rt, arr, key],
                        Some(types::F64),
                    )?
                    .ok_or_else(|| diagnostic("lrt_f64_array_get missing return"))?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_f64_array_set", &[arr, key, val]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                let is_small = builder.ins().band_imm_s(key, 1);
                let check_arr = builder.create_block();
                builder
                    .ins()
                    .brif(is_small, check_arr, &[], slow_block, &[]);
                builder.switch_to_block(check_arr);
                Self::emit_ptr_guard(builder, arr, slow_block);
                guard_kind(builder, arr, KIND_FLOAT_ARRAY, slow_block);
                let idx = builder.ins().sshr_imm_s(key, 1);
                let len =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_LEN_OFF);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let ptr =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let elem_addr = builder.ins().iadd(ptr, byte_off);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, elem_addr, 0);
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                let out = self
                    .native_typed(
                        builder,
                        name,
                        &[types::I64, types::I64, types::I64, types::F64],
                        &[rt, arr, key, val],
                        Some(types::I64),
                    )?
                    .ok_or_else(|| diagnostic("lrt_f64_array_set missing return"))?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_array_get", &[arr, key]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                let is_small = builder.ins().band_imm_s(key, 1);
                let check_arr = builder.create_block();
                builder
                    .ins()
                    .brif(is_small, check_arr, &[], slow_block, &[]);
                builder.switch_to_block(check_arr);
                Self::emit_ptr_guard(builder, arr, slow_block);
                guard_kind(builder, arr, KIND_ARRAY, slow_block);
                let idx = builder.ins().sshr_imm_s(key, 1);
                let len =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_LEN_OFF);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let ptr =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let elem_addr = builder.ins().iadd(ptr, byte_off);
                let loaded =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), elem_addr, 0);
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, arr, key])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_array_set", &[arr, key, val]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                let is_small = builder.ins().band_imm_s(key, 1);
                let check_arr = builder.create_block();
                builder
                    .ins()
                    .brif(is_small, check_arr, &[], slow_block, &[]);
                builder.switch_to_block(check_arr);
                Self::emit_ptr_guard(builder, arr, slow_block);
                guard_kind(builder, arr, KIND_ARRAY, slow_block);
                let idx = builder.ins().sshr_imm_s(key, 1);
                let len =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_LEN_OFF);
                let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(in_bounds, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let ptr =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
                let byte_off = builder.ins().ishl_imm_s(idx, 3);
                let elem_addr = builder.ins().iadd(ptr, byte_off);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, elem_addr, 0);
                self.emit_write_barrier(builder, rt, arr, val)?;
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, arr, key, val])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_is_tag_id", &[obj, expected]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, obj, slow_block);
                let kind =
                    builder
                        .ins()
                        .load(types::I8, ir::MemFlagsData::trusted(), obj, HDR_KIND_OFF);
                let is_fast_tag =
                    builder
                        .ins()
                        .icmp_imm_s(IntCC::UnsignedLessThanOrEqual, kind, KIND_TAG2);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(is_fast_tag, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let tag32 =
                    builder
                        .ins()
                        .load(types::I32, ir::MemFlagsData::trusted(), obj, HDR_AUX_OFF);
                let tag64 = builder.ins().uextend(types::I64, tag32);
                let eq = builder.ins().icmp(IntCC::Equal, tag64, expected);
                let t = builder.ins().iconst(types::I64, TAG_TRUE);
                let f = builder.ins().iconst(types::I64, TAG_FALSE);
                let res = builder.ins().select(eq, t, f);
                emit_normal(builder, res);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, obj, expected])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_len", &[obj]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                Self::emit_ptr_guard(builder, obj, slow_block);
                let kind =
                    builder
                        .ins()
                        .load(types::I8, ir::MemFlagsData::trusted(), obj, HDR_KIND_OFF);
                let is_arr = builder.ins().icmp_imm_s(IntCC::Equal, kind, KIND_ARRAY);
                let is_farr = builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, kind, KIND_FLOAT_ARRAY);
                let ok_kind = builder.ins().bor(is_arr, is_farr);
                let fast_block = builder.create_block();
                builder
                    .ins()
                    .brif(ok_kind, fast_block, &[], slow_block, &[]);
                builder.switch_to_block(fast_block);
                let len =
                    builder
                        .ins()
                        .load(types::I64, ir::MemFlagsData::trusted(), obj, ARR_LEN_OFF);
                let sh = builder.ins().ishl_imm_s(len, 1);
                let tagged = builder.ins().bor_imm_s(sh, 1);
                emit_normal(builder, tagged);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, obj])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            ("lrt_load", &[obj, key]) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                guard_no_drafts(builder, slow_block);
                let is_small = builder.ins().band_imm_s(key, 1);
                let check_obj = builder.create_block();
                builder
                    .ins()
                    .brif(is_small, check_obj, &[], slow_block, &[]);
                builder.switch_to_block(check_obj);
                Self::emit_ptr_guard(builder, obj, slow_block);
                let kind =
                    builder
                        .ins()
                        .load(types::I8, ir::MemFlagsData::trusted(), obj, HDR_KIND_OFF);
                let is_tag2 = builder.ins().icmp_imm_s(IntCC::Equal, kind, KIND_TAG2);
                let tag2_block = builder.create_block();
                let check_tag1 = builder.create_block();
                builder
                    .ins()
                    .brif(is_tag2, tag2_block, &[], check_tag1, &[]);

                builder.switch_to_block(tag2_block);
                let idx = builder.ins().sshr_imm_s(key, 1);
                let lt2 = builder.ins().icmp_imm_s(IntCC::UnsignedLessThan, idx, 2);
                let load_tag2 = builder.create_block();
                builder.ins().brif(lt2, load_tag2, &[], slow_block, &[]);
                builder.switch_to_block(load_tag2);
                let off = builder.ins().ishl_imm_s(idx, 3);
                let addr = builder.ins().iadd(obj, off);
                let val = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    addr,
                    TAG_PAYLOAD_OFF,
                );
                emit_normal(builder, val);

                builder.switch_to_block(check_tag1);
                let is_tag1 = builder.ins().icmp_imm_s(IntCC::Equal, kind, KIND_TAG1);
                let idx0 = builder.ins().icmp_imm_s(IntCC::Equal, key, 1); // SmallInt(0) == 1
                let ok_tag1 = builder.ins().band(is_tag1, idx0);
                let load_tag1 = builder.create_block();
                builder.ins().brif(ok_tag1, load_tag1, &[], slow_block, &[]);
                builder.switch_to_block(load_tag1);
                let val = builder.ins().load(
                    types::I64,
                    ir::MemFlagsData::trusted(),
                    obj,
                    TAG_PAYLOAD_OFF,
                );
                emit_normal(builder, val);

                builder.switch_to_block(slow_block);
                let out = self.handle(builder, name, &[rt, obj, key])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn emit_int_to_f64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        a: Value,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);
        let is_small = builder.ins().band(a, one);

        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::F64);
        builder.set_cold_block(slow_block);

        builder
            .ins()
            .brif(is_small, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let untagged = builder.ins().sshr(a, one);
        let fast = builder.ins().fcvt_from_sint(types::F64, untagged);
        builder.ins().jump(merge_block, &[BlockArg::Value(fast)]);

        builder.switch_to_block(slow_block);
        let fallback = self
            .native_typed(
                builder,
                "lrt_to_f64_raw",
                &[types::I64, types::I64],
                &[rt, a],
                Some(types::F64),
            )?
            .ok_or_else(|| diagnostic("lrt_to_f64_raw must return f64"))?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for IntToF64"))
    }

    fn instruction(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        instruction: &Instruction,
    ) -> Result<Value> {
        match instruction {
            Instruction::Environment
            | Instruction::StackLoad(_)
            | Instruction::StackStore { .. }
            | Instruction::IntBinOp { .. }
            | Instruction::IntUnaryOp { .. }
            | Instruction::BoolNot(_)
            | Instruction::EqConst { .. }
            | Instruction::FloatConst(_)
            | Instruction::BoxF64(_)
            | Instruction::UnboxF64(_)
            | Instruction::BitcastF64ToU64(_)
            | Instruction::FloatBinOp { .. }
            | Instruction::FloatCmp { .. }
            | Instruction::FloatUnaryOp { .. }
            | Instruction::IntToF64(_) => Err(diagnostic("missing native incoming parameter")),
            Instruction::ConstSmallInt(number) => {
                let tagged = (u64::from_ne_bytes(number.to_ne_bytes()) << 1) | 1;
                Ok(builder
                    .ins()
                    .iconst(types::I64, i64::from_ne_bytes(tagged.to_ne_bytes())))
            }
            Instruction::FunctionAddress(id) => {
                let fun = self
                    .module
                    .declare_func_in_func(self.function_id(*id)?, builder.func);
                Ok(builder.ins().func_addr(types::I64, fun))
            }
            Instruction::Handle(value) | Instruction::RawU64(value) => Ok(builder
                .ins()
                .iconst(types::I64, i64::from_ne_bytes(value.to_ne_bytes()))),
            Instruction::Float(bits) => {
                let bits = builder
                    .ins()
                    .iconst(types::I64, i64::from_ne_bytes(bits.to_ne_bytes()));
                self.handle(builder, "lrt_f64_literal", &[rt, bits])
            }
            Instruction::StaticText(blob_id) | Instruction::StaticBytes(blob_id) => {
                let name = match instruction {
                    Instruction::StaticText(_) => "lrt_static_string",
                    _ => "lrt_static_bytes",
                };
                let (id, byte_len) = self
                    .rodata_ids
                    .get(*blob_id)
                    .copied()
                    .ok_or_else(|| diagnostic(format!("invalid rodata blob id {blob_id}")))?;
                let global = self.module.declare_data_in_func(id, builder.func);
                let addr = builder.ins().symbol_value(types::I64, global);
                let len = number(builder, byte_len)?;
                self.handle(builder, name, &[rt, addr, len])
            }
            Instruction::Integer(data) | Instruction::Text(data) | Instruction::Bytes(data) => {
                let name = match instruction {
                    Instruction::Integer(_) => "lrt_int_literal",
                    Instruction::Text(_) => "lrt_string",
                    _ => "lrt_bytes",
                };
                let id = if let Some(&cached) = self.data_pool.get(data) {
                    cached
                } else {
                    let id = self
                        .module
                        .declare_anonymous_data(false, false)
                        .map_err(diagnostic)?;
                    let mut description = DataDescription::new();
                    description.define(if data.is_empty() {
                        Box::new([0])
                    } else {
                        data.clone()
                    });
                    self.module
                        .define_data(id, &description)
                        .map_err(diagnostic)?;
                    self.data_pool.insert(data.clone(), id);
                    id
                };
                let global = self.module.declare_data_in_func(id, builder.func);
                let addr = builder.ins().symbol_value(types::I64, global);
                let len = number(builder, data.len())?;
                self.handle(builder, name, &[rt, addr, len])
            }
        }
    }
}
