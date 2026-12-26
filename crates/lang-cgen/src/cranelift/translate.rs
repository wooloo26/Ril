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
use lang_abi::ops::{AbiTy, RuntimeOp};
use lang_mir::{
    BitUnaryOp, BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Instruction, IntBinOp, IntUnaryOp,
    MirTy, Register, StackArrayElem, Target, Terminator, WrapBinOp,
};

use super::{
    MirToClifTranslator, Result, TAG_FALSE, TAG_TRUE, TAG_UNIT,
    abi::{number, reg},
    diagnostic,
    liveness::{
        ColdSite, RootLayout, SlotLoc, emit_cold_spills, reachable, store_root, target_can_unwind,
    },
};

// Fixed `#[repr(C)]` layout constants sourced from `lang-abi` (verified in `lang-rt`).
const RT_HAS_DRAFTS_OFF: i32 = lang_abi::layout::RT_HAS_DRAFTS_OFF as i32;
const HDR_KIND_OFF: i32 = lang_abi::layout::HDR_KIND_OFF as i32;
const HDR_FLAGS_OFF: i32 = lang_abi::layout::HDR_FLAGS_OFF as i32;
const HDR_AUX_OFF: i32 = lang_abi::layout::HDR_AUX_OFF as i32;
const FLAG_YOUNG: i64 = lang_abi::heap::FLAG_YOUNG as i64;
const FLAG_REMEMBERED: i64 = lang_abi::heap::FLAG_REMEMBERED as i64;
const FLAG_NON_GC: i64 = lang_abi::heap::FLAG_NON_GC as i64;
const F64_BITS_OFF: i32 = lang_abi::layout::F64_BITS_OFF as i32;
const TAG_PAYLOAD_OFF: i32 = lang_abi::layout::TAG_PAYLOAD_OFF as i32;
const REC_LEN_OFF: i32 = lang_abi::layout::REC_LEN_OFF as i32;
const REC_FIELDS_OFF: i32 = lang_abi::layout::REC_FIELDS_OFF as i32;
const ARR_PTR_OFF: i32 = lang_abi::layout::ARR_PTR_OFF as i32;
const ARR_LEN_OFF: i32 = lang_abi::layout::ARR_LEN_OFF as i32;
const SYS_BUF_PTR_OFF: i32 = lang_abi::layout::SYS_BUF_PTR_OFF as i32;
const SYS_BUF_LEN_OFF: i32 = lang_abi::layout::SYS_BUF_LEN_OFF as i32;

const KIND_TAG1: i64 = lang_abi::heap::KIND_TAG1 as i64;
const KIND_TAG2: i64 = lang_abi::heap::KIND_TAG2 as i64;
const KIND_F64: i64 = lang_abi::heap::KIND_F64 as i64;
const KIND_RECORD: i64 = lang_abi::heap::KIND_RECORD as i64;
const KIND_ARRAY: i64 = lang_abi::heap::KIND_ARRAY as i64;
const KIND_FLOAT_ARRAY: i64 = lang_abi::heap::KIND_FLOAT_ARRAY as i64;
const KIND_PACKED_ARRAY: i64 = lang_abi::heap::KIND_PACKED_ARRAY as i64;
const SMALL_INT_MAX: i64 = lang_abi::value::SMALL_INT_MAX;

impl<M: Module> MirToClifTranslator<'_, M> {
    pub(super) fn translate(
        &mut self,
        id: FuncId,
        function: &lang_mir::Function,
    ) -> Result<String> {
        let mut context = self.module.make_context();
        context.func.signature = self.mir_function_signature(function);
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
        let root_layout =
            RootLayout::build(function, &order, &self.fn_nounwind, &self.fn_may_alloc);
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
        let raw_frame = if root_layout.raw_slots > 0 {
            let bytes = u32::try_from(root_layout.raw_slots * 8).map_err(diagnostic)?;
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
                    let param_ty = match function.reg_types.get(register.0) {
                        Some(MirTy::RawF64) => types::F64,
                        Some(MirTy::RawF32) => types::F32,
                        _ => types::I64,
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
            for (inst_idx, (result, instruction)) in source.instructions.iter().enumerate() {
                match instruction {
                    Instruction::StackLoad(slot) => {
                        let value = match root_layout.stack_loc(*slot)? {
                            SlotLoc::Gc(offset) => {
                                let frame = root_frame.ok_or_else(|| {
                                    diagnostic("missing root frame for MIR stack slot")
                                })?;
                                builder
                                    .ins()
                                    .stack_load(types::I64, types::I64, frame, offset)
                            }
                            SlotLoc::Raw(offset, ty) => {
                                let frame = raw_frame.ok_or_else(|| {
                                    diagnostic("missing raw frame for MIR stack slot")
                                })?;
                                builder.ins().stack_load(types::I64, ty, frame, offset)
                            }
                        };
                        registers.insert(*result, value);
                        store_root(&mut builder, root_frame, &root_layout, *result, value);
                    }
                    Instruction::StackStore { slot, value } => {
                        let value = reg(&registers, *value)?;
                        match root_layout.stack_loc(*slot)? {
                            SlotLoc::Gc(offset) => {
                                let frame = root_frame.ok_or_else(|| {
                                    diagnostic("missing root frame for MIR stack slot")
                                })?;
                                builder.ins().stack_store(types::I64, value, frame, offset);
                            }
                            SlotLoc::Raw(offset, _ty) => {
                                let frame = raw_frame.ok_or_else(|| {
                                    diagnostic("missing raw frame for MIR stack slot")
                                })?;
                                builder.ins().stack_store(types::I64, value, frame, offset);
                            }
                        }
                        let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                        registers.insert(*result, unit);
                    }
                    Instruction::StackArrayInit { count, elem } => {
                        const RAW_VEC_HDR_BYTES: usize = 40;
                        let raw_data_bytes = (*count).max(1) * elem.elem_bytes();
                        let aligned_data_bytes = (raw_data_bytes + 7) & !7;
                        let bytes = u32::try_from(RAW_VEC_HDR_BYTES + aligned_data_bytes)
                            .map_err(diagnostic)?;
                        let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                            ir::StackSlotKind::ExplicitSlot,
                            bytes,
                            3,
                        ));
                        let slot_addr = builder.ins().stack_addr(types::I64, slot, 0);
                        let data_addr =
                            builder
                                .ins()
                                .stack_addr(types::I64, slot, RAW_VEC_HDR_BYTES as i32);
                        let zero64 = builder.ins().iconst(types::I64, 0);
                        let (kind_byte, aux_word) = match elem {
                            StackArrayElem::Value => (KIND_ARRAY, 0i64),
                            StackArrayElem::F64 => (KIND_FLOAT_ARRAY, 0i64),
                            other => (
                                KIND_PACKED_ARRAY,
                                i64::from(
                                    other.packed_kind().unwrap_or(lang_abi::heap::PACKED_U64),
                                ),
                            ),
                        };
                        let meta_word = (kind_byte & 0xFF)
                            | ((i64::from(lang_abi::heap::FLAG_NON_GC) & 0xFF) << 8)
                            | ((aux_word & 0xFFFF_FFFF) << 32);
                        let meta_val = builder.ins().iconst(types::I64, meta_word);
                        let len_val = builder
                            .ins()
                            .iconst(types::I64, i64::try_from(*count).map_err(diagnostic)?);
                        builder.ins().stack_store(
                            types::I64,
                            zero64,
                            slot,
                            lang_abi::layout::HDR_NEXT_OFF as i32,
                        );
                        builder.ins().stack_store(
                            types::I64,
                            meta_val,
                            slot,
                            lang_abi::layout::HDR_KIND_OFF as i32,
                        );
                        builder
                            .ins()
                            .stack_store(types::I64, data_addr, slot, ARR_PTR_OFF);
                        builder
                            .ins()
                            .stack_store(types::I64, len_val, slot, ARR_LEN_OFF);
                        builder.ins().stack_store(
                            types::I64,
                            len_val,
                            slot,
                            lang_abi::layout::ARR_CAP_OFF as i32,
                        );
                        registers.insert(*result, slot_addr);
                        store_root(&mut builder, root_frame, &root_layout, *result, slot_addr);
                    }
                    Instruction::StackCompositeInit {
                        kind,
                        len,
                        aux,
                        ptr_mask,
                    } => {
                        let has_nested = *ptr_mask != 0;
                        let hdr_off: i32 = if has_nested { 8 } else { 0 };
                        let (kind_byte, node_bytes, write_len) = match kind {
                            lang_mir::StackCompositeKind::Record => {
                                (lang_abi::heap::KIND_RECORD, 24 + len * 8, true)
                            }
                            lang_mir::StackCompositeKind::Tuple => {
                                (lang_abi::heap::KIND_TUPLE, 24 + len * 8, true)
                            }
                            lang_mir::StackCompositeKind::Tag => match len {
                                1 => (lang_abi::heap::KIND_TAG1, 24, false),
                                2 => (lang_abi::heap::KIND_TAG2, 32, false),
                                _ => (lang_abi::heap::KIND_TAG_N, 24 + len * 8, true),
                            },
                        };
                        let total_bytes =
                            u32::try_from((hdr_off as usize) + node_bytes).map_err(diagnostic)?;
                        let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                            ir::StackSlotKind::ExplicitSlot,
                            total_bytes,
                            3,
                        ));
                        if has_nested {
                            let mask_val = builder.ins().iconst(types::I64, *ptr_mask as i64);
                            builder.ins().stack_store(types::I64, mask_val, slot, 0);
                        }
                        let zero64 = builder.ins().iconst(types::I64, 0);
                        let flags = lang_abi::heap::FLAG_NON_GC
                            | if has_nested {
                                lang_abi::heap::FLAG_HAS_NESTED_PTRS
                            } else {
                                0
                            };
                        let meta_word = i64::from(kind_byte)
                            | (i64::from(flags) << 8)
                            | (i64::from(*aux) << 32);
                        let meta_val = builder.ins().iconst(types::I64, meta_word);
                        builder.ins().stack_store(
                            types::I64,
                            zero64,
                            slot,
                            hdr_off + lang_abi::layout::HDR_NEXT_OFF as i32,
                        );
                        builder.ins().stack_store(
                            types::I64,
                            meta_val,
                            slot,
                            hdr_off + lang_abi::layout::HDR_KIND_OFF as i32,
                        );
                        if write_len {
                            let len_val = builder
                                .ins()
                                .iconst(types::I64, i64::try_from(*len).map_err(diagnostic)?);
                            builder.ins().stack_store(
                                types::I64,
                                len_val,
                                slot,
                                hdr_off + lang_abi::layout::REC_LEN_OFF as i32,
                            );
                        }
                        let obj_addr = builder.ins().stack_addr(types::I64, slot, hdr_off);
                        registers.insert(*result, obj_addr);
                        store_root(&mut builder, root_frame, &root_layout, *result, obj_addr);
                    }
                    Instruction::StackSretBuf(bytes) => {
                        let sz = (*bytes).max(8);
                        let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                            ir::StackSlotKind::ExplicitSlot,
                            sz,
                            3,
                        ));
                        let addr = builder.ins().stack_addr(types::I64, slot, 0);
                        registers.insert(*result, addr);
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
                        let result_known_small =
                            function.reg_types.get(result.0) == Some(&MirTy::SmallInt);
                        let const_rhs = small_consts.get(right).copied();
                        let cold_spills = root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                        let value = self.emit_int_binop(
                            &mut builder,
                            rt,
                            *op,
                            a,
                            b,
                            both_known_small,
                            result_known_small,
                            const_rhs,
                            root_frame,
                            cold_spills,
                            &registers,
                        )?;
                        registers.insert(*result, value);
                        store_root(&mut builder, root_frame, &root_layout, *result, value);
                    }
                    Instruction::IntUnaryOp { op, value } => {
                        let a = reg(&registers, *value)?;
                        let arg_known_small =
                            function.reg_types.get(value.0) == Some(&MirTy::SmallInt);
                        let result_known_small =
                            function.reg_types.get(result.0) == Some(&MirTy::SmallInt);
                        let cold_spills = root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                        let out = self.emit_int_unaryop(
                            &mut builder,
                            rt,
                            *op,
                            a,
                            arg_known_small,
                            result_known_small,
                            root_frame,
                            cold_spills,
                            &registers,
                        )?;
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
                        if self.use_nogc || function.mem_policy.is_hard_nogc() {
                            let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                                ir::StackSlotKind::ExplicitSlot,
                                24,
                                3,
                            ));
                            let addr = builder.ins().stack_addr(types::I64, slot, 0);
                            let zero64 = builder.ins().iconst(types::I64, 0);
                            let hdr_meta =
                                (KIND_F64 as u64) | ((lang_abi::heap::FLAG_NON_GC as u64) << 8);
                            let meta_val = builder.ins().iconst(types::I64, hdr_meta as i64);
                            builder.ins().stack_store(types::I64, zero64, slot, 0);
                            builder.ins().stack_store(types::I64, meta_val, slot, 8);
                            builder.ins().stack_store(types::I64, bits, slot, 16);
                            registers.insert(*result, addr);
                        } else {
                            let boxed =
                                self.handle(&mut builder, "lrt_f64_literal", &[rt, bits])?;
                            registers.insert(*result, boxed);
                            store_root(&mut builder, root_frame, &root_layout, *result, boxed);
                        }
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
                    Instruction::BitcastU64ToF64(value) => {
                        let v = reg(&registers, *value)?;
                        let f = builder
                            .ins()
                            .bitcast(types::F64, ir::MemFlagsData::new(), v);
                        registers.insert(*result, f);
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
                        let out = match function.reg_types.get(value.0).copied() {
                            Some(MirTy::IntU64) => builder.ins().fcvt_from_uint(types::F64, a),
                            Some(MirTy::IntI64) => builder.ins().fcvt_from_sint(types::F64, a),
                            Some(MirTy::SmallInt) => {
                                self.emit_int_to_f64(&mut builder, rt, a, true)?
                            }
                            _ => self.emit_int_to_f64(&mut builder, rt, a, false)?,
                        };
                        registers.insert(*result, out);
                    }
                    Instruction::F32Const(bits) => {
                        let val = builder.ins().f32const(f32::from_bits(*bits));
                        registers.insert(*result, val);
                    }
                    Instruction::BoxF32(value) => {
                        let a = reg(&registers, *value)?;
                        let bits32 = builder
                            .ins()
                            .bitcast(types::I32, ir::MemFlagsData::new(), a);
                        let bits64 = builder.ins().uextend(types::I64, bits32);
                        let shifted = builder.ins().ishl_imm_s(bits64, 32);
                        let tagged = builder
                            .ins()
                            .bor_imm_s(shifted, lang_abi::value::TAG_F32 as i64);
                        registers.insert(*result, tagged);
                    }
                    Instruction::UnboxF32(value) => {
                        let a = reg(&registers, *value)?;
                        let shifted = builder.ins().ushr_imm_s(a, 32);
                        let bits32 = builder.ins().ireduce(types::I32, shifted);
                        let out =
                            builder
                                .ins()
                                .bitcast(types::F32, ir::MemFlagsData::new(), bits32);
                        registers.insert(*result, out);
                    }
                    Instruction::F32BinOp { op, left, right } => {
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
                    Instruction::F32Cmp { op, left, right } => {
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
                    Instruction::F32UnaryOp { op, value } => {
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
                    Instruction::IntToF32(value) => {
                        let a = reg(&registers, *value)?;
                        let out = match function.reg_types.get(value.0).copied() {
                            Some(MirTy::IntU64) => builder.ins().fcvt_from_uint(types::F32, a),
                            Some(MirTy::IntI64) => builder.ins().fcvt_from_sint(types::F32, a),
                            Some(MirTy::SmallInt) => {
                                self.emit_int_to_f32(&mut builder, rt, a, true)?
                            }
                            _ => self.emit_int_to_f32(&mut builder, rt, a, false)?,
                        };
                        registers.insert(*result, out);
                    }
                    Instruction::F32ToF64(value) => {
                        let a = reg(&registers, *value)?;
                        let out = builder.ins().fpromote(types::F64, a);
                        registers.insert(*result, out);
                    }
                    Instruction::F64ToF32(value) => {
                        let a = reg(&registers, *value)?;
                        let out = builder.ins().fdemote(types::F32, a);
                        registers.insert(*result, out);
                    }
                    Instruction::BitcastF32ToU32(value) => {
                        let a = reg(&registers, *value)?;
                        let bits32 = builder
                            .ins()
                            .bitcast(types::I32, ir::MemFlagsData::new(), a);
                        let bits64 = builder.ins().uextend(types::I64, bits32);
                        registers.insert(*result, bits64);
                    }
                    Instruction::BitcastU32ToF32(value) => {
                        let a = reg(&registers, *value)?;
                        let bits32 = builder.ins().ireduce(types::I32, a);
                        let out =
                            builder
                                .ins()
                                .bitcast(types::F32, ir::MemFlagsData::new(), bits32);
                        registers.insert(*result, out);
                    }
                    Instruction::ConstU64(n) => {
                        let val = builder
                            .ins()
                            .iconst(types::I64, i64::from_ne_bytes(n.to_ne_bytes()));
                        registers.insert(*result, val);
                    }
                    Instruction::ConstI64(n) => {
                        let val = builder.ins().iconst(types::I64, *n);
                        registers.insert(*result, val);
                    }
                    Instruction::U64ToSmallInt(value) | Instruction::I64ToSmallInt(value) => {
                        let v = reg(&registers, *value)?;
                        let sh = builder.ins().ishl_imm_s(v, 1);
                        let tagged = builder.ins().bor_imm_s(sh, 1);
                        registers.insert(*result, tagged);
                    }
                    Instruction::BoxU64(value) => {
                        let v = reg(&registers, *value)?;
                        let cold_spills = root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                        let boxed = self.emit_box_u64(
                            &mut builder,
                            rt,
                            v,
                            root_frame,
                            cold_spills,
                            &registers,
                        )?;
                        registers.insert(*result, boxed);
                        store_root(&mut builder, root_frame, &root_layout, *result, boxed);
                    }
                    Instruction::BoxI64(value) => {
                        let v = reg(&registers, *value)?;
                        let cold_spills = root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                        let boxed = self.emit_box_i64(
                            &mut builder,
                            rt,
                            v,
                            root_frame,
                            cold_spills,
                            &registers,
                        )?;
                        registers.insert(*result, boxed);
                        store_root(&mut builder, root_frame, &root_layout, *result, boxed);
                    }
                    Instruction::UnboxU64(value) => {
                        let v = reg(&registers, *value)?;
                        let arg_small = function.reg_types.get(value.0) == Some(&MirTy::SmallInt);
                        let out = self.emit_unbox_int64(&mut builder, rt, v, arg_small, false)?;
                        registers.insert(*result, out);
                    }
                    Instruction::UnboxI64(value) => {
                        let v = reg(&registers, *value)?;
                        let arg_small = function.reg_types.get(value.0) == Some(&MirTy::SmallInt);
                        let out = self.emit_unbox_int64(&mut builder, rt, v, arg_small, true)?;
                        registers.insert(*result, out);
                    }
                    Instruction::U64BinOp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let out = Self::emit_u64_binop(&mut builder, *op, a, b);
                        registers.insert(*result, out);
                    }
                    Instruction::I64BinOp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let out = Self::emit_i64_binop(&mut builder, *op, a, b);
                        registers.insert(*result, out);
                    }
                    Instruction::I64Neg(value) => {
                        let a = reg(&registers, *value)?;
                        let out = builder.ins().ineg(a);
                        registers.insert(*result, out);
                    }
                    Instruction::U64WrapOp { op, left, right } => {
                        let a = reg(&registers, *left)?;
                        let b = reg(&registers, *right)?;
                        let out = Self::emit_u64_wrap_op(&mut builder, *op, a, b);
                        registers.insert(*result, out);
                    }
                    Instruction::U64BitUnary { op, value } => {
                        let a = reg(&registers, *value)?;
                        let out = Self::emit_u64_bit_unary(&mut builder, *op, a);
                        registers.insert(*result, out);
                    }
                    Instruction::RuntimeCall { op, arguments } => {
                        let args: Vec<Value> = arguments
                            .iter()
                            .map(|r| reg(&registers, *r))
                            .collect::<Result<_>>()?;
                        let out = match (*op, args.as_slice(), arguments.as_slice()) {
                            (RuntimeOp::IsTagId, [obj, expected], _) => {
                                self.emit_inline_is_tag_id(&mut builder, rt, *obj, *expected)?
                            }
                            (RuntimeOp::SysBufLen, [handle], _) => {
                                Self::emit_inline_sys_buf_len(&mut builder, *handle)
                            }
                            (RuntimeOp::SysBufGetF64, [handle, idx], _) => {
                                Self::emit_inline_sys_buf_get_f64(&mut builder, *handle, *idx)
                            }
                            (RuntimeOp::SysBufSetF64, [handle, idx, val], _) => {
                                Self::emit_inline_sys_buf_set_f64(&mut builder, *handle, *idx, *val)
                            }
                            (
                                RuntimeOp::ArrayGetProved
                                | RuntimeOp::F64ArrayGetProved
                                | RuntimeOp::Raw64ArrayGetProved,
                                [arr, key],
                                [_, key_reg],
                            ) => {
                                let key_small =
                                    function.reg_types.get(key_reg.0) == Some(&MirTy::SmallInt);
                                let cold_spills =
                                    root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                                self.emit_inline_array_get_proved(
                                    &mut builder,
                                    rt,
                                    *op,
                                    *arr,
                                    *key,
                                    key_small,
                                    root_frame,
                                    cold_spills,
                                    &registers,
                                )?
                            }
                            (
                                RuntimeOp::ArraySetProved
                                | RuntimeOp::F64ArraySetProved
                                | RuntimeOp::Raw64ArraySetProved,
                                [arr, key, val],
                                [_, key_reg, val_reg],
                            ) => {
                                let key_small =
                                    function.reg_types.get(key_reg.0) == Some(&MirTy::SmallInt);
                                let val_is_scalar = matches!(
                                    function.reg_types.get(val_reg.0),
                                    Some(
                                        MirTy::SmallInt
                                            | MirTy::Bool
                                            | MirTy::Unit
                                            | MirTy::RawU64
                                            | MirTy::F32
                                            | MirTy::RawF32
                                            | MirTy::RawF64
                                            | MirTy::IntU64
                                            | MirTy::IntI64
                                    )
                                );
                                let cold_spills =
                                    root_layout.cold_spills(ColdSite::Inst(id, inst_idx));
                                self.emit_inline_array_set_proved(
                                    &mut builder,
                                    rt,
                                    *op,
                                    *arr,
                                    *key,
                                    *val,
                                    key_small,
                                    val_is_scalar,
                                    root_frame,
                                    cold_spills,
                                    &registers,
                                )?
                            }
                            _ => self.call_runtime_op(&mut builder, rt, *op, &args)?,
                        };
                        registers.insert(*result, out);
                        store_root(&mut builder, root_frame, &root_layout, *result, out);
                    }
                    _ => {
                        let value = self.instruction(
                            &mut builder,
                            rt,
                            instruction,
                            function.mem_policy.is_hard_nogc(),
                        )?;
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
                        && let Target::Runtime(op) = target
                        && self.try_emit_inline_runtime(
                            &mut builder,
                            rt,
                            *op,
                            &args,
                            labels(*normal)?,
                            labels(*unwind)?,
                            *keep_result,
                            root_frame,
                            root_layout.cold_spills(ColdSite::Term(id)),
                            &registers,
                        )?
                    {
                        continue;
                    }
                    if *cleanup {
                        self.native(&mut builder, RuntimeOp::CleanupEnter.symbol(), &[rt], None)?;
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
                        Target::Runtime(op) => {
                            self.call_runtime_op(&mut builder, rt, *op, &args)?
                        }
                        Target::Draft(operation) => {
                            let args = std::iter::once(rt).chain(args).collect::<Vec<_>>();
                            self.handle(&mut builder, operation.symbol(), &args)?
                        }
                        Target::Foreign(fid) => {
                            let thunk_sym = format!("__ril_decl_thunk_{}", fid.0);
                            let args_ptr = if args.is_empty() {
                                builder.ins().iconst(types::I64, 0)
                            } else {
                                let bytes = u32::try_from(args.len() * 8).map_err(diagnostic)?;
                                let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                                    ir::StackSlotKind::ExplicitSlot,
                                    bytes,
                                    3,
                                ));
                                for (i, &val) in args.iter().enumerate() {
                                    let word = if builder.func.dfg.value_type(val) == types::F64 {
                                        builder.ins().bitcast(
                                            types::I64,
                                            ir::MemFlagsData::new(),
                                            val,
                                        )
                                    } else {
                                        val
                                    };
                                    let off = i32::try_from(i * 8).map_err(diagnostic)?;
                                    builder.ins().stack_store(types::I64, word, slot, off);
                                }
                                builder.ins().stack_addr(types::I64, slot, 0)
                            };
                            let raw_ret = self.handle(&mut builder, &thunk_sym, &[rt, args_ptr])?;
                            let wants_f64 = *keep_result
                                && function
                                    .blocks
                                    .get(normal.0)
                                    .and_then(|b| b.params.first())
                                    .is_some_and(|r| {
                                        function.reg_types.get(r.0) == Some(&MirTy::RawF64)
                                    });
                            if wants_f64 {
                                builder
                                    .ins()
                                    .bitcast(types::F64, ir::MemFlagsData::new(), raw_ret)
                            } else {
                                raw_ret
                            }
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
        result_known_small: bool,
        const_rhs: Option<i64>,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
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
                IntBinOp::Add if result_known_small => {
                    let a_even = builder.ins().bxor(a, one);
                    return Ok(builder.ins().iadd(a_even, b));
                }
                IntBinOp::Sub if result_known_small => {
                    let b_even = builder.ins().bxor(b, one);
                    return Ok(builder.ins().isub(a, b_even));
                }
                IntBinOp::Mul if result_known_small => {
                    let a_raw = builder.ins().sshr(a, one);
                    let b_even = builder.ins().bxor(b, one);
                    let prod_even = builder.ins().imul(a_raw, b_even);
                    return Ok(builder.ins().bor(prod_even, one));
                }
                IntBinOp::Shl if result_known_small => {
                    let a_raw = builder.ins().sshr(a, one);
                    let b_raw = builder.ins().sshr(b, one);
                    let shifted = builder.ins().ishl(a_raw, b_raw);
                    let sh_even = builder.ins().ishl(shifted, one);
                    return Ok(builder.ins().bor(sh_even, one));
                }
                IntBinOp::Shr if result_known_small => {
                    let a_raw = builder.ins().sshr(a, one);
                    let b_raw = builder.ins().sshr(b, one);
                    let gt63 = builder
                        .ins()
                        .icmp_imm_s(IntCC::SignedGreaterThan, b_raw, 63);
                    let c63 = builder.ins().iconst(types::I64, 63);
                    let shift = builder.ins().select(gt63, c63, b_raw);
                    let r = builder.ins().sshr(a_raw, shift);
                    let r_even = builder.ins().ishl(r, one);
                    return Ok(builder.ins().bor(r_even, one));
                }
                IntBinOp::Div if result_known_small => {
                    if let Some(k) = const_rhs.filter(|&k| k != 0) {
                        if k == 1 {
                            return Ok(a);
                        }
                        let a_raw = builder.ins().sshr_imm_s(a, 1);
                        let q = if k > 0 && (k & (k - 1)) == 0 {
                            let shift = i64::from(k.trailing_zeros());
                            let sign = builder.ins().sshr_imm_s(a_raw, 63);
                            let bias = builder.ins().band_imm_s(sign, k - 1);
                            let adj = builder.ins().iadd(a_raw, bias);
                            builder.ins().sshr_imm_s(adj, shift)
                        } else {
                            let b_raw = builder.ins().iconst(types::I64, k);
                            builder.ins().sdiv(a_raw, b_raw)
                        };
                        let q_even = builder.ins().ishl_imm_s(q, 1);
                        return Ok(builder.ins().bor_imm_s(q_even, 1));
                    }
                }
                IntBinOp::Rem if result_known_small => {
                    if let Some(k) = const_rhs.filter(|&k| k != 0) {
                        if k == 1 {
                            return Ok(builder.ins().iconst(types::I64, 1));
                        }
                        let a_raw = builder.ins().sshr_imm_s(a, 1);
                        let r = if k > 0 && (k & (k - 1)) == 0 {
                            let shift = i64::from(k.trailing_zeros());
                            let sign = builder.ins().sshr_imm_s(a_raw, 63);
                            let bias = builder.ins().band_imm_s(sign, k - 1);
                            let adj = builder.ins().iadd(a_raw, bias);
                            let q = builder.ins().sshr_imm_s(adj, shift);
                            let qk = builder.ins().ishl_imm_s(q, shift);
                            builder.ins().isub(a_raw, qk)
                        } else {
                            let b_raw = builder.ins().iconst(types::I64, k);
                            builder.ins().srem(a_raw, b_raw)
                        };
                        let r_even = builder.ins().ishl_imm_s(r, 1);
                        return Ok(builder.ins().bor_imm_s(r_even, 1));
                    }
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
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let fallback = self.handle(builder, op.slow_op().symbol(), &[rt, a, b])?;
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

    #[allow(clippy::too_many_arguments)]
    fn emit_int_unaryop(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: IntUnaryOp,
        a: Value,
        arg_known_small: bool,
        result_known_small: bool,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);
        if arg_known_small {
            match op {
                IntUnaryOp::BitNot => {
                    let mask = builder.ins().iconst(types::I64, -2);
                    return Ok(builder.ins().bxor(a, mask));
                }
                IntUnaryOp::Neg if result_known_small => {
                    let zero = builder.ins().iconst(types::I64, 0);
                    let a_even = builder.ins().bxor(a, one);
                    let neg_even = builder.ins().isub(zero, a_even);
                    return Ok(builder.ins().bor(neg_even, one));
                }
                _ => {}
            }
        }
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
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let fallback = self.handle(builder, op.slow_op().symbol(), &[rt, a])?;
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
            .band_imm_s(p_flags, FLAG_YOUNG | FLAG_REMEMBERED | FLAG_NON_GC);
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

    fn call_runtime_op(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: RuntimeOp,
        args: &[Value],
    ) -> Result<Value> {
        let meta = op.meta();
        let to_clif = |ty: AbiTy| match ty {
            AbiTy::I64 => Some(types::I64),
            AbiTy::F64 => Some(types::F64),
            AbiTy::F32 => Some(types::F32),
            AbiTy::I32 => Some(types::I32),
            AbiTy::Void => None,
        };
        let mut param_tys = Vec::with_capacity(usize::from(meta.takes_rt) + meta.params.len());
        let mut full_args = Vec::with_capacity(usize::from(meta.takes_rt) + args.len());
        if meta.takes_rt {
            param_tys.push(types::I64);
            full_args.push(rt);
        }
        for &p in meta.params {
            param_tys.push(to_clif(p).unwrap_or(types::I64));
        }
        full_args.extend_from_slice(args);
        let ret_ty = to_clif(meta.ret);
        let res = self.native_typed(builder, meta.symbol, &param_tys, &full_args, ret_ty)?;
        Ok(res.unwrap_or_else(|| builder.ins().iconst(types::I64, TAG_UNIT)))
    }

    #[allow(clippy::too_many_arguments)]
    fn try_emit_inline_runtime(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: RuntimeOp,
        args: &[Value],
        normal_block: ir::Block,
        unwind_block: ir::Block,
        keep_result: bool,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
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

        let emit_record_slot_addr = |builder: &mut FunctionBuilder<'_>,
                                     target: Value,
                                     idx: Value,
                                     slow_block: ir::Block|
         -> Value {
            guard_no_drafts(builder, slow_block);
            Self::emit_ptr_guard(builder, target, slow_block);
            guard_kind(builder, target, KIND_RECORD, slow_block);
            let len =
                builder
                    .ins()
                    .load(types::I64, ir::MemFlagsData::trusted(), target, REC_LEN_OFF);
            let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
            let fast_block = builder.create_block();
            builder
                .ins()
                .brif(in_bounds, fast_block, &[], slow_block, &[]);
            builder.switch_to_block(fast_block);
            let byte_off = builder.ins().ishl_imm_s(idx, 3);
            builder.ins().iadd(target, byte_off)
        };
        let emit_array_elem_addr = |builder: &mut FunctionBuilder<'_>,
                                    arr: Value,
                                    key: Value,
                                    expected_kind: i64,
                                    slow_block: ir::Block|
         -> Value {
            guard_no_drafts(builder, slow_block);
            let is_small = builder.ins().band_imm_s(key, 1);
            let check_arr = builder.create_block();
            builder
                .ins()
                .brif(is_small, check_arr, &[], slow_block, &[]);
            builder.switch_to_block(check_arr);
            Self::emit_ptr_guard(builder, arr, slow_block);
            guard_kind(builder, arr, expected_kind, slow_block);
            let idx = builder.ins().sshr_imm_s(key, 1);
            let len = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_LEN_OFF);
            let in_bounds = builder.ins().icmp(IntCC::UnsignedLessThan, idx, len);
            let fast_block = builder.create_block();
            builder
                .ins()
                .brif(in_bounds, fast_block, &[], slow_block, &[]);
            builder.switch_to_block(fast_block);
            let ptr = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
            let byte_off = builder.ins().ishl_imm_s(idx, 3);
            builder.ins().iadd(ptr, byte_off)
        };

        match (op, args) {
            (RuntimeOp::RecordGetF64 | RuntimeOp::RecordGet, &[target, idx]) => {
                let is_f64 = op == RuntimeOp::RecordGetF64;
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                let addr = emit_record_slot_addr(builder, target, idx, slow_block);
                let val_ty = if is_f64 { types::F64 } else { types::I64 };
                let loaded =
                    builder
                        .ins()
                        .load(val_ty, ir::MemFlagsData::trusted(), addr, REC_FIELDS_OFF);
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                emit_cold_spills(builder, root_frame, cold_spills, registers)?;
                let out = self.call_runtime_op(builder, rt, op, &[target, idx])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (RuntimeOp::RecordSetF64 | RuntimeOp::RecordSet, &[target, idx, val]) => {
                let is_f64 = op == RuntimeOp::RecordSetF64;
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                let addr = emit_record_slot_addr(builder, target, idx, slow_block);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, addr, REC_FIELDS_OFF);
                if !is_f64 {
                    self.emit_write_barrier(builder, rt, target, val)?;
                }
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                emit_cold_spills(builder, root_frame, cold_spills, registers)?;
                let out = self.call_runtime_op(builder, rt, op, &[target, idx, val])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (
                RuntimeOp::F64ArrayGet | RuntimeOp::Raw64ArrayGet | RuntimeOp::ArrayGet,
                &[arr, key],
            ) => {
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                let (kind, val_ty) = match op {
                    RuntimeOp::F64ArrayGet => (KIND_FLOAT_ARRAY, types::F64),
                    RuntimeOp::Raw64ArrayGet => (KIND_PACKED_ARRAY, types::I64),
                    _ => (KIND_ARRAY, types::I64),
                };
                let elem_addr = emit_array_elem_addr(builder, arr, key, kind, slow_block);
                let loaded = builder
                    .ins()
                    .load(val_ty, ir::MemFlagsData::trusted(), elem_addr, 0);
                emit_normal(builder, loaded);

                builder.switch_to_block(slow_block);
                emit_cold_spills(builder, root_frame, cold_spills, registers)?;
                let out = self.call_runtime_op(builder, rt, op, &[arr, key])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (
                RuntimeOp::F64ArraySet | RuntimeOp::Raw64ArraySet | RuntimeOp::ArraySet,
                &[arr, key, val],
            ) => {
                let is_raw = matches!(op, RuntimeOp::F64ArraySet | RuntimeOp::Raw64ArraySet);
                let slow_block = builder.create_block();
                builder.set_cold_block(slow_block);
                let kind = match op {
                    RuntimeOp::F64ArraySet => KIND_FLOAT_ARRAY,
                    RuntimeOp::Raw64ArraySet => KIND_PACKED_ARRAY,
                    _ => KIND_ARRAY,
                };
                let elem_addr = emit_array_elem_addr(builder, arr, key, kind, slow_block);
                builder
                    .ins()
                    .store(ir::MemFlagsData::trusted(), val, elem_addr, 0);
                if !is_raw {
                    self.emit_write_barrier(builder, rt, arr, val)?;
                }
                let unit = builder.ins().iconst(types::I64, TAG_UNIT);
                emit_normal(builder, unit);

                builder.switch_to_block(slow_block);
                emit_cold_spills(builder, root_frame, cold_spills, registers)?;
                let out = self.call_runtime_op(builder, rt, op, &[arr, key, val])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (RuntimeOp::IsTagId, &[obj, expected]) => {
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
                let out = self.call_runtime_op(builder, rt, op, &[obj, expected])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (RuntimeOp::Len, &[obj]) => {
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
                let is_parr = builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, kind, KIND_PACKED_ARRAY);
                let ok1 = builder.ins().bor(is_arr, is_farr);
                let ok_kind = builder.ins().bor(ok1, is_parr);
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
                let out = self.call_runtime_op(builder, rt, op, &[obj])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            (RuntimeOp::Load, &[obj, key]) => {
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
                let out = self.call_runtime_op(builder, rt, op, &[obj, key])?;
                emit_slow_finish(builder, out);
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn emit_inline_is_tag_id(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        obj: Value,
        expected: Value,
    ) -> Result<Value> {
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);

        let has_drafts = builder.ins().load(
            types::I8,
            ir::MemFlagsData::trusted(),
            rt,
            RT_HAS_DRAFTS_OFF,
        );
        let no_drafts = builder.create_block();
        builder
            .ins()
            .brif(has_drafts, slow_block, &[], no_drafts, &[]);
        builder.switch_to_block(no_drafts);
        Self::emit_ptr_guard(builder, obj, slow_block);
        let kind = builder
            .ins()
            .load(types::I8, ir::MemFlagsData::trusted(), obj, HDR_KIND_OFF);
        let is_fast_tag = builder
            .ins()
            .icmp_imm_s(IntCC::UnsignedLessThanOrEqual, kind, KIND_TAG2);
        let fast_block = builder.create_block();
        builder
            .ins()
            .brif(is_fast_tag, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let tag32 = builder
            .ins()
            .load(types::I32, ir::MemFlagsData::trusted(), obj, HDR_AUX_OFF);
        let tag64 = builder.ins().uextend(types::I64, tag32);
        let eq = builder.ins().icmp(IntCC::Equal, tag64, expected);
        let t = builder.ins().iconst(types::I64, TAG_TRUE);
        let f = builder.ins().iconst(types::I64, TAG_FALSE);
        let res = builder.ins().select(eq, t, f);
        builder.ins().jump(merge_block, &[BlockArg::Value(res)]);

        builder.switch_to_block(slow_block);
        let out = self.call_runtime_op(builder, rt, RuntimeOp::IsTagId, &[obj, expected])?;
        builder.ins().jump(merge_block, &[BlockArg::Value(out)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for IsTagId"))
    }

    fn emit_inline_sys_buf_len(builder: &mut FunctionBuilder<'_>, handle: Value) -> Value {
        let low = builder.ins().band_imm_s(handle, 1);
        let is_small = builder.ins().icmp_imm_s(IntCC::NotEqual, low, 0);
        let shifted = builder.ins().sshr_imm_s(handle, 1);
        let is_pos = builder
            .ins()
            .icmp_imm_s(IntCC::SignedGreaterThan, shifted, 0);
        let is_valid = builder.ins().band(is_small, is_pos);

        let fast_block = builder.create_block();
        let zero_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(zero_block);

        builder
            .ins()
            .brif(is_valid, fast_block, &[], zero_block, &[]);

        builder.switch_to_block(fast_block);
        let hdr_ptr = builder.ins().ishl_imm_s(shifted, 3);
        let len = builder.ins().load(
            types::I64,
            ir::MemFlagsData::trusted(),
            hdr_ptr,
            SYS_BUF_LEN_OFF,
        );
        let sh = builder.ins().ishl_imm_s(len, 1);
        let tagged = builder.ins().bor_imm_s(sh, 1);
        builder.ins().jump(merge_block, &[BlockArg::Value(tagged)]);

        builder.switch_to_block(zero_block);
        let zero_tagged = builder.ins().iconst(types::I64, 1); // SmallInt(0)
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(zero_tagged)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .unwrap_or(zero_tagged)
    }

    fn emit_inline_sys_buf_get_f64(
        builder: &mut FunctionBuilder<'_>,
        handle: Value,
        idx: Value,
    ) -> Value {
        let shifted = builder.ins().sshr_imm_s(handle, 1);
        let hdr_ptr = builder.ins().ishl_imm_s(shifted, 3);
        let data_ptr = builder.ins().load(
            types::I64,
            ir::MemFlagsData::trusted(),
            hdr_ptr,
            SYS_BUF_PTR_OFF,
        );
        let raw_idx = builder.ins().sshr_imm_s(idx, 1);
        let byte_off = builder.ins().ishl_imm_s(raw_idx, 3);
        let elem_ptr = builder.ins().iadd(data_ptr, byte_off);
        builder
            .ins()
            .load(types::F64, ir::MemFlagsData::trusted(), elem_ptr, 0)
    }

    fn emit_inline_sys_buf_set_f64(
        builder: &mut FunctionBuilder<'_>,
        handle: Value,
        idx: Value,
        val: Value,
    ) -> Value {
        let shifted = builder.ins().sshr_imm_s(handle, 1);
        let hdr_ptr = builder.ins().ishl_imm_s(shifted, 3);
        let data_ptr = builder.ins().load(
            types::I64,
            ir::MemFlagsData::trusted(),
            hdr_ptr,
            SYS_BUF_PTR_OFF,
        );
        let raw_idx = builder.ins().sshr_imm_s(idx, 1);
        let byte_off = builder.ins().ishl_imm_s(raw_idx, 3);
        let elem_ptr = builder.ins().iadd(data_ptr, byte_off);
        builder
            .ins()
            .store(ir::MemFlagsData::trusted(), val, elem_ptr, 0);
        builder.ins().iconst(types::I64, TAG_UNIT)
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_inline_array_get_proved(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: RuntimeOp,
        arr: Value,
        key: Value,
        key_known_small: bool,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
    ) -> Result<Value> {
        let is_f64 = op == RuntimeOp::F64ArrayGetProved;
        let is_raw64 = op == RuntimeOp::Raw64ArrayGetProved;
        let val_ty = if is_f64 { types::F64 } else { types::I64 };

        // Pure zero-branch fast path in nogc mode for F64 / Raw64 arrays when index is SmallInt.
        if self.use_nogc && key_known_small && (is_f64 || is_raw64) {
            let idx = builder.ins().sshr_imm_s(key, 1);
            let ptr = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
            let byte_off = builder.ins().ishl_imm_s(idx, 3);
            let elem_addr = builder.ins().iadd(ptr, byte_off);
            return Ok(builder
                .ins()
                .load(val_ty, ir::MemFlagsData::trusted(), elem_addr, 0));
        }

        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, val_ty);
        builder.set_cold_block(slow_block);

        if !self.use_nogc {
            let has_drafts = builder.ins().load(
                types::I8,
                ir::MemFlagsData::trusted(),
                rt,
                RT_HAS_DRAFTS_OFF,
            );
            let no_drafts = builder.create_block();
            builder
                .ins()
                .brif(has_drafts, slow_block, &[], no_drafts, &[]);
            builder.switch_to_block(no_drafts);
        }
        if !key_known_small {
            let is_small = builder.ins().band_imm_s(key, 1);
            let ok_key = builder.create_block();
            builder.ins().brif(is_small, ok_key, &[], slow_block, &[]);
            builder.switch_to_block(ok_key);
        }
        let expected_kind = if is_f64 {
            KIND_FLOAT_ARRAY
        } else if is_raw64 {
            KIND_PACKED_ARRAY
        } else {
            KIND_ARRAY
        };
        let kind = builder
            .ins()
            .load(types::I8, ir::MemFlagsData::trusted(), arr, HDR_KIND_OFF);
        let is_kind = builder.ins().icmp_imm_s(IntCC::Equal, kind, expected_kind);
        let ok_kind = builder.create_block();
        if !is_f64 && !is_raw64 {
            let check_packed = builder.create_block();
            builder.ins().brif(is_kind, ok_kind, &[], check_packed, &[]);
            builder.switch_to_block(check_packed);
            let is_packed = builder
                .ins()
                .icmp_imm_s(IntCC::Equal, kind, KIND_PACKED_ARRAY);
            let check_u8 = builder.create_block();
            builder
                .ins()
                .brif(is_packed, check_u8, &[], slow_block, &[]);
            builder.switch_to_block(check_u8);
            let aux = builder
                .ins()
                .load(types::I32, ir::MemFlagsData::trusted(), arr, HDR_AUX_OFF);
            let is_u8 =
                builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, aux, i64::from(lang_abi::heap::PACKED_U8));
            let fast_u8 = builder.create_block();
            builder.ins().brif(is_u8, fast_u8, &[], slow_block, &[]);
            builder.switch_to_block(fast_u8);
            let idx = builder.ins().sshr_imm_s(key, 1);
            let ptr = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
            let elem_addr = builder.ins().iadd(ptr, idx);
            let byte = builder
                .ins()
                .load(types::I8, ir::MemFlagsData::trusted(), elem_addr, 0);
            let ext = builder.ins().uextend(types::I64, byte);
            let sh = builder.ins().ishl_imm_s(ext, 1);
            let tagged = builder.ins().bor_imm_s(sh, 1);
            builder.ins().jump(merge_block, &[BlockArg::Value(tagged)]);
        } else {
            builder.ins().brif(is_kind, ok_kind, &[], slow_block, &[]);
        }
        builder.switch_to_block(ok_kind);

        let idx = builder.ins().sshr_imm_s(key, 1);
        let ptr = builder
            .ins()
            .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
        let byte_off = builder.ins().ishl_imm_s(idx, 3);
        let elem_addr = builder.ins().iadd(ptr, byte_off);
        let loaded = builder
            .ins()
            .load(val_ty, ir::MemFlagsData::trusted(), elem_addr, 0);
        builder.ins().jump(merge_block, &[BlockArg::Value(loaded)]);

        builder.switch_to_block(slow_block);
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let out = self.call_runtime_op(builder, rt, op, &[arr, key])?;
        builder.ins().jump(merge_block, &[BlockArg::Value(out)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for ArrayGetProved"))
    }

    #[allow(clippy::too_many_arguments)]
    fn emit_inline_array_set_proved(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        op: RuntimeOp,
        arr: Value,
        key: Value,
        val: Value,
        key_known_small: bool,
        val_is_scalar: bool,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
    ) -> Result<Value> {
        let is_f64 = op == RuntimeOp::F64ArraySetProved;
        let is_raw64 = op == RuntimeOp::Raw64ArraySetProved;
        let is_raw = is_f64 || is_raw64;

        // Pure zero-branch fast path in nogc mode for F64 / Raw64 arrays when index is SmallInt.
        if self.use_nogc && key_known_small && is_raw {
            let idx = builder.ins().sshr_imm_s(key, 1);
            let ptr = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
            let byte_off = builder.ins().ishl_imm_s(idx, 3);
            let elem_addr = builder.ins().iadd(ptr, byte_off);
            builder
                .ins()
                .store(ir::MemFlagsData::trusted(), val, elem_addr, 0);
            return Ok(builder.ins().iconst(types::I64, TAG_UNIT));
        }

        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.set_cold_block(slow_block);

        if !self.use_nogc {
            let has_drafts = builder.ins().load(
                types::I8,
                ir::MemFlagsData::trusted(),
                rt,
                RT_HAS_DRAFTS_OFF,
            );
            let no_drafts = builder.create_block();
            builder
                .ins()
                .brif(has_drafts, slow_block, &[], no_drafts, &[]);
            builder.switch_to_block(no_drafts);
        }
        if !key_known_small {
            let is_small = builder.ins().band_imm_s(key, 1);
            let ok_key = builder.create_block();
            builder.ins().brif(is_small, ok_key, &[], slow_block, &[]);
            builder.switch_to_block(ok_key);
        }
        let expected_kind = if is_f64 {
            KIND_FLOAT_ARRAY
        } else if is_raw64 {
            KIND_PACKED_ARRAY
        } else {
            KIND_ARRAY
        };
        let kind = builder
            .ins()
            .load(types::I8, ir::MemFlagsData::trusted(), arr, HDR_KIND_OFF);
        let is_kind = builder.ins().icmp_imm_s(IntCC::Equal, kind, expected_kind);
        let ok_kind = builder.create_block();
        if !is_raw {
            let check_packed = builder.create_block();
            builder.ins().brif(is_kind, ok_kind, &[], check_packed, &[]);
            builder.switch_to_block(check_packed);
            let is_packed = builder
                .ins()
                .icmp_imm_s(IntCC::Equal, kind, KIND_PACKED_ARRAY);
            let check_u8 = builder.create_block();
            builder
                .ins()
                .brif(is_packed, check_u8, &[], slow_block, &[]);
            builder.switch_to_block(check_u8);
            let aux = builder
                .ins()
                .load(types::I32, ir::MemFlagsData::trusted(), arr, HDR_AUX_OFF);
            let is_u8 =
                builder
                    .ins()
                    .icmp_imm_s(IntCC::Equal, aux, i64::from(lang_abi::heap::PACKED_U8));
            let fast_u8 = builder.create_block();
            builder.ins().brif(is_u8, fast_u8, &[], slow_block, &[]);
            builder.switch_to_block(fast_u8);
            let idx = builder.ins().sshr_imm_s(key, 1);
            let ptr = builder
                .ins()
                .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
            let elem_addr = builder.ins().iadd(ptr, idx);
            let raw_val = builder.ins().sshr_imm_s(val, 1);
            let byte = builder.ins().ireduce(types::I8, raw_val);
            builder
                .ins()
                .store(ir::MemFlagsData::trusted(), byte, elem_addr, 0);
            builder.ins().jump(merge_block, &[]);
        } else {
            builder.ins().brif(is_kind, ok_kind, &[], slow_block, &[]);
        }
        builder.switch_to_block(ok_kind);

        let idx = builder.ins().sshr_imm_s(key, 1);
        let ptr = builder
            .ins()
            .load(types::I64, ir::MemFlagsData::trusted(), arr, ARR_PTR_OFF);
        let byte_off = builder.ins().ishl_imm_s(idx, 3);
        let elem_addr = builder.ins().iadd(ptr, byte_off);
        builder
            .ins()
            .store(ir::MemFlagsData::trusted(), val, elem_addr, 0);
        if !is_raw && !self.use_nogc && !val_is_scalar {
            self.emit_write_barrier(builder, rt, arr, val)?;
        }
        builder.ins().jump(merge_block, &[]);

        builder.switch_to_block(slow_block);
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let _ = self.call_runtime_op(builder, rt, op, &[arr, key, val])?;
        builder.ins().jump(merge_block, &[]);

        builder.switch_to_block(merge_block);
        Ok(builder.ins().iconst(types::I64, TAG_UNIT))
    }

    fn emit_box_u64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        v: Value,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
    ) -> Result<Value> {
        let fits = builder
            .ins()
            .icmp_imm_s(IntCC::UnsignedLessThanOrEqual, v, SMALL_INT_MAX);
        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);
        builder.ins().brif(fits, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let sh = builder.ins().ishl_imm_s(v, 1);
        let tagged = builder.ins().bor_imm_s(sh, 1);
        builder.ins().jump(merge_block, &[BlockArg::Value(tagged)]);

        builder.switch_to_block(slow_block);
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let boxed = self.handle(builder, "lrt_box_u64", &[rt, v])?;
        builder.ins().jump(merge_block, &[BlockArg::Value(boxed)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for BoxU64"))
    }

    fn emit_box_i64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        v: Value,
        root_frame: Option<ir::StackSlot>,
        cold_spills: &[(Register, i32)],
        registers: &BTreeMap<Register, Value>,
    ) -> Result<Value> {
        let sh = builder.ins().ishl_imm_s(v, 1);
        let back = builder.ins().sshr_imm_s(sh, 1);
        let fits = builder.ins().icmp(IntCC::Equal, back, v);
        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);
        builder.ins().brif(fits, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let tagged = builder.ins().bor_imm_s(sh, 1);
        builder.ins().jump(merge_block, &[BlockArg::Value(tagged)]);

        builder.switch_to_block(slow_block);
        emit_cold_spills(builder, root_frame, cold_spills, registers)?;
        let boxed = self.handle(builder, "lrt_box_i64", &[rt, v])?;
        builder.ins().jump(merge_block, &[BlockArg::Value(boxed)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for BoxI64"))
    }

    fn emit_unbox_int64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        v: Value,
        arg_known_small: bool,
        signed: bool,
    ) -> Result<Value> {
        if arg_known_small {
            return Ok(builder.ins().sshr_imm_s(v, 1));
        }
        let is_small = builder.ins().band_imm_s(v, 1);
        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::I64);
        builder.set_cold_block(slow_block);
        builder
            .ins()
            .brif(is_small, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let raw = builder.ins().sshr_imm_s(v, 1);
        builder.ins().jump(merge_block, &[BlockArg::Value(raw)]);

        builder.switch_to_block(slow_block);
        let sym = if signed {
            "lrt_unbox_i64"
        } else {
            "lrt_unbox_u64"
        };
        let fallback = self.handle(builder, sym, &[rt, v])?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for UnboxInt64"))
    }

    fn emit_u64_binop(
        builder: &mut FunctionBuilder<'_>,
        op: IntBinOp,
        a: Value,
        b: Value,
    ) -> Value {
        match op {
            IntBinOp::Add => builder.ins().iadd(a, b),
            IntBinOp::Sub => builder.ins().isub(a, b),
            IntBinOp::Mul => builder.ins().imul(a, b),
            IntBinOp::Div => builder.ins().udiv(a, b),
            IntBinOp::Rem => builder.ins().urem(a, b),
            IntBinOp::BitAnd => builder.ins().band(a, b),
            IntBinOp::BitOr => builder.ins().bor(a, b),
            IntBinOp::BitXor => builder.ins().bxor(a, b),
            IntBinOp::Shl => builder.ins().ishl(a, b),
            IntBinOp::Shr => {
                let ge64 = builder
                    .ins()
                    .icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, b, 64);
                let zero = builder.ins().iconst(types::I64, 0);
                let sh = builder.ins().ushr(a, b);
                builder.ins().select(ge64, zero, sh)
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
                    IntBinOp::Lt => IntCC::UnsignedLessThan,
                    IntBinOp::Le => IntCC::UnsignedLessThanOrEqual,
                    IntBinOp::Gt => IntCC::UnsignedGreaterThan,
                    IntBinOp::Ge => IntCC::UnsignedGreaterThanOrEqual,
                    _ => unreachable!(),
                };
                let cmp = builder.ins().icmp(cc, a, b);
                let t = builder.ins().iconst(types::I64, TAG_TRUE);
                let f = builder.ins().iconst(types::I64, TAG_FALSE);
                builder.ins().select(cmp, t, f)
            }
        }
    }

    fn emit_i64_binop(
        builder: &mut FunctionBuilder<'_>,
        op: IntBinOp,
        a: Value,
        b: Value,
    ) -> Value {
        match op {
            IntBinOp::Add => builder.ins().iadd(a, b),
            IntBinOp::Sub => builder.ins().isub(a, b),
            IntBinOp::Mul => builder.ins().imul(a, b),
            IntBinOp::Div => builder.ins().sdiv(a, b),
            IntBinOp::Rem => builder.ins().srem(a, b),
            IntBinOp::BitAnd => builder.ins().band(a, b),
            IntBinOp::BitOr => builder.ins().bor(a, b),
            IntBinOp::BitXor => builder.ins().bxor(a, b),
            IntBinOp::Shl => builder.ins().ishl(a, b),
            IntBinOp::Shr => {
                let gt63 = builder.ins().icmp_imm_s(IntCC::SignedGreaterThan, b, 63);
                let c63 = builder.ins().iconst(types::I64, 63);
                let shift = builder.ins().select(gt63, c63, b);
                builder.ins().sshr(a, shift)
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
                builder.ins().select(cmp, t, f)
            }
        }
    }

    fn emit_u64_wrap_op(
        builder: &mut FunctionBuilder<'_>,
        op: WrapBinOp,
        a: Value,
        b: Value,
    ) -> Value {
        match op {
            WrapBinOp::Add => builder.ins().iadd(a, b),
            WrapBinOp::Sub => builder.ins().isub(a, b),
            WrapBinOp::Mul => builder.ins().imul(a, b),
            WrapBinOp::SatAdd => {
                let (sum, ovf) = builder.ins().uadd_overflow(a, b);
                let max = builder.ins().iconst(types::I64, -1);
                builder.ins().select(ovf, max, sum)
            }
            WrapBinOp::SatSub => {
                let (diff, ovf) = builder.ins().usub_overflow(a, b);
                let zero = builder.ins().iconst(types::I64, 0);
                builder.ins().select(ovf, zero, diff)
            }
            WrapBinOp::Rotl => builder.ins().rotl(a, b),
            WrapBinOp::Rotr => builder.ins().rotr(a, b),
        }
    }

    fn emit_u64_bit_unary(builder: &mut FunctionBuilder<'_>, op: BitUnaryOp, a: Value) -> Value {
        match op {
            BitUnaryOp::Clz => {
                let c = builder.ins().clz(a);
                let sh = builder.ins().ishl_imm_s(c, 1);
                builder.ins().bor_imm_s(sh, 1)
            }
            BitUnaryOp::Ctz => {
                let c = builder.ins().ctz(a);
                let sh = builder.ins().ishl_imm_s(c, 1);
                builder.ins().bor_imm_s(sh, 1)
            }
            BitUnaryOp::Popcount => {
                let c = builder.ins().popcnt(a);
                let sh = builder.ins().ishl_imm_s(c, 1);
                builder.ins().bor_imm_s(sh, 1)
            }
            BitUnaryOp::Bswap => builder.ins().bswap(a),
            BitUnaryOp::RevBits => builder.ins().bitrev(a),
        }
    }

    fn emit_int_to_f64(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        a: Value,
        arg_known_small: bool,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);
        if arg_known_small {
            let untagged = builder.ins().sshr(a, one);
            return Ok(builder.ins().fcvt_from_sint(types::F64, untagged));
        }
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

    fn emit_int_to_f32(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        a: Value,
        arg_known_small: bool,
    ) -> Result<Value> {
        let one = builder.ins().iconst(types::I64, 1);
        if arg_known_small {
            let untagged = builder.ins().sshr(a, one);
            return Ok(builder.ins().fcvt_from_sint(types::F32, untagged));
        }
        let is_small = builder.ins().band(a, one);

        let fast_block = builder.create_block();
        let slow_block = builder.create_block();
        let merge_block = builder.create_block();
        builder.append_block_param(merge_block, types::F32);
        builder.set_cold_block(slow_block);

        builder
            .ins()
            .brif(is_small, fast_block, &[], slow_block, &[]);

        builder.switch_to_block(fast_block);
        let untagged = builder.ins().sshr(a, one);
        let fast = builder.ins().fcvt_from_sint(types::F32, untagged);
        builder.ins().jump(merge_block, &[BlockArg::Value(fast)]);

        builder.switch_to_block(slow_block);
        let fallback = self
            .native_typed(
                builder,
                "lrt_to_f32_raw",
                &[types::I64, types::I64],
                &[rt, a],
                Some(types::F32),
            )?
            .ok_or_else(|| diagnostic("lrt_to_f32_raw must return f32"))?;
        builder
            .ins()
            .jump(merge_block, &[BlockArg::Value(fallback)]);

        builder.switch_to_block(merge_block);
        builder
            .block_params(merge_block)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing merge param for IntToF32"))
    }

    fn instruction(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        instruction: &Instruction,
        fn_hard_nogc: bool,
    ) -> Result<Value> {
        match instruction {
            Instruction::Environment
            | Instruction::StackLoad(_)
            | Instruction::StackStore { .. }
            | Instruction::StackArrayInit { .. }
            | Instruction::StackCompositeInit { .. }
            | Instruction::StackSretBuf(_)
            | Instruction::IntBinOp { .. }
            | Instruction::IntUnaryOp { .. }
            | Instruction::BoolNot(_)
            | Instruction::EqConst { .. }
            | Instruction::FloatConst(_)
            | Instruction::BoxF64(_)
            | Instruction::UnboxF64(_)
            | Instruction::BitcastF64ToU64(_)
            | Instruction::BitcastU64ToF64(_)
            | Instruction::FloatBinOp { .. }
            | Instruction::FloatCmp { .. }
            | Instruction::FloatUnaryOp { .. }
            | Instruction::IntToF64(_)
            | Instruction::F32Const(_)
            | Instruction::BoxF32(_)
            | Instruction::UnboxF32(_)
            | Instruction::F32BinOp { .. }
            | Instruction::F32Cmp { .. }
            | Instruction::F32UnaryOp { .. }
            | Instruction::IntToF32(_)
            | Instruction::F32ToF64(_)
            | Instruction::F64ToF32(_)
            | Instruction::BitcastF32ToU32(_)
            | Instruction::BitcastU32ToF32(_)
            | Instruction::ConstU64(_)
            | Instruction::ConstI64(_)
            | Instruction::BoxU64(_)
            | Instruction::UnboxU64(_)
            | Instruction::BoxI64(_)
            | Instruction::UnboxI64(_)
            | Instruction::U64ToSmallInt(_)
            | Instruction::I64ToSmallInt(_)
            | Instruction::U64BinOp { .. }
            | Instruction::I64BinOp { .. }
            | Instruction::I64Neg(_)
            | Instruction::U64WrapOp { .. }
            | Instruction::U64BitUnary { .. }
            | Instruction::RuntimeCall { .. } => {
                Err(diagnostic("missing native incoming parameter"))
            }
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
                let (id, byte_len) = self
                    .rodata_ids
                    .get(*blob_id)
                    .copied()
                    .ok_or_else(|| diagnostic(format!("invalid rodata blob id {blob_id}")))?;
                if self.use_nogc
                    || (fn_hard_nogc && matches!(instruction, Instruction::StaticBytes(_)))
                {
                    return self.emit_nogc_static_bytes(builder, id, byte_len);
                }
                let name = match instruction {
                    Instruction::StaticText(_) => "lrt_static_string",
                    _ => "lrt_static_bytes",
                };
                let global = self.module.declare_data_in_func(id, builder.func);
                let addr = builder.ins().symbol_value(types::I64, global);
                let len = number(builder, byte_len)?;
                self.handle(builder, name, &[rt, addr, len])
            }
            Instruction::Integer(data) | Instruction::Text(data) | Instruction::Bytes(data) => {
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
                if (self.use_nogc && !matches!(instruction, Instruction::Integer(_)))
                    || (fn_hard_nogc && matches!(instruction, Instruction::Bytes(_)))
                {
                    return self.emit_nogc_static_bytes(builder, id, data.len());
                }
                let name = match instruction {
                    Instruction::Integer(_) => "lrt_int_literal",
                    Instruction::Text(_) => "lrt_string",
                    _ => "lrt_bytes",
                };
                let global = self.module.declare_data_in_func(id, builder.func);
                let addr = builder.ins().symbol_value(types::I64, global);
                let len = number(builder, data.len())?;
                self.handle(builder, name, &[rt, addr, len])
            }
        }
    }

    fn emit_nogc_static_bytes(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        data_id: cranelift_module::DataId,
        byte_len: usize,
    ) -> Result<Value> {
        let desc_id = self
            .module
            .declare_anonymous_data(true, false)
            .map_err(diagnostic)?;
        let mut desc = DataDescription::new();
        desc.set_align(8);
        let mut buf = [0u8; 32];
        // NogcHeader: next=0 (0..8), kind=KIND_STATIC_BYTES (8), flags=FLAG_NON_GC (9)
        buf[8] = lang_abi::heap::KIND_STATIC_BYTES;
        buf[9] = lang_abi::heap::FLAG_NON_GC;
        // len at offset 24..32
        buf[24..32].copy_from_slice(&(byte_len as u64).to_ne_bytes());
        desc.define(Box::new(buf));
        let data_gv = self.module.declare_data_in_data(data_id, &mut desc);
        desc.write_data_addr(16, data_gv, 0);
        self.module
            .define_data(desc_id, &desc)
            .map_err(diagnostic)?;
        let desc_gv = self.module.declare_data_in_func(desc_id, builder.func);
        Ok(builder.ins().symbol_value(types::I64, desc_gv))
    }
}
