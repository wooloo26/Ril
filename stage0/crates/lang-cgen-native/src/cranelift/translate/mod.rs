mod calls;
mod fast_paths;
mod inst;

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
use lang_abi::ops::RuntimeOp;
use lang_mir::{
    BlockId, FloatBinOp, FloatCmpOp, FloatUnaryOp, Instruction, MirTy, StackArrayElem, Target,
    Terminator,
};

use super::{
    MirToClifTranslator, Result, TAG_FALSE, TAG_TRUE, TAG_UNIT,
    abi::{number, reg},
    diagnostic,
    liveness::{ColdSite, RootLayout, SlotLoc, reachable, store_root, target_can_unwind},
};

// Fixed `#[repr(C)]` layout constants sourced from `lang-abi` (verified in `lang-rt`).
const RT_HAS_DRAFTS_OFF: i32 = lang_abi::layout::RT_HAS_DRAFTS_OFF as i32;
const HDR_KIND_OFF: i32 = lang_abi::layout::HDR_KIND_OFF as i32;
const HDR_FLAGS_OFF: i32 = lang_abi::layout::HDR_FLAGS_OFF as i32;
const HDR_AUX_OFF: i32 = lang_abi::layout::HDR_AUX_OFF as i32;
const FLAG_YOUNG: i64 = lang_abi::heap::FLAG_YOUNG as i64;
const FLAG_REMEMBERED: i64 = lang_abi::heap::FLAG_REMEMBERED as i64;
const FLAG_UNMANAGED: i64 = lang_abi::heap::FLAG_UNMANAGED as i64;
const FLAG_SLICE_VIEW: i64 = lang_abi::heap::FLAG_SLICE_VIEW as i64;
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
    pub(in crate::cranelift) fn translate(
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
                            | ((i64::from(lang_abi::heap::FLAG_UNMANAGED) & 0xFF) << 8)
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
                            lang_mir::StackCompositeKind::Tuple
                            | lang_mir::StackCompositeKind::ScopedEnvironment(_) => {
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
                        let flags = lang_abi::heap::FLAG_UNMANAGED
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
                    Instruction::RefineSmallInt(value)
                    | Instruction::I64ToU64(value)
                    | Instruction::U64ToI64(value) => {
                        let bits = reg(&registers, *value)?;
                        registers.insert(*result, bits);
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
                        if self.use_core_rt || function.mem_policy.is_strict() {
                            let slot = builder.create_sized_stack_slot(ir::StackSlotData::new(
                                ir::StackSlotKind::ExplicitSlot,
                                24,
                                3,
                            ));
                            let addr = builder.ins().stack_addr(types::I64, slot, 0);
                            let zero64 = builder.ins().iconst(types::I64, 0);
                            let hdr_meta =
                                (KIND_F64 as u64) | ((lang_abi::heap::FLAG_UNMANAGED as u64) << 8);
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
                    Instruction::StaticSlotAddr(idx) => {
                        let data_id = self
                            .static_ids
                            .get(*idx)
                            .copied()
                            .ok_or_else(|| diagnostic("invalid static slot index"))?;
                        let gv = self.module.declare_data_in_func(data_id, builder.func);
                        let addr = builder.ins().symbol_value(types::I64, gv);
                        let shifted = builder.ins().ushr_imm_s(addr, 3);
                        let doubled = builder.ins().ishl_imm_s(shifted, 1);
                        let tagged = builder.ins().bor_imm_s(doubled, 1);
                        registers.insert(*result, tagged);
                    }
                    Instruction::ConstU32(_)
                    | Instruction::ConstI32(_)
                    | Instruction::UnboxU32(_)
                    | Instruction::UnboxI32(_)
                    | Instruction::U32ToSmallInt(_)
                    | Instruction::I32ToSmallInt(_)
                    | Instruction::U32BinOp { .. }
                    | Instruction::I32BinOp { .. }
                    | Instruction::I32Neg(_)
                    | Instruction::U32WrapOp { .. }
                    | Instruction::U32BitUnary { .. } => {
                        return Err(diagnostic(
                            "32-bit narrow MIR ops are only emitted for --target c",
                        ));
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
                            function.mem_policy.is_strict(),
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

    fn instruction(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        instruction: &Instruction,
        fn_strict_flat: bool,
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
            | Instruction::RefineSmallInt(_)
            | Instruction::I64ToU64(_)
            | Instruction::U64ToI64(_)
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
            | Instruction::StaticSlotAddr(_)
            | Instruction::ConstU32(_)
            | Instruction::ConstI32(_)
            | Instruction::UnboxU32(_)
            | Instruction::UnboxI32(_)
            | Instruction::U32ToSmallInt(_)
            | Instruction::I32ToSmallInt(_)
            | Instruction::U32BinOp { .. }
            | Instruction::I32BinOp { .. }
            | Instruction::I32Neg(_)
            | Instruction::U32WrapOp { .. }
            | Instruction::U32BitUnary { .. }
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
                let (id, byte_len, scalar_len) = self
                    .rodata_ids
                    .get(*blob_id)
                    .copied()
                    .ok_or_else(|| diagnostic(format!("invalid rodata blob id {blob_id}")))?;
                let is_str = matches!(instruction, Instruction::StaticText(_));
                if self.use_core_rt || fn_strict_flat {
                    return self.emit_nogc_static_bytes(builder, id, byte_len, is_str, scalar_len);
                }
                let name = if is_str {
                    "lrt_static_string"
                } else {
                    "lrt_static_bytes"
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
                let is_str = matches!(instruction, Instruction::Text(_));
                if !matches!(instruction, Instruction::Integer(_))
                    && (self.use_core_rt || fn_strict_flat)
                {
                    let scalar_len = if is_str {
                        core::str::from_utf8(data).map_or(0u32, |s| {
                            u32::try_from(s.chars().count()).unwrap_or(u32::MAX)
                        })
                    } else {
                        0
                    };
                    return self.emit_nogc_static_bytes(
                        builder,
                        id,
                        data.len(),
                        is_str,
                        scalar_len,
                    );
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
        is_str: bool,
        scalar_len: u32,
    ) -> Result<Value> {
        let desc_id = self
            .module
            .declare_anonymous_data(true, false)
            .map_err(diagnostic)?;
        let mut desc = DataDescription::new();
        desc.set_align(8);
        let mut buf = [0u8; 32];
        // ObjHeader: next=0 (0..8), kind (8), flags=FLAG_UNMANAGED (9), age=0 (10..12), aux (12..16)
        buf[8] = if is_str {
            lang_abi::heap::KIND_STATIC_STR
        } else {
            lang_abi::heap::KIND_STATIC_BYTES
        };
        buf[9] = lang_abi::heap::FLAG_UNMANAGED;
        buf[12..16].copy_from_slice(&scalar_len.to_ne_bytes());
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
