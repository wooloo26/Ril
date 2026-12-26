use std::collections::BTreeMap;

use cranelift_codegen::ir::{self, BlockArg, InstBuilder as _, Value, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use lang_abi::ops::RuntimeOp;
use lang_mir::Register;

use super::{
    ARR_LEN_OFF, ARR_PTR_OFF, HDR_AUX_OFF, HDR_KIND_OFF, KIND_ARRAY, KIND_FLOAT_ARRAY,
    KIND_PACKED_ARRAY, KIND_RECORD, KIND_TAG1, KIND_TAG2, REC_FIELDS_OFF, REC_LEN_OFF,
    RT_HAS_DRAFTS_OFF, SYS_BUF_LEN_OFF, SYS_BUF_PTR_OFF, TAG_PAYLOAD_OFF,
};
use crate::cranelift::{
    MirToClifTranslator, Result, TAG_FALSE, TAG_TRUE, TAG_UNIT, diagnostic,
    liveness::emit_cold_spills,
};

impl<M: Module> MirToClifTranslator<'_, M> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_emit_inline_runtime(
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

    pub(super) fn emit_inline_is_tag_id(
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

    pub(super) fn emit_inline_sys_buf_len(
        builder: &mut FunctionBuilder<'_>,
        handle: Value,
    ) -> Value {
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

    pub(super) fn emit_inline_sys_buf_get_f64(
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

    pub(super) fn emit_inline_sys_buf_set_f64(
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
    pub(super) fn emit_inline_array_get_proved(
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
        if self.use_core_rt && key_known_small && (is_f64 || is_raw64) {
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

        if !self.use_core_rt {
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
    pub(super) fn emit_inline_array_set_proved(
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
        if self.use_core_rt && key_known_small && is_raw {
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

        if !self.use_core_rt {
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
        if !is_raw && !self.use_core_rt && !val_is_scalar {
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
}
