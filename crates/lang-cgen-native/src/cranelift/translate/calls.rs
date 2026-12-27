use cranelift_codegen::ir::{self, BlockArg, InstBuilder as _, Value, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use lang_abi::ops::{AbiTy, RuntimeOp};

use super::{
    F64_BITS_OFF, FLAG_REMEMBERED, FLAG_SLICE_VIEW, FLAG_UNMANAGED, FLAG_YOUNG, HDR_FLAGS_OFF,
    HDR_KIND_OFF, KIND_F64,
};
use crate::cranelift::{MirToClifTranslator, Result, TAG_UNIT, diagnostic};

impl<M: Module> MirToClifTranslator<'_, M> {
    pub(super) fn emit_ptr_guard(
        builder: &mut FunctionBuilder<'_>,
        val: Value,
        slow_block: ir::Block,
    ) {
        let non_zero = builder.ins().icmp_imm_s(IntCC::NotEqual, val, 0);
        let low = builder.ins().band_imm_s(val, 7);
        let aligned = builder.ins().icmp_imm_s(IntCC::Equal, low, 0);
        let is_ptr = builder.ins().band(non_zero, aligned);
        let ok_block = builder.create_block();
        builder.ins().brif(is_ptr, ok_block, &[], slow_block, &[]);
        builder.switch_to_block(ok_block);
    }

    pub(super) fn emit_write_barrier(
        &mut self,
        builder: &mut FunctionBuilder<'_>,
        rt: Value,
        parent: Value,
        child: Value,
    ) -> Result<()> {
        let done = builder.create_block();
        let check_unmanaged = builder.create_block();
        let check_slice_view = builder.create_block();
        let check_owner_flags = builder.create_block();
        let check_child = builder.create_block();
        builder.append_block_param(check_child, types::I64);
        let check_child_young = builder.create_block();
        let slow_wb = builder.create_block();
        builder.set_cold_block(check_slice_view);
        builder.set_cold_block(check_owner_flags);
        builder.set_cold_block(slow_wb);

        // Fast skip if parent is already young or already in the remembered set.
        let p_flags = builder.ins().load(
            types::I8,
            ir::MemFlagsData::trusted(),
            parent,
            HDR_FLAGS_OFF,
        );
        let skip_fast = builder
            .ins()
            .band_imm_s(p_flags, FLAG_YOUNG | FLAG_REMEMBERED);
        builder
            .ins()
            .brif(skip_fast, done, &[], check_unmanaged, &[]);

        builder.switch_to_block(check_unmanaged);
        let is_unmanaged = builder.ins().band_imm_s(p_flags, FLAG_UNMANAGED);
        builder.ins().brif(
            is_unmanaged,
            check_slice_view,
            &[],
            check_child,
            &[BlockArg::Value(parent)],
        );

        // Slice views carry FLAG_UNMANAGED | FLAG_SLICE_VIEW and store their owning GC array
        // header in `ObjHeader.next` (offset 0) so Old-Gen parents are still remembered.
        builder.switch_to_block(check_slice_view);
        let is_slice_view = builder.ins().band_imm_s(p_flags, FLAG_SLICE_VIEW);
        let load_owner = builder.create_block();
        builder.set_cold_block(load_owner);
        builder
            .ins()
            .brif(is_slice_view, load_owner, &[], done, &[]);

        builder.switch_to_block(load_owner);
        let owner = builder
            .ins()
            .load(types::I64, ir::MemFlagsData::trusted(), parent, 0);
        builder.ins().brif(owner, check_owner_flags, &[], done, &[]);

        builder.switch_to_block(check_owner_flags);
        let o_flags =
            builder
                .ins()
                .load(types::I8, ir::MemFlagsData::trusted(), owner, HDR_FLAGS_OFF);
        let skip_owner = builder
            .ins()
            .band_imm_s(o_flags, FLAG_YOUNG | FLAG_REMEMBERED | FLAG_UNMANAGED);
        builder.ins().brif(
            skip_owner,
            done,
            &[],
            check_child,
            &[BlockArg::Value(owner)],
        );

        builder.switch_to_block(check_child);
        let target_parent = builder
            .block_params(check_child)
            .first()
            .copied()
            .ok_or_else(|| diagnostic("missing target_parent block param in emit_write_barrier"))?;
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
        self.native(builder, "lrt_write_barrier", &[rt, target_parent], None)?;
        builder.ins().jump(done, &[]);

        builder.switch_to_block(done);
        Ok(())
    }

    pub(super) fn emit_unbox_f64(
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

    pub(super) fn call_runtime_op(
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
}
