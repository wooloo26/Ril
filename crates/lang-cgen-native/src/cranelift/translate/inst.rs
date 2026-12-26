use std::collections::BTreeMap;

use cranelift_codegen::ir::{self, BlockArg, InstBuilder as _, Value, condcodes::IntCC, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use lang_mir::{BitUnaryOp, IntBinOp, IntUnaryOp, Register, WrapBinOp};

use super::SMALL_INT_MAX;
use crate::cranelift::{
    MirToClifTranslator, Result, TAG_FALSE, TAG_TRUE, diagnostic, liveness::emit_cold_spills,
};

impl<M: Module> MirToClifTranslator<'_, M> {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn emit_int_binop(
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
    pub(super) fn emit_int_unaryop(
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

    pub(super) fn emit_box_u64(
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

    pub(super) fn emit_box_i64(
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

    pub(super) fn emit_unbox_int64(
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

    pub(super) fn emit_u64_binop(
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

    pub(super) fn emit_i64_binop(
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

    pub(super) fn emit_u64_wrap_op(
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

    pub(super) fn emit_u64_bit_unary(
        builder: &mut FunctionBuilder<'_>,
        op: BitUnaryOp,
        a: Value,
    ) -> Value {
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

    pub(super) fn emit_int_to_f64(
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

    pub(super) fn emit_int_to_f32(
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
}
