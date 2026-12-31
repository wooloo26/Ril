use std::collections::{BTreeSet, HashMap};

use lang_abi::ops::AbiTy;
use lang_source::diag::Diagnostic;

use super::{
    BitUnaryOp, BlockId, Function, Instruction, MirTy, Program, Register, ScalarAbi, Target,
    Terminator,
};

fn err(function: &Function, detail: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::unsupported(format!("MIR verifier error in {}: {detail}", function.name))
}

/// Verifies structural, CFG, SSA dominance, stack-slot, runtime-op ABI, and GC-type invariants.
pub(crate) fn verify(program: &Program) -> Result<(), Diagnostic> {
    if !program.functions.is_empty() && program.entry.0 >= program.functions.len() {
        return Err(Diagnostic::unsupported(format!(
            "MIR verifier error: entry function {:?} out of bounds ({})",
            program.entry,
            program.functions.len()
        )));
    }
    for function in &program.functions {
        verify_function(function, &program.functions)?;
    }
    Ok(())
}

fn verify_function(function: &Function, all_functions: &[Function]) -> Result<(), Diagnostic> {
    let function_count = all_functions.len();
    if function.blocks.is_empty() {
        return Err(err(function, "function has no basic blocks"));
    }
    if function.param_abi.len() != function.arity {
        return Err(err(
            function,
            format!(
                "param_abi length {} does not match arity {}",
                function.param_abi.len(),
                function.arity
            ),
        ));
    }
    if function.reg_types.len() != function.registers {
        return Err(err(
            function,
            format!(
                "reg_types length {} does not match registers {}",
                function.reg_types.len(),
                function.registers
            ),
        ));
    }
    let Some(entry) = function.blocks.first() else {
        return Err(err(function, "function has no basic blocks"));
    };
    if entry.params.len() != function.arity {
        return Err(err(
            function,
            format!(
                "entry block param count {} does not match arity {}",
                entry.params.len(),
                function.arity
            ),
        ));
    }
    let ty_abi = |ty: MirTy| -> ScalarAbi {
        match ty {
            MirTy::RawF64 => ScalarAbi::RawF64,
            MirTy::IntU32 => ScalarAbi::IntU32,
            MirTy::IntI32 => ScalarAbi::IntI32,
            MirTy::IntU64 => ScalarAbi::IntU64,
            MirTy::IntI64 => ScalarAbi::IntI64,
            _ => ScalarAbi::Value,
        }
    };
    let reg_abi = |r: Register| -> ScalarAbi {
        function
            .reg_types
            .get(r.0)
            .copied()
            .map_or(ScalarAbi::Value, ty_abi)
    };
    for (idx, &param) in entry.params.iter().enumerate() {
        let expect_abi = function
            .param_abi
            .get(idx)
            .copied()
            .unwrap_or(ScalarAbi::Value);
        let actual_abi = reg_abi(param);
        if actual_abi != expect_abi {
            return Err(err(
                function,
                format!(
                    "entry param #{idx} {:?} ({actual_abi:?}) mismatches param_abi={expect_abi:?}",
                    param
                ),
            ));
        }
    }

    // Collect reachable blocks in reverse post-order.
    let mut order = Vec::new();
    let mut visited = BTreeSet::new();
    let mut stack = vec![(BlockId(0), false)];
    while let Some((id, done)) = stack.pop() {
        if done {
            order.push(id);
            continue;
        }
        if !visited.insert(id) {
            continue;
        }
        let block = function
            .blocks
            .get(id.0)
            .ok_or_else(|| err(function, format!("invalid block {:?}", id)))?;
        let Some(term) = &block.terminator else {
            return Err(err(
                function,
                format!("reachable block {:?} is unterminated", id),
            ));
        };
        stack.push((id, true));
        for succ in term.successors() {
            stack.push((succ, false));
        }
    }
    order.reverse();

    // Compute bitset dominators on reachable blocks for full SSA dominance verification.
    let n = order.len();
    let pos: HashMap<BlockId, usize> = order.iter().enumerate().map(|(i, &b)| (b, i)).collect();
    let mut preds = vec![Vec::new(); n];
    for (i, &bid) in order.iter().enumerate() {
        if let Some(block) = function.blocks.get(bid.0)
            && let Some(term) = &block.terminator
        {
            for succ in term.successors() {
                if let Some(&j) = pos.get(&succ)
                    && let Some(p) = preds.get_mut(j)
                    && !p.contains(&i)
                {
                    p.push(i);
                }
            }
        }
    }
    let words = n.div_ceil(64).max(1);
    let mut dom = vec![vec![u64::MAX; words]; n];
    if let Some(entry_dom) = dom.first_mut() {
        entry_dom.fill(0);
        if let Some(w) = entry_dom.first_mut() {
            *w |= 1;
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for i in 1..n {
            let Some(pred_list) = preds.get(i) else {
                continue;
            };
            let mut next = vec![u64::MAX; words];
            for &p in pred_list {
                if let Some(pdom) = dom.get(p) {
                    for (nw, &pw) in next.iter_mut().zip(pdom.iter()) {
                        *nw &= pw;
                    }
                }
            }
            if let Some(w) = next.get_mut(i / 64) {
                *w |= 1u64 << (i % 64);
            }
            if dom.get(i) != Some(&next) {
                if let Some(slot) = dom.get_mut(i) {
                    *slot = next;
                }
                changed = true;
            }
        }
    }
    let dominates = |a: BlockId, b: BlockId| -> bool {
        let (Some(&ai), Some(&bi)) = (pos.get(&a), pos.get(&b)) else {
            return false;
        };
        dom.get(bi)
            .and_then(|bits| bits.get(ai / 64))
            .is_some_and(|w| (w & (1u64 << (ai % 64))) != 0)
    };

    let check_reg = |r: Register| -> Result<(), Diagnostic> {
        if r.0 >= function.registers {
            return Err(err(
                function,
                format!("register {:?} out of range (max {})", r, function.registers),
            ));
        }
        Ok(())
    };

    // Pass 1: record unique SSA definition site `(block, pos)` (`0` = block param, `i + 1` = inst `i`).
    let mut def_site: HashMap<Register, (BlockId, usize)> =
        HashMap::with_capacity(function.registers);
    let mut define = |r: Register, block_id: BlockId, site: usize| -> Result<(), Diagnostic> {
        check_reg(r)?;
        if def_site.insert(r, (block_id, site)).is_some() {
            return Err(err(
                function,
                format!("SSA violation: register {:?} defined more than once", r),
            ));
        }
        Ok(())
    };
    for &id in &order {
        let block = function
            .blocks
            .get(id.0)
            .ok_or_else(|| err(function, format!("invalid block {:?}", id)))?;
        for &param in &block.params {
            define(param, id, 0)?;
        }
        for (inst_idx, &(dst, _)) in block.instructions.iter().enumerate() {
            define(dst, id, inst_idx + 1)?;
        }
    }

    let check_use = |r: Register, use_block: BlockId, use_pos: usize| -> Result<(), Diagnostic> {
        check_reg(r)?;
        let Some(&(def_block, def_pos)) = def_site.get(&r) else {
            return Err(err(
                function,
                format!(
                    "SSA violation: register {:?} used in {:?} without a reachable definition",
                    r, use_block
                ),
            ));
        };
        let dominated = if def_block == use_block {
            def_pos <= use_pos
        } else {
            dominates(def_block, use_block)
        };
        if !dominated {
            return Err(err(
                function,
                format!(
                    "SSA dominance violation: use of {:?} in {:?} is not dominated by def in {:?}",
                    r, use_block, def_block
                ),
            ));
        }
        Ok(())
    };

    let is_raw_f64 = |r: Register| function.reg_types.get(r.0) == Some(&MirTy::RawF64);

    // Pass 2: verify dominance, stack slots, types, and runtime op ABI signatures.
    for &id in &order {
        let block = function
            .blocks
            .get(id.0)
            .ok_or_else(|| err(function, format!("invalid block {:?}", id)))?;
        for (inst_idx, (dst, inst)) in block.instructions.iter().enumerate() {
            match inst {
                Instruction::I64ToU64(src)
                    if reg_abi(*src) != ScalarAbi::IntI64 || reg_abi(*dst) != ScalarAbi::IntU64 =>
                {
                    return Err(err(
                        function,
                        "I64ToU64 requires raw I64 input and U64 output",
                    ));
                }
                Instruction::U64ToI64(src)
                    if reg_abi(*src) != ScalarAbi::IntU64 || reg_abi(*dst) != ScalarAbi::IntI64 =>
                {
                    return Err(err(
                        function,
                        "U64ToI64 requires raw U64 input and I64 output",
                    ));
                }
                Instruction::RefineSmallInt(src)
                    if reg_abi(*src) != ScalarAbi::Value
                        || function.reg_types.get(dst.0) != Some(&MirTy::SmallInt) =>
                {
                    return Err(err(
                        function,
                        "small integer refinement requires a tagged input and a SmallInt output"
                            .to_owned(),
                    ));
                }
                Instruction::FunctionAddress(fid) => {
                    if fid.0 >= function_count {
                        return Err(err(
                            function,
                            format!("FunctionAddress {:?} out of bounds", fid),
                        ));
                    }
                    if function
                        .reg_types
                        .get(dst.0)
                        .is_some_and(|ty| ty.is_gc_managed())
                    {
                        return Err(err(
                            function,
                            format!("FunctionAddress register {:?} must not be GC-managed", dst),
                        ));
                    }
                }
                Instruction::RawU64(_)
                | Instruction::StaticSlotAddr(_)
                | Instruction::ConstU32(_)
                | Instruction::ConstI32(_)
                | Instruction::UnboxU32(_)
                | Instruction::UnboxI32(_)
                | Instruction::U32BinOp { .. }
                | Instruction::I32BinOp { .. }
                | Instruction::I32Neg(_)
                | Instruction::U32WrapOp { .. }
                | Instruction::U32BitUnary { .. }
                | Instruction::ConstU64(_)
                | Instruction::ConstI64(_)
                | Instruction::UnboxU64(_)
                | Instruction::UnboxI64(_)
                | Instruction::U64BinOp { .. }
                | Instruction::I64BinOp { .. }
                | Instruction::I64Neg(_)
                | Instruction::U64WrapOp { .. }
                | Instruction::U64BitUnary { .. }
                | Instruction::FloatConst(_)
                | Instruction::UnboxF64(_)
                | Instruction::BitcastF64ToU64(_)
                | Instruction::BitcastU64ToF64(_)
                | Instruction::FloatBinOp { .. }
                | Instruction::FloatUnaryOp { .. }
                | Instruction::IntToF64(_)
                | Instruction::F32Const(_)
                | Instruction::BoxF32(_)
                | Instruction::UnboxF32(_)
                | Instruction::F32BinOp { .. }
                | Instruction::F32UnaryOp { .. }
                | Instruction::IntToF32(_)
                | Instruction::F32ToF64(_)
                | Instruction::F64ToF32(_)
                | Instruction::BitcastF32ToU32(_)
                | Instruction::BitcastU32ToF32(_) => {
                    if function
                        .reg_types
                        .get(dst.0)
                        .is_some_and(|ty| ty.is_gc_managed())
                    {
                        return Err(err(
                            function,
                            format!("unboxed register {:?} must not be GC-managed", dst),
                        ));
                    }
                }
                Instruction::StackLoad(slot) => {
                    let Some(&slot_ty) = function.stack_slots.get(*slot) else {
                        return Err(err(
                            function,
                            format!(
                                "stack slot {slot} out of range (max {})",
                                function.stack_slots.len()
                            ),
                        ));
                    };
                    if reg_abi(*dst) != ty_abi(slot_ty) {
                        return Err(err(
                            function,
                            format!(
                                "StackLoad dst {:?} ({:?}) mismatches slot {slot} ({slot_ty:?})",
                                dst,
                                reg_abi(*dst)
                            ),
                        ));
                    }
                }
                Instruction::StackStore { slot, value } => {
                    let Some(&slot_ty) = function.stack_slots.get(*slot) else {
                        return Err(err(
                            function,
                            format!(
                                "stack slot {slot} out of range (max {})",
                                function.stack_slots.len()
                            ),
                        ));
                    };
                    if reg_abi(*value) != ty_abi(slot_ty) {
                        return Err(err(
                            function,
                            format!(
                                "StackStore value {:?} ({:?}) mismatches slot {slot} ({slot_ty:?})",
                                value,
                                reg_abi(*value)
                            ),
                        ));
                    }
                }
                _ => {}
            }
            match inst {
                Instruction::ConstU32(_)
                | Instruction::UnboxU32(_)
                | Instruction::U32WrapOp { .. }
                    if reg_abi(*dst) != ScalarAbi::IntU32 =>
                {
                    return Err(err(
                        function,
                        format!("u32 instruction dst {:?} must be MirTy::IntU32", dst),
                    ));
                }
                Instruction::ConstI32(_) | Instruction::UnboxI32(_) | Instruction::I32Neg(_)
                    if reg_abi(*dst) != ScalarAbi::IntI32 =>
                {
                    return Err(err(
                        function,
                        format!("i32 instruction dst {:?} must be MirTy::IntI32", dst),
                    ));
                }
                Instruction::U32ToSmallInt(r) | Instruction::U32BitUnary { value: r, .. }
                    if reg_abi(*r) != ScalarAbi::IntU32 =>
                {
                    return Err(err(
                        function,
                        format!("u32 op operand {:?} must be MirTy::IntU32", r),
                    ));
                }
                Instruction::U32BitUnary { op, .. }
                    if matches!(op, BitUnaryOp::Bswap | BitUnaryOp::RevBits)
                        && reg_abi(*dst) != ScalarAbi::IntU32 =>
                {
                    return Err(err(
                        function,
                        format!("u32 unary dst {:?} must be MirTy::IntU32", dst),
                    ));
                }
                Instruction::I32ToSmallInt(r) | Instruction::I32Neg(r)
                    if reg_abi(*r) != ScalarAbi::IntI32 =>
                {
                    return Err(err(
                        function,
                        format!("i32 op operand {:?} must be MirTy::IntI32", r),
                    ));
                }
                Instruction::U32BinOp { left, right, .. }
                | Instruction::U32WrapOp { left, right, .. }
                    if reg_abi(*left) != ScalarAbi::IntU32
                        || reg_abi(*right) != ScalarAbi::IntU32 =>
                {
                    return Err(err(
                        function,
                        format!(
                            "u32 binary operands {:?}, {:?} must be MirTy::IntU32",
                            left, right
                        ),
                    ));
                }
                Instruction::I32BinOp { left, right, .. }
                    if reg_abi(*left) != ScalarAbi::IntI32
                        || reg_abi(*right) != ScalarAbi::IntI32 =>
                {
                    return Err(err(
                        function,
                        format!(
                            "i32 binary operands {:?}, {:?} must be MirTy::IntI32",
                            left, right
                        ),
                    ));
                }
                Instruction::ConstU64(_)
                | Instruction::UnboxU64(_)
                | Instruction::U64WrapOp { .. }
                    if reg_abi(*dst) != ScalarAbi::IntU64 =>
                {
                    return Err(err(
                        function,
                        format!("u64 instruction dst {:?} must be MirTy::IntU64", dst),
                    ));
                }
                Instruction::ConstI64(_) | Instruction::UnboxI64(_) | Instruction::I64Neg(_)
                    if reg_abi(*dst) != ScalarAbi::IntI64 =>
                {
                    return Err(err(
                        function,
                        format!("i64 instruction dst {:?} must be MirTy::IntI64", dst),
                    ));
                }
                Instruction::BoxU64(r)
                | Instruction::U64ToSmallInt(r)
                | Instruction::BitcastU64ToF64(r)
                | Instruction::BitcastU32ToF32(r)
                | Instruction::U64BitUnary { value: r, .. }
                    if reg_abi(*r) != ScalarAbi::IntU64 =>
                {
                    return Err(err(
                        function,
                        format!("u64 op operand {:?} must be MirTy::IntU64", r),
                    ));
                }
                Instruction::U64BitUnary { op, .. }
                    if matches!(op, BitUnaryOp::Bswap | BitUnaryOp::RevBits)
                        && reg_abi(*dst) != ScalarAbi::IntU64 =>
                {
                    return Err(err(
                        function,
                        format!("u64 unary dst {:?} must be MirTy::IntU64", dst),
                    ));
                }
                Instruction::BoxI64(r) | Instruction::I64ToSmallInt(r) | Instruction::I64Neg(r)
                    if reg_abi(*r) != ScalarAbi::IntI64 =>
                {
                    return Err(err(
                        function,
                        format!("i64 op operand {:?} must be MirTy::IntI64", r),
                    ));
                }
                Instruction::U64BinOp { left, right, .. }
                | Instruction::U64WrapOp { left, right, .. }
                    if reg_abi(*left) != ScalarAbi::IntU64
                        || reg_abi(*right) != ScalarAbi::IntU64 =>
                {
                    return Err(err(
                        function,
                        format!(
                            "u64 binary operands {:?}, {:?} must be MirTy::IntU64",
                            left, right
                        ),
                    ));
                }
                Instruction::I64BinOp { left, right, .. }
                    if reg_abi(*left) != ScalarAbi::IntI64
                        || reg_abi(*right) != ScalarAbi::IntI64 =>
                {
                    return Err(err(
                        function,
                        format!(
                            "i64 binary operands {:?}, {:?} must be MirTy::IntI64",
                            left, right
                        ),
                    ));
                }
                Instruction::FloatConst(_)
                | Instruction::UnboxF64(_)
                | Instruction::BitcastU64ToF64(_)
                | Instruction::F32ToF64(_)
                | Instruction::FloatBinOp { .. }
                | Instruction::FloatUnaryOp { .. }
                | Instruction::IntToF64(_)
                    if !is_raw_f64(*dst) =>
                {
                    return Err(err(
                        function,
                        format!("float instruction dst {:?} must be MirTy::RawF64", dst),
                    ));
                }
                Instruction::F32Const(_)
                | Instruction::UnboxF32(_)
                | Instruction::F32BinOp { .. }
                | Instruction::F32UnaryOp { .. }
                | Instruction::IntToF32(_)
                | Instruction::F64ToF32(_)
                | Instruction::BitcastU32ToF32(_)
                    if function.reg_types.get(dst.0).copied() != Some(MirTy::RawF32) =>
                {
                    return Err(err(
                        function,
                        format!("f32 instruction dst {:?} must be MirTy::RawF32", dst),
                    ));
                }
                Instruction::BoxF64(r)
                | Instruction::BitcastF64ToU64(r)
                | Instruction::F64ToF32(r)
                | Instruction::FloatUnaryOp { value: r, .. }
                    if !is_raw_f64(*r) =>
                {
                    return Err(err(
                        function,
                        format!("float op operand {:?} must be MirTy::RawF64", r),
                    ));
                }
                Instruction::BoxF32(r)
                | Instruction::F32ToF64(r)
                | Instruction::BitcastF32ToU32(r)
                | Instruction::F32UnaryOp { value: r, .. }
                    if function.reg_types.get(r.0).copied() != Some(MirTy::RawF32) =>
                {
                    return Err(err(
                        function,
                        format!("f32 op operand {:?} must be MirTy::RawF32", r),
                    ));
                }
                Instruction::F32BinOp { left, right, .. }
                | Instruction::F32Cmp { left, right, .. }
                    if function.reg_types.get(left.0).copied() != Some(MirTy::RawF32)
                        || function.reg_types.get(right.0).copied() != Some(MirTy::RawF32) =>
                {
                    return Err(err(
                        function,
                        format!(
                            "f32 binary operands {:?}, {:?} must be MirTy::RawF32",
                            left, right
                        ),
                    ));
                }
                Instruction::FloatBinOp { left, right, .. }
                | Instruction::FloatCmp { left, right, .. }
                    if !is_raw_f64(*left) || !is_raw_f64(*right) =>
                {
                    return Err(err(
                        function,
                        format!(
                            "float binary operands {:?}, {:?} must be MirTy::RawF64",
                            left, right
                        ),
                    ));
                }
                Instruction::RuntimeCall { op, arguments } => {
                    if !op.is_nounwind() {
                        return Err(err(
                            function,
                            format!("Instruction::RuntimeCall {} must be nounwind", op.symbol()),
                        ));
                    }
                    let meta = op.meta();
                    if arguments.len() != meta.params.len() {
                        return Err(err(
                            function,
                            format!(
                                "runtime call {} expects {} args, got {}",
                                meta.symbol,
                                meta.params.len(),
                                arguments.len()
                            ),
                        ));
                    }
                    for (&arg, &expected_ty) in arguments.iter().zip(meta.params) {
                        let expect_f64 = expected_ty == AbiTy::F64;
                        let expect_f32 = expected_ty == AbiTy::F32;
                        let actual_f32 =
                            function.reg_types.get(arg.0).copied() == Some(MirTy::RawF32);
                        if is_raw_f64(arg) != expect_f64 || actual_f32 != expect_f32 {
                            return Err(err(
                                function,
                                format!(
                                    "runtime call {} arg {:?} RawF64={} RawF32={} mismatches ABI {:?}",
                                    meta.symbol,
                                    arg,
                                    is_raw_f64(arg),
                                    actual_f32,
                                    expected_ty
                                ),
                            ));
                        }
                    }
                    let expect_ret_f64 = meta.ret == AbiTy::F64;
                    let expect_ret_f32 = meta.ret == AbiTy::F32;
                    let actual_ret_f32 =
                        function.reg_types.get(dst.0).copied() == Some(MirTy::RawF32);
                    if is_raw_f64(*dst) != expect_ret_f64 || actual_ret_f32 != expect_ret_f32 {
                        return Err(err(
                            function,
                            format!(
                                "runtime call {} result {:?} RawF64={} RawF32={} mismatches ABI {:?}",
                                meta.symbol,
                                dst,
                                is_raw_f64(*dst),
                                actual_ret_f32,
                                meta.ret
                            ),
                        ));
                    }
                }
                _ => {}
            }
            let mut read_err = None;
            inst.visit_reads(|r| {
                if read_err.is_none()
                    && let Err(e) = check_use(r, id, inst_idx)
                {
                    read_err = Some(e);
                }
            });
            if let Some(e) = read_err {
                return Err(e);
            }
        }
        if let Some(term) = &block.terminator {
            match term {
                Terminator::Unreachable => {}
                Terminator::Return(r) => {
                    check_use(*r, id, usize::MAX)?;
                    if reg_abi(*r) != function.ret_abi {
                        return Err(err(
                            function,
                            format!(
                                "Return value {:?} ({:?}) mismatches ret_abi={:?}",
                                r,
                                reg_abi(*r),
                                function.ret_abi
                            ),
                        ));
                    }
                }
                Terminator::Branch { condition, yes, no } => {
                    check_use(*condition, id, usize::MAX)?;
                    for &target in &[yes, no] {
                        let target_block = function.blocks.get(target.0).ok_or_else(|| {
                            err(function, format!("invalid branch target {:?}", target))
                        })?;
                        if !target_block.params.is_empty() {
                            return Err(err(
                                function,
                                format!("branch target {:?} expects block params", target),
                            ));
                        }
                    }
                }
                Terminator::Jump(target, args) => {
                    let target_block = function.blocks.get(target.0).ok_or_else(|| {
                        err(function, format!("invalid jump target {:?}", target))
                    })?;
                    if target_block.params.len() != args.len() {
                        return Err(err(
                            function,
                            format!(
                                "jump to {:?} passes {} args, target expects {}",
                                target,
                                args.len(),
                                target_block.params.len()
                            ),
                        ));
                    }
                    for (&arg, &param) in args.iter().zip(&target_block.params) {
                        check_use(arg, id, usize::MAX)?;
                        let arg_abi = reg_abi(arg);
                        let param_abi = reg_abi(param);
                        if arg_abi != param_abi {
                            return Err(err(
                                function,
                                format!(
                                    "jump arg {:?} ({arg_abi:?}) mismatches param {:?} ({param_abi:?})",
                                    arg, param
                                ),
                            ));
                        }
                    }
                }
                Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    keep_result,
                    ..
                } => {
                    for &arg in arguments {
                        check_use(arg, id, usize::MAX)?;
                    }
                    match target {
                        Target::Function(fid) => {
                            let Some(callee) = all_functions.get(fid.0) else {
                                return Err(err(
                                    function,
                                    format!("invoke target {:?} out of bounds", fid),
                                ));
                            };
                            for (idx, &arg) in arguments.iter().enumerate() {
                                let expect_abi = callee
                                    .param_abi
                                    .get(idx)
                                    .copied()
                                    .unwrap_or(ScalarAbi::Value);
                                if reg_abi(arg) != expect_abi {
                                    return Err(err(
                                        function,
                                        format!(
                                            "call {} arg #{idx} {:?} ({:?}) mismatches param_abi={expect_abi:?}",
                                            callee.name,
                                            arg,
                                            reg_abi(arg)
                                        ),
                                    ));
                                }
                            }
                        }
                        Target::FunctionWithEnv {
                            function: fid,
                            environment,
                        } => {
                            let Some(callee) = all_functions.get(fid.0) else {
                                return Err(err(
                                    function,
                                    format!("invoke target {:?} out of bounds", fid),
                                ));
                            };
                            check_use(*environment, id, usize::MAX)?;
                            for (idx, &arg) in arguments.iter().enumerate() {
                                let expect_abi = callee
                                    .param_abi
                                    .get(idx)
                                    .copied()
                                    .unwrap_or(ScalarAbi::Value);
                                if reg_abi(arg) != expect_abi {
                                    return Err(err(
                                        function,
                                        format!(
                                            "call {} arg #{idx} {:?} ({:?}) mismatches param_abi={expect_abi:?}",
                                            callee.name,
                                            arg,
                                            reg_abi(arg)
                                        ),
                                    ));
                                }
                            }
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            check_use(*address, id, usize::MAX)?;
                            check_use(*environment, id, usize::MAX)?;
                        }
                        Target::Runtime(op) => {
                            let meta = op.meta();
                            if arguments.len() != meta.params.len() {
                                return Err(err(
                                    function,
                                    format!(
                                        "runtime op {} expects {} args, got {}",
                                        meta.symbol,
                                        meta.params.len(),
                                        arguments.len()
                                    ),
                                ));
                            }
                            for (&arg, &expected_ty) in arguments.iter().zip(meta.params) {
                                let expect_f64 = expected_ty == AbiTy::F64;
                                if is_raw_f64(arg) != expect_f64 {
                                    return Err(err(
                                        function,
                                        format!(
                                            "runtime op {} arg {:?} (RawF64={}) mismatches ABI {expected_ty:?}",
                                            meta.symbol,
                                            arg,
                                            is_raw_f64(arg)
                                        ),
                                    ));
                                }
                            }
                        }
                        Target::Draft(_) | Target::Foreign(_) => {}
                    }
                    let normal_block = function.blocks.get(normal.0).ok_or_else(|| {
                        err(function, format!("invalid normal block {:?}", normal))
                    })?;
                    let expected_params = usize::from(*keep_result);
                    if normal_block.params.len() != expected_params {
                        return Err(err(
                            function,
                            format!(
                                "invoke normal target {:?} has {} params, expected {}",
                                normal,
                                normal_block.params.len(),
                                expected_params
                            ),
                        ));
                    }
                    if let Target::Runtime(op) = target
                        && let Some(&res) = normal_block.params.first()
                    {
                        let expect_f64 = op.meta().ret == AbiTy::F64;
                        if is_raw_f64(res) != expect_f64 {
                            return Err(err(
                                function,
                                format!(
                                    "runtime op {} result {:?} (RawF64={}) mismatches ABI {:?}",
                                    op.symbol(),
                                    res,
                                    is_raw_f64(res),
                                    op.meta().ret
                                ),
                            ));
                        }
                    } else if let Target::Function(fid)
                    | Target::FunctionWithEnv { function: fid, .. } = target
                        && let Some(callee) = all_functions.get(fid.0)
                        && let Some(&res) = normal_block.params.first()
                        && reg_abi(res) != callee.ret_abi
                    {
                        return Err(err(
                            function,
                            format!(
                                "call {} result {:?} ({:?}) mismatches ret_abi={:?}",
                                callee.name,
                                res,
                                reg_abi(res),
                                callee.ret_abi
                            ),
                        ));
                    }
                    let unwind_block = function.blocks.get(unwind.0).ok_or_else(|| {
                        err(function, format!("invalid unwind block {:?}", unwind))
                    })?;
                    if !unwind_block.params.is_empty() {
                        return Err(err(
                            function,
                            format!("invoke unwind target {:?} must take 0 params", unwind),
                        ));
                    }
                }
            }
        }
    }

    // Verify no non-GC-managed raw registers are marked managed.
    for (idx, ty) in function.reg_types.iter().enumerate() {
        if matches!(
            ty,
            MirTy::RawFnPtr | MirTy::RawU64 | MirTy::IntU64 | MirTy::IntI64
        ) && ty.is_gc_managed()
        {
            return Err(err(
                function,
                format!("raw register r{idx} must never be GC-managed"),
            ));
        }
    }

    Ok(())
}

/// Unconditional Low-MIR memory-contract verifier (runs in both debug and release builds).
///
/// Scans ONLY reachable functions and `live_rpo` blocks (ignoring dead unwind pads of `nounwind`
/// callees) and enforces:
/// 1. `reg_domains.len() == registers` on every reachable function.
/// 2. Address-taken non-`ParThunk` functions never carry `sret_bytes > 0`.
/// 3. `StrictFlat` / `StrictArena` functions contain zero GC heap ops/allocations,
///    `StrictArena` contains zero surviving `BoxF64` / `StackCompositeInit`, and `Arena*`
///    allocations occur only inside active arena scopes.
/// 4. `Managed` / `InferredUnmanaged` functions (`sret_bytes == 0`) never return a
///    `MemDomain::Stack` register, never store a `MemDomain::Stack` register into a
///    `MemDomain::GcHeap` container, and never pass a `MemDomain::Stack` argument into a direct
///    callee whose formal parameter escapes it.
pub fn verify_mem_contracts(program: &Program) -> Result<(), Diagnostic> {
    if program.target.is_js() || program.target.is_py() {
        return Ok(());
    }
    let reachable = crate::analysis::reachable_functions(program);
    let mut addr_taken_non_par: BTreeSet<crate::FunctionId> = BTreeSet::new();

    for (idx, &is_live) in reachable.iter().enumerate() {
        if !is_live {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            continue;
        };
        let live_blocks = crate::analysis::live_rpo(program, func);
        let mut fn_addr_regs: HashMap<Register, crate::FunctionId> = HashMap::new();
        for &bid in &live_blocks {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for &(dst, ref inst) in &block.instructions {
                if let Instruction::FunctionAddress(fid) = inst {
                    fn_addr_regs.insert(dst, *fid);
                }
            }
        }
        if fn_addr_regs.is_empty() {
            continue;
        }
        for &bid in &live_blocks {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                match inst {
                    Instruction::RuntimeCall {
                        op: lang_abi::ops::RuntimeOp::ParJoin,
                        arguments,
                    } => {
                        for (arg_idx, &r) in arguments.iter().enumerate() {
                            if arg_idx != 0
                                && arg_idx != 3
                                && let Some(&fid) = fn_addr_regs.get(&r)
                            {
                                addr_taken_non_par.insert(fid);
                            }
                        }
                    }
                    _ => {
                        inst.visit_reads(|r| {
                            if let Some(&fid) = fn_addr_regs.get(&r) {
                                addr_taken_non_par.insert(fid);
                            }
                        });
                    }
                }
            }
            if let Some(term) = &block.terminator {
                match term {
                    Terminator::Invoke {
                        target: Target::Runtime(lang_abi::ops::RuntimeOp::ParJoin),
                        arguments,
                        ..
                    } => {
                        for (arg_idx, &r) in arguments.iter().enumerate() {
                            if arg_idx != 0
                                && arg_idx != 3
                                && let Some(&fid) = fn_addr_regs.get(&r)
                            {
                                addr_taken_non_par.insert(fid);
                            }
                        }
                    }
                    _ => {
                        term.visit_reads(|r| {
                            if let Some(&fid) = fn_addr_regs.get(&r) {
                                addr_taken_non_par.insert(fid);
                            }
                        });
                    }
                }
            }
        }
    }

    let param_escapes = compute_direct_param_escapes(program);

    for (idx, &is_live) in reachable.iter().enumerate() {
        if !is_live {
            continue;
        }
        let Some(func) = program.functions.get(idx) else {
            continue;
        };
        if func.reg_domains.len() != func.registers {
            return Err(err(
                func,
                format!(
                    "reg_domains length {} does not match registers {}",
                    func.reg_domains.len(),
                    func.registers
                ),
            ));
        }
        if addr_taken_non_par.contains(&crate::FunctionId(idx)) && func.sret_bytes > 0 {
            return Err(err(
                func,
                format!(
                    "address-taken function cannot require hidden sret_bytes={}",
                    func.sret_bytes
                ),
            ));
        }
        let live_blocks = crate::analysis::live_rpo(program, func);
        if func.mem_policy.is_strict() {
            let (entry_depth, _) = crate::domains::compute_arena_depths(func);
            for bid in &live_blocks {
                let mut cur_depth = entry_depth.get(bid).copied().unwrap_or(0);
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                for (_, inst) in &block.instructions {
                    match inst {
                        Instruction::Float(_) | Instruction::Integer(_) => {
                            return Err(err(
                                func,
                                format!(
                                    "{} function forbids GC instruction `{inst:?}`",
                                    func.mem_policy.label()
                                ),
                            ));
                        }
                        Instruction::BoxU64(_) | Instruction::BoxI64(_)
                            if program.target.is_c() =>
                        {
                            return Err(err(
                                func,
                                format!("C target forbids GC-boxing `{inst:?}`"),
                            ));
                        }
                        Instruction::BoxF64(_)
                            if func.mem_policy == crate::MemPolicy::StrictArena =>
                        {
                            return Err(err(
                                func,
                                "StrictArena function forbids surviving stack BoxF64 (must use ArenaBoxF64)",
                            ));
                        }
                        Instruction::StackCompositeInit { .. }
                            if func.mem_policy == crate::MemPolicy::StrictArena =>
                        {
                            return Err(err(
                                func,
                                "StrictArena function forbids StackCompositeInit (must allocate in active arena)",
                            ));
                        }
                        Instruction::RuntimeCall { op, .. } => {
                            if !op.is_core_rt() {
                                return Err(err(
                                    func,
                                    format!(
                                        "{} function forbids GC runtime op `{}`",
                                        func.mem_policy.label(),
                                        op.symbol()
                                    ),
                                ));
                            }
                            if crate::domains::is_arena_alloc_op(*op) && cur_depth == 0 {
                                return Err(err(
                                    func,
                                    format!(
                                        "arena allocation `{}` outside active Sys::Arena scope",
                                        op.symbol()
                                    ),
                                ));
                            }
                            let delta = crate::domains::arena_scope_delta(*op);
                            if delta > 0 {
                                cur_depth = cur_depth.saturating_add(delta as usize);
                            } else if delta < 0 {
                                cur_depth = cur_depth.saturating_sub((-delta) as usize);
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(Terminator::Invoke { target, .. }) = &block.terminator {
                    match target {
                        Target::Draft(_) => {
                            return Err(err(
                                func,
                                format!("{} function forbids GC draft op", func.mem_policy.label()),
                            ));
                        }
                        Target::Runtime(op) => {
                            if !op.is_core_rt() {
                                return Err(err(
                                    func,
                                    format!(
                                        "{} function forbids GC runtime call `{}`",
                                        func.mem_policy.label(),
                                        op.symbol()
                                    ),
                                ));
                            }
                            if crate::domains::is_arena_alloc_op(*op) && cur_depth == 0 {
                                return Err(err(
                                    func,
                                    format!(
                                        "arena allocation `{}` outside active Sys::Arena scope",
                                        op.symbol()
                                    ),
                                ));
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        if func.sret_bytes == 0 {
            let mut may_be_stack = vec![false; func.registers];
            let mut slot_may_be_stack = vec![false; func.stack_slots.len()];
            for (r, &dom) in func.reg_domains.iter().enumerate() {
                if dom == crate::MemDomain::Stack
                    && let Some(slot) = may_be_stack.get_mut(r)
                {
                    *slot = true;
                }
            }
            let is_stack_runtime_op = |op: lang_abi::ops::RuntimeOp| {
                matches!(
                    op,
                    lang_abi::ops::RuntimeOp::SretCopy
                        | lang_abi::ops::RuntimeOp::ArraySplitView
                        | lang_abi::ops::RuntimeOp::SliceViewFromBytes
                        | lang_abi::ops::RuntimeOp::SliceViewFromSysBuf
                )
            };
            let max_iters = func
                .registers
                .saturating_add(func.stack_slots.len())
                .saturating_add(1);
            for _ in 0..max_iters {
                let mut changed = false;
                for bid in &live_blocks {
                    let Some(block) = func.blocks.get(bid.0) else {
                        continue;
                    };
                    for &(dst, ref inst) in &block.instructions {
                        let sets_stack = match inst {
                            Instruction::StackCompositeInit { .. }
                            | Instruction::StackArrayInit { .. }
                            | Instruction::StackSretBuf(_) => true,
                            Instruction::BoxF64(_) if func.mem_policy.is_strict() => true,
                            Instruction::RuntimeCall { op, .. } if is_stack_runtime_op(*op) => true,
                            Instruction::StackLoad(slot) => {
                                slot_may_be_stack.get(*slot).copied().unwrap_or(false)
                            }
                            Instruction::StackStore { slot, value } => {
                                if may_be_stack.get(value.0).copied().unwrap_or(false)
                                    && let Some(entry) = slot_may_be_stack.get_mut(*slot)
                                    && !*entry
                                {
                                    *entry = true;
                                    changed = true;
                                }
                                false
                            }
                            _ => false,
                        };
                        if sets_stack
                            && let Some(entry) = may_be_stack.get_mut(dst.0)
                            && !*entry
                        {
                            *entry = true;
                            changed = true;
                        }
                    }
                    match &block.terminator {
                        Some(Terminator::Jump(target, args)) => {
                            if let Some(target_block) = func.blocks.get(target.0) {
                                for (&arg, &param) in args.iter().zip(&target_block.params) {
                                    if may_be_stack.get(arg.0).copied().unwrap_or(false)
                                        && let Some(entry) = may_be_stack.get_mut(param.0)
                                        && !*entry
                                    {
                                        *entry = true;
                                        changed = true;
                                    }
                                }
                            }
                        }
                        Some(Terminator::Invoke {
                            target,
                            arguments,
                            normal,
                            keep_result: true,
                            ..
                        }) => {
                            let produces_stack = match target {
                                Target::Runtime(op) => is_stack_runtime_op(*op),
                                Target::Function(fid)
                                | Target::FunctionWithEnv { function: fid, .. } => {
                                    program
                                        .functions
                                        .get(fid.0)
                                        .is_some_and(|callee| callee.sret_bytes > 0)
                                        && arguments.last().is_some_and(|arg| {
                                            may_be_stack.get(arg.0).copied().unwrap_or(false)
                                        })
                                }
                                _ => false,
                            };
                            if produces_stack
                                && let Some(&res) =
                                    func.blocks.get(normal.0).and_then(|b| b.params.first())
                                && let Some(entry) = may_be_stack.get_mut(res.0)
                                && !*entry
                            {
                                *entry = true;
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                if !changed {
                    break;
                }
            }
            if !func.mem_policy.is_strict() {
                let dom_of = |r: Register| {
                    func.reg_domains
                        .get(r.0)
                        .copied()
                        .unwrap_or(crate::MemDomain::Any)
                };
                let is_stack = |r: Register| {
                    dom_of(r) == crate::MemDomain::Stack
                        || may_be_stack.get(r.0).copied().unwrap_or(false)
                };
                let check_no_stack_in_gc = |op: lang_abi::ops::RuntimeOp,
                                            args: &[Register]|
                 -> Result<(), Diagnostic> {
                    use lang_abi::ops::RuntimeOp;
                    match op {
                        RuntimeOp::Record1
                        | RuntimeOp::Record2
                        | RuntimeOp::Record3
                        | RuntimeOp::Record4 => {
                            for &val in args.iter().skip(1) {
                                if is_stack(val) {
                                    return Err(err(
                                        func,
                                        format!(
                                            "Managed function stores Stack register {val:?} into GC record"
                                        ),
                                    ));
                                }
                            }
                        }
                        RuntimeOp::Tuple1
                        | RuntimeOp::Tuple2
                        | RuntimeOp::Tuple3
                        | RuntimeOp::Tuple4 => {
                            for &val in args {
                                if is_stack(val) {
                                    return Err(err(
                                        func,
                                        format!(
                                            "Managed function stores Stack register {val:?} into GC tuple"
                                        ),
                                    ));
                                }
                            }
                        }
                        RuntimeOp::Tag1 | RuntimeOp::Tag2 | RuntimeOp::Tag3 | RuntimeOp::Tag4 => {
                            for &val in args.iter().skip(1) {
                                if is_stack(val) {
                                    return Err(err(
                                        func,
                                        format!(
                                            "Managed function stores Stack register {val:?} into GC tag"
                                        ),
                                    ));
                                }
                            }
                        }
                        RuntimeOp::Closure => {
                            if let [_, _, env] = args
                                && is_stack(*env)
                            {
                                return Err(err(
                                    func,
                                    format!(
                                        "Managed function stores Stack environment {env:?} into GC closure"
                                    ),
                                ));
                            }
                        }
                        RuntimeOp::RecordSet | RuntimeOp::Store => {
                            if let [container, _, val] = args
                                && dom_of(*container) == crate::MemDomain::GcHeap
                                && is_stack(*val)
                            {
                                return Err(err(
                                    func,
                                    format!(
                                        "Managed function stores Stack register {val:?} into GcHeap container {container:?}"
                                    ),
                                ));
                            }
                        }
                        RuntimeOp::Append => {
                            if let [container, val] = args
                                && dom_of(*container) == crate::MemDomain::GcHeap
                                && is_stack(*val)
                            {
                                return Err(err(
                                    func,
                                    format!(
                                        "Managed function appends Stack register {val:?} into GcHeap array {container:?}"
                                    ),
                                ));
                            }
                        }
                        _ => {}
                    }
                    Ok(())
                };
                for bid in &live_blocks {
                    let Some(block) = func.blocks.get(bid.0) else {
                        continue;
                    };
                    for (_, inst) in &block.instructions {
                        if let Instruction::RuntimeCall { op, arguments } = inst {
                            check_no_stack_in_gc(*op, arguments)?;
                        }
                    }
                    if let Some(Terminator::Invoke {
                        target: Target::Runtime(op),
                        arguments,
                        ..
                    }) = &block.terminator
                    {
                        check_no_stack_in_gc(*op, arguments)?;
                    }
                }
            }
            for bid in &live_blocks {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                if let Some(Terminator::Return(r)) = &block.terminator
                    && may_be_stack.get(r.0).copied().unwrap_or(false)
                {
                    return Err(err(
                        func,
                        format!(
                            "{} function (sret_bytes=0) returns escaping Stack register {r:?}",
                            func.mem_policy.label()
                        ),
                    ));
                }
            }
            // Interprocedural guard: never pass a `may_be_stack` argument (other than a callee's
            // trailing sret out-buffer) to a direct callee formal parameter that returns it or
            // stores it into a GC heap container.
            for bid in &live_blocks {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                let Some(Terminator::Invoke {
                    target: Target::Function(cid) | Target::FunctionWithEnv { function: cid, .. },
                    arguments,
                    ..
                }) = &block.terminator
                else {
                    continue;
                };
                let Some(callee) = program.functions.get(cid.0) else {
                    continue;
                };
                let Some(escaping_params) = param_escapes.get(cid.0) else {
                    continue;
                };
                for (arg_idx, &arg) in arguments.iter().enumerate() {
                    if callee.sret_bytes > 0 && arg_idx + 1 == arguments.len() {
                        continue;
                    }
                    if may_be_stack.get(arg.0).copied().unwrap_or(false)
                        && escaping_params.get(arg_idx).copied().unwrap_or(false)
                    {
                        return Err(err(
                            func,
                            format!(
                                "{} function passes escaping Stack register {arg:?} to `{}` param #{arg_idx}",
                                func.mem_policy.label(),
                                callee.name
                            ),
                        ));
                    }
                }
            }
        }
    }

    Ok(())
}

/// Interprocedural fixpoint computing for every function `f` and formal parameter `p_idx`
/// whether `p_idx` may escape by direct return (`sret_bytes == 0`), by being stored into a
/// GC heap object in a non-strict function, or transitively via a direct call.
fn compute_direct_param_escapes(program: &Program) -> Vec<Vec<bool>> {
    use lang_abi::ops::RuntimeOp;
    let n = program.functions.len();
    let mut escapes: Vec<Vec<bool>> = program
        .functions
        .iter()
        .map(|f| vec![false; f.arity])
        .collect();

    // Per-function propagation of which formal parameters can reach each register/slot.
    let mut reg_taints: Vec<Vec<u64>> = Vec::with_capacity(n);
    let mut live_lists: Vec<Vec<BlockId>> = Vec::with_capacity(n);

    for func in &program.functions {
        let live = crate::analysis::live_rpo(program, func);
        let mut reg_mask = vec![0u64; func.registers];
        let mut slot_mask = vec![0u64; func.stack_slots.len()];
        if let Some(entry) = func.blocks.first() {
            for (i, &p) in entry.params.iter().enumerate() {
                if i < 64
                    && let Some(m) = reg_mask.get_mut(p.0)
                {
                    *m |= 1u64 << i;
                }
            }
        }
        let max_iters = func
            .registers
            .saturating_add(func.stack_slots.len())
            .min(64)
            .saturating_add(1);
        for _ in 0..max_iters {
            let mut changed = false;
            for &bid in &live {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                for &(dst, ref inst) in &block.instructions {
                    match inst {
                        Instruction::StackStore { slot, value } => {
                            let vm = reg_mask.get(value.0).copied().unwrap_or(0);
                            if let Some(sm) = slot_mask.get_mut(*slot)
                                && (*sm | vm) != *sm
                            {
                                *sm |= vm;
                                changed = true;
                            }
                        }
                        Instruction::StackLoad(slot) => {
                            let sm = slot_mask.get(*slot).copied().unwrap_or(0);
                            if let Some(rm) = reg_mask.get_mut(dst.0)
                                && (*rm | sm) != *rm
                            {
                                *rm |= sm;
                                changed = true;
                            }
                        }
                        _ => {}
                    }
                }
                if let Some(Terminator::Jump(target, args)) = &block.terminator
                    && let Some(tblk) = func.blocks.get(target.0)
                {
                    for (&arg, &param) in args.iter().zip(&tblk.params) {
                        let am = reg_mask.get(arg.0).copied().unwrap_or(0);
                        if let Some(pm) = reg_mask.get_mut(param.0)
                            && (*pm | am) != *pm
                        {
                            *pm |= am;
                            changed = true;
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        reg_taints.push(reg_mask);
        live_lists.push(live);
    }

    let mark_mask = |slot: &mut [bool], mask: u64| -> bool {
        let mut changed = false;
        let mut m = mask;
        while m != 0 {
            let bit = m.trailing_zeros() as usize;
            m &= m - 1;
            if let Some(e) = slot.get_mut(bit)
                && !*e
            {
                *e = true;
                changed = true;
            }
        }
        changed
    };

    let gc_store_mask = |func: &Function, op: RuntimeOp, args: &[Register], rm: &[u64]| -> u64 {
        if func.mem_policy.is_strict() {
            return 0;
        }
        let dom_of = |r: Register| {
            func.reg_domains
                .get(r.0)
                .copied()
                .unwrap_or(crate::MemDomain::Any)
        };
        let mut out = 0u64;
        match op {
            RuntimeOp::Record1
            | RuntimeOp::Record2
            | RuntimeOp::Record3
            | RuntimeOp::Record4
            | RuntimeOp::Tag1
            | RuntimeOp::Tag2
            | RuntimeOp::Tag3
            | RuntimeOp::Tag4 => {
                for &v in args.iter().skip(1) {
                    out |= rm.get(v.0).copied().unwrap_or(0);
                }
            }
            RuntimeOp::Tuple1 | RuntimeOp::Tuple2 | RuntimeOp::Tuple3 | RuntimeOp::Tuple4 => {
                for &v in args {
                    out |= rm.get(v.0).copied().unwrap_or(0);
                }
            }
            RuntimeOp::Closure => {
                if let [_, _, env] = args {
                    out |= rm.get(env.0).copied().unwrap_or(0);
                }
            }
            RuntimeOp::RecordSet | RuntimeOp::Store => {
                if let [container, _, val] = args
                    && dom_of(*container) == crate::MemDomain::GcHeap
                {
                    out |= rm.get(val.0).copied().unwrap_or(0);
                }
            }
            RuntimeOp::Append => {
                if let [container, val] = args
                    && dom_of(*container) == crate::MemDomain::GcHeap
                {
                    out |= rm.get(val.0).copied().unwrap_or(0);
                }
            }
            _ => {}
        }
        out
    };

    // Seed direct escapes (Return when sret_bytes == 0, or GC store in non-strict functions).
    for (idx, func) in program.functions.iter().enumerate() {
        let Some(rm) = reg_taints.get(idx) else {
            continue;
        };
        let Some(live) = live_lists.get(idx) else {
            continue;
        };
        let mut mask = 0u64;
        for &bid in live {
            let Some(block) = func.blocks.get(bid.0) else {
                continue;
            };
            for (_, inst) in &block.instructions {
                if let Instruction::RuntimeCall { op, arguments } = inst {
                    mask |= gc_store_mask(func, *op, arguments, rm);
                }
            }
            match &block.terminator {
                Some(Terminator::Return(r)) if func.sret_bytes == 0 => {
                    mask |= rm.get(r.0).copied().unwrap_or(0);
                }
                Some(Terminator::Invoke {
                    target: Target::Runtime(op),
                    arguments,
                    ..
                }) => {
                    mask |= gc_store_mask(func, *op, arguments, rm);
                }
                _ => {}
            }
        }
        if let Some(slot) = escapes.get_mut(idx) {
            mark_mask(slot, mask);
        }
    }

    // Propagate escapes transitively across direct calls.
    for _ in 0..n.min(16).saturating_add(1) {
        let mut changed = false;
        for idx in 0..n {
            let Some(func) = program.functions.get(idx) else {
                continue;
            };
            let Some(rm) = reg_taints.get(idx) else {
                continue;
            };
            let Some(live) = live_lists.get(idx) else {
                continue;
            };
            let mut add_mask = 0u64;
            for &bid in live {
                let Some(block) = func.blocks.get(bid.0) else {
                    continue;
                };
                let Some(Terminator::Invoke {
                    target: Target::Function(cid) | Target::FunctionWithEnv { function: cid, .. },
                    arguments,
                    ..
                }) = &block.terminator
                else {
                    continue;
                };
                let Some(callee_esc) = escapes.get(cid.0) else {
                    continue;
                };
                for (ai, &arg) in arguments.iter().enumerate() {
                    if callee_esc.get(ai).copied().unwrap_or(false) {
                        add_mask |= rm.get(arg.0).copied().unwrap_or(0);
                    }
                }
            }
            if add_mask != 0
                && let Some(slot) = escapes.get_mut(idx)
                && mark_mask(slot, add_mask)
            {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }

    escapes
}

#[cfg(test)]
mod contract_tests {
    use lang_abi::ops::RuntimeOp;
    use lang_source::target::{CompileTarget, NoProfile};

    use super::verify_mem_contracts;
    use crate::{
        Block, BlockId, Function, FunctionId, Instruction, MemDomain, MemPolicy, MirTy, Program,
        Register, ScalarAbi, StackCompositeKind, Target, Terminator,
    };

    fn make_program(functions: Vec<Function>) -> Program {
        Program {
            target: CompileTarget::Native,
            no: NoProfile::NONE,
            target_triple: None,
            entry: FunctionId(0),
            functions,
            source_locs: Vec::new(),
            rodata: Vec::new(),
            tag_names: Vec::new(),
            record_shapes: Vec::new(),
            foreign_fns: Vec::new(),
            exports: Vec::new(),
            statics: Vec::new(),
            interrupts: Vec::new(),
        }
    }

    fn make_fn(
        name: &str,
        mem_policy: MemPolicy,
        reg_types: Vec<MirTy>,
        reg_domains: Vec<MemDomain>,
        blocks: Vec<Block>,
    ) -> Function {
        Function {
            name: name.to_owned(),
            symbol: name.to_owned(),
            source_loc: None,
            arity: 0,
            param_abi: Vec::new(),
            wide_int_params: Vec::new(),
            ret_abi: ScalarAbi::Value,
            registers: reg_types.len(),
            reg_types,
            reg_domains,
            stack_slots: Vec::new(),
            inline_always: false,
            nounwind: false,
            sret_bytes: 0,
            pending_sret_bytes: 0,
            mem_policy,
            draft_root_shapes: Vec::new(),
            blocks,
        }
    }

    #[test]
    fn rejects_gc_op_in_strict_flat() {
        let f = make_fn(
            "bad_nogc",
            MemPolicy::StrictFlat,
            vec![MirTy::Array],
            vec![MemDomain::GcHeap],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::RuntimeCall {
                        op: RuntimeOp::ArrayNew,
                        arguments: Vec::new(),
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f]))
            .expect_err("StrictFlat must reject lrt_array_new");
        assert!(err.message.contains("forbids GC runtime op"), "{err:?}");
    }

    #[test]
    fn rejects_surviving_box_f64_and_stack_composite_in_strict_arena() {
        let f_box = make_fn(
            "bad_arena_box_f64",
            MemPolicy::StrictArena,
            vec![MirTy::RawF64, MirTy::F64],
            vec![MemDomain::Scalar, MemDomain::Stack],
            vec![Block {
                params: Vec::new(),
                instructions: vec![
                    (Register(0), Instruction::FloatConst(1.5f64.to_bits())),
                    (Register(1), Instruction::BoxF64(Register(0))),
                ],
                terminator: Some(Terminator::Return(Register(1))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f_box]))
            .expect_err("StrictArena must reject BoxF64");
        assert!(err.message.contains("surviving stack BoxF64"), "{err:?}");

        let f_stack = make_fn(
            "bad_arena_stack_comp",
            MemPolicy::StrictArena,
            vec![MirTy::Obj],
            vec![MemDomain::Stack],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 1,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f_stack]))
            .expect_err("StrictArena must reject StackCompositeInit");
        assert!(
            err.message.contains("forbids StackCompositeInit"),
            "{err:?}"
        );
    }

    #[test]
    fn rejects_arena_alloc_outside_active_scope() {
        let f = make_fn(
            "bad_arena_outside_scope",
            MemPolicy::StrictFlat,
            vec![MirTy::Array],
            vec![MemDomain::Arena],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::RuntimeCall {
                        op: RuntimeOp::ArenaArrayNew,
                        arguments: Vec::new(),
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f]))
            .expect_err("Arena alloc outside active Sys::Arena scope must fail");
        assert!(
            err.message.contains("outside active Sys::Arena scope"),
            "{err:?}"
        );
    }

    #[test]
    fn rejects_address_taken_sret_function_except_par_join() {
        let mut sret_callee = make_fn(
            "sret_callee",
            MemPolicy::StrictFlat,
            vec![MirTy::Unit],
            vec![MemDomain::Scalar],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(Register(0), Instruction::Handle(0))],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        sret_callee.sret_bytes = 32;

        let caller_bad = make_fn(
            "main",
            MemPolicy::Managed,
            vec![MirTy::RawFnPtr, MirTy::RawU64, MirTy::Unit, MirTy::Closure],
            vec![
                MemDomain::Scalar,
                MemDomain::Scalar,
                MemDomain::Scalar,
                MemDomain::GcHeap,
            ],
            vec![Block {
                params: Vec::new(),
                instructions: vec![
                    (Register(0), Instruction::FunctionAddress(FunctionId(1))),
                    (Register(1), Instruction::RawU64(0)),
                    (Register(2), Instruction::Handle(0)),
                    (
                        Register(3),
                        Instruction::RuntimeCall {
                            op: RuntimeOp::Closure,
                            arguments: vec![Register(0), Register(1), Register(2)],
                        },
                    ),
                ],
                terminator: Some(Terminator::Return(Register(3))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![caller_bad, sret_callee]))
            .expect_err("address-taken non-ParJoin sret function must fail");
        assert!(
            err.message.contains("cannot require hidden sret_bytes=32"),
            "{err:?}"
        );
    }

    #[test]
    fn rejects_gc_managed_stack_escape_and_gc_container_store() {
        let f_ret = make_fn(
            "bad_stack_ret",
            MemPolicy::Managed,
            vec![MirTy::Obj],
            vec![MemDomain::Stack],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 1,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f_ret]))
            .expect_err("Managed must reject returning MemDomain::Stack");
        assert!(
            err.message.contains("returns escaping Stack register"),
            "{err:?}"
        );

        let f_store = make_fn(
            "bad_stack_store",
            MemPolicy::Managed,
            vec![MirTy::Array, MirTy::Obj, MirTy::Unit],
            vec![MemDomain::GcHeap, MemDomain::Stack, MemDomain::Scalar],
            vec![
                Block {
                    params: Vec::new(),
                    instructions: vec![
                        (
                            Register(0),
                            Instruction::RuntimeCall {
                                op: RuntimeOp::ArrayNew,
                                arguments: Vec::new(),
                            },
                        ),
                        (
                            Register(1),
                            Instruction::StackCompositeInit {
                                kind: StackCompositeKind::Tuple,
                                len: 1,
                                aux: 0,
                                ptr_mask: 0,
                            },
                        ),
                    ],
                    terminator: Some(Terminator::Invoke {
                        target: Target::Runtime(RuntimeOp::Append),
                        arguments: vec![Register(0), Register(1)],
                        normal: BlockId(1),
                        unwind: BlockId(1),
                        cleanup: false,
                        keep_result: false,
                    }),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: vec![(Register(2), Instruction::Handle(0))],
                    terminator: Some(Terminator::Return(Register(2))),
                    source_loc: None,
                },
            ],
        );
        let err = verify_mem_contracts(&make_program(vec![f_store]))
            .expect_err("Managed must reject appending MemDomain::Stack into GcHeap array");
        assert!(
            err.message
                .contains("appends Stack register Register(1) into GcHeap array"),
            "{err:?}"
        );
    }

    #[test]
    fn strict_flat_sret_zero_rejects_escaping_stack_return_direct_and_merged() {
        let f_direct = make_fn(
            "bad_strict_flat_ret",
            MemPolicy::StrictFlat,
            vec![MirTy::Obj],
            vec![MemDomain::Stack],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 2,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f_direct]))
            .expect_err("StrictFlat with sret_bytes=0 must reject returning StackCompositeInit");
        assert!(
            err.message.contains("returns escaping Stack register"),
            "{err:?}"
        );

        let mut f_merged = make_fn(
            "bad_strict_flat_merged_ret",
            MemPolicy::StrictFlat,
            vec![MirTy::Bool, MirTy::Obj, MirTy::Obj, MirTy::Obj],
            vec![
                MemDomain::Scalar,
                MemDomain::Any,
                MemDomain::Stack,
                MemDomain::Any,
            ],
            vec![
                Block {
                    params: vec![Register(0), Register(1)],
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Branch {
                        condition: Register(0),
                        yes: BlockId(1),
                        no: BlockId(2),
                    }),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: vec![(
                        Register(2),
                        Instruction::StackCompositeInit {
                            kind: StackCompositeKind::Tuple,
                            len: 2,
                            aux: 0,
                            ptr_mask: 0,
                        },
                    )],
                    terminator: Some(Terminator::Jump(BlockId(3), vec![Register(2)])),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Jump(BlockId(3), vec![Register(1)])),
                    source_loc: None,
                },
                Block {
                    params: vec![Register(3)],
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Return(Register(3))),
                    source_loc: None,
                },
            ],
        );
        f_merged.arity = 2;
        f_merged.param_abi = vec![ScalarAbi::Value, ScalarAbi::Value];
        let err = verify_mem_contracts(&make_program(vec![f_merged]))
            .expect_err("StrictFlat with sret_bytes=0 must reject mixed Any+Stack merge at Return");
        assert!(
            err.message.contains("returns escaping Stack register"),
            "{err:?}"
        );

        let mut f_sret_ok = make_fn(
            "ok_strict_flat_sret",
            MemPolicy::StrictFlat,
            vec![MirTy::Obj],
            vec![MemDomain::Stack],
            vec![Block {
                params: Vec::new(),
                instructions: vec![(
                    Register(0),
                    Instruction::StackCompositeInit {
                        kind: StackCompositeKind::Tuple,
                        len: 2,
                        aux: 0,
                        ptr_mask: 0,
                    },
                )],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        f_sret_ok.sret_bytes = 40;
        verify_mem_contracts(&make_program(vec![f_sret_ok]))
            .expect("StrictFlat with sret_bytes>0 permits returning StackCompositeInit");
    }

    #[test]
    fn rejects_managed_merged_stack_into_gc_and_deep_reverse_slot_chain() {
        let mut f_gc_merged = make_fn(
            "bad_managed_merged_gc_store",
            MemPolicy::Managed,
            vec![
                MirTy::Bool,
                MirTy::Obj,
                MirTy::Obj,
                MirTy::Obj,
                MirTy::Obj,
                MirTy::Obj,
            ],
            vec![
                MemDomain::Scalar,
                MemDomain::Any,
                MemDomain::Stack,
                MemDomain::Any,
                MemDomain::Scalar,
                MemDomain::GcHeap,
            ],
            vec![
                Block {
                    params: vec![Register(0), Register(1)],
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Branch {
                        condition: Register(0),
                        yes: BlockId(1),
                        no: BlockId(2),
                    }),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: vec![(
                        Register(2),
                        Instruction::StackCompositeInit {
                            kind: StackCompositeKind::Tuple,
                            len: 2,
                            aux: 0,
                            ptr_mask: 0,
                        },
                    )],
                    terminator: Some(Terminator::Jump(BlockId(3), vec![Register(2)])),
                    source_loc: None,
                },
                Block {
                    params: Vec::new(),
                    instructions: Vec::new(),
                    terminator: Some(Terminator::Jump(BlockId(3), vec![Register(1)])),
                    source_loc: None,
                },
                Block {
                    params: vec![Register(3)],
                    instructions: vec![
                        (Register(4), Instruction::Handle(0)),
                        (
                            Register(5),
                            Instruction::RuntimeCall {
                                op: RuntimeOp::Record1,
                                arguments: vec![Register(4), Register(3)],
                            },
                        ),
                    ],
                    terminator: Some(Terminator::Return(Register(5))),
                    source_loc: None,
                },
            ],
        );
        f_gc_merged.arity = 2;
        f_gc_merged.param_abi = vec![ScalarAbi::Value, ScalarAbi::Value];
        let err = verify_mem_contracts(&make_program(vec![f_gc_merged]))
            .expect_err("Managed must reject merged Any+Stack register stored into GC record");
        assert!(err.message.contains("stores Stack register"), "{err:?}");

        let mut f_deep_slots = make_fn(
            "bad_deep_reverse_slot_chain",
            MemPolicy::StrictFlat,
            vec![MirTy::Obj; 6],
            vec![
                MemDomain::Stack,
                MemDomain::Any,
                MemDomain::Any,
                MemDomain::Any,
                MemDomain::Any,
                MemDomain::Any,
            ],
            vec![Block {
                params: Vec::new(),
                instructions: vec![
                    (Register(5), Instruction::StackLoad(3)),
                    (
                        Register(4),
                        Instruction::StackStore {
                            slot: 3,
                            value: Register(3),
                        },
                    ),
                    (Register(3), Instruction::StackLoad(2)),
                    (
                        Register(4),
                        Instruction::StackStore {
                            slot: 2,
                            value: Register(2),
                        },
                    ),
                    (Register(2), Instruction::StackLoad(1)),
                    (
                        Register(4),
                        Instruction::StackStore {
                            slot: 1,
                            value: Register(1),
                        },
                    ),
                    (Register(1), Instruction::StackLoad(0)),
                    (
                        Register(0),
                        Instruction::StackCompositeInit {
                            kind: StackCompositeKind::Tuple,
                            len: 2,
                            aux: 0,
                            ptr_mask: 0,
                        },
                    ),
                    (
                        Register(4),
                        Instruction::StackStore {
                            slot: 0,
                            value: Register(0),
                        },
                    ),
                ],
                terminator: Some(Terminator::Return(Register(5))),
                source_loc: None,
            }],
        );
        f_deep_slots.stack_slots = vec![MirTy::Obj; 4];
        let err = verify_mem_contracts(&make_program(vec![f_deep_slots]))
            .expect_err("1-block reverse-ordered 4-slot chain must reach fixpoint and fail");
        assert!(
            err.message.contains("returns escaping Stack register"),
            "{err:?}"
        );
    }

    #[test]
    fn rejects_mismatched_reg_domains_length() {
        let f = make_fn(
            "bad_domains_len",
            MemPolicy::Managed,
            vec![MirTy::Unit],
            Vec::new(),
            vec![Block {
                params: Vec::new(),
                instructions: vec![(Register(0), Instruction::Handle(0))],
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        let err = verify_mem_contracts(&make_program(vec![f]))
            .expect_err("mismatched reg_domains length must fail");
        assert!(err.message.contains("reg_domains length"), "{err:?}");
    }

    #[test]
    fn rejects_passing_stack_register_to_escaping_direct_callee() {
        let mut callee_escape = make_fn(
            "identity_escape",
            MemPolicy::Managed,
            vec![MirTy::Obj],
            vec![MemDomain::Any],
            vec![Block {
                params: vec![Register(0)],
                instructions: Vec::new(),
                terminator: Some(Terminator::Return(Register(0))),
                source_loc: None,
            }],
        );
        callee_escape.arity = 1;
        callee_escape.param_abi = vec![ScalarAbi::Value];

        let caller_bad = make_fn(
            "caller_passes_stack",
            MemPolicy::Managed,
            vec![MirTy::Obj, MirTy::Obj, MirTy::Unit],
            vec![MemDomain::Stack, MemDomain::Any, MemDomain::Scalar],
            vec![
                Block {
                    params: Vec::new(),
                    instructions: vec![(
                        Register(0),
                        Instruction::StackCompositeInit {
                            kind: StackCompositeKind::Tuple,
                            len: 2,
                            aux: 0,
                            ptr_mask: 0,
                        },
                    )],
                    terminator: Some(Terminator::Invoke {
                        target: Target::Function(FunctionId(1)),
                        arguments: vec![Register(0)],
                        normal: BlockId(1),
                        unwind: BlockId(1),
                        cleanup: false,
                        keep_result: true,
                    }),
                    source_loc: None,
                },
                Block {
                    params: vec![Register(1)],
                    instructions: vec![(Register(2), Instruction::Handle(0))],
                    terminator: Some(Terminator::Return(Register(2))),
                    source_loc: None,
                },
            ],
        );
        let err = verify_mem_contracts(&make_program(vec![caller_bad, callee_escape]))
            .expect_err("must reject passing Stack register to escaping direct callee");
        assert!(
            err.message.contains("passes escaping Stack register"),
            "{err:?}"
        );
    }
}
