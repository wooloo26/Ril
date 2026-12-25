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
