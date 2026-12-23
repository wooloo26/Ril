use std::collections::{BTreeSet, HashMap};

use lang_abi::ops::AbiTy;
use lang_source::diag::Diagnostic;

use super::{BlockId, Function, Instruction, MirTy, Program, Register, Target, Terminator};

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
    if function.param_f64.len() != function.arity {
        return Err(err(
            function,
            format!(
                "param_f64 length {} does not match arity {}",
                function.param_f64.len(),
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
    for (idx, &param) in entry.params.iter().enumerate() {
        let expect_f64 = function.param_f64.get(idx).copied().unwrap_or(false);
        let actual_f64 = function.reg_types.get(param.0) == Some(&MirTy::RawF64);
        if actual_f64 != expect_f64 {
            return Err(err(
                function,
                format!(
                    "entry param #{idx} {:?} (RawF64={actual_f64}) mismatches param_f64={expect_f64}",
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
                | Instruction::FloatConst(_)
                | Instruction::UnboxF64(_)
                | Instruction::BitcastF64ToU64(_)
                | Instruction::FloatBinOp { .. }
                | Instruction::FloatUnaryOp { .. }
                | Instruction::IntToF64(_) => {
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
                    if is_raw_f64(*dst) != (slot_ty == MirTy::RawF64) {
                        return Err(err(
                            function,
                            format!(
                                "StackLoad dst {:?} (RawF64={}) mismatches slot {slot} ({slot_ty:?})",
                                dst,
                                is_raw_f64(*dst)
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
                    if is_raw_f64(*value) != (slot_ty == MirTy::RawF64) {
                        return Err(err(
                            function,
                            format!(
                                "StackStore value {:?} (RawF64={}) mismatches slot {slot} ({slot_ty:?})",
                                value,
                                is_raw_f64(*value)
                            ),
                        ));
                    }
                }
                _ => {}
            }
            match inst {
                Instruction::FloatConst(_)
                | Instruction::UnboxF64(_)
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
                Instruction::BoxF64(r)
                | Instruction::BitcastF64ToU64(r)
                | Instruction::FloatUnaryOp { value: r, .. }
                    if !is_raw_f64(*r) =>
                {
                    return Err(err(
                        function,
                        format!("float op operand {:?} must be MirTy::RawF64", r),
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
                        if is_raw_f64(arg) != expect_f64 {
                            return Err(err(
                                function,
                                format!(
                                    "runtime call {} arg {:?} RawF64={} mismatches ABI {:?}",
                                    meta.symbol,
                                    arg,
                                    is_raw_f64(arg),
                                    expected_ty
                                ),
                            ));
                        }
                    }
                    let expect_ret_f64 = meta.ret == AbiTy::F64;
                    if is_raw_f64(*dst) != expect_ret_f64 {
                        return Err(err(
                            function,
                            format!(
                                "runtime call {} result {:?} RawF64={} mismatches ABI {:?}",
                                meta.symbol,
                                dst,
                                is_raw_f64(*dst),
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
                    if is_raw_f64(*r) != function.ret_f64 {
                        return Err(err(
                            function,
                            format!(
                                "Return value {:?} (RawF64={}) mismatches ret_f64={}",
                                r,
                                is_raw_f64(*r),
                                function.ret_f64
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
                        let arg_f64 = is_raw_f64(arg);
                        let param_f64 = is_raw_f64(param);
                        if arg_f64 != param_f64 {
                            return Err(err(
                                function,
                                format!(
                                    "jump arg {:?} (RawF64={arg_f64}) mismatches param {:?} (RawF64={param_f64})",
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
                                let expect_f64 =
                                    callee.param_f64.get(idx).copied().unwrap_or(false);
                                if is_raw_f64(arg) != expect_f64 {
                                    return Err(err(
                                        function,
                                        format!(
                                            "call {} arg #{idx} {:?} (RawF64={}) mismatches param_f64={expect_f64}",
                                            callee.name,
                                            arg,
                                            is_raw_f64(arg)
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
                                let expect_f64 =
                                    callee.param_f64.get(idx).copied().unwrap_or(false);
                                if is_raw_f64(arg) != expect_f64 {
                                    return Err(err(
                                        function,
                                        format!(
                                            "call {} arg #{idx} {:?} (RawF64={}) mismatches param_f64={expect_f64}",
                                            callee.name,
                                            arg,
                                            is_raw_f64(arg)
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
                        && is_raw_f64(res) != callee.ret_f64
                    {
                        return Err(err(
                            function,
                            format!(
                                "call {} result {:?} (RawF64={}) mismatches ret_f64={}",
                                callee.name,
                                res,
                                is_raw_f64(res),
                                callee.ret_f64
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
        if matches!(ty, MirTy::RawFnPtr | MirTy::RawU64) && ty.is_gc_managed() {
            return Err(err(
                function,
                format!("raw register r{idx} must never be GC-managed"),
            ));
        }
    }

    Ok(())
}
