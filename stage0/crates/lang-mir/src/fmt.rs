use std::fmt::Write as _;

use super::{
    BitUnaryOp, FloatBinOp, FloatCmpOp, FloatUnaryOp, Function, Instruction, IntBinOp, IntUnaryOp,
    MirTy, Program, Register, StackArrayElem, Target, Terminator, WrapBinOp,
};

fn fmt_ty(ty: MirTy) -> &'static str {
    match ty {
        MirTy::Unit => "unit",
        MirTy::Bool => "bool",
        MirTy::SmallInt => "smi",
        MirTy::Int => "int",
        MirTy::IntU32 => "raw_u32",
        MirTy::IntI32 => "raw_i32",
        MirTy::IntU64 => "raw_u64",
        MirTy::IntI64 => "raw_i64",
        MirTy::F32 => "f32",
        MirTy::RawF32 => "raw_f32",
        MirTy::F64 => "f64",
        MirTy::RawF64 => "raw_f64",
        MirTy::Never => "never",
        MirTy::Str => "str",
        MirTy::Bytes => "bytes",
        MirTy::Obj => "obj",
        MirTy::Sum => "sum",
        MirTy::Array => "arr",
        MirTy::Map => "map",
        MirTy::Closure => "clos",
        MirTy::Continuation => "ctl",
        MirTy::RawFnPtr => "fnptr",
        MirTy::RawU64 => "u64",
        MirTy::Any => "any",
    }
}

fn fmt_reg(r: Register) -> String {
    format!("r{}", r.0)
}

fn fmt_regs(regs: &[Register]) -> String {
    regs.iter()
        .map(|r| fmt_reg(*r))
        .collect::<Vec<_>>()
        .join(", ")
}

fn fmt_int_bin(op: IntBinOp) -> &'static str {
    match op {
        IntBinOp::Add => "add",
        IntBinOp::Sub => "sub",
        IntBinOp::Mul => "mul",
        IntBinOp::Div => "div",
        IntBinOp::Rem => "rem",
        IntBinOp::BitAnd => "bitand",
        IntBinOp::BitOr => "bitor",
        IntBinOp::BitXor => "bitxor",
        IntBinOp::Shl => "shl",
        IntBinOp::Shr => "shr",
        IntBinOp::Eq => "eq",
        IntBinOp::Ne => "ne",
        IntBinOp::Lt => "lt",
        IntBinOp::Le => "le",
        IntBinOp::Gt => "gt",
        IntBinOp::Ge => "ge",
    }
}

fn fmt_int_un(op: IntUnaryOp) -> &'static str {
    match op {
        IntUnaryOp::Neg => "neg",
        IntUnaryOp::BitNot => "bitnot",
    }
}

fn fmt_float_bin(op: FloatBinOp) -> &'static str {
    match op {
        FloatBinOp::Add => "fadd",
        FloatBinOp::Sub => "fsub",
        FloatBinOp::Mul => "fmul",
        FloatBinOp::Div => "fdiv",
    }
}

fn fmt_float_cmp(op: FloatCmpOp) -> &'static str {
    match op {
        FloatCmpOp::Eq => "feq",
        FloatCmpOp::Ne => "fne",
        FloatCmpOp::Lt => "flt",
        FloatCmpOp::Le => "fle",
        FloatCmpOp::Gt => "fgt",
        FloatCmpOp::Ge => "fge",
    }
}

fn fmt_float_un(op: FloatUnaryOp) -> &'static str {
    match op {
        FloatUnaryOp::Neg => "fneg",
        FloatUnaryOp::Sqrt => "fsqrt",
        FloatUnaryOp::Floor => "ffloor",
        FloatUnaryOp::Ceil => "fceil",
        FloatUnaryOp::Trunc => "ftrunc",
    }
}

fn fmt_wrap_op(op: WrapBinOp) -> &'static str {
    match op {
        WrapBinOp::Add => "wrap_add",
        WrapBinOp::Sub => "wrap_sub",
        WrapBinOp::Mul => "wrap_mul",
        WrapBinOp::SatAdd => "sat_add",
        WrapBinOp::SatSub => "sat_sub",
        WrapBinOp::Rotl => "rotl",
        WrapBinOp::Rotr => "rotr",
    }
}

fn fmt_bit_un(op: BitUnaryOp) -> &'static str {
    match op {
        BitUnaryOp::Clz => "clz",
        BitUnaryOp::Ctz => "ctz",
        BitUnaryOp::Popcount => "popcount",
        BitUnaryOp::Bswap => "bswap",
        BitUnaryOp::RevBits => "revbits",
    }
}

fn fmt_inst(out: &mut String, program: &Program, inst: &Instruction) {
    match inst {
        Instruction::Handle(h) => {
            let _ = write!(out, "handle 0x{h:x}");
        }
        Instruction::ConstSmallInt(v) => {
            let _ = write!(out, "const.smi {v}");
        }
        Instruction::ConstU32(v) => {
            let _ = write!(out, "const.raw_u32 {v}");
        }
        Instruction::ConstI32(v) => {
            let _ = write!(out, "const.raw_i32 {v}");
        }
        Instruction::ConstU64(v) => {
            let _ = write!(out, "const.raw_u64 {v}");
        }
        Instruction::ConstI64(v) => {
            let _ = write!(out, "const.raw_i64 {v}");
        }
        Instruction::RawU64(v) => {
            let _ = write!(out, "const.u64 {v}");
        }
        Instruction::UnboxU32(r) => {
            let _ = write!(out, "unbox_u32 r{}", r.0);
        }
        Instruction::UnboxI32(r) => {
            let _ = write!(out, "unbox_i32 r{}", r.0);
        }
        Instruction::U32ToSmallInt(r) => {
            let _ = write!(out, "u32_to_smi r{}", r.0);
        }
        Instruction::I32ToSmallInt(r) => {
            let _ = write!(out, "i32_to_smi r{}", r.0);
        }
        Instruction::U32BinOp { op, left, right } => {
            let _ = write!(out, "u32.{} r{}, r{}", fmt_int_bin(*op), left.0, right.0);
        }
        Instruction::I32BinOp { op, left, right } => {
            let _ = write!(out, "i32.{} r{}, r{}", fmt_int_bin(*op), left.0, right.0);
        }
        Instruction::I32Neg(r) => {
            let _ = write!(out, "i32.neg r{}", r.0);
        }
        Instruction::U32WrapOp { op, left, right } => {
            let _ = write!(out, "u32.{} r{}, r{}", fmt_wrap_op(*op), left.0, right.0);
        }
        Instruction::U32BitUnary { op, value } => {
            let _ = write!(out, "u32.{} r{}", fmt_bit_un(*op), value.0);
        }
        Instruction::StaticSlotAddr(idx) => {
            let _ = write!(out, "static_slot #{idx}");
        }
        Instruction::BoxU64(r) => {
            let _ = write!(out, "box_u64 r{}", r.0);
        }
        Instruction::UnboxU64(r) => {
            let _ = write!(out, "unbox_u64 r{}", r.0);
        }
        Instruction::BoxI64(r) => {
            let _ = write!(out, "box_i64 r{}", r.0);
        }
        Instruction::UnboxI64(r) => {
            let _ = write!(out, "unbox_i64 r{}", r.0);
        }
        Instruction::U64ToSmallInt(r) => {
            let _ = write!(out, "u64_to_smi r{}", r.0);
        }
        Instruction::I64ToSmallInt(r) => {
            let _ = write!(out, "i64_to_smi r{}", r.0);
        }
        Instruction::U64BinOp { op, left, right } => {
            let _ = write!(out, "u64.{} r{}, r{}", fmt_int_bin(*op), left.0, right.0);
        }
        Instruction::I64BinOp { op, left, right } => {
            let _ = write!(out, "i64.{} r{}, r{}", fmt_int_bin(*op), left.0, right.0);
        }
        Instruction::I64Neg(r) => {
            let _ = write!(out, "i64.neg r{}", r.0);
        }
        Instruction::U64WrapOp { op, left, right } => {
            let _ = write!(out, "u64.{} r{}, r{}", fmt_wrap_op(*op), left.0, right.0);
        }
        Instruction::U64BitUnary { op, value } => {
            let _ = write!(out, "u64.{} r{}", fmt_bit_un(*op), value.0);
        }
        Instruction::Environment => out.push_str("env"),
        Instruction::FunctionAddress(fid) => {
            let sym = program
                .functions
                .get(fid.0)
                .map_or("?", |f| f.symbol.as_str());
            let _ = write!(out, "fn_addr f{} ({sym})", fid.0);
        }
        Instruction::Integer(bytes) => {
            let text = std::str::from_utf8(bytes).unwrap_or("<bytes>");
            let _ = write!(out, "const.bigint {text}");
        }
        Instruction::Float(bits) => {
            let _ = write!(out, "const.f64 {}", f64::from_bits(*bits));
        }
        Instruction::FloatConst(bits) => {
            let _ = write!(out, "const.raw_f64 {}", f64::from_bits(*bits));
        }
        Instruction::BoxF64(r) => {
            let _ = write!(out, "box_f64 r{}", r.0);
        }
        Instruction::UnboxF64(r) => {
            let _ = write!(out, "unbox_f64 r{}", r.0);
        }
        Instruction::BitcastF64ToU64(r) => {
            let _ = write!(out, "bitcast_f64_u64 r{}", r.0);
        }
        Instruction::BitcastU64ToF64(r) => {
            let _ = write!(out, "bitcast_u64_f64 r{}", r.0);
        }
        Instruction::FloatBinOp { op, left, right } => {
            let _ = write!(out, "{} r{}, r{}", fmt_float_bin(*op), left.0, right.0);
        }
        Instruction::FloatCmp { op, left, right } => {
            let _ = write!(out, "{} r{}, r{}", fmt_float_cmp(*op), left.0, right.0);
        }
        Instruction::FloatUnaryOp { op, value } => {
            let _ = write!(out, "{} r{}", fmt_float_un(*op), value.0);
        }
        Instruction::IntToF64(r) => {
            let _ = write!(out, "int_to_f64 r{}", r.0);
        }
        Instruction::F32Const(bits) => {
            let _ = write!(out, "const.raw_f32 {}", f32::from_bits(*bits));
        }
        Instruction::BoxF32(r) => {
            let _ = write!(out, "box_f32 r{}", r.0);
        }
        Instruction::UnboxF32(r) => {
            let _ = write!(out, "unbox_f32 r{}", r.0);
        }
        Instruction::F32BinOp { op, left, right } => {
            let _ = write!(out, "f32.{} r{}, r{}", fmt_float_bin(*op), left.0, right.0);
        }
        Instruction::F32Cmp { op, left, right } => {
            let _ = write!(out, "f32.{} r{}, r{}", fmt_float_cmp(*op), left.0, right.0);
        }
        Instruction::F32UnaryOp { op, value } => {
            let _ = write!(out, "f32.{} r{}", fmt_float_un(*op), value.0);
        }
        Instruction::IntToF32(r) => {
            let _ = write!(out, "int_to_f32 r{}", r.0);
        }
        Instruction::F32ToF64(r) => {
            let _ = write!(out, "f32_to_f64 r{}", r.0);
        }
        Instruction::F64ToF32(r) => {
            let _ = write!(out, "f64_to_f32 r{}", r.0);
        }
        Instruction::BitcastF32ToU32(r) => {
            let _ = write!(out, "bitcast_f32_u32 r{}", r.0);
        }
        Instruction::BitcastU32ToF32(r) => {
            let _ = write!(out, "bitcast_u32_f32 r{}", r.0);
        }
        Instruction::Text(bytes) => {
            let s = String::from_utf8_lossy(bytes);
            let _ = write!(out, "const.str {s:?}");
        }
        Instruction::Bytes(bytes) => {
            let _ = write!(out, "const.bytes [len={}]", bytes.len());
        }
        Instruction::StaticText(idx) => {
            let len = program.rodata.get(*idx).map_or(0, |b| b.bytes.len());
            let _ = write!(out, "static_str rodata[{idx}] (len={len})");
        }
        Instruction::StaticBytes(idx) => {
            let len = program.rodata.get(*idx).map_or(0, |b| b.bytes.len());
            let _ = write!(out, "static_bytes rodata[{idx}] (len={len})");
        }
        Instruction::IntBinOp { op, left, right } => {
            let _ = write!(out, "int.{} r{}, r{}", fmt_int_bin(*op), left.0, right.0);
        }
        Instruction::IntUnaryOp { op, value } => {
            let _ = write!(out, "int.{} r{}", fmt_int_un(*op), value.0);
        }
        Instruction::I64ToU64(r) => {
            let _ = write!(out, "i64_to_u64 r{}", r.0);
        }
        Instruction::U64ToI64(r) => {
            let _ = write!(out, "u64_to_i64 r{}", r.0);
        }
        Instruction::RefineSmallInt(r) => {
            let _ = write!(out, "refine.smi r{}", r.0);
        }
        Instruction::BoolNot(r) => {
            let _ = write!(out, "bool.not r{}", r.0);
        }
        Instruction::EqConst { value, constant } => {
            let _ = write!(out, "eq_const r{}, 0x{constant:x}", value.0);
        }
        Instruction::StackLoad(slot) => {
            let _ = write!(out, "stack_load s{slot}");
        }
        Instruction::StackStore { slot, value } => {
            let _ = write!(out, "stack_store s{slot}, r{}", value.0);
        }
        Instruction::StackArrayInit { count, elem } => {
            let kind = match elem {
                StackArrayElem::Value => "val",
                StackArrayElem::F64 => "f64",
                StackArrayElem::U64 => "u64",
                StackArrayElem::I64 => "i64",
                StackArrayElem::U8 => "u8",
                StackArrayElem::I8 => "i8",
                StackArrayElem::U16 => "u16",
                StackArrayElem::I16 => "i16",
                StackArrayElem::U32 => "u32",
                StackArrayElem::I32 => "i32",
                StackArrayElem::F32 => "f32",
            };
            let _ = write!(out, "stack_array_init {kind}[{count}]");
        }
        Instruction::StackCompositeInit {
            kind,
            len,
            aux,
            ptr_mask,
        } => {
            let _ = write!(
                out,
                "stack_composite_init {kind:?}(len={len}, aux={aux}, mask=0x{ptr_mask:x})"
            );
        }
        Instruction::StackSretBuf(bytes) => {
            let _ = write!(out, "stack_sret_buf {bytes}");
        }
        Instruction::RuntimeCall { op, arguments } => {
            let _ = write!(out, "call {}({})", op.symbol(), fmt_regs(arguments));
        }
    }
}

fn fmt_function(out: &mut String, program: &Program, idx: usize, func: &Function) {
    let mut attrs = Vec::new();
    if idx == program.entry.0 {
        attrs.push("entry");
    }
    attrs.push(func.mem_policy.label());
    if func.nounwind {
        attrs.push("nounwind");
    }
    if func.inline_always {
        attrs.push("inline_always");
    }
    let attr_str = if attrs.is_empty() {
        String::new()
    } else {
        format!(" [{}]", attrs.join(", "))
    };
    let _ = writeln!(
        out,
        "fn f{} @{} (arity={}, regs={}, slots={}){attr_str} {{",
        idx,
        func.symbol,
        func.arity,
        func.registers,
        func.stack_slots.len()
    );
    for (bid, block) in func.blocks.iter().enumerate() {
        let params: Vec<String> = block
            .params
            .iter()
            .map(|r| {
                let ty = func.reg_types.get(r.0).copied().unwrap_or(MirTy::Any);
                format!("r{}: {}", r.0, fmt_ty(ty))
            })
            .collect();
        if params.is_empty() {
            let _ = writeln!(out, "  bb{bid}:");
        } else {
            let _ = writeln!(out, "  bb{bid}({}):", params.join(", "));
        }
        for (dst, inst) in &block.instructions {
            let ty = func.reg_types.get(dst.0).copied().unwrap_or(MirTy::Any);
            let _ = write!(out, "    r{}: {} = ", dst.0, fmt_ty(ty));
            fmt_inst(out, program, inst);
            out.push('\n');
        }
        match &block.terminator {
            None => out.push_str("    <no terminator>\n"),
            Some(Terminator::Unreachable) => out.push_str("    unreachable\n"),
            Some(Terminator::Return(r)) => {
                let _ = writeln!(out, "    return r{}", r.0);
            }
            Some(Terminator::Jump(target, args)) => {
                if args.is_empty() {
                    let _ = writeln!(out, "    jump bb{}", target.0);
                } else {
                    let _ = writeln!(out, "    jump bb{}({})", target.0, fmt_regs(args));
                }
            }
            Some(Terminator::Branch { condition, yes, no }) => {
                let _ = writeln!(out, "    br r{}, bb{}, bb{}", condition.0, yes.0, no.0);
            }
            Some(Terminator::Invoke {
                target,
                arguments,
                normal,
                unwind,
                cleanup,
                keep_result,
            }) => {
                let callee = match target {
                    Target::Function(fid) => {
                        let sym = program
                            .functions
                            .get(fid.0)
                            .map_or("?", |f| f.symbol.as_str());
                        format!("f{} @{sym}", fid.0)
                    }
                    Target::FunctionWithEnv {
                        function,
                        environment,
                    } => {
                        let sym = program
                            .functions
                            .get(function.0)
                            .map_or("?", |f| f.symbol.as_str());
                        format!("f{} @{sym}[env=r{}]", function.0, environment.0)
                    }
                    Target::Runtime(op) => format!("rt::{}", op.symbol()),
                    Target::Draft(op) => format!("draft::{}", op.symbol()),
                    Target::Foreign(fid) => {
                        let name = program
                            .foreign_fns
                            .get(fid.0)
                            .map_or("?", |f| f.ril_name.as_str());
                        format!("foreign::{}({name})", fid.0)
                    }
                    Target::Indirect {
                        address,
                        environment,
                    } => format!("indirect(r{}, env=r{})", address.0, environment.0),
                };
                let mut flags = Vec::new();
                if *cleanup {
                    flags.push("cleanup");
                }
                if !*keep_result {
                    flags.push("void");
                }
                let flag_str = if flags.is_empty() {
                    String::new()
                } else {
                    format!(" [{}]", flags.join(", "))
                };
                let _ = writeln!(
                    out,
                    "    invoke {callee}({}) -> bb{} unwind bb{}{flag_str}",
                    fmt_regs(arguments),
                    normal.0,
                    unwind.0
                );
            }
        }
    }
    out.push_str("}\n");
}

impl Program {
    /// Formats this MIR program in a concise, human-readable SSA assembly representation.
    pub fn format_pretty(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "; Ril MIR (functions={}, entry=f{}, rodata={}, tags={}, shapes={})",
            self.functions.len(),
            self.entry.0,
            self.rodata.len(),
            self.tag_names.len(),
            self.record_shapes.len()
        );
        if !self.tag_names.is_empty() {
            let _ = writeln!(out, "; tags: {:?}", self.tag_names);
        }
        for (idx, func) in self.functions.iter().enumerate() {
            out.push('\n');
            fmt_function(&mut out, self, idx, func);
        }
        out
    }
}
