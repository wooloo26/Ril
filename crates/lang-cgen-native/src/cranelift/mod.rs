mod abi;
mod liveness;
mod translate;

use std::collections::HashMap;

use cranelift_codegen::{
    ir::types,
    isa,
    settings::{self, Configurable as _},
};
use cranelift_module::{DataDescription, DataId, FuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use lang_source::diag::Diagnostic;
use sha2::{Digest as _, Sha256};

use lang_mir::{self, FunctionId, Instruction, Target, Terminator};

type Result<T> = std::result::Result<T, Diagnostic>;

const TAG_UNIT: i64 = lang_abi::value::TAG_UNIT as i64;
const TAG_FALSE: i64 = lang_abi::value::TAG_FALSE as i64;
const TAG_TRUE: i64 = lang_abi::value::TAG_TRUE as i64;

/// Cranelift backend optimization level exposed to `ril build` / `ril run`.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum OptLevel {
    #[default]
    None,
    Speed,
    SpeedAndSize,
}

impl OptLevel {
    const fn as_cranelift(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Speed => "speed",
            Self::SpeedAndSize => "speed_and_size",
        }
    }
}

fn diagnostic(error: impl std::fmt::Display) -> Diagnostic {
    Diagnostic::unsupported(format!("native code generation: {error}"))
}

#[cfg(feature = "native-runtime")]
fn target(pic: bool, opt_level: OptLevel) -> Result<isa::OwnedTargetIsa> {
    target_for_triple(pic, opt_level, None)
}

fn target_for_triple(
    pic: bool,
    opt_level: OptLevel,
    triple_str: Option<&str>,
) -> Result<isa::OwnedTargetIsa> {
    let mut flags = settings::builder();
    flags
        .set("is_pic", if pic { "true" } else { "false" })
        .map_err(diagnostic)?;
    flags
        .set("opt_level", opt_level.as_cranelift())
        .map_err(diagnostic)?;
    flags.set("unwind_info", "true").map_err(diagnostic)?;
    flags
        .set("probestack_strategy", "inline")
        .map_err(diagnostic)?;
    flags
        .set(
            "enable_verifier",
            if cfg!(debug_assertions) {
                "true"
            } else {
                "false"
            },
        )
        .map_err(diagnostic)?;
    let builder = if let Some(raw) = triple_str {
        let triple: target_lexicon::Triple = raw
            .parse()
            .map_err(|err| diagnostic(format!("invalid target triple {raw:?}: {err}")))?;
        if triple.pointer_width() != Ok(target_lexicon::PointerWidth::U64) {
            return Err(diagnostic(format!(
                "the Ril native Cranelift ABI requires a 64-bit target triple (got '{raw}'); use '--target c --freestanding' for 32-bit MCUs"
            )));
        }
        cranelift_codegen::isa::lookup(triple).map_err(|err| {
            diagnostic(format!(
                "unsupported Cranelift target triple {raw:?}: {err}"
            ))
        })?
    } else {
        cranelift_native::builder().map_err(diagnostic)?
    };
    let isa = builder
        .finish(settings::Flags::new(flags))
        .map_err(diagnostic)?;
    if isa.pointer_type() != types::I64 {
        return Err(diagnostic(
            "the Ril native ABI requires a 64-bit host target",
        ));
    }
    Ok(isa)
}

fn triple_is_macos(triple_str: Option<&str>) -> bool {
    if let Some(raw) = triple_str {
        raw.contains("darwin") || raw.contains("macos")
    } else {
        cfg!(target_os = "macos")
    }
}

pub fn object(program: &lang_mir::Program) -> Result<Vec<u8>> {
    object_with_opt(program, OptLevel::None)
}

pub fn object_with_opt(program: &lang_mir::Program, opt_level: OptLevel) -> Result<Vec<u8>> {
    let triple = program.target_triple.as_deref();
    let mut object = ObjectBuilder::new(
        target_for_triple(true, opt_level, triple)?,
        "program",
        default_libcall_names(),
    )
    .map_err(diagnostic)?;
    object.unwind_info(!triple_is_macos(triple));
    let mut module = ObjectModule::new(object);
    let use_core_rt = program_uses_core_runtime(program);
    let _ =
        MirToClifTranslator::compile_unit(&mut module, program, None, false, use_core_rt, false)?;
    module.finish().emit().map_err(diagnostic)
}

/// Emits a PIC native object file for `--target native --unit lib/cdylib` where every
/// `program.exports` MIR function is exported (`Linkage::Export`) and no `main` entry is emitted.
pub fn library_object_with_opt(
    program: &lang_mir::Program,
    opt_level: OptLevel,
) -> Result<Vec<u8>> {
    let triple = program.target_triple.as_deref();
    let mut object = ObjectBuilder::new(
        target_for_triple(true, opt_level, triple)?,
        "program",
        default_libcall_names(),
    )
    .map_err(diagnostic)?;
    object.unwind_info(false);
    let mut module = ObjectModule::new(object);
    let use_core_rt = program_uses_core_runtime(program);
    let _ =
        MirToClifTranslator::compile_unit(&mut module, program, None, false, use_core_rt, true)?;
    module.finish().emit().map_err(diagnostic)
}

/// Returns `true` when every function reachable from `program.entry` and `program.exports`
/// (along live CFG blocks) performs zero GC allocations and invokes only `lang-rt-core` symbols.
pub fn program_uses_core_runtime(program: &lang_mir::Program) -> bool {
    lang_mir::ProgramAnalysis::compute(program).uses_core_runtime()
}

/// Deterministic CGU partition mapping each function index to its owning CGU index `0..count`.
pub fn cgu_owners(program: &lang_mir::Program, cgu_count: usize) -> (usize, Vec<usize>) {
    let count = cgu_count.max(1).min(program.functions.len().max(1));
    let owners = program
        .functions
        .iter()
        .enumerate()
        .map(|(idx, function)| {
            if count <= 1 || FunctionId(idx) == program.entry {
                0
            } else {
                let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
                for &b in function.symbol.as_bytes() {
                    hash ^= u64::from(b);
                    hash = hash.wrapping_mul(0x0100_0000_01b3);
                }
                usize::try_from(hash % (count as u64)).unwrap_or(0)
            }
        })
        .collect();
    (count, owners)
}

fn hash_fn_ref(
    h: &mut Sha256,
    program: &lang_mir::Program,
    fn_may_alloc: &[bool],
    fid: FunctionId,
) {
    if let Some(f) = program.functions.get(fid.0) {
        h.update(f.symbol.as_bytes());
        h.update([0]);
        h.update((f.arity as u64).to_le_bytes());
        h.update((f.param_abi.len() as u64).to_le_bytes());
        for &abi in &f.param_abi {
            h.update([abi as u8]);
        }
        h.update([
            f.ret_abi as u8,
            u8::from(f.nounwind),
            f.mem_policy as u8,
            u8::from(fn_may_alloc.get(fid.0).copied().unwrap_or(true)),
        ]);
        h.update(f.sret_bytes.to_le_bytes());
    } else {
        h.update(b"<missing>");
    }
}

/// Computes a content-addressed SHA-256 fingerprint for a single CGU in `program`,
/// normalizing `FunctionId` operands to `(symbol, arity, nounwind, may_alloc)` and rodata indices
/// to their SHA-256 digests so unrelated edits in other CGUs do not invalidate this CGU.
pub fn cgu_fingerprint(
    program: &lang_mir::Program,
    owners: &[usize],
    cgu: usize,
    opt_level: OptLevel,
) -> [u8; 32] {
    let fn_may_alloc = liveness::compute_fn_may_alloc(program);
    let mut h = Sha256::new();
    h.update(b"ril-cgu-v1\0");
    if let Some(triple) = &program.target_triple {
        h.update(triple.as_bytes());
    }
    h.update([0]);
    h.update(opt_level.as_cranelift().as_bytes());
    h.update([0]);
    h.update([u8::from(program_uses_core_runtime(program))]);
    h.update((cgu as u64).to_le_bytes());
    if cgu == 0 {
        hash_fn_ref(&mut h, program, &fn_may_alloc, program.entry);
        h.update((program.tag_names.len() as u64).to_le_bytes());
        for tag in &program.tag_names {
            h.update(tag.as_bytes());
            h.update([0]);
        }
        h.update((program.record_shapes.len() as u64).to_le_bytes());
        for shape in &program.record_shapes {
            h.update((shape.len() as u64).to_le_bytes());
            for (name, is_f64) in shape {
                h.update(name.as_bytes());
                h.update([u8::from(*is_f64)]);
            }
        }
        for blob in &program.rodata {
            if blob.bytes.len() >= 256 {
                h.update(b"rodata:");
                h.update(blob.sha256);
            }
        }
        h.update((program.statics.len() as u64).to_le_bytes());
        for slot in &program.statics {
            match slot {
                lang_mir::StaticSlot::Atomic8(v) => {
                    h.update([1, *v]);
                }
                lang_mir::StaticSlot::Atomic32(v) => {
                    h.update([2]);
                    h.update(v.to_le_bytes());
                }
                lang_mir::StaticSlot::Atomic64(v) => {
                    h.update([3]);
                    h.update(v.to_le_bytes());
                }
                lang_mir::StaticSlot::CriticalCell {
                    words,
                    record_shape_id,
                } => {
                    h.update([4]);
                    h.update(record_shape_id.unwrap_or(u32::MAX).to_le_bytes());
                    h.update((words.len() as u64).to_le_bytes());
                    for w in words {
                        h.update(w.to_le_bytes());
                    }
                }
                lang_mir::StaticSlot::IrqRingU8 { cap } => {
                    h.update([5]);
                    h.update((*cap as u64).to_le_bytes());
                }
            }
        }
        h.update((program.interrupts.len() as u64).to_le_bytes());
        for isr in &program.interrupts {
            h.update(isr.symbol.as_bytes());
            h.update([0]);
            hash_fn_ref(&mut h, program, &fn_may_alloc, isr.function);
        }
    }
    for (idx, func) in program.functions.iter().enumerate() {
        if owners.get(idx).copied() != Some(cgu) {
            continue;
        }
        h.update(b"fn:");
        h.update(func.symbol.as_bytes());
        h.update([0]);
        h.update((func.arity as u64).to_le_bytes());
        for &abi in &func.param_abi {
            h.update([abi as u8]);
        }
        h.update([func.ret_abi as u8, func.mem_policy as u8]);
        h.update(func.sret_bytes.to_le_bytes());
        h.update((func.reg_domains.len() as u64).to_le_bytes());
        for &dom in &func.reg_domains {
            h.update([dom as u8]);
        }
        h.update((func.registers as u64).to_le_bytes());
        h.update((func.stack_slots.len() as u64).to_le_bytes());
        for ty in &func.stack_slots {
            h.update([*ty as u8]);
        }
        h.update([u8::from(func.nounwind)]);
        if let Some(loc_id) = func.source_loc
            && let Some(loc) = program.source_locs.get(loc_id as usize)
        {
            h.update(loc.file.as_bytes());
            h.update(loc.line.to_le_bytes());
            h.update(loc.column.to_le_bytes());
        }
        for ty in &func.reg_types {
            h.update([*ty as u8]);
        }
        h.update((func.blocks.len() as u64).to_le_bytes());
        for block in &func.blocks {
            h.update((block.params.len() as u64).to_le_bytes());
            for p in &block.params {
                h.update((p.0 as u64).to_le_bytes());
            }
            h.update((block.instructions.len() as u64).to_le_bytes());
            for (dst, inst) in &block.instructions {
                h.update((dst.0 as u64).to_le_bytes());
                match inst {
                    Instruction::FunctionAddress(fid) => {
                        h.update([1]);
                        hash_fn_ref(&mut h, program, &fn_may_alloc, *fid);
                    }
                    Instruction::StaticText(i) => {
                        h.update([2]);
                        if let Some(blob) = program.rodata.get(*i) {
                            h.update(blob.sha256);
                            h.update((blob.bytes.len() as u64).to_le_bytes());
                        }
                    }
                    Instruction::StaticBytes(i) => {
                        h.update([3]);
                        if let Some(blob) = program.rodata.get(*i) {
                            h.update(blob.sha256);
                            h.update((blob.bytes.len() as u64).to_le_bytes());
                        }
                    }
                    Instruction::Handle(v) => {
                        h.update([4]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::ConstSmallInt(v) => {
                        h.update([5]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::RawU64(v) => {
                        h.update([6]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::Environment => h.update([7]),
                    Instruction::Integer(b) => {
                        h.update([8]);
                        h.update((b.len() as u64).to_le_bytes());
                        h.update(b);
                    }
                    Instruction::Float(bits) => {
                        h.update([9]);
                        h.update(bits.to_le_bytes());
                    }
                    Instruction::FloatConst(bits) => {
                        h.update([10]);
                        h.update(bits.to_le_bytes());
                    }
                    Instruction::BoxF64(r) => {
                        h.update([11]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::UnboxF64(r) => {
                        h.update([12]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BitcastF64ToU64(r) => {
                        h.update([13]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BitcastU64ToF64(r) => {
                        h.update([130]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::FloatBinOp { op, left, right } => {
                        h.update([14, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::FloatCmp { op, left, right } => {
                        h.update([15, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::FloatUnaryOp { op, value } => {
                        h.update([16, *op as u8]);
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::IntToF64(r) => {
                        h.update([17]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::F32Const(bits) => {
                        h.update([131]);
                        h.update(bits.to_le_bytes());
                    }
                    Instruction::BoxF32(r) => {
                        h.update([132]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::UnboxF32(r) => {
                        h.update([133]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::F32BinOp { op, left, right } => {
                        h.update([134, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::F32Cmp { op, left, right } => {
                        h.update([135, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::F32UnaryOp { op, value } => {
                        h.update([136, *op as u8]);
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::IntToF32(r) => {
                        h.update([137]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::F32ToF64(r) => {
                        h.update([138]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::F64ToF32(r) => {
                        h.update([139]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BitcastF32ToU32(r) => {
                        h.update([140]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BitcastU32ToF32(r) => {
                        h.update([141]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::Text(b) => {
                        h.update([18]);
                        h.update((b.len() as u64).to_le_bytes());
                        h.update(b);
                    }
                    Instruction::Bytes(b) => {
                        h.update([19]);
                        h.update((b.len() as u64).to_le_bytes());
                        h.update(b);
                    }
                    Instruction::IntBinOp { op, left, right } => {
                        h.update([20, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::IntUnaryOp { op, value } => {
                        h.update([21, *op as u8]);
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::I64ToU64(r) => {
                        h.update([143]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U64ToI64(r) => {
                        h.update([144]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::RefineSmallInt(r) => {
                        h.update([142]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BoolNot(r) => {
                        h.update([22]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::EqConst { value, constant } => {
                        h.update([23]);
                        h.update((value.0 as u64).to_le_bytes());
                        h.update(constant.to_le_bytes());
                    }
                    Instruction::StackLoad(slot) => {
                        h.update([24]);
                        h.update((*slot as u64).to_le_bytes());
                    }
                    Instruction::StackStore { slot, value } => {
                        h.update([25]);
                        h.update((*slot as u64).to_le_bytes());
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::StackArrayInit { count, elem } => {
                        h.update([27, *elem as u8]);
                        h.update((*count as u64).to_le_bytes());
                    }
                    Instruction::ConstU64(v) => {
                        h.update([30]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::ConstI64(v) => {
                        h.update([31]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::BoxU64(r) => {
                        h.update([32]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::UnboxU64(r) => {
                        h.update([33]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::BoxI64(r) => {
                        h.update([34]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::UnboxI64(r) => {
                        h.update([35]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U64ToSmallInt(r) => {
                        h.update([36]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::I64ToSmallInt(r) => {
                        h.update([37]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U64BinOp { op, left, right } => {
                        h.update([38, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::I64BinOp { op, left, right } => {
                        h.update([39, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::I64Neg(r) => {
                        h.update([40]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U64WrapOp { op, left, right } => {
                        h.update([41, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::StaticSlotAddr(idx) => {
                        h.update([43]);
                        h.update((*idx as u64).to_le_bytes());
                    }
                    Instruction::ConstU32(v) => {
                        h.update([44]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::ConstI32(v) => {
                        h.update([45]);
                        h.update(v.to_le_bytes());
                    }
                    Instruction::UnboxU32(r) => {
                        h.update([46]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::UnboxI32(r) => {
                        h.update([47]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U32ToSmallInt(r) => {
                        h.update([48]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::I32ToSmallInt(r) => {
                        h.update([49]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U32BinOp { op, left, right } => {
                        h.update([50, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::I32BinOp { op, left, right } => {
                        h.update([51, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::I32Neg(r) => {
                        h.update([52]);
                        h.update((r.0 as u64).to_le_bytes());
                    }
                    Instruction::U32WrapOp { op, left, right } => {
                        h.update([53, *op as u8]);
                        h.update((left.0 as u64).to_le_bytes());
                        h.update((right.0 as u64).to_le_bytes());
                    }
                    Instruction::U32BitUnary { op, value } => {
                        h.update([54, *op as u8]);
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::U64BitUnary { op, value } => {
                        h.update([42, *op as u8]);
                        h.update((value.0 as u64).to_le_bytes());
                    }
                    Instruction::StackCompositeInit {
                        kind,
                        len,
                        aux,
                        ptr_mask,
                    } => {
                        let k = match kind {
                            lang_mir::StackCompositeKind::Record => 0u8,
                            lang_mir::StackCompositeKind::Tuple
                            | lang_mir::StackCompositeKind::ScopedEnvironment(_) => 1u8,
                            lang_mir::StackCompositeKind::Tag => 2u8,
                        };
                        h.update([28, k]);
                        h.update((*len as u64).to_le_bytes());
                        h.update(aux.to_le_bytes());
                        h.update(ptr_mask.to_le_bytes());
                    }
                    Instruction::StackSretBuf(bytes) => {
                        h.update([29]);
                        h.update(bytes.to_le_bytes());
                    }
                    Instruction::RuntimeCall { op, arguments } => {
                        h.update([26]);
                        h.update(op.symbol().as_bytes());
                        h.update([0]);
                        h.update((arguments.len() as u64).to_le_bytes());
                        for a in arguments {
                            h.update((a.0 as u64).to_le_bytes());
                        }
                    }
                }
            }
            match &block.terminator {
                None => h.update([0]),
                Some(Terminator::Unreachable) => h.update([1]),
                Some(Terminator::Return(r)) => {
                    h.update([2]);
                    h.update((r.0 as u64).to_le_bytes());
                }
                Some(Terminator::Jump(b, args)) => {
                    h.update([3]);
                    h.update((b.0 as u64).to_le_bytes());
                    h.update((args.len() as u64).to_le_bytes());
                    for a in args {
                        h.update((a.0 as u64).to_le_bytes());
                    }
                }
                Some(Terminator::Branch { condition, yes, no }) => {
                    h.update([4]);
                    h.update((condition.0 as u64).to_le_bytes());
                    h.update((yes.0 as u64).to_le_bytes());
                    h.update((no.0 as u64).to_le_bytes());
                }
                Some(Terminator::Invoke {
                    target,
                    arguments,
                    normal,
                    unwind,
                    cleanup,
                    keep_result,
                }) => {
                    h.update([5]);
                    match target {
                        Target::Function(fid) => {
                            h.update([1]);
                            hash_fn_ref(&mut h, program, &fn_may_alloc, *fid);
                        }
                        Target::FunctionWithEnv {
                            function,
                            environment,
                        } => {
                            h.update([2]);
                            hash_fn_ref(&mut h, program, &fn_may_alloc, *function);
                            h.update((environment.0 as u64).to_le_bytes());
                        }
                        Target::Runtime(op) => {
                            h.update([3]);
                            h.update(op.symbol().as_bytes());
                            h.update([0]);
                        }
                        Target::Draft(op) => {
                            h.update([4]);
                            h.update(op.symbol().as_bytes());
                        }
                        Target::Foreign(fid) => {
                            h.update([6]);
                            h.update((fid.0 as u64).to_le_bytes());
                        }
                        Target::Indirect {
                            address,
                            environment,
                        } => {
                            h.update([5]);
                            h.update((address.0 as u64).to_le_bytes());
                            h.update((environment.0 as u64).to_le_bytes());
                        }
                    }
                    h.update((arguments.len() as u64).to_le_bytes());
                    for a in arguments {
                        h.update((a.0 as u64).to_le_bytes());
                    }
                    h.update((normal.0 as u64).to_le_bytes());
                    h.update((unwind.0 as u64).to_le_bytes());
                    h.update([u8::from(*cleanup), u8::from(*keep_result)]);
                }
            }
        }
    }
    h.finalize().into()
}

/// Compiles a single CGU into an object file.
pub fn compile_cgu_object(
    program: &lang_mir::Program,
    owners: &[usize],
    cgu: usize,
    opt_level: OptLevel,
) -> Result<Vec<u8>> {
    let name = format!("cgu.{cgu}");
    let triple = program.target_triple.as_deref();
    let mut object = ObjectBuilder::new(
        target_for_triple(true, opt_level, triple)?,
        name,
        default_libcall_names(),
    )
    .map_err(diagnostic)?;
    object.unwind_info(!triple_is_macos(triple));
    let mut module = ObjectModule::new(object);
    MirToClifTranslator::compile_cgu(&mut module, program, owners, cgu)?;
    module.finish().emit().map_err(diagnostic)
}

/// Compile a MIR program into `cgu_count` single-owner object files in parallel using
/// deterministic canonical symbol partitioning (`Linkage::Export` in the owning CGU,
/// `Linkage::Import` in all other CGUs). The executable `main` wrapper is emitted in CGU 0.
pub fn objects_with_opt(
    program: &lang_mir::Program,
    cgu_count: usize,
    opt_level: OptLevel,
) -> Result<Vec<Vec<u8>>> {
    let (count, owners) = cgu_owners(program, cgu_count);
    if count <= 1 {
        return Ok(vec![object_with_opt(program, opt_level)?]);
    }
    let workers = std::thread::available_parallelism()
        .map(std::num::NonZeroUsize::get)
        .unwrap_or(1)
        .clamp(1, count);
    let next_cgu = std::sync::atomic::AtomicUsize::new(0);
    let results: Vec<std::sync::Mutex<Option<Result<Vec<u8>>>>> =
        (0..count).map(|_| std::sync::Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let cgu = next_cgu.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if cgu >= count {
                        break;
                    }
                    let res = compile_cgu_object(program, &owners, cgu, opt_level);
                    if let Some(slot) = results.get(cgu)
                        && let Ok(mut guard) = slot.lock()
                    {
                        *guard = Some(res);
                    }
                }
            });
        }
    });
    let mut objects = Vec::with_capacity(count);
    for (cgu, slot) in results.into_iter().enumerate() {
        let res =
            slot.into_inner().ok().flatten().unwrap_or_else(|| {
                Err(diagnostic(format!("missing object output for CGU {cgu}")))
            })?;
        objects.push(res);
    }
    Ok(objects)
}

pub fn emit_clif(program: &lang_mir::Program) -> Result<String> {
    emit_clif_with_opt(program, OptLevel::None)
}

pub fn emit_clif_with_opt(program: &lang_mir::Program, opt_level: OptLevel) -> Result<String> {
    let object = ObjectBuilder::new(
        target_for_triple(true, opt_level, program.target_triple.as_deref())?,
        "program",
        default_libcall_names(),
    )
    .map_err(diagnostic)?;
    let mut module = ObjectModule::new(object);
    let (_, text) = MirToClifTranslator::compile(&mut module, program, true)?;
    Ok(text)
}

#[cfg(feature = "native-runtime")]
#[allow(
    unsafe_code,
    reason = "execute the verified native entry while its JIT module owns the code"
)]
pub fn jit(program: &lang_mir::Program) -> Result<i32> {
    jit_with_opt(program, OptLevel::None)
}

#[cfg(feature = "native-runtime")]
#[allow(
    unsafe_code,
    reason = "execute the verified native entry while its JIT module owns the code"
)]
pub fn jit_with_opt(program: &lang_mir::Program, opt_level: OptLevel) -> Result<i32> {
    use cranelift_jit::{JITBuilder, JITModule};

    let mut builder = JITBuilder::with_isa(target(false, opt_level)?, default_libcall_names());
    builder.symbols(lang_rt::symbols());
    let mut module = JITModule::new(builder);
    let (entry, _) = MirToClifTranslator::compile(&mut module, program, false)?;
    module.finalize_definitions().map_err(diagnostic)?;
    let address = module.get_finalized_function(entry);
    // SAFETY: the translator defines entry with the platform C signature () -> i32.
    // Runtime imports are bound to the linked Ril ABI and the JIT module stays alive
    // during execution.
    let execute = unsafe { std::mem::transmute::<*const u8, extern "C" fn() -> i32>(address) };
    Ok(execute())
}

#[cfg(feature = "native-runtime")]
pub fn jit_with_opt_and_args(
    program: &lang_mir::Program,
    opt_level: OptLevel,
    argv: Option<Vec<String>>,
) -> Result<i32> {
    let Some(argv) = argv else {
        return jit_with_opt(program, opt_level);
    };
    let session = JitTestSession::compile(program, opt_level)?;
    let gc_stress = std::env::var_os("RIL_GC_STRESS").is_some();
    session.run_with_args(program.entry, gc_stress, argv)
}

/// Reusable JIT-compiled test module executing individual 0-arg test functions in fresh
/// `lang_rt::Runtime` instances with per-test GC stress control and exact panic/error capture.
#[cfg(feature = "native-runtime")]
pub struct JitTestSession {
    module: cranelift_jit::JITModule,
    functions: Vec<FuncId>,
    tag_names: Vec<String>,
    record_shapes: Vec<Vec<(String, bool)>>,
}

#[cfg(feature = "native-runtime")]
impl JitTestSession {
    pub fn compile(program: &lang_mir::Program, opt_level: OptLevel) -> Result<Self> {
        use cranelift_jit::{JITBuilder, JITModule};

        let mut builder = JITBuilder::with_isa(target(false, opt_level)?, default_libcall_names());
        builder.symbols(lang_rt::symbols());
        let mut module = JITModule::new(builder);
        let (_, _, functions) = MirToClifTranslator::compile_with_ids(&mut module, program, false)?;
        module.finalize_definitions().map_err(diagnostic)?;
        Ok(Self {
            module,
            functions,
            tag_names: program.tag_names.clone(),
            record_shapes: program.record_shapes.clone(),
        })
    }

    #[allow(
        unsafe_code,
        reason = "invoke a verified 0-arg MIR test function while JITModule owns the code"
    )]
    pub fn run(&self, fn_id: FunctionId, gc_stress: bool) -> Result<lang_rt::FinishOutcome> {
        let func_id = self
            .functions
            .get(fn_id.0)
            .copied()
            .ok_or_else(|| diagnostic(format!("test function {:?} out of range", fn_id)))?;
        let address = self.module.get_finalized_function(func_id);
        let mut rt = lang_rt::Runtime::new_with_stress(gc_stress);
        rt.gc.register_tag_names(&self.tag_names);
        rt.gc.register_record_shapes(&self.record_shapes);
        // SAFETY: every 0-arg Ril MIR function uses the uniform C ABI (*mut Runtime, i64) -> i64,
        // `rt` is a valid aligned Runtime, and `self.module` stays alive across the call.
        let execute = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*mut lang_rt::Runtime, i64) -> i64>(
                address,
            )
        };
        let raw = execute(&raw mut rt, TAG_UNIT);
        Ok(rt.finish_outcome(lang_rt::Value(u64::from_ne_bytes(raw.to_ne_bytes()))))
    }

    #[allow(
        unsafe_code,
        reason = "invoke a verified 0-arg MIR function with overridden argv while JITModule owns the code"
    )]
    pub fn run_with_args(
        &self,
        fn_id: FunctionId,
        gc_stress: bool,
        argv: Vec<String>,
    ) -> Result<i32> {
        let func_id = self
            .functions
            .get(fn_id.0)
            .copied()
            .ok_or_else(|| diagnostic(format!("function {:?} out of range", fn_id)))?;
        let address = self.module.get_finalized_function(func_id);
        let mut rt = lang_rt::Runtime::new_with_stress(gc_stress);
        rt.set_argv(argv);
        rt.gc.register_tag_names(&self.tag_names);
        rt.gc.register_record_shapes(&self.record_shapes);
        // SAFETY: every 0-arg Ril MIR function uses the uniform C ABI (*mut Runtime, i64) -> i64,
        // `rt` is a valid aligned Runtime, and `self.module` stays alive across the call.
        let execute = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*mut lang_rt::Runtime, i64) -> i64>(
                address,
            )
        };
        let raw = execute(&raw mut rt, TAG_UNIT);
        Ok(rt.finish(lang_rt::Value(u64::from_ne_bytes(raw.to_ne_bytes()))))
    }

    #[allow(
        unsafe_code,
        reason = "invoke a verified 0-arg MIR function with captured stdio while JITModule owns the code"
    )]
    pub fn run_captured(
        &self,
        fn_id: FunctionId,
        gc_stress: bool,
    ) -> Result<(i32, Vec<u8>, Vec<u8>)> {
        self.run_captured_with_args(fn_id, gc_stress, None)
    }

    #[allow(
        unsafe_code,
        reason = "invoke a verified 0-arg MIR function with captured stdio and optional argv while JITModule owns the code"
    )]
    pub fn run_captured_with_args(
        &self,
        fn_id: FunctionId,
        gc_stress: bool,
        argv: Option<Vec<String>>,
    ) -> Result<(i32, Vec<u8>, Vec<u8>)> {
        let func_id = self
            .functions
            .get(fn_id.0)
            .copied()
            .ok_or_else(|| diagnostic(format!("function {:?} out of range", fn_id)))?;
        let address = self.module.get_finalized_function(func_id);
        let mut rt = lang_rt::Runtime::new_captured(gc_stress);
        if let Some(args) = argv {
            rt.set_argv(args);
        }
        rt.gc.register_tag_names(&self.tag_names);
        rt.gc.register_record_shapes(&self.record_shapes);
        // SAFETY: every 0-arg Ril MIR function uses the uniform C ABI (*mut Runtime, i64) -> i64,
        // `rt` is a valid aligned Runtime, and `self.module` stays alive across the call.
        let execute = unsafe {
            std::mem::transmute::<*const u8, extern "C" fn(*mut lang_rt::Runtime, i64) -> i64>(
                address,
            )
        };
        let raw = execute(&raw mut rt, TAG_UNIT);
        Ok(rt.finish_captured(lang_rt::Value(u64::from_ne_bytes(raw.to_ne_bytes()))))
    }
}

#[cfg(feature = "native-runtime")]
pub fn jit_captured_with_opt(
    program: &lang_mir::Program,
    opt_level: OptLevel,
    gc_stress: bool,
) -> Result<(i32, Vec<u8>, Vec<u8>)> {
    jit_captured_with_opt_and_args(program, opt_level, gc_stress, None)
}

#[cfg(feature = "native-runtime")]
pub fn jit_captured_with_opt_and_args(
    program: &lang_mir::Program,
    opt_level: OptLevel,
    gc_stress: bool,
    argv: Option<Vec<String>>,
) -> Result<(i32, Vec<u8>, Vec<u8>)> {
    let session = JitTestSession::compile(program, opt_level)?;
    session.run_captured_with_args(program.entry, gc_stress, argv)
}

struct MirToClifTranslator<'a, M> {
    module: &'a mut M,
    functions: Vec<Option<FuncId>>,
    fn_nounwind: Vec<bool>,
    fn_may_alloc: Vec<bool>,
    data_pool: HashMap<Box<[u8]>, DataId>,
    rodata_ids: Vec<(DataId, usize, u32)>,
    static_ids: Vec<DataId>,
    emit_text: bool,
    use_core_rt: bool,
}

impl<'a, M: Module> MirToClifTranslator<'a, M> {
    fn compile(
        module: &'a mut M,
        program: &lang_mir::Program,
        emit_text: bool,
    ) -> Result<(FuncId, String)> {
        let (entry, ir, _) = Self::compile_with_ids(module, program, emit_text)?;
        Ok((entry, ir))
    }

    fn compile_with_ids(
        module: &'a mut M,
        program: &lang_mir::Program,
        emit_text: bool,
    ) -> Result<(FuncId, String, Vec<FuncId>)> {
        let (entry, ir, functions) =
            Self::compile_unit(module, program, None, emit_text, false, false)?;
        let entry = entry.ok_or_else(|| diagnostic("missing executable entry wrapper"))?;
        let functions = functions
            .into_iter()
            .map(|f| f.ok_or_else(|| diagnostic("missing compiled JIT function ID")))
            .collect::<Result<Vec<_>>>()?;
        Ok((entry, ir, functions))
    }

    fn compile_cgu(
        module: &'a mut M,
        program: &lang_mir::Program,
        owners: &[usize],
        cgu: usize,
    ) -> Result<()> {
        let use_core_rt = program_uses_core_runtime(program);
        let _ = Self::compile_unit(
            module,
            program,
            Some((owners, cgu)),
            false,
            use_core_rt,
            false,
        )?;
        Ok(())
    }

    fn compile_unit(
        module: &'a mut M,
        program: &lang_mir::Program,
        cgu_partition: Option<(&[usize], usize)>,
        emit_text: bool,
        use_core_wrapper: bool,
        is_library: bool,
    ) -> Result<(Option<FuncId>, String, Vec<Option<FuncId>>)> {
        let mut compiler = MirToClifTranslator {
            module,
            functions: Vec::new(),
            fn_nounwind: program.functions.iter().map(|f| f.nounwind).collect(),
            fn_may_alloc: liveness::compute_fn_may_alloc(program),
            data_pool: HashMap::new(),
            rodata_ids: Vec::with_capacity(program.rodata.len()),
            static_ids: Vec::with_capacity(program.statics.len()),
            emit_text,
            use_core_rt: use_core_wrapper,
        };
        for blob in &program.rodata {
            let shared_cgu = cgu_partition.map(|(_, cgu)| cgu);
            let id = if let Some(cgu) = shared_cgu
                && blob.bytes.len() >= 256
            {
                let sym = format!("__ril_rodata_{}", blob.hex16());
                let linkage = if cgu == 0 {
                    Linkage::Export
                } else {
                    Linkage::Import
                };
                let id = compiler
                    .module
                    .declare_data(&sym, linkage, false, false)
                    .map_err(diagnostic)?;
                if cgu == 0 {
                    let mut description = DataDescription::new();
                    description.define(blob.bytes.as_ref().into());
                    compiler
                        .module
                        .define_data(id, &description)
                        .map_err(diagnostic)?;
                }
                id
            } else {
                let id = compiler
                    .module
                    .declare_anonymous_data(false, false)
                    .map_err(diagnostic)?;
                let mut description = DataDescription::new();
                description.define(if blob.bytes.is_empty() {
                    Box::new([0])
                } else {
                    blob.bytes.as_ref().into()
                });
                compiler
                    .module
                    .define_data(id, &description)
                    .map_err(diagnostic)?;
                id
            };
            let scalar_len = core::str::from_utf8(&blob.bytes).map_or(0u32, |s| {
                u32::try_from(s.chars().count()).unwrap_or(u32::MAX)
            });
            compiler.rodata_ids.push((id, blob.bytes.len(), scalar_len));
        }
        for (idx, slot) in program.statics.iter().enumerate() {
            let is_owner = cgu_partition.is_none_or(|(_, cgu)| cgu == 0);
            let id = if let Some((_, cgu)) = cgu_partition {
                let sym = format!("__ril_static_{idx}");
                let linkage = if cgu == 0 {
                    Linkage::Export
                } else {
                    Linkage::Import
                };
                compiler
                    .module
                    .declare_data(&sym, linkage, true, false)
                    .map_err(diagnostic)?
            } else {
                compiler
                    .module
                    .declare_anonymous_data(true, false)
                    .map_err(diagnostic)?
            };
            if is_owner {
                let mut description = DataDescription::new();
                description.set_align(8);
                match slot {
                    lang_mir::StaticSlot::Atomic8(v) => {
                        let mut bytes = [0u8; 8];
                        bytes[0] = *v;
                        description.define(Box::new(bytes));
                    }
                    lang_mir::StaticSlot::Atomic32(v) => {
                        let mut bytes = [0u8; 8];
                        bytes[..4].copy_from_slice(&v.to_le_bytes());
                        description.define(Box::new(bytes));
                    }
                    lang_mir::StaticSlot::Atomic64(v) => {
                        description.define(Box::new(v.to_le_bytes()));
                    }
                    lang_mir::StaticSlot::CriticalCell {
                        words,
                        record_shape_id: None,
                    } => {
                        let w = words.first().copied().unwrap_or(0);
                        description.define(Box::new(w.to_le_bytes()));
                    }
                    lang_mir::StaticSlot::CriticalCell {
                        words,
                        record_shape_id: Some(shape_id),
                    } => {
                        let mut bytes = Vec::with_capacity(24 + words.len() * 8);
                        bytes.extend_from_slice(&0u64.to_le_bytes()); // next
                        bytes.push(lang_abi::heap::KIND_RECORD);
                        bytes.push(lang_abi::heap::FLAG_UNMANAGED);
                        bytes.extend_from_slice(&0u16.to_le_bytes()); // age + _pad
                        bytes.extend_from_slice(&shape_id.to_le_bytes()); // aux
                        bytes.extend_from_slice(&(words.len() as u64).to_le_bytes()); // len
                        for w in words {
                            bytes.extend_from_slice(&w.to_le_bytes());
                        }
                        description.define(bytes.into_boxed_slice());
                    }
                    lang_mir::StaticSlot::IrqRingU8 { cap } => {
                        let buf_id = compiler
                            .module
                            .declare_anonymous_data(true, false)
                            .map_err(diagnostic)?;
                        let mut buf_desc = DataDescription::new();
                        buf_desc.define_zeroinit((*cap).max(1));
                        compiler
                            .module
                            .define_data(buf_id, &buf_desc)
                            .map_err(diagnostic)?;
                        let mut bytes = [0u8; 24];
                        bytes[8..12].copy_from_slice(&(*cap as u32).to_le_bytes());
                        description.define(Box::new(bytes));
                        let buf_gv = compiler
                            .module
                            .declare_data_in_data(buf_id, &mut description);
                        description.write_data_addr(0, buf_gv, 0);
                    }
                }
                compiler
                    .module
                    .define_data(id, &description)
                    .map_err(diagnostic)?;
            }
            compiler.static_ids.push(id);
        }
        let reachable = use_core_wrapper.then(|| lang_mir::reachable_functions(program));
        let is_live = |index: usize| {
            reachable
                .as_ref()
                .is_none_or(|r| r.get(index).copied().unwrap_or(false))
        };
        let owned = |index: usize| {
            cgu_partition.is_none_or(|(owners, cgu)| owners.get(index).copied() == Some(cgu))
                && is_live(index)
        };
        let exported_fns: std::collections::HashSet<usize> =
            program.exports.iter().map(|e| e.function.0).collect();
        for (index, function) in program.functions.iter().enumerate() {
            if !is_live(index) {
                compiler.functions.push(None);
                continue;
            }
            let signature = compiler.mir_function_signature(function);
            let linkage = match cgu_partition {
                None if is_library && exported_fns.contains(&index) => Linkage::Export,
                None => Linkage::Local,
                Some(_) if owned(index) => Linkage::Export,
                Some(_) => Linkage::Import,
            };
            let id = compiler
                .module
                .declare_function(&function.symbol, linkage, &signature)
                .map_err(diagnostic)?;
            compiler.functions.push(Some(id));
        }
        let mut ir = String::new();
        for (index, function) in program.functions.iter().enumerate() {
            if !owned(index) {
                continue;
            }
            let id = compiler.function_id(FunctionId(index))?;
            let code = compiler.translate(id, function)?;
            if emit_text {
                use std::fmt::Write as _;
                writeln!(
                    ir,
                    "\n; {}\n; symbol: {}\n{code}",
                    function.name, function.symbol
                )
                .map_err(diagnostic)?;
            }
        }
        let entry = if !is_library && cgu_partition.is_none_or(|(_, cgu)| cgu == 0) {
            let (entry, wrapper) = if use_core_wrapper {
                compiler.wrapper_core(program.entry)?
            } else {
                compiler.wrapper(program.entry, &program.tag_names, &program.record_shapes)?
            };
            if emit_text {
                use std::fmt::Write as _;
                writeln!(ir, "\n; executable entry\n{wrapper}").map_err(diagnostic)?;
            }
            Some(entry)
        } else {
            None
        };
        Ok((entry, ir, compiler.functions))
    }
}
