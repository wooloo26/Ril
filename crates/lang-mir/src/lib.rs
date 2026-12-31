#![forbid(unsafe_code)]

pub mod analysis;
mod defunctionalize;
mod domains;
pub mod features;
pub mod ffi;
mod fmt;
mod inline;
mod lower;
mod opt;
mod opt_derive;
pub mod oracle_wire;
mod specialize_ctl;
mod specialize_fn_effects;
mod stack_promote;
mod stack_promote_interproc;
mod verify;

use lang_hir::DefinitionId;
use lang_source::diag::Diagnostic;
use lang_ty::TypedProgram;
use serde::{Deserialize, Serialize};

pub use analysis::{
    ProgramAnalysis, RuntimeProfile, int_op_is_small_inline, live_rpo, reachable_functions,
};
pub use features::{required_runtime_features, slice_runtime_sections};
pub use ffi::{
    ExportedFn, FfiField, FfiLiteral, FfiMode, FfiSchema, FfiVariant, ForeignFn, ForeignFnId,
    ForeignParam,
};
pub use lang_abi::features::RuntimeFeatures;
pub use lang_abi::ops::RuntimeOp;
pub use verify::verify_mem_contracts;

#[derive(Clone, Copy, Debug, Default)]
pub struct LowerOptions<'a> {
    pub stack_promote: bool,
    pub no: lang_source::target::NoProfile,
    pub lowering_plan: Option<&'a lang_ty::LoweringPlan>,
}

/// Lowered multi-test MIR program together with the `FunctionId` of each test in input order.
#[derive(Debug)]
pub struct LoweredTestSuite {
    pub program: Program,
    pub test_fns: Vec<FunctionId>,
}

pub fn lower(program: &TypedProgram) -> Result<Program, Diagnostic> {
    lower_with_options(program, LowerOptions::default())
}

pub fn lower_with_options(
    program: &TypedProgram,
    options: LowerOptions<'_>,
) -> Result<Program, Diagnostic> {
    let mut lowered = lower::lower_with_no(program, options.no, options.lowering_plan)?;
    optimize_and_verify(&mut lowered, options)?;
    Ok(lowered)
}

pub fn lower_library_with_options(
    program: &TypedProgram,
    options: LowerOptions<'_>,
) -> Result<Program, Diagnostic> {
    let mut lowered = lower::lower_library_with_no(program, options.no, options.lowering_plan)?;
    optimize_and_verify(&mut lowered, options)?;
    Ok(lowered)
}

pub fn lower_tests_with_options(
    program: &TypedProgram,
    tests: &[DefinitionId],
    options: LowerOptions<'_>,
) -> Result<LoweredTestSuite, Diagnostic> {
    lower_tests_for_target(
        program,
        tests,
        lang_source::target::CompileTarget::Native,
        options,
    )
}

pub fn lower_tests_for_target(
    program: &TypedProgram,
    tests: &[DefinitionId],
    target: lang_source::target::CompileTarget,
    options: LowerOptions<'_>,
) -> Result<LoweredTestSuite, Diagnostic> {
    let mut suite =
        lower::lower_tests_with_no(program, tests, target, options.no, options.lowering_plan)?;
    optimize_and_verify(&mut suite.program, options)?;
    Ok(suite)
}

fn optimize_and_verify(lowered: &mut Program, options: LowerOptions<'_>) -> Result<(), Diagnostic> {
    // Stage A — High-MIR fixpoint: scalar opt, devirtualization/inlining, effect & ctl specialization.
    opt::optimize(lowered);
    inline::inline_program(lowered);
    let abort_dirty = specialize_ctl::specialize_program(lowered);
    if !abort_dirty.is_empty() {
        opt::optimize_functions(lowered, &abort_dirty);
        inline::inline_program(lowered);
    }
    let fn_dirty = specialize_fn_effects::specialize_program(lowered);
    if !fn_dirty.is_empty() {
        opt::optimize_functions(lowered, &fn_dirty);
        inline::inline_program(lowered);
    }
    let defunc_dirty = defunctionalize::defunctionalize_program(lowered);
    if !defunc_dirty.is_empty() {
        opt::optimize_functions(lowered, &defunc_dirty);
        let abort_dirty2 = specialize_ctl::specialize_program(lowered);
        if !abort_dirty2.is_empty() {
            opt::optimize_functions(lowered, &abort_dirty2);
            inline::inline_program(lowered);
        }
        let fn_dirty2 = specialize_fn_effects::specialize_program(lowered);
        if !fn_dirty2.is_empty() {
            opt::optimize_functions(lowered, &fn_dirty2);
            inline::inline_program(lowered);
        }
    }
    let derive_dirty = opt_derive::optimize_program(lowered);
    if !derive_dirty.is_empty() {
        opt::optimize_functions(lowered, &derive_dirty);
    }

    // Stage B — Mid-MIR ABI & memory-domain lowering: pending sret promotion, scalar unboxing,
    // stack scalar replacement, active-arena BoxF64 rewriting, and SSA MemDomain inference.
    let sret_dirty = defunctionalize::apply_pending_sret(lowered);
    if !sret_dirty.is_empty() {
        opt::optimize_functions(lowered, &sret_dirty);
    }
    opt::propagate_interprocedural_return_small_int(lowered);
    opt::unbox_scalar_functions(lowered);
    let has_strict_unmanaged = lowered.functions.iter().any(|f| f.mem_policy.is_strict());
    if options.stack_promote || options.no.is_nogc() || has_strict_unmanaged {
        let promo_dirty = stack_promote::promote_program(lowered);
        if !promo_dirty.is_empty() {
            opt::optimize_functions(lowered, &promo_dirty);
        }
    }
    domains::rewrite_arena_box_f64(lowered);
    domains::infer_domains(lowered);

    // Stage C — Low-MIR backend facts & unconditional GC/NoGC contract verification.
    opt::compute_nounwind(lowered);
    features::mark_task_exports(lowered);
    verify::verify_mem_contracts(lowered)?;
    if cfg!(debug_assertions) {
        verify::verify(lowered)?;
    }
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct FunctionId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct BlockId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Register(pub usize);

/// Static type of a MIR SSA register, separating GC-managed values from raw/immediate words.
#[allow(
    dead_code,
    reason = "typed MIR classification used by verifier and codegen"
)]
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum MirTy {
    Unit,
    Bool,
    SmallInt,
    Int,
    IntU32,
    IntI32,
    IntU64,
    IntI64,
    F32,
    RawF32,
    F64,
    RawF64,
    Never,
    Str,
    Bytes,
    Obj,
    Sum,
    Array,
    Map,
    Closure,
    Continuation,
    RawFnPtr,
    RawU64,
    #[default]
    Any,
}

impl MirTy {
    /// Returns `true` when values of this MIR type may point to a GC-managed heap object
    /// and therefore require a slot in the stack `RootFrame`.
    pub const fn is_gc_managed(self) -> bool {
        !matches!(
            self,
            Self::Unit
                | Self::Bool
                | Self::SmallInt
                | Self::IntU32
                | Self::IntI32
                | Self::IntU64
                | Self::IntI64
                | Self::F32
                | Self::RawF32
                | Self::RawF64
                | Self::Never
                | Self::RawFnPtr
                | Self::RawU64
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum IntBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl IntBinOp {
    pub const fn slow_op(self) -> RuntimeOp {
        match self {
            Self::Add => RuntimeOp::IntAdd,
            Self::Sub => RuntimeOp::IntSub,
            Self::Mul => RuntimeOp::IntMul,
            Self::Div => RuntimeOp::IntDiv,
            Self::Rem => RuntimeOp::IntRem,
            Self::BitAnd => RuntimeOp::IntAnd,
            Self::BitOr => RuntimeOp::IntOr,
            Self::BitXor => RuntimeOp::IntXor,
            Self::Shl => RuntimeOp::IntShl,
            Self::Shr => RuntimeOp::IntShr,
            Self::Eq => RuntimeOp::Equal,
            Self::Ne => RuntimeOp::NotEqual,
            Self::Lt => RuntimeOp::Lt,
            Self::Le => RuntimeOp::Le,
            Self::Gt => RuntimeOp::Gt,
            Self::Ge => RuntimeOp::Ge,
        }
    }

    pub fn from_token(token: &str) -> Option<Self> {
        Some(match token {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "/" => Self::Div,
            "%" => Self::Rem,
            "&" => Self::BitAnd,
            "|" => Self::BitOr,
            "^" => Self::BitXor,
            "<<" => Self::Shl,
            ">>" => Self::Shr,
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            _ => return None,
        })
    }

    pub const fn result_ty(self) -> MirTy {
        match self {
            Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge => MirTy::Bool,
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::Rem
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::Shl
            | Self::Shr => MirTy::Int,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum IntUnaryOp {
    Neg,
    BitNot,
}

impl IntUnaryOp {
    pub const fn slow_op(self) -> RuntimeOp {
        match self {
            Self::Neg => RuntimeOp::Neg,
            Self::BitNot => RuntimeOp::BitNot,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum FloatBinOp {
    Add,
    Sub,
    Mul,
    Div,
}

impl FloatBinOp {
    pub fn from_token(token: &str) -> Option<Self> {
        Some(match token {
            "+" => Self::Add,
            "-" => Self::Sub,
            "*" => Self::Mul,
            "/" => Self::Div,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum FloatCmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl FloatCmpOp {
    pub fn from_token(token: &str) -> Option<Self> {
        Some(match token {
            "==" => Self::Eq,
            "!=" => Self::Ne,
            "<" => Self::Lt,
            "<=" => Self::Le,
            ">" => Self::Gt,
            ">=" => Self::Ge,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum FloatUnaryOp {
    Neg,
    Sqrt,
    Floor,
    Ceil,
    Trunc,
}

/// Source-location table entry attached to lowered MIR functions for debugger/profiler mapping.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct SourceLocEntry {
    pub id: u32,
    pub file: String,
    pub line: u32,
    pub column: u32,
}

mod serde_arc_bytes {
    use std::sync::Arc;

    use serde::{Deserialize as _, Deserializer, Serializer};

    pub(super) fn serialize<S: Serializer>(
        bytes: &Arc<[u8]>,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.serialize_bytes(bytes)
    }

    pub(super) fn deserialize<'de, D: Deserializer<'de>>(
        deserializer: D,
    ) -> Result<Arc<[u8]>, D::Error> {
        let vec = Vec::<u8>::deserialize(deserializer)?;
        Ok(Arc::from(vec))
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct ConstBlob {
    pub sha256: [u8; 32],
    #[serde(with = "serde_arc_bytes")]
    pub bytes: std::sync::Arc<[u8]>,
}

impl ConstBlob {
    pub fn hex16(&self) -> String {
        use std::fmt::Write as _;
        let mut s = String::with_capacity(16);
        for b in &self.sha256[..8] {
            let _ = write!(s, "{b:02x}");
        }
        s
    }
}

/// Statically allocated `.bss` / `.data` storage slot emitted for `Sys::Static::*`.
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum StaticSlot {
    Atomic8(u8),
    Atomic32(u32),
    Atomic64(u64),
    CriticalCell {
        words: Vec<u64>,
        record_shape_id: Option<u32>,
    },
    IrqRingU8 {
        cap: usize,
    },
}

/// Exported zero-argument bare-metal interrupt handler (`meta(Sys::Interrupt::("SYM"))`).
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct InterruptFn {
    pub symbol: String,
    pub function: FunctionId,
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Program {
    pub target: lang_source::target::CompileTarget,
    #[serde(default)]
    pub no: lang_source::target::NoProfile,
    #[serde(default)]
    pub target_triple: Option<String>,
    pub functions: Vec<Function>,
    pub entry: FunctionId,
    pub source_locs: Vec<SourceLocEntry>,
    pub rodata: Vec<ConstBlob>,
    #[serde(default)]
    pub statics: Vec<StaticSlot>,
    #[serde(default)]
    pub interrupts: Vec<InterruptFn>,
    pub tag_names: Vec<String>,
    pub record_shapes: Vec<Vec<(String, bool)>>,
    pub foreign_fns: Vec<ForeignFn>,
    pub exports: Vec<ExportedFn>,
}

impl Program {
    /// Returns the deterministic canonical linker symbols of all lowered MIR functions.
    pub fn function_symbols(&self) -> Vec<&str> {
        self.functions.iter().map(|f| f.symbol.as_str()).collect()
    }

    /// Returns the debug source-location table emitted alongside Cranelift `SourceLoc` records.
    pub fn source_locations(&self) -> &[SourceLocEntry] {
        &self.source_locs
    }
}

/// Calling-convention representation for direct-call scalar parameters and return values.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum ScalarAbi {
    #[default]
    Value,
    RawF64,
    IntU32,
    IntI32,
    IntU64,
    IntI64,
}

impl ScalarAbi {
    pub const fn is_raw(self) -> bool {
        !matches!(self, Self::Value)
    }

    pub const fn is_f64(self) -> bool {
        matches!(self, Self::RawF64)
    }

    pub const fn mir_ty(self) -> Option<MirTy> {
        match self {
            Self::Value => None,
            Self::RawF64 => Some(MirTy::RawF64),
            Self::IntU32 => Some(MirTy::IntU32),
            Self::IntI32 => Some(MirTy::IntI32),
            Self::IntU64 => Some(MirTy::IntU64),
            Self::IntI64 => Some(MirTy::IntI64),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum WrapBinOp {
    Add,
    Sub,
    Mul,
    SatAdd,
    SatSub,
    Rotl,
    Rotr,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum BitUnaryOp {
    Clz,
    Ctz,
    Popcount,
    Bswap,
    RevBits,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum StackArrayElem {
    Value,
    F64,
    U64,
    I64,
    U8,
    I8,
    U16,
    I16,
    U32,
    I32,
    F32,
}

impl StackArrayElem {
    pub const fn packed_kind(self) -> Option<u32> {
        match self {
            Self::U64 => Some(lang_abi::heap::PACKED_U64),
            Self::I64 => Some(lang_abi::heap::PACKED_I64),
            Self::U8 => Some(lang_abi::heap::PACKED_U8),
            Self::I8 => Some(lang_abi::heap::PACKED_I8),
            Self::U16 => Some(lang_abi::heap::PACKED_U16),
            Self::I16 => Some(lang_abi::heap::PACKED_I16),
            Self::U32 => Some(lang_abi::heap::PACKED_U32),
            Self::I32 => Some(lang_abi::heap::PACKED_I32),
            Self::F32 => Some(lang_abi::heap::PACKED_F32),
            Self::Value | Self::F64 => None,
        }
    }

    pub const fn elem_bytes(self) -> usize {
        match self {
            Self::U8 | Self::I8 => 1,
            Self::U16 | Self::I16 => 2,
            Self::U32 | Self::I32 | Self::F32 => 4,
            Self::Value | Self::F64 | Self::U64 | Self::I64 => 8,
        }
    }
}

/// Explicit per-function GC / NoGC memory policy enforced by the MIR verifier and backends.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum MemPolicy {
    /// Explicitly `@no(gc)` (or package/target `no = ["gc"]`) outside an arena scope.
    StrictFlat,
    /// Explicitly `@no(gc)` executing inside an active `Sys::Arena` bump scope.
    StrictArena,
    /// Not annotated `@no(gc)`, but proven zero-GC by interprocedural behavior analysis.
    InferredUnmanaged,
    /// General GC-managed function (also forced for JS and Python targets).
    Managed,
}

impl MemPolicy {
    pub const fn is_strict(self) -> bool {
        matches!(self, Self::StrictFlat | Self::StrictArena)
    }

    pub const fn is_unmanaged(self) -> bool {
        matches!(
            self,
            Self::StrictFlat | Self::StrictArena | Self::InferredUnmanaged
        )
    }

    pub const fn is_arena(self) -> bool {
        matches!(self, Self::StrictArena)
    }

    pub const fn label(self) -> &'static str {
        match self {
            Self::StrictFlat => "strict_flat",
            Self::StrictArena => "strict_arena",
            Self::InferredUnmanaged => "inferred_unmanaged",
            Self::Managed => "managed",
        }
    }
}

/// Static memory domain inferred per MIR SSA register for contract verification and precise
/// GC `RootFrame` filtering.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum MemDomain {
    /// Immediate/unboxed scalar (never a heap pointer; never needs GC rooting).
    Scalar,
    /// Function-frame stack composite/array/sret pointer (`FLAG_UNMANAGED`, non-escaping).
    Stack,
    /// Bump-arena object (`FLAG_UNMANAGED | FLAG_ARENA`, scoped to active `Sys::Arena`).
    Arena,
    /// Manual OS-heap handle (`Sys::Buffer`, `Ffi::OwnedHandle`, `Atomic`, `Mutex`, `Chan`).
    ManualBuf,
    /// Static rodata constant (`StaticText` / `StaticBytes`; still rooted in mixed GC mode).
    Static,
    /// GC-managed Immix heap object (requires GC rooting across safepoints).
    GcHeap,
    /// Unknown / polymorphic / joined across distinct pointer domains (conservatively rooted).
    #[default]
    Any,
}

impl MemDomain {
    /// Returns `true` when registers in this domain NEVER point into the Immix GC heap and can
    /// safely be excluded from `RootFrame` slots in `Managed` functions.
    pub const fn is_definitely_non_gc(self) -> bool {
        matches!(
            self,
            Self::Scalar | Self::Stack | Self::Arena | Self::ManualBuf
        )
    }

    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (a, b) if a as u8 == b as u8 => a,
            (Self::Scalar, other) | (other, Self::Scalar) => other,
            _ => Self::Any,
        }
    }
}

/// Static root aggregate shape attached to a `DraftOp::Begin` token register so
/// `opt_derive` can bypass the runtime draft table for root-only `Record`/`Tuple` updates.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum DraftRootShape {
    Record { shape_id: u32 },
    Tuple { len: usize },
}

#[derive(Debug, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub symbol: String,
    pub source_loc: Option<u32>,
    pub arity: usize,
    #[serde(default)]
    pub param_abi: Vec<ScalarAbi>,
    /// Declared ranges of wide integer entry parameters, retained until ABI selection.
    #[serde(skip)]
    pub wide_int_params: Vec<(Register, ScalarAbi)>,
    #[serde(default)]
    pub ret_abi: ScalarAbi,
    pub registers: usize,
    pub reg_types: Vec<MirTy>,
    pub reg_domains: Vec<MemDomain>,
    pub stack_slots: Vec<MirTy>,
    pub inline_always: bool,
    pub nounwind: bool,
    #[serde(default)]
    pub sret_bytes: u32,
    #[serde(default)]
    pub pending_sret_bytes: u32,
    pub mem_policy: MemPolicy,
    #[serde(default)]
    pub draft_root_shapes: Vec<(Register, DraftRootShape)>,
    pub blocks: Vec<Block>,
}

impl Function {
    /// Returns all blocks reachable from the entry block (`BlockId(0)`) in reverse post-order.
    pub fn rpo(&self) -> Vec<BlockId> {
        let mut order = Vec::new();
        let mut visited = std::collections::BTreeSet::new();
        let mut stack = vec![(BlockId(0), false)];
        while let Some((id, done)) = stack.pop() {
            if done {
                order.push(id);
            } else if visited.insert(id) {
                let Some(block) = self.blocks.get(id.0) else {
                    continue;
                };
                stack.push((id, true));
                if let Some(term) = &block.terminator {
                    for succ in term.successors() {
                        stack.push((succ, false));
                    }
                }
            }
        }
        order.reverse();
        order
    }
}

#[derive(Debug, Default, Serialize, Deserialize)]
pub struct Block {
    pub params: Vec<Register>,
    pub instructions: Vec<(Register, Instruction)>,
    pub terminator: Option<Terminator>,
    /// Optional index into `Program::source_locs` for line-level Source Map emission.
    pub source_loc: Option<u32>,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum StackCompositeKind {
    Record,
    Tuple,
    Tag,
    /// Tuple passed only to the indicated synchronous fork thunk. Its
    /// captured callable slots participate in closure flow analysis.
    ScopedEnvironment(FunctionId),
}

#[derive(Debug, Serialize, Deserialize)]
pub enum Instruction {
    Handle(u64),
    ConstSmallInt(i64),
    ConstU32(u32),
    ConstI32(i32),
    ConstU64(u64),
    ConstI64(i64),
    RawU64(u64),
    UnboxU32(Register),
    UnboxI32(Register),
    U32ToSmallInt(Register),
    I32ToSmallInt(Register),
    U32BinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    I32BinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    I32Neg(Register),
    U32WrapOp {
        op: WrapBinOp,
        left: Register,
        right: Register,
    },
    U32BitUnary {
        op: BitUnaryOp,
        value: Register,
    },
    BoxU64(Register),
    UnboxU64(Register),
    BoxI64(Register),
    UnboxI64(Register),
    U64ToSmallInt(Register),
    I64ToSmallInt(Register),
    U64BinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    I64BinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    I64Neg(Register),
    U64WrapOp {
        op: WrapBinOp,
        left: Register,
        right: Register,
    },
    U64BitUnary {
        op: BitUnaryOp,
        value: Register,
    },
    Environment,
    FunctionAddress(FunctionId),
    Integer(Box<[u8]>),
    Float(u64),
    FloatConst(u64),
    BoxF64(Register),
    UnboxF64(Register),
    BitcastF64ToU64(Register),
    BitcastU64ToF64(Register),
    FloatBinOp {
        op: FloatBinOp,
        left: Register,
        right: Register,
    },
    FloatCmp {
        op: FloatCmpOp,
        left: Register,
        right: Register,
    },
    FloatUnaryOp {
        op: FloatUnaryOp,
        value: Register,
    },
    IntToF64(Register),
    F32Const(u32),
    BoxF32(Register),
    UnboxF32(Register),
    F32BinOp {
        op: FloatBinOp,
        left: Register,
        right: Register,
    },
    F32Cmp {
        op: FloatCmpOp,
        left: Register,
        right: Register,
    },
    F32UnaryOp {
        op: FloatUnaryOp,
        value: Register,
    },
    IntToF32(Register),
    F32ToF64(Register),
    F64ToF32(Register),
    BitcastF32ToU32(Register),
    BitcastU32ToF32(Register),
    Text(Box<[u8]>),
    Bytes(Box<[u8]>),
    StaticText(usize),
    StaticBytes(usize),
    /// Returns the encoded handle of `.bss` static slot `Program::statics[idx]`.
    StaticSlotAddr(usize),
    IntBinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    IntUnaryOp {
        op: IntUnaryOp,
        value: Register,
    },
    /// The same tagged value, proved to fit a small integer at this use.
    /// Its source may still be boxed on other control-flow paths.
    RefineSmallInt(Register),
    /// Preserve the low 64 bits when changing the signedness of a raw
    /// machine word, including operands of range-checked addition/subtraction.
    I64ToU64(Register),
    U64ToI64(Register),
    BoolNot(Register),
    EqConst {
        value: Register,
        constant: u64,
    },
    StackLoad(usize),
    StackStore {
        slot: usize,
        value: Register,
    },
    /// Allocates a fixed-size non-escaping scalar array (`ObjRawVec` header + inline data)
    /// directly in the function's native stack frame (`FLAG_UNMANAGED`, zero heap, zero GC).
    StackArrayInit {
        count: usize,
        elem: StackArrayElem,
    },
    /// Allocates a flat `Record`, `Tuple`, or `Tag` composite (`FLAG_UNMANAGED`) directly in the
    /// function's native stack frame. When `ptr_mask != 0`, stores `ptr_mask` at `ptr - 8` and
    /// sets `FLAG_HAS_NESTED_PTRS` so `lrt_sret_copy` copies only genuine nested pointers.
    StackCompositeInit {
        kind: StackCompositeKind,
        len: usize,
        aux: u32,
        ptr_mask: u64,
    },
    /// Allocates an 8-byte-aligned scratch `sret` stack buffer of `bytes` bytes (`MirTy::RawU64`).
    StackSretBuf(u32),
    RuntimeCall {
        op: RuntimeOp,
        arguments: Vec<Register>,
    },
}

impl Instruction {
    /// Managed callers can pass an immutable group to a strict function. Its
    /// compact constructors carry the slots in the instruction itself.
    pub(crate) fn managed_fields(&self) -> Option<&[Register]> {
        let Instruction::RuntimeCall { op, arguments } = self else {
            return None;
        };
        match op {
            RuntimeOp::Tuple1 | RuntimeOp::Tuple2 | RuntimeOp::Tuple3 | RuntimeOp::Tuple4 => {
                Some(arguments)
            }
            RuntimeOp::Record1 | RuntimeOp::Record2 | RuntimeOp::Record3 | RuntimeOp::Record4 => {
                arguments.get(1..)
            }
            RuntimeOp::TupleNew | RuntimeOp::RecordNew => Some(&[]),
            _ => None,
        }
    }

    pub fn visit_reads(&self, mut visit: impl FnMut(Register)) {
        match self {
            Self::StackStore { value, .. }
            | Self::IntUnaryOp { value, .. }
            | Self::FloatUnaryOp { value, .. }
            | Self::BoxF64(value)
            | Self::UnboxF64(value)
            | Self::BitcastF64ToU64(value)
            | Self::BitcastU64ToF64(value)
            | Self::F32UnaryOp { value, .. }
            | Self::BoxF32(value)
            | Self::UnboxF32(value)
            | Self::IntToF32(value)
            | Self::F32ToF64(value)
            | Self::F64ToF32(value)
            | Self::BitcastF32ToU32(value)
            | Self::BitcastU32ToF32(value)
            | Self::UnboxU32(value)
            | Self::UnboxI32(value)
            | Self::U32ToSmallInt(value)
            | Self::I32ToSmallInt(value)
            | Self::I32Neg(value)
            | Self::U32BitUnary { value, .. }
            | Self::BoxU64(value)
            | Self::UnboxU64(value)
            | Self::BoxI64(value)
            | Self::UnboxI64(value)
            | Self::U64ToSmallInt(value)
            | Self::I64ToSmallInt(value)
            | Self::I64Neg(value)
            | Self::U64BitUnary { value, .. }
            | Self::IntToF64(value)
            | Self::RefineSmallInt(value)
            | Self::I64ToU64(value)
            | Self::U64ToI64(value)
            | Self::BoolNot(value)
            | Self::EqConst { value, .. } => visit(*value),
            Self::IntBinOp { left, right, .. }
            | Self::U32BinOp { left, right, .. }
            | Self::I32BinOp { left, right, .. }
            | Self::U32WrapOp { left, right, .. }
            | Self::U64BinOp { left, right, .. }
            | Self::I64BinOp { left, right, .. }
            | Self::U64WrapOp { left, right, .. }
            | Self::FloatBinOp { left, right, .. }
            | Self::FloatCmp { left, right, .. }
            | Self::F32BinOp { left, right, .. }
            | Self::F32Cmp { left, right, .. } => {
                visit(*left);
                visit(*right);
            }
            Self::RuntimeCall { arguments, .. } => {
                for &arg in arguments {
                    visit(arg);
                }
            }
            Self::Handle(_)
            | Self::ConstSmallInt(_)
            | Self::ConstU32(_)
            | Self::ConstI32(_)
            | Self::ConstU64(_)
            | Self::ConstI64(_)
            | Self::RawU64(_)
            | Self::Environment
            | Self::FunctionAddress(_)
            | Self::Integer(_)
            | Self::Float(_)
            | Self::FloatConst(_)
            | Self::F32Const(_)
            | Self::Text(_)
            | Self::Bytes(_)
            | Self::StaticText(_)
            | Self::StaticBytes(_)
            | Self::StaticSlotAddr(_)
            | Self::StackLoad(_)
            | Self::StackArrayInit { .. }
            | Self::StackCompositeInit { .. }
            | Self::StackSretBuf(_) => {}
        }
    }

    pub fn remap_reads(&mut self, mut remap: impl FnMut(&mut Register)) {
        match self {
            Self::StackStore { value, .. }
            | Self::IntUnaryOp { value, .. }
            | Self::FloatUnaryOp { value, .. }
            | Self::BoxF64(value)
            | Self::UnboxF64(value)
            | Self::BitcastF64ToU64(value)
            | Self::BitcastU64ToF64(value)
            | Self::F32UnaryOp { value, .. }
            | Self::BoxF32(value)
            | Self::UnboxF32(value)
            | Self::IntToF32(value)
            | Self::F32ToF64(value)
            | Self::F64ToF32(value)
            | Self::BitcastF32ToU32(value)
            | Self::BitcastU32ToF32(value)
            | Self::UnboxU32(value)
            | Self::UnboxI32(value)
            | Self::U32ToSmallInt(value)
            | Self::I32ToSmallInt(value)
            | Self::I32Neg(value)
            | Self::U32BitUnary { value, .. }
            | Self::BoxU64(value)
            | Self::UnboxU64(value)
            | Self::BoxI64(value)
            | Self::UnboxI64(value)
            | Self::U64ToSmallInt(value)
            | Self::I64ToSmallInt(value)
            | Self::I64Neg(value)
            | Self::U64BitUnary { value, .. }
            | Self::IntToF64(value)
            | Self::RefineSmallInt(value)
            | Self::I64ToU64(value)
            | Self::U64ToI64(value)
            | Self::BoolNot(value)
            | Self::EqConst { value, .. } => remap(value),
            Self::IntBinOp { left, right, .. }
            | Self::U32BinOp { left, right, .. }
            | Self::I32BinOp { left, right, .. }
            | Self::U32WrapOp { left, right, .. }
            | Self::U64BinOp { left, right, .. }
            | Self::I64BinOp { left, right, .. }
            | Self::U64WrapOp { left, right, .. }
            | Self::FloatBinOp { left, right, .. }
            | Self::FloatCmp { left, right, .. }
            | Self::F32BinOp { left, right, .. }
            | Self::F32Cmp { left, right, .. } => {
                remap(left);
                remap(right);
            }
            Self::RuntimeCall { arguments, .. } => {
                for arg in arguments {
                    remap(arg);
                }
            }
            Self::Handle(_)
            | Self::ConstSmallInt(_)
            | Self::ConstU32(_)
            | Self::ConstI32(_)
            | Self::ConstU64(_)
            | Self::ConstI64(_)
            | Self::RawU64(_)
            | Self::Environment
            | Self::FunctionAddress(_)
            | Self::Integer(_)
            | Self::Float(_)
            | Self::FloatConst(_)
            | Self::F32Const(_)
            | Self::Text(_)
            | Self::Bytes(_)
            | Self::StaticText(_)
            | Self::StaticBytes(_)
            | Self::StaticSlotAddr(_)
            | Self::StackLoad(_)
            | Self::StackArrayInit { .. }
            | Self::StackCompositeInit { .. }
            | Self::StackSretBuf(_) => {}
        }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Target {
    Function(FunctionId),
    FunctionWithEnv {
        function: FunctionId,
        environment: Register,
    },
    Runtime(RuntimeOp),
    Draft(DraftOp),
    Foreign(ForeignFnId),
    Indirect {
        address: Register,
        environment: Register,
    },
}

#[derive(Debug, Serialize, Deserialize)]
pub enum Terminator {
    Unreachable,
    Jump(BlockId, Vec<Register>),
    Branch {
        condition: Register,
        yes: BlockId,
        no: BlockId,
    },
    Invoke {
        target: Target,
        arguments: Vec<Register>,
        normal: BlockId,
        unwind: BlockId,
        cleanup: bool,
        keep_result: bool,
    },
    Return(Register),
}

impl Terminator {
    pub fn successors(&self) -> Vec<BlockId> {
        match self {
            Self::Unreachable | Self::Return(_) => Vec::new(),
            Self::Jump(target, _) => vec![*target],
            Self::Branch { yes, no, .. } => vec![*yes, *no],
            Self::Invoke { normal, unwind, .. } => vec![*normal, *unwind],
        }
    }

    pub fn visit_reads(&self, mut visit: impl FnMut(Register)) {
        match self {
            Self::Unreachable => {}
            Self::Return(reg) => visit(*reg),
            Self::Jump(_, args) => {
                for &arg in args {
                    visit(arg);
                }
            }
            Self::Branch { condition, .. } => visit(*condition),
            Self::Invoke {
                target, arguments, ..
            } => {
                match target {
                    Target::FunctionWithEnv { environment, .. } => visit(*environment),
                    Target::Indirect {
                        address,
                        environment,
                    } => {
                        visit(*address);
                        visit(*environment);
                    }
                    Target::Function(_)
                    | Target::Runtime(_)
                    | Target::Draft(_)
                    | Target::Foreign(_) => {}
                }
                for &arg in arguments {
                    visit(arg);
                }
            }
        }
    }

    pub fn remap_reads(&mut self, mut remap: impl FnMut(&mut Register)) {
        match self {
            Self::Unreachable => {}
            Self::Return(reg) => remap(reg),
            Self::Jump(_, args) => {
                for arg in args {
                    remap(arg);
                }
            }
            Self::Branch { condition, .. } => remap(condition),
            Self::Invoke {
                target, arguments, ..
            } => {
                match target {
                    Target::FunctionWithEnv { environment, .. } => remap(environment),
                    Target::Indirect {
                        address,
                        environment,
                    } => {
                        remap(address);
                        remap(environment);
                    }
                    Target::Function(_)
                    | Target::Runtime(_)
                    | Target::Draft(_)
                    | Target::Foreign(_) => {}
                }
                for arg in arguments {
                    remap(arg);
                }
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub enum DraftOp {
    Begin,
    Read,
    Commit,
    Abort,
}

impl DraftOp {
    pub const fn symbol(self) -> &'static str {
        match self {
            Self::Begin => "lrt_draft_begin",
            Self::Read => "lrt_draft_read",
            Self::Commit => "lrt_draft_commit",
            Self::Abort => "lrt_draft_abort",
        }
    }
}

pub trait IntLowering {
    fn binary(&self, operator: &str) -> Option<RuntimeOp>;
    fn unary(&self, operator: &str) -> Option<RuntimeOp>;
}

pub struct ManagedInt;

impl IntLowering for ManagedInt {
    fn binary(&self, operator: &str) -> Option<RuntimeOp> {
        Some(match operator {
            "+" => RuntimeOp::IntAdd,
            "-" => RuntimeOp::IntSub,
            "*" => RuntimeOp::IntMul,
            "/" => RuntimeOp::IntDiv,
            "%" => RuntimeOp::IntRem,
            "&" => RuntimeOp::IntAnd,
            "|" => RuntimeOp::IntOr,
            "^" => RuntimeOp::IntXor,
            "<<" => RuntimeOp::IntShl,
            ">>" => RuntimeOp::IntShr,
            "==" => RuntimeOp::Equal,
            "!=" => RuntimeOp::NotEqual,
            "<" => RuntimeOp::Lt,
            "<=" => RuntimeOp::Le,
            ">" => RuntimeOp::Gt,
            ">=" => RuntimeOp::Ge,
            _ => return None,
        })
    }
    fn unary(&self, operator: &str) -> Option<RuntimeOp> {
        Some(match operator {
            "-" => RuntimeOp::Neg,
            "!" => RuntimeOp::Not,
            "~" => RuntimeOp::BitNot,
            _ => return None,
        })
    }
}
