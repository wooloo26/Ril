#![forbid(unsafe_code)]

mod fmt;
mod inline;
mod lower;
mod opt;
mod promote;
mod specialize_abort_ctl;
mod specialize_fn_effects;
mod verify;

use lang_hir::DefinitionId;
use lang_source::diag::Diagnostic;
use lang_ty::TypedProgram;
use serde::{Deserialize, Serialize};

pub use opt::runtime_is_nounwind;

#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct LowerOptions {
    pub stack_promote: bool,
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
    options: LowerOptions,
) -> Result<Program, Diagnostic> {
    let mut lowered = lower::lower(program)?;
    optimize_and_verify(&mut lowered, options)?;
    Ok(lowered)
}

pub fn lower_tests_with_options(
    program: &TypedProgram,
    tests: &[DefinitionId],
    options: LowerOptions,
) -> Result<LoweredTestSuite, Diagnostic> {
    let mut suite = lower::lower_tests(program, tests)?;
    optimize_and_verify(&mut suite.program, options)?;
    Ok(suite)
}

fn optimize_and_verify(lowered: &mut Program, options: LowerOptions) -> Result<(), Diagnostic> {
    opt::optimize(lowered);
    inline::inline_program(lowered);
    let abort_dirty = specialize_abort_ctl::specialize_program(lowered);
    if !abort_dirty.is_empty() {
        opt::optimize_functions(lowered, &abort_dirty);
        inline::inline_program(lowered);
    }
    let fn_dirty = specialize_fn_effects::specialize_program(lowered);
    if !fn_dirty.is_empty() {
        opt::optimize_functions(lowered, &fn_dirty);
        inline::inline_program(lowered);
    }
    if cfg!(debug_assertions) {
        verify::verify(lowered)?;
    }
    if options.stack_promote {
        let promo_dirty = promote::promote_program(lowered);
        if !promo_dirty.is_empty() {
            opt::optimize_functions(lowered, &promo_dirty);
        }
        if cfg!(debug_assertions) {
            verify::verify(lowered)?;
        }
    }
    opt::compute_nounwind(lowered);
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
    pub const fn slow_symbol(self) -> &'static str {
        match self {
            Self::Add => "lrt_int_add",
            Self::Sub => "lrt_int_sub",
            Self::Mul => "lrt_int_mul",
            Self::Div => "lrt_int_div",
            Self::Rem => "lrt_int_rem",
            Self::BitAnd => "lrt_int_and",
            Self::BitOr => "lrt_int_or",
            Self::BitXor => "lrt_int_xor",
            Self::Shl => "lrt_int_shl",
            Self::Shr => "lrt_int_shr",
            Self::Eq => "lrt_equal",
            Self::Ne => "lrt_not_equal",
            Self::Lt => "lrt_lt",
            Self::Le => "lrt_le",
            Self::Gt => "lrt_gt",
            Self::Ge => "lrt_ge",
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
    pub const fn slow_symbol(self) -> &'static str {
        match self {
            Self::Neg => "lrt_neg",
            Self::BitNot => "lrt_bit_not",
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

mod serde_runtime_sym {
    use std::{
        collections::HashSet,
        sync::{Mutex, OnceLock},
    };

    pub(super) fn intern(name: String) -> &'static str {
        static INTERNER: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
        let table = INTERNER.get_or_init(|| Mutex::new(HashSet::new()));
        let mut guard = table
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if let Some(&existing) = guard.get(name.as_str()) {
            return existing;
        }
        let leaked: &'static str = Box::leak(name.into_boxed_str());
        guard.insert(leaked);
        leaked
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

#[derive(Debug, Serialize, Deserialize)]
pub struct Program {
    pub functions: Vec<Function>,
    pub entry: FunctionId,
    pub source_locs: Vec<SourceLocEntry>,
    pub rodata: Vec<ConstBlob>,
    pub tag_names: Vec<String>,
    pub record_shapes: Vec<Vec<(String, bool)>>,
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

#[derive(Debug, Serialize, Deserialize)]
pub struct Function {
    pub name: String,
    pub symbol: String,
    pub source_loc: Option<u32>,
    pub arity: usize,
    pub registers: usize,
    pub reg_types: Vec<MirTy>,
    pub stack_slots: usize,
    pub inline_always: bool,
    pub nounwind: bool,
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
}

#[derive(Debug, Serialize, Deserialize)]
pub enum Instruction {
    Handle(u64),
    ConstSmallInt(i64),
    RawU64(u64),
    Environment,
    FunctionAddress(FunctionId),
    Integer(Box<[u8]>),
    Float(u64),
    FloatConst(u64),
    BoxF64(Register),
    UnboxF64(Register),
    BitcastF64ToU64(Register),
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
    Text(Box<[u8]>),
    Bytes(Box<[u8]>),
    StaticText(usize),
    StaticBytes(usize),
    IntBinOp {
        op: IntBinOp,
        left: Register,
        right: Register,
    },
    IntUnaryOp {
        op: IntUnaryOp,
        value: Register,
    },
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
}

impl Instruction {
    pub fn visit_reads(&self, mut visit: impl FnMut(Register)) {
        match self {
            Self::StackStore { value, .. }
            | Self::IntUnaryOp { value, .. }
            | Self::FloatUnaryOp { value, .. }
            | Self::BoxF64(value)
            | Self::UnboxF64(value)
            | Self::BitcastF64ToU64(value)
            | Self::IntToF64(value)
            | Self::BoolNot(value)
            | Self::EqConst { value, .. } => visit(*value),
            Self::IntBinOp { left, right, .. }
            | Self::FloatBinOp { left, right, .. }
            | Self::FloatCmp { left, right, .. } => {
                visit(*left);
                visit(*right);
            }
            Self::Handle(_)
            | Self::ConstSmallInt(_)
            | Self::RawU64(_)
            | Self::Environment
            | Self::FunctionAddress(_)
            | Self::Integer(_)
            | Self::Float(_)
            | Self::FloatConst(_)
            | Self::Text(_)
            | Self::Bytes(_)
            | Self::StaticText(_)
            | Self::StaticBytes(_)
            | Self::StackLoad(_) => {}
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
            | Self::IntToF64(value)
            | Self::BoolNot(value)
            | Self::EqConst { value, .. } => remap(value),
            Self::IntBinOp { left, right, .. }
            | Self::FloatBinOp { left, right, .. }
            | Self::FloatCmp { left, right, .. } => {
                remap(left);
                remap(right);
            }
            Self::Handle(_)
            | Self::ConstSmallInt(_)
            | Self::RawU64(_)
            | Self::Environment
            | Self::FunctionAddress(_)
            | Self::Integer(_)
            | Self::Float(_)
            | Self::FloatConst(_)
            | Self::Text(_)
            | Self::Bytes(_)
            | Self::StaticText(_)
            | Self::StaticBytes(_)
            | Self::StackLoad(_) => {}
        }
    }
}

#[derive(Clone, Debug, Serialize)]
pub enum Target {
    Function(FunctionId),
    FunctionWithEnv {
        function: FunctionId,
        environment: Register,
    },
    Runtime(&'static str),
    Draft(DraftOp),
    Indirect {
        address: Register,
        environment: Register,
    },
}

impl<'de> Deserialize<'de> for Target {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        enum TargetWire {
            Function(FunctionId),
            FunctionWithEnv {
                function: FunctionId,
                environment: Register,
            },
            Runtime(String),
            Draft(DraftOp),
            Indirect {
                address: Register,
                environment: Register,
            },
        }
        Ok(match TargetWire::deserialize(deserializer)? {
            TargetWire::Function(id) => Self::Function(id),
            TargetWire::FunctionWithEnv {
                function,
                environment,
            } => Self::FunctionWithEnv {
                function,
                environment,
            },
            TargetWire::Runtime(name) => Self::Runtime(serde_runtime_sym::intern(name)),
            TargetWire::Draft(op) => Self::Draft(op),
            TargetWire::Indirect {
                address,
                environment,
            } => Self::Indirect {
                address,
                environment,
            },
        })
    }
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
                    Target::Function(_) | Target::Runtime(_) | Target::Draft(_) => {}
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
                    Target::Function(_) | Target::Runtime(_) | Target::Draft(_) => {}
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
    fn binary(&self, operator: &str) -> Option<&'static str>;
    fn unary(&self, operator: &str) -> Option<&'static str>;
}

pub struct ManagedInt;

impl IntLowering for ManagedInt {
    fn binary(&self, operator: &str) -> Option<&'static str> {
        Some(match operator {
            "+" => "lrt_int_add",
            "-" => "lrt_int_sub",
            "*" => "lrt_int_mul",
            "/" => "lrt_int_div",
            "%" => "lrt_int_rem",
            "&" => "lrt_int_and",
            "|" => "lrt_int_or",
            "^" => "lrt_int_xor",
            "<<" => "lrt_int_shl",
            ">>" => "lrt_int_shr",
            "==" => "lrt_equal",
            "!=" => "lrt_not_equal",
            "<" => "lrt_lt",
            "<=" => "lrt_le",
            ">" => "lrt_gt",
            ">=" => "lrt_ge",
            _ => return None,
        })
    }
    fn unary(&self, operator: &str) -> Option<&'static str> {
        Some(match operator {
            "-" => "lrt_neg",
            "!" => "lrt_not",
            "~" => "lrt_bit_not",
            _ => return None,
        })
    }
}
