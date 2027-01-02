use std::{path::Path, sync::OnceLock};

use lang_abi::ops::RuntimeOp;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
};

use lang_syntax::{
    lexer,
    parser::{self, FileKind},
    syntax::{Function, GenericParam, StmtId, StmtKind, TypeDecl},
};

use super::{File, Intrinsic, PrimitivePhase, StdType};

/// Implicit runtime behavioral facts seeded for a bodyless standard library primitive.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct BehaviorFlags(u8);

impl BehaviorFlags {
    pub const NONE: Self = Self(0);
    pub const MAY_GC: Self = Self(1 << 0);
    pub const MAY_OS_ALLOC: Self = Self(1 << 1);
    pub const MAY_BLOCK: Self = Self(1 << 2);
    pub const MAY_PANIC: Self = Self(1 << 3);
    pub const MAY_DIVERGE: Self = Self(1 << 4);

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

/// MIR lowering classification flags for bodyless standard library primitives.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct MirIntrinsicFlags(u8);

impl MirIntrinsicFlags {
    pub const NONE: Self = Self(0);
    /// Generic `f32`/`f64` math or numeric conversion intrinsic lowered via `emit_float_intrinsic`.
    pub const FLOAT: Self = Self(1 << 0);

    pub const fn contains(self, other: Self) -> bool {
        (self.0 & other.0) == other.0
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimitiveSpec {
    pub module: &'static str,
    pub name: &'static str,
    pub phase: PrimitivePhase,
    pub runtime_op: Option<RuntimeOp>,
    pub intrinsic: Option<Intrinsic>,
    pub behaviors: BehaviorFlags,
    pub mir_flags: MirIntrinsicFlags,
}

impl PrimitiveSpec {
    pub const fn runtime_symbol(&self) -> Option<&'static str> {
        match self.runtime_op {
            Some(op) => Some(op.symbol()),
            None => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimitiveTypeSpec {
    pub module: &'static str,
    pub name: &'static str,
    pub std_type: StdType,
    pub primitive_phase: Option<PrimitivePhase>,
}

const fn prim(
    module: &'static str,
    name: &'static str,
    phase: PrimitivePhase,
    runtime_op: Option<RuntimeOp>,
    intrinsic: Option<Intrinsic>,
    behaviors: BehaviorFlags,
) -> PrimitiveSpec {
    PrimitiveSpec {
        module,
        name,
        phase,
        runtime_op,
        intrinsic,
        behaviors,
        mir_flags: MirIntrinsicFlags::NONE,
    }
}

const fn prim_float(
    module: &'static str,
    name: &'static str,
    phase: PrimitivePhase,
    intrinsic: Intrinsic,
    behaviors: BehaviorFlags,
) -> PrimitiveSpec {
    PrimitiveSpec {
        module,
        name,
        phase,
        runtime_op: None,
        intrinsic: Some(intrinsic),
        behaviors,
        mir_flags: MirIntrinsicFlags::FLOAT,
    }
}

const fn ptype(
    module: &'static str,
    name: &'static str,
    std_type: StdType,
    primitive_phase: Option<PrimitivePhase>,
) -> PrimitiveTypeSpec {
    PrimitiveTypeSpec {
        module,
        name,
        std_type,
        primitive_phase,
    }
}

/// Single central manifest of compiler-known standard library types.
pub const PRIMITIVE_TYPES: &[PrimitiveTypeSpec] = {
    use StdType::*;
    &[
        ptype("Core", "Option", Option, None),
        ptype("Core", "Result", Result, None),
        ptype("Core::Panic", "Report", PanicReport, None),
        ptype("Meta", "KeyOf", KeyOf, None),
        ptype("Meta", "SumTagOf", SumTagOf, None),
        ptype("Meta", "Access", Access, None),
        ptype("Meta", "Slot", Slot, None),
        ptype("Meta", "Field", Field, None),
        ptype("Core", "AttributeSpec", AttrSpec, None),
        ptype("Core", "NonPortable", MetaNonPortable, None),
        ptype("Core", "Owns", MetaOwns, None),
        ptype("Core", "MustHandle", MetaMustHandle, None),
        ptype("Core", "Opaque", MetaOpaque, None),
        ptype("Core", "ConsumeOnly", MetaConsumeOnly, None),
        ptype("Core", "StaticInit", MetaStaticInit, None),
        ptype("Platform", "Targets", PlatformTargets, None),
        ptype("Core", "Set", Set, Some(PrimitivePhase::Runtime)),
        ptype("Ctl", "Ctl", Ctl, None),
        ptype("Core", "Buffer", SysBuffer, None),
        ptype("Core", "Len", Len, None),
        ptype("Core", "Pre", Pre, None),
        ptype("Core", "IsTag", IsTag, None),
        ptype("Core", "All", All, None),
        ptype("Ffi", "Handle", FfiHandle, None),
        ptype("Ffi", "OwnedHandle", FfiOwnedHandle, None),
        ptype("Ffi", "Error", FfiError, None),
        ptype("Ffi", "Fault", FfiFault, None),
        ptype("Ffi", "Async", FfiAsync, None),
        ptype("Ffi", "Symbol", FfiSymbol, None),
        ptype("Sys", "Layout", SysLayout, None),
        ptype("Sys", "Interrupt", SysInterrupt, None),
        ptype("Sys::Arena", "RegionToken", SysRegionToken, None),
        ptype("Sys::Atomic", "Atomic", SysAtomicCell, None),
        ptype("Sys::Static", "CriticalCell", SysStaticCriticalCell, None),
        ptype("Sys::Static::IrqRing", "IrqRing", SysStaticIrqRing, None),
        ptype("Sync::Mutex", "Mutex", SyncMutexLock, None),
        ptype("Sync::Channel", "Sender", SyncChanTx, None),
        ptype("Sync::Channel", "Receiver", SyncChanRx, None),
        ptype("Sync::SharedCell", "SharedCell", SyncSharedCell, None),
        ptype("Task", "Scope", ConcScope, None),
        ptype("Task", "Handle", ConcTask, None),
        ptype("AsyncIo", "Operation", RingIoOp, None),
    ]
};

/// Single central manifest of all bodyless standard library primitives.
///
/// Ordinary bodied `.ril` functions in `std/*.ril` are NOT listed here and can
/// be added, edited, or moved without touching compiler code.
pub const PRIMITIVE_FNS: &[PrimitiveSpec] = {
    use Intrinsic::*;
    use PrimitivePhase::{Both, Runtime, Static};
    use RuntimeOp as Op;
    const NONE: BehaviorFlags = BehaviorFlags::NONE;
    const GC: BehaviorFlags = BehaviorFlags::MAY_GC;
    const OS_ALLOC: BehaviorFlags = BehaviorFlags::MAY_OS_ALLOC;
    const BLOCK: BehaviorFlags = BehaviorFlags::MAY_BLOCK;
    const PANIC: BehaviorFlags = BehaviorFlags::MAY_PANIC;
    const DIVERGE: BehaviorFlags = BehaviorFlags::MAY_DIVERGE;
    const GC_BLOCK: BehaviorFlags = GC.union(BLOCK);
    const GC_DIV: BehaviorFlags = GC.union(DIVERGE);
    const GC_BLOCK_DIV: BehaviorFlags = GC.union(BLOCK).union(DIVERGE);
    const BLOCK_DIV: BehaviorFlags = BLOCK.union(DIVERGE);
    &[
        // Core & Prelude
        prim("Core", "len", Both, Some(Op::Len), Some(Len), NONE),
        prim("Prelude", "clone", Both, Some(Op::Clone), Some(Clone), GC),
        prim(
            "Ctl",
            "resume",
            Runtime,
            Some(Op::ResumeCtl),
            Some(ResumeCtl),
            NONE,
        ),
        prim(
            "Ctl",
            "unwind",
            Runtime,
            Some(Op::AbortCtl),
            Some(UnwindCtl),
            NONE,
        ),
        prim(
            "Core::Panic",
            "recover",
            Runtime,
            None,
            Some(RecoverPanic),
            GC,
        ),
        prim(
            "Meta",
            "compile_error",
            Static,
            None,
            Some(CompileError),
            NONE,
        ),
        prim("Meta", "assert", Static, None, Some(MetaAssert), NONE),
        prim(
            "Macro",
            "input_run",
            Static,
            None,
            Some(MacroInputRun),
            NONE,
        ),
        prim(
            "Platform",
            "target_os",
            Static,
            None,
            Some(PlatformTargetOs),
            NONE,
        ),
        prim(
            "Platform",
            "target_arch",
            Static,
            None,
            Some(PlatformTargetArch),
            NONE,
        ),
        prim(
            "Platform",
            "target_name",
            Static,
            None,
            Some(PlatformTargetName),
            NONE,
        ),
        prim(
            "Platform",
            "target_is_little_endian",
            Static,
            None,
            Some(PlatformTargetIsLittleEndian),
            NONE,
        ),
        prim(
            "Platform",
            "target_pointer_width",
            Static,
            None,
            Some(PlatformTargetPointerWidth),
            NONE,
        ),
        prim(
            "Ffi",
            "same_handle",
            Runtime,
            Some(Op::FfiSameHandle),
            Some(FfiSameHandle),
            NONE,
        ),
        prim("Core", "panic", Both, Some(Op::Panic), Some(Panic), PANIC),
        // Io / Env / Fs / Process
        prim(
            "Io",
            "print_raw",
            Runtime,
            Some(Op::Print),
            Some(Print),
            BLOCK,
        ),
        prim(
            "Io",
            "eprint_raw",
            Runtime,
            Some(Op::Eprint),
            Some(Eprint),
            BLOCK,
        ),
        prim(
            "Io",
            "read_stdin_bytes_raw",
            Runtime,
            Some(Op::ReadStdinBytes),
            Some(ReadStdinBytes),
            GC_BLOCK_DIV,
        ),
        prim(
            "Io",
            "read_stdin_line_raw",
            Runtime,
            Some(Op::ReadStdinLine),
            Some(ReadStdinLine),
            GC_BLOCK_DIV,
        ),
        prim(
            "Io",
            "read_stdin_exact_raw",
            Runtime,
            Some(Op::ReadStdinExact),
            Some(ReadStdinExact),
            GC_BLOCK_DIV,
        ),
        prim(
            "Env",
            "args_raw",
            Runtime,
            Some(Op::EnvArgs),
            Some(EnvArgs),
            GC,
        ),
        prim(
            "Env",
            "get_raw",
            Runtime,
            Some(Op::EnvVar),
            Some(EnvVar),
            GC,
        ),
        prim(
            "Env",
            "vars_raw",
            Runtime,
            Some(Op::EnvVars),
            Some(EnvVars),
            GC,
        ),
        prim(
            "Env",
            "current_dir_raw",
            Runtime,
            Some(Op::EnvCurrentDir),
            Some(EnvCurrentDir),
            GC,
        ),
        prim(
            "Env",
            "temp_dir_raw",
            Runtime,
            Some(Op::EnvTempDir),
            Some(EnvTempDir),
            GC,
        ),
        prim(
            "Env",
            "home_dir_raw",
            Runtime,
            Some(Op::EnvHomeDir),
            Some(EnvHomeDir),
            GC,
        ),
        prim(
            "Env",
            "executable_path_raw",
            Runtime,
            Some(Op::EnvExecutablePath),
            Some(EnvExecutablePath),
            GC,
        ),
        prim(
            "Fs",
            "read_bytes_raw",
            Runtime,
            Some(Op::FsReadBytes),
            Some(FsReadBytes),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "write_bytes_raw",
            Runtime,
            Some(Op::FsWriteBytes),
            Some(FsWriteBytes),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "read_dir_raw",
            Runtime,
            Some(Op::FsReadDir),
            Some(FsReadDir),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "metadata_raw",
            Runtime,
            Some(Op::FsMetadata),
            Some(FsMetadata),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "canonicalize_raw",
            Runtime,
            Some(Op::FsCanonicalize),
            Some(FsCanonicalize),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "create_dir_all_raw",
            Runtime,
            Some(Op::FsCreateDirAll),
            Some(FsCreateDirAll),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "remove_file_raw",
            Runtime,
            Some(Op::FsRemoveFile),
            Some(FsRemoveFile),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "remove_dir_all_raw",
            Runtime,
            Some(Op::FsRemoveDirAll),
            Some(FsRemoveDirAll),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "rename_raw",
            Runtime,
            Some(Op::FsRename),
            Some(FsRename),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "make_temp_dir",
            Runtime,
            Some(Op::FsMakeTempDir),
            Some(FsMakeTempDir),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "read_link_raw",
            Runtime,
            Some(Op::FsReadLink),
            Some(FsReadLink),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "symlink_raw",
            Runtime,
            Some(Op::FsSymlink),
            Some(FsSymlink),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "sync_raw",
            Runtime,
            Some(Op::FsSync),
            Some(FsSync),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "set_mode_raw",
            Runtime,
            Some(Op::FsSetMode),
            Some(FsSetMode),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "symlink_metadata_raw",
            Runtime,
            Some(Op::FsSymlinkMetadata),
            Some(FsSymlinkMetadata),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_open_raw",
            Runtime,
            Some(Op::FsFileOpen),
            Some(FsFileOpen),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_read_chunk_raw",
            Runtime,
            Some(Op::FsFileReadChunk),
            Some(FsFileReadChunk),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_read_at_raw",
            Runtime,
            Some(Op::FsFileReadAt),
            Some(FsFileReadAt),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_write_chunk_raw",
            Runtime,
            Some(Op::FsFileWriteChunk),
            Some(FsFileWriteChunk),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_write_at_raw",
            Runtime,
            Some(Op::FsFileWriteAt),
            Some(FsFileWriteAt),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_seek_raw",
            Runtime,
            Some(Op::FsFileSeek),
            Some(FsFileSeek),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_set_len_raw",
            Runtime,
            Some(Op::FsFileSetLen),
            Some(FsFileSetLen),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_flush_raw",
            Runtime,
            Some(Op::FsFileFlush),
            Some(FsFileFlush),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_sync_raw",
            Runtime,
            Some(Op::FsFileSync),
            Some(FsFileSync),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_metadata_raw",
            Runtime,
            Some(Op::FsFileMetadata),
            Some(FsFileMetadata),
            GC_BLOCK,
        ),
        prim(
            "Fs",
            "file_close_raw",
            Runtime,
            Some(Op::FsFileClose),
            Some(FsFileClose),
            GC_BLOCK,
        ),
        prim(
            "Process",
            "run_raw",
            Runtime,
            Some(Op::ProcRun),
            Some(ProcRun),
            GC_BLOCK_DIV,
        ),
        prim(
            "Process",
            "exit",
            Runtime,
            Some(Op::ProcExit),
            Some(ProcExit),
            GC_DIV,
        ),
        prim(
            "Process",
            "spawn_raw",
            Runtime,
            Some(Op::ProcSpawn),
            Some(ProcSpawn),
            GC_BLOCK,
        ),
        prim(
            "Process",
            "wait_raw",
            Runtime,
            Some(Op::ProcWait),
            Some(ProcWait),
            GC_BLOCK_DIV,
        ),
        prim(
            "Process",
            "try_wait_raw",
            Runtime,
            Some(Op::ProcTryWait),
            Some(ProcTryWait),
            GC,
        ),
        prim(
            "Process",
            "kill_raw",
            Runtime,
            Some(Op::ProcKill),
            Some(ProcKill),
            GC,
        ),
        prim(
            "Process",
            "spawn_piped_raw",
            Runtime,
            Some(Op::ProcSpawnPiped),
            Some(ProcSpawnPiped),
            GC_BLOCK,
        ),
        prim(
            "Process",
            "exec_raw",
            Runtime,
            Some(Op::ProcExec),
            Some(ProcExec),
            GC_BLOCK_DIV,
        ),
        prim(
            "Process",
            "signal_host_enter_raw",
            Runtime,
            Some(Op::ProcSignalEnter),
            Some(ProcSignalEnter),
            GC,
        ),
        prim(
            "Process",
            "signal_host_wait_raw",
            Runtime,
            Some(Op::ProcSignalWait),
            Some(ProcSignalWait),
            GC,
        ),
        prim(
            "Process",
            "signal_host_exit_raw",
            Runtime,
            Some(Op::ProcSignalExit),
            Some(ProcSignalExit),
            GC,
        ),
        // Time
        prim(
            "Time",
            "now_ms_raw",
            Runtime,
            Some(Op::TimeNowMs),
            Some(TimeNowMs),
            NONE,
        ),
        prim(
            "Time",
            "now_ns_raw",
            Runtime,
            Some(Op::TimeNowNs),
            Some(TimeNowNs),
            NONE,
        ),
        prim(
            "Time",
            "unix_ms_raw",
            Runtime,
            Some(Op::TimeUnixMs),
            Some(TimeUnixMs),
            NONE,
        ),
        prim(
            "Time",
            "unix_ns_raw",
            Runtime,
            Some(Op::TimeUnixNs),
            Some(TimeUnixNs),
            NONE,
        ),
        prim(
            "Time",
            "local_offset_seconds_raw",
            Runtime,
            Some(Op::TimeLocalOffsetSec),
            Some(TimeLocalOffsetSec),
            NONE,
        ),
        prim(
            "Time",
            "sleep_ms_raw",
            Runtime,
            Some(Op::TimeSleepMs),
            Some(TimeSleepMs),
            BLOCK_DIV,
        ),
        // Int & Float
        prim_float("Int", "to_float", Both, NumericToFloat, NONE),
        prim(
            "Int",
            "parse_raw",
            Both,
            Some(Op::ParseIntRadix),
            Some(NumericParseIntRadix),
            GC,
        ),
        prim(
            "Int",
            "format_raw",
            Both,
            Some(Op::FormatIntRadix),
            Some(NumericFormatIntRadix),
            GC,
        ),
        prim_float("Float", "to_f64", Both, NumericF32ToF64, NONE),
        prim_float("Float", "to_f32", Both, NumericF64ToF32, NONE),
        prim_float("Float", "to_bits_u32", Both, NumericF32ToBits, NONE),
        prim_float("Float", "from_bits_u32", Both, NumericF32FromBits, NONE),
        prim_float("Float", "to_bits_u64", Both, NumericF64ToBits, NONE),
        prim_float("Float", "from_bits_u64", Both, NumericF64FromBits, NONE),
        prim_float("Float", "floor", Both, MathFloor, NONE),
        prim_float("Float", "ceil", Both, MathCeil, NONE),
        prim_float("Float", "round", Both, MathRound, NONE),
        prim_float("Float", "trunc", Both, MathTrunc, NONE),
        prim_float("Float", "to_int_truncating", Both, NumericTrunc, GC),
        prim_float("Float", "parse_f64_raw", Both, FloatParseF64Raw, NONE),
        prim_float("Float", "parse_f32_raw", Both, FloatParseF32Raw, NONE),
        // Math
        prim_float("Math", "sqrt", Both, MathSqrt, NONE),
        prim_float("Math", "pow", Both, MathPow, NONE),
        prim_float("Math", "exp", Both, MathExp, NONE),
        prim_float("Math", "ln", Both, MathLn, NONE),
        prim_float("Math", "sin", Both, MathSin, NONE),
        prim_float("Math", "cos", Both, MathCos, NONE),
        prim_float("Math", "tan", Both, MathTan, NONE),
        prim_float("Math", "atan2", Both, MathAtan2, NONE),
        prim_float("Math", "asin", Both, MathAsin, NONE),
        prim_float("Math", "acos", Both, MathAcos, NONE),
        prim_float("Math", "atan", Both, MathAtan, NONE),
        prim_float("Math", "log2", Both, MathLog2, NONE),
        prim_float("Math", "log10", Both, MathLog10, NONE),
        prim_float("Math", "hypot", Both, MathHypot, NONE),
        prim_float("Math", "sinh", Both, MathSinh, NONE),
        prim_float("Math", "cosh", Both, MathCosh, NONE),
        prim_float("Math", "tanh", Both, MathTanh, NONE),
        prim_float("Math", "fma", Both, MathFma, NONE),
        // Array
        prim(
            "Array",
            "with_capacity",
            Runtime,
            Some(Op::ArrayWithCapacity),
            Some(ArrayWithCapacity),
            GC,
        ),
        prim("Array", "push", Both, Some(Op::Append), Some(ArrayPush), GC),
        prim("Array", "pop", Both, Some(Op::ArrayPop), Some(ArrayPop), GC),
        prim(
            "Array",
            "truncate",
            Both,
            Some(Op::ArrayTruncate),
            Some(ArrayTruncate),
            NONE,
        ),
        prim(
            "Array",
            "swap",
            Both,
            Some(Op::ArraySwap),
            Some(ArraySwap),
            NONE,
        ),
        prim(
            "Array",
            "reverse",
            Both,
            Some(Op::ArrayReverse),
            Some(ArrayReverse),
            NONE,
        ),
        prim(
            "Array",
            "sort",
            Both,
            Some(Op::ArraySort),
            Some(ArraySort),
            NONE,
        ),
        prim(
            "Array",
            "split_mut",
            Runtime,
            None,
            Some(ArraySplitMut),
            NONE,
        ),
        // Map
        prim(
            "Map",
            "with_capacity",
            Runtime,
            Some(Op::MapWithCapacity),
            Some(MapWithCapacity),
            GC,
        ),
        prim(
            "Map",
            "replace",
            Both,
            Some(Op::MapReplace),
            Some(MapReplace),
            GC,
        ),
        prim(
            "Map",
            "remove",
            Both,
            Some(Op::MapRemove),
            Some(MapRemove),
            GC,
        ),
        prim(
            "Map",
            "pop_entry",
            Both,
            Some(Op::MapPopEntry),
            Some(MapPopEntry),
            GC,
        ),
        prim("Map", "keys", Both, Some(Op::MapKeys), Some(MapKeys), GC),
        prim(
            "Map",
            "entries",
            Both,
            Some(Op::MapEntries),
            Some(MapEntries),
            GC,
        ),
        // Set
        prim("Set", "create", Both, Some(Op::MapNew), Some(SetEmpty), GC),
        prim(
            "Set",
            "with_capacity",
            Runtime,
            Some(Op::MapWithCapacity),
            Some(SetWithCapacity),
            GC,
        ),
        prim(
            "Set",
            "insert_raw",
            Both,
            Some(Op::MapReplace),
            Some(SetRawInsert),
            GC,
        ),
        prim(
            "Set",
            "remove_raw",
            Both,
            Some(Op::MapRemove),
            Some(SetRawRemove),
            GC,
        ),
        prim(
            "Set",
            "pop_entry_raw",
            Both,
            Some(Op::MapPopEntry),
            Some(SetRawPopEntry),
            GC,
        ),
        prim(
            "Set",
            "to_array",
            Both,
            Some(Op::MapKeys),
            Some(SetToArray),
            GC,
        ),
        // String
        prim("String", "repr", Both, None, Some(StringRepr), GC),
        prim(
            "String",
            "scalar_at",
            Both,
            Some(Op::StrAt),
            Some(StringAt),
            NONE,
        ),
        prim(
            "String",
            "encode_utf8",
            Both,
            Some(Op::EncodeUtf8),
            Some(StringEncodeUtf8),
            GC,
        ),
        prim(
            "String",
            "decode_utf8",
            Both,
            Some(Op::DecodeUtf8),
            Some(StringDecodeUtf8),
            GC,
        ),
        prim(
            "String",
            "starts_with",
            Both,
            Some(Op::StrStartsWith),
            Some(StringStartsWith),
            NONE,
        ),
        prim(
            "String",
            "ends_with",
            Both,
            Some(Op::StrEndsWith),
            Some(StringEndsWith),
            NONE,
        ),
        prim(
            "String",
            "contains",
            Both,
            Some(Op::StrContains),
            Some(StringContains),
            NONE,
        ),
        prim(
            "String",
            "index_of_raw",
            Both,
            Some(Op::StrIndexOfRaw),
            Some(StringIndexOfRaw),
            NONE,
        ),
        prim(
            "String",
            "last_index_of_raw",
            Both,
            Some(Op::StrLastIndexOfRaw),
            Some(StringLastIndexOfRaw),
            NONE,
        ),
        prim(
            "String",
            "trim",
            Both,
            Some(Op::StrTrim),
            Some(StringTrim),
            GC,
        ),
        prim(
            "String",
            "trim_start",
            Both,
            Some(Op::StrTrimStart),
            Some(StringTrimStart),
            GC,
        ),
        prim(
            "String",
            "trim_end",
            Both,
            Some(Op::StrTrimEnd),
            Some(StringTrimEnd),
            GC,
        ),
        prim(
            "String",
            "split",
            Both,
            Some(Op::StrSplit),
            Some(StringSplit),
            GC,
        ),
        prim(
            "String",
            "replace",
            Both,
            Some(Op::StrReplace),
            Some(StringReplace),
            GC,
        ),
        prim(
            "String",
            "join_raw",
            Both,
            Some(Op::StrJoin),
            Some(StringJoin),
            GC,
        ),
        prim(
            "String",
            "repeat",
            Both,
            Some(Op::StrRepeat),
            Some(StringRepeat),
            GC,
        ),
        prim(
            "String",
            "to_ascii_lower",
            Both,
            Some(Op::StrToAsciiLower),
            Some(StringToAsciiLower),
            GC,
        ),
        prim(
            "String",
            "to_ascii_upper",
            Both,
            Some(Op::StrToAsciiUpper),
            Some(StringToAsciiUpper),
            GC,
        ),
        prim(
            "String",
            "scalars",
            Both,
            Some(Op::StrScalars),
            Some(StringScalars),
            GC,
        ),
        prim(
            "String",
            "from_scalars",
            Both,
            Some(Op::StrFromScalars),
            Some(StringFromScalars),
            GC,
        ),
        // Bytes
        prim(
            "Bytes",
            "from_array",
            Both,
            Some(Op::BytesFromArray),
            Some(BytesFromArray),
            GC,
        ),
        prim(
            "Bytes",
            "from_u8_slice",
            Both,
            Some(Op::BytesFromU8),
            Some(BytesFromU8),
            GC,
        ),
        prim(
            "Bytes",
            "copy_slice",
            Both,
            Some(Op::BytesCopySlice),
            Some(BytesCopySlice),
            NONE,
        ),
        prim(
            "Bytes",
            "from_slice",
            Both,
            Some(Op::BytesFromSlice),
            Some(BytesFromSlice),
            GC,
        ),
        prim(
            "Bytes",
            "extend_slice_raw",
            Both,
            Some(Op::BytesExtendSlice),
            Some(BytesExtendSlice),
            GC,
        ),
        prim(
            "Bytes",
            "extend_str_raw",
            Both,
            Some(Op::BytesExtendStr),
            Some(BytesExtendStr),
            GC,
        ),
        prim(
            "Bytes",
            "concat_all",
            Both,
            Some(Op::BytesConcatAll),
            Some(BytesConcatAll),
            GC,
        ),
        prim(
            "Bytes",
            "to_hex",
            Both,
            Some(Op::BytesToHex),
            Some(BytesToHex),
            GC,
        ),
        prim(
            "Bytes",
            "from_hex",
            Both,
            Some(Op::BytesFromHex),
            Some(BytesFromHex),
            GC,
        ),
        // Meta
        prim("Meta", "type_name", Static, None, Some(TypeName), NONE),
        prim("Meta", "fields", Static, None, Some(Fields), NONE),
        prim(
            "Meta",
            "tuple_arity",
            Static,
            None,
            Some(ReflectTupleLen),
            NONE,
        ),
        prim("Meta", "sum_cases", Static, None, Some(SumCases), NONE),
        prim(
            "Meta",
            "type_kind",
            Static,
            None,
            Some(ReflectTypeKind),
            NONE,
        ),
        prim(
            "Meta",
            "is_writable",
            Static,
            None,
            Some(ReflectIsWritable),
            NONE,
        ),
        prim(
            "Meta",
            "is_composite",
            Static,
            None,
            Some(ReflectIsComposite),
            NONE,
        ),
        prim(
            "Meta",
            "is_linear",
            Static,
            None,
            Some(ReflectIsLinear),
            NONE,
        ),
        prim("Meta", "is_flat", Static, None, Some(ReflectIsFlat), NONE),
        prim("Meta", "size_of", Static, None, Some(ReflectSizeOf), NONE),
        prim("Meta", "align_of", Static, None, Some(ReflectAlignOf), NONE),
        prim(
            "Meta",
            "offset_of",
            Static,
            None,
            Some(ReflectOffsetOf),
            NONE,
        ),
        prim("Meta", "attributes", Static, None, Some(ReflectAttrs), NONE),
        prim("Meta", "operations", Static, None, Some(ReflectOps), NONE),
        prim("Meta", "functions", Static, None, Some(ReflectFns), NONE),
        prim(
            "Meta",
            "default_value",
            Static,
            None,
            Some(ReflectDefaultValue),
            NONE,
        ),
        prim("Meta", "embed_text", Static, None, Some(MetaEmbedStr), NONE),
        prim(
            "Meta",
            "embed_bytes",
            Static,
            None,
            Some(MetaEmbedBytes),
            NONE,
        ),
        // Sys (zero-GC system primitives)
        prim(
            "Sys::Buffer",
            "alloc",
            Runtime,
            None,
            Some(SysBufAlloc),
            OS_ALLOC,
        ),
        prim(
            "Sys::Buffer",
            "split_mut",
            Runtime,
            None,
            Some(SysBufSplitMut),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "free_raw",
            Runtime,
            Some(Op::SysBufFree),
            Some(SysBufFree),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "get_raw",
            Runtime,
            Some(Op::SysBufGet),
            Some(SysBufGet),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "set_raw",
            Runtime,
            Some(Op::SysBufSet),
            Some(SysBufSet),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "fill_raw",
            Runtime,
            Some(Op::SysBufFill),
            Some(SysBufFill),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "copy_from_raw",
            Runtime,
            Some(Op::SysBufCopyFrom),
            Some(SysBufCopyFrom),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "copy_within_raw",
            Runtime,
            Some(Op::SysBufCopyWithin),
            Some(SysBufCopyWithin),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "equal_raw",
            Runtime,
            Some(Op::SysBufEqual),
            Some(SysBufEqual),
            NONE,
        ),
        prim(
            "Sys::Buffer",
            "resize_raw",
            Runtime,
            Some(Op::SysBufResize),
            Some(SysBufResize),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "new_raw",
            Runtime,
            Some(Op::SysArenaNew),
            Some(SysArenaNew),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "used_raw",
            Runtime,
            Some(Op::SysArenaUsed),
            Some(SysArenaUsed),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "cap_raw",
            Runtime,
            Some(Op::SysArenaCap),
            Some(SysArenaCap),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "free_raw",
            Runtime,
            Some(Op::SysArenaFree),
            Some(SysArenaFree),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "fixed",
            Runtime,
            None,
            Some(SysArenaFixed),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "frame",
            Runtime,
            None,
            Some(SysArenaFrame),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "scoped",
            Runtime,
            None,
            Some(SysArenaScoped),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "in_region",
            Runtime,
            None,
            Some(SysArenaInRegion),
            NONE,
        ),
        prim(
            "Fd::Native",
            "write_bytes_raw",
            Runtime,
            Some(Op::SysWriteBuf),
            Some(SysWriteBuf),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "read_bytes_raw",
            Runtime,
            Some(Op::SysReadBuf),
            Some(SysReadBuf),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_open_raw",
            Runtime,
            Some(Op::SysFdOpen),
            Some(SysFdOpen),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_close_raw",
            Runtime,
            Some(Op::SysFdClose),
            Some(SysFdClose),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_poll_raw",
            Runtime,
            Some(Op::SysFdPoll),
            Some(SysFdPoll),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_set_nonblocking_raw",
            Runtime,
            Some(Op::SysFdSetNonblocking),
            Some(SysFdSetNonblocking),
            NONE,
        ),
        prim(
            "Fd::Native",
            "fd_poll_many_raw",
            Runtime,
            Some(Op::SysFdPollMany),
            Some(SysFdPollMany),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_ioctl_raw",
            Runtime,
            Some(Op::SysFdIoctl),
            Some(SysFdIoctl),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_sync_raw",
            Runtime,
            Some(Op::SysFdSync),
            Some(SysFdSync),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_datasync_raw",
            Runtime,
            Some(Op::SysFdDatasync),
            Some(SysFdDatasync),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_ioctl_bytes_raw",
            Runtime,
            Some(Op::SysFdIoctlBytes),
            Some(SysFdIoctlBytes),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_seek_raw",
            Runtime,
            Some(Op::SysFdSeek),
            Some(SysFdSeek),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_read_at_raw",
            Runtime,
            Some(Op::SysFdReadAt),
            Some(SysFdReadAt),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_write_at_raw",
            Runtime,
            Some(Op::SysFdWriteAt),
            Some(SysFdWriteAt),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_truncate_raw",
            Runtime,
            Some(Op::SysFdTruncate),
            Some(SysFdTruncate),
            BLOCK,
        ),
        prim(
            "Fd::Native",
            "fd_size_raw",
            Runtime,
            Some(Op::SysFdSize),
            Some(SysFdSize),
            BLOCK,
        ),
        prim(
            "Sys::Mmap",
            "map_raw",
            Runtime,
            Some(Op::SysMmapFd),
            Some(SysMmapFd),
            BLOCK,
        ),
        prim(
            "Sys::Mmap",
            "unmap_raw",
            Runtime,
            Some(Op::SysMunmap),
            Some(SysMunmap),
            BLOCK,
        ),
        prim(
            "Sys::Mmap",
            "len_raw",
            Runtime,
            Some(Op::SysMmapLen),
            Some(SysMmapLen),
            NONE,
        ),
        prim(
            "Sys::Mmap",
            "read_into_raw",
            Runtime,
            Some(Op::SysMmapReadInto),
            Some(SysMmapReadInto),
            NONE,
        ),
        prim(
            "Sys::Mmap",
            "write_from_raw",
            Runtime,
            Some(Op::SysMmapWriteFrom),
            Some(SysMmapWriteFrom),
            NONE,
        ),
        prim(
            "Random",
            "fill_raw",
            Runtime,
            Some(Op::SysRandomFill),
            Some(SysRandomFill),
            NONE,
        ),
        prim(
            "String",
            "encode_utf8_into_raw",
            Runtime,
            Some(Op::SysStrCopyBytes),
            Some(SysStrCopyBytes),
            NONE,
        ),
        prim(
            "NumberText",
            "write_f64_raw",
            Runtime,
            Some(Op::SysFormatF64),
            Some(SysFormatF64),
            NONE,
        ),
        prim(
            "NumberText",
            "write_f32_raw",
            Runtime,
            Some(Op::SysFormatF32),
            Some(SysFormatF32),
            NONE,
        ),
        prim(
            "Net",
            "dns_resolve_raw",
            Runtime,
            Some(Op::NetDnsResolve),
            Some(NetDnsResolve),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_connect_raw",
            Runtime,
            Some(Op::NetTcpConnect),
            Some(NetTcpConnect),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_accept_raw",
            Runtime,
            Some(Op::NetTcpAccept),
            Some(NetTcpAccept),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_read_raw",
            Runtime,
            Some(Op::NetTcpRead),
            Some(NetTcpRead),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_write_raw",
            Runtime,
            Some(Op::NetTcpWrite),
            Some(NetTcpWrite),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_close_raw",
            Runtime,
            Some(Op::NetTcpClose),
            Some(NetTcpClose),
            GC,
        ),
        prim(
            "Net",
            "tcp_listener_close_raw",
            Runtime,
            Some(Op::NetTcpListenerClose),
            Some(NetTcpListenerClose),
            GC,
        ),
        prim(
            "Net",
            "tcp_local_addr_raw",
            Runtime,
            Some(Op::NetTcpLocalAddr),
            Some(NetTcpLocalAddr),
            GC,
        ),
        prim(
            "Net",
            "udp_bind_raw",
            Runtime,
            Some(Op::NetUdpBind),
            Some(NetUdpBind),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "udp_send_to_raw",
            Runtime,
            Some(Op::NetUdpSendTo),
            Some(NetUdpSendTo),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "udp_recv_from_raw",
            Runtime,
            Some(Op::NetUdpRecvFrom),
            Some(NetUdpRecvFrom),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "udp_close_raw",
            Runtime,
            Some(Op::NetUdpClose),
            Some(NetUdpClose),
            GC,
        ),
        prim(
            "Net",
            "udp_local_addr_raw",
            Runtime,
            Some(Op::NetUdpLocalAddr),
            Some(NetUdpLocalAddr),
            GC,
        ),
        prim(
            "Net",
            "tcp_listen_opts_raw",
            Runtime,
            Some(Op::NetTcpListenOpts),
            Some(NetTcpListenOpts),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_set_options_raw",
            Runtime,
            Some(Op::NetTcpSetOptions),
            Some(NetTcpSetOptions),
            GC,
        ),
        prim(
            "Net",
            "tcp_into_fd_raw",
            Runtime,
            Some(Op::NetTcpIntoFd),
            Some(NetTcpIntoFd),
            GC,
        ),
        prim(
            "Net",
            "tcp_read_buf_raw",
            Runtime,
            Some(Op::NetTcpReadBuf),
            Some(NetTcpReadBuf),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_write_slice_raw",
            Runtime,
            Some(Op::NetTcpWriteSlice),
            Some(NetTcpWriteSlice),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "tcp_split_raw",
            Runtime,
            Some(Op::NetTcpSplit),
            Some(NetTcpSplit),
            GC,
        ),
        prim(
            "Net",
            "tcp_reunite_raw",
            Runtime,
            Some(Op::NetTcpReunite),
            Some(NetTcpReunite),
            GC,
        ),
        prim(
            "Net",
            "tcp_shutdown_raw",
            Runtime,
            Some(Op::NetTcpShutdown),
            Some(NetTcpShutdown),
            GC,
        ),
        prim(
            "Net",
            "tcp_close_reader_raw",
            Runtime,
            Some(Op::NetTcpCloseReader),
            Some(NetTcpCloseReader),
            GC,
        ),
        prim(
            "Net",
            "tcp_close_writer_raw",
            Runtime,
            Some(Op::NetTcpCloseWriter),
            Some(NetTcpCloseWriter),
            GC,
        ),
        prim(
            "Net",
            "tcp_stream_local_addr_raw",
            Runtime,
            Some(Op::NetTcpStreamLocalAddr),
            Some(NetTcpStreamLocalAddr),
            GC,
        ),
        prim(
            "Net",
            "tcp_stream_peer_addr_raw",
            Runtime,
            Some(Op::NetTcpStreamPeerAddr),
            Some(NetTcpStreamPeerAddr),
            GC,
        ),
        prim(
            "Net",
            "unix_connect_raw",
            Runtime,
            Some(Op::NetUnixConnect),
            Some(NetUnixConnect),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "unix_listen_raw",
            Runtime,
            Some(Op::NetUnixListen),
            Some(NetUnixListen),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "unix_accept_raw",
            Runtime,
            Some(Op::NetUnixAccept),
            Some(NetUnixAccept),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "unix_read_raw",
            Runtime,
            Some(Op::NetUnixRead),
            Some(NetUnixRead),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "unix_write_raw",
            Runtime,
            Some(Op::NetUnixWrite),
            Some(NetUnixWrite),
            GC_BLOCK,
        ),
        prim(
            "Net",
            "unix_close_raw",
            Runtime,
            Some(Op::NetUnixClose),
            Some(NetUnixClose),
            GC,
        ),
        prim(
            "Net",
            "unix_listener_close_raw",
            Runtime,
            Some(Op::NetUnixListenerClose),
            Some(NetUnixListenerClose),
            GC,
        ),
        prim(
            "Net",
            "unix_into_fd_raw",
            Runtime,
            Some(Op::NetUnixIntoFd),
            Some(NetUnixIntoFd),
            GC,
        ),
        prim(
            "Bits",
            "leading_zeros_u32",
            Both,
            Some(Op::SysClzU32),
            Some(SysClzU32),
            NONE,
        ),
        prim(
            "Bits",
            "trailing_zeros_u32",
            Both,
            Some(Op::SysCtzU32),
            Some(SysCtzU32),
            NONE,
        ),
        prim(
            "Bits",
            "count_ones_u32",
            Both,
            Some(Op::SysPopcountU32),
            Some(SysPopcountU32),
            NONE,
        ),
        prim(
            "Bits",
            "leading_zeros_u64",
            Both,
            None,
            Some(SysClzU64),
            NONE,
        ),
        prim(
            "Bits",
            "trailing_zeros_u64",
            Both,
            None,
            Some(SysCtzU64),
            NONE,
        ),
        prim(
            "Bits",
            "count_ones_u64",
            Both,
            None,
            Some(SysPopcountU64),
            NONE,
        ),
        prim(
            "Bits",
            "wrapping_add_u64",
            Both,
            None,
            Some(SysWrappingAddU64),
            NONE,
        ),
        prim(
            "Bits",
            "wrapping_sub_u64",
            Both,
            None,
            Some(SysWrappingSubU64),
            NONE,
        ),
        prim(
            "Bits",
            "wrapping_mul_u64",
            Both,
            None,
            Some(SysWrappingMulU64),
            NONE,
        ),
        prim(
            "Bits",
            "saturating_add_u64",
            Both,
            None,
            Some(SysSaturatingAddU64),
            NONE,
        ),
        prim(
            "Bits",
            "saturating_sub_u64",
            Both,
            None,
            Some(SysSaturatingSubU64),
            NONE,
        ),
        prim(
            "Bits",
            "rotate_left_u64",
            Both,
            None,
            Some(SysRotlU64),
            NONE,
        ),
        prim(
            "Bits",
            "rotate_right_u64",
            Both,
            None,
            Some(SysRotrU64),
            NONE,
        ),
        prim(
            "Bits",
            "swap_bytes_u64",
            Both,
            None,
            Some(SysBswapU64),
            NONE,
        ),
        prim(
            "Bits",
            "reverse_bits_u64",
            Both,
            None,
            Some(SysReverseBitsU64),
            NONE,
        ),
        prim(
            "Sys",
            "exit_immediate",
            Runtime,
            Some(Op::SysExit),
            Some(SysExit),
            NONE,
        ),
        // Meta cross-thread portability classification
        prim(
            "Meta",
            "is_portable",
            Static,
            None,
            Some(MetaIsPortable),
            NONE,
        ),
        // Sys::Atomic (generic Cell<T |> AtomicTarget>)
        prim(
            "Sys::Atomic",
            "scoped",
            Runtime,
            None,
            Some(AtomicScoped),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "alloc_raw",
            Runtime,
            None,
            Some(AtomicAlloc),
            OS_ALLOC,
        ),
        prim(
            "Sys::Atomic",
            "free_raw",
            Runtime,
            None,
            Some(AtomicFree),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "load_raw",
            Runtime,
            None,
            Some(AtomicLoad),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "store_raw",
            Runtime,
            None,
            Some(AtomicStore),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "swap_raw",
            Runtime,
            None,
            Some(AtomicSwap),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "fetch_add_raw",
            Runtime,
            None,
            Some(AtomicFetchAdd),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "fetch_sub_raw",
            Runtime,
            None,
            Some(AtomicFetchSub),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "cas_raw",
            Runtime,
            None,
            Some(AtomicCas),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "fence_raw",
            Runtime,
            None,
            Some(AtomicFence),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "static_cell",
            Runtime,
            None,
            Some(AtomicStaticCell),
            NONE,
        ),
        // Sys::Mmio (generic volatile peripheral register access)
        prim("Sys::Mmio", "read", Runtime, None, Some(SysMmioRead), NONE),
        prim(
            "Sys::Mmio",
            "write",
            Runtime,
            None,
            Some(SysMmioWrite),
            NONE,
        ),
        // Sys::Static (controlled `.bss` static slots & IRQ-safe rings)
        prim(
            "Sys::Static",
            "critical_cell",
            Runtime,
            None,
            Some(StaticCriticalCell),
            NONE,
        ),
        prim("Sys::Static", "lock", Runtime, None, Some(StaticLock), NONE),
        prim("Sys::Static", "get", Runtime, None, Some(StaticGet), NONE),
        prim("Sys::Static", "set", Runtime, None, Some(StaticSet), NONE),
        prim(
            "Sys::Static::IrqRing",
            "create_u8",
            Runtime,
            None,
            Some(StaticRingU8),
            NONE,
        ),
        prim(
            "Sys::Static::IrqRing",
            "push",
            Runtime,
            Some(Op::StaticRingPush),
            Some(StaticRingPush),
            NONE,
        ),
        prim(
            "Sys::Static::IrqRing",
            "pop_raw",
            Runtime,
            Some(Op::StaticRingPop),
            Some(StaticRingPop),
            NONE,
        ),
        prim(
            "Sys::Static::IrqRing",
            "len",
            Runtime,
            Some(Op::StaticRingLen),
            Some(StaticRingLen),
            NONE,
        ),
        // Parallel
        prim("Parallel", "join", Runtime, None, Some(ParJoin), NONE),
        prim(
            "Parallel",
            "available_parallelism",
            Runtime,
            Some(Op::ParAvailable),
            Some(ParAvailable),
            NONE,
        ),
        // Sync & Sync::Mutex & Sync::Channel
        prim(
            "Sync",
            "sync_fence_raw",
            Runtime,
            Some(Op::SyncFence),
            Some(SyncFenceRaw),
            NONE,
        ),
        prim(
            "Sync::Mutex",
            "create",
            Runtime,
            None,
            Some(MutexCreate),
            OS_ALLOC,
        ),
        prim(
            "Sync::Mutex",
            "scoped",
            Runtime,
            None,
            Some(MutexScoped),
            OS_ALLOC,
        ),
        prim("Sync::Mutex", "lock", Runtime, None, Some(MutexLock), NONE),
        prim(
            "Sync::Mutex",
            "try_lock",
            Runtime,
            None,
            Some(MutexTryLock),
            NONE,
        ),
        prim("Sync::Mutex", "get", Runtime, None, Some(MutexGet), NONE),
        prim("Sync::Mutex", "set", Runtime, None, Some(MutexSet), NONE),
        prim("Sync::Mutex", "free", Runtime, None, Some(MutexFree), NONE),
        prim(
            "Sync::Channel",
            "create",
            Runtime,
            None,
            Some(ChanBounded),
            OS_ALLOC,
        ),
        prim(
            "Sync::Channel",
            "send",
            Runtime,
            None,
            Some(ChanSend),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "send_new",
            Runtime,
            None,
            Some(ChanSendNew),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "try_send",
            Runtime,
            None,
            Some(ChanTrySend),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "try_send_new",
            Runtime,
            None,
            Some(ChanTrySendNew),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "receive",
            Runtime,
            None,
            Some(ChanRecv),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "receive_new",
            Runtime,
            None,
            Some(ChanRecvNew),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "try_receive",
            Runtime,
            None,
            Some(ChanTryRecv),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "close_sender",
            Runtime,
            None,
            Some(ChanCloseTx),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "close_receiver",
            Runtime,
            None,
            Some(ChanCloseRx),
            NONE,
        ),
        prim(
            "Sync::SharedCell",
            "create",
            Runtime,
            None,
            Some(SharedCellCreate),
            GC,
        ),
        prim(
            "Sync::SharedCell",
            "load",
            Runtime,
            None,
            Some(SharedCellLoad),
            GC,
        ),
        prim(
            "Sync::SharedCell",
            "store",
            Runtime,
            None,
            Some(SharedCellStore),
            GC,
        ),
        prim(
            "Sync::SharedCell",
            "cas_raw",
            Runtime,
            None,
            Some(SharedCellCas),
            GC,
        ),
        // Task
        prim(
            "Task",
            "scope_enter_raw",
            Runtime,
            Some(Op::ConcScopeEnter),
            Some(ConcScopeEnter),
            GC,
        ),
        prim(
            "Task",
            "scope_exit_raw",
            Runtime,
            Some(Op::ConcScopeExit),
            Some(ConcScopeExit),
            GC,
        ),
        prim("Task", "spawn", Runtime, None, Some(ConcSpawn), GC),
        prim("Task", "await", Runtime, None, Some(ConcJoin), GC),
        prim("Task", "join", Runtime, None, Some(TaskJoin), GC),
        prim("Task", "race", Runtime, None, Some(ConcRace), GC),
        prim("Task", "race_any", Runtime, None, Some(ConcRaceAny), GC),
        prim(
            "Task",
            "wait_fd_raw",
            Runtime,
            Some(Op::ConcWaitFd),
            Some(ConcWaitFd),
            GC,
        ),
        prim("Task", "blocking", Runtime, None, Some(ConcBlocking), GC),
        prim(
            "Task::Notify",
            "create",
            Runtime,
            Some(Op::ConcNotifyNew),
            Some(ConcNotifyCreate),
            GC,
        ),
        prim(
            "Task::Notify",
            "epoch",
            Runtime,
            Some(Op::ConcNotifyEpoch),
            Some(ConcNotifyEpoch),
            GC,
        ),
        prim(
            "Task::Notify",
            "notify_all",
            Runtime,
            Some(Op::ConcNotifyNotifyAll),
            Some(ConcNotifyNotifyAll),
            GC,
        ),
        prim(
            "Task::Notify",
            "wait_since",
            Runtime,
            Some(Op::ConcNotifyWaitSince),
            Some(ConcNotifyWaitSince),
            GC,
        ),
        prim(
            "Task::Notify",
            "close",
            Runtime,
            Some(Op::ConcNotifyClose),
            Some(ConcNotifyClose),
            GC,
        ),
        prim(
            "Task",
            "simulate_enter_raw",
            Runtime,
            Some(Op::ConcSimEnter),
            Some(ConcSimEnter),
            GC,
        ),
        prim(
            "Task",
            "simulate_exit_raw",
            Runtime,
            Some(Op::ConcSimExit),
            Some(ConcSimExit),
            GC,
        ),
        prim(
            "Task",
            "host_enter_raw",
            Runtime,
            Some(Op::ConcHostEnter),
            Some(ConcHostEnter),
            GC,
        ),
        prim(
            "Task",
            "host_exit_raw",
            Runtime,
            Some(Op::ConcHostExit),
            Some(ConcHostExit),
            GC,
        ),
        prim(
            "Task",
            "clock_ms_raw",
            Runtime,
            Some(Op::ConcClockMs),
            Some(ConcClockMs),
            GC,
        ),
        prim(
            "Task",
            "clock_ns_raw",
            Runtime,
            Some(Op::ConcClockNs),
            Some(ConcClockNs),
            GC,
        ),
        prim(
            "Task",
            "sleep_ms_raw",
            Runtime,
            Some(Op::ConcSleepMs),
            Some(ConcSleepMs),
            GC,
        ),
        prim(
            "Task",
            "yield_raw",
            Runtime,
            Some(Op::ConcYield),
            Some(ConcYieldRaw),
            GC,
        ),
        // AsyncIo
        prim(
            "AsyncIo",
            "submit_read_raw",
            Runtime,
            None,
            Some(AioSubmitRead),
            NONE,
        ),
        prim(
            "AsyncIo",
            "submit_write_raw",
            Runtime,
            None,
            Some(AioSubmitWrite),
            NONE,
        ),
        prim(
            "AsyncIo",
            "wait_raw",
            Runtime,
            Some(Op::AioWait),
            Some(AioWait),
            BLOCK,
        ),
        prim(
            "AsyncIo",
            "finish_raw",
            Runtime,
            None,
            Some(AioFinish),
            NONE,
        ),
        prim(
            "AsyncIo",
            "cancel_raw",
            Runtime,
            Some(Op::AioCancel),
            Some(AioCancel),
            NONE,
        ),
    ]
};

pub(crate) fn lookup_primitive(module_name: &str, name: &str) -> Option<&'static PrimitiveSpec> {
    PRIMITIVE_FNS
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
}

/// Looks up the single-source `PrimitiveSpec` for a bodyless runtime/static `Intrinsic`.
pub fn primitive_spec_by_intrinsic(intrinsic: Intrinsic) -> Option<&'static PrimitiveSpec> {
    PRIMITIVE_FNS
        .iter()
        .find(|spec| spec.intrinsic == Some(intrinsic))
}

pub(super) enum TypeRegistration {
    Primitive(PrimitivePhase),
    Regular,
}

pub(super) struct StdModule {
    pub(super) module_name: &'static str,
    pub(super) import_key: &'static str,
    pub(super) file: File,
}

use lang_std_embed::STD_SOURCES;

fn render_diagnostic(source: &SourceFile, diag: &Diagnostic) -> String {
    let mut map = lang_source::span::SourceMap::default();
    let _ = map.add_with_id(source.id(), source.path().into(), source.text().as_bytes());
    let mut out = Vec::new();
    let _ = diag.render(&map, &mut out);
    String::from_utf8_lossy(&out).into_owned()
}

pub(super) fn parse_embedded(path_str: &str, text: &str) -> File {
    let path = Path::new(path_str);
    let id = FileId::from_path(path);
    let source = SourceFile::from_bytes(id, path.into(), text.as_bytes())
        .unwrap_or_else(|error| lang_source::ice!("invalid stdlib source {path_str}: {error}"));
    let tokens = lexer::lex(&source).unwrap_or_else(|error| {
        lang_source::ice!(
            "invalid stdlib tokens in {path_str}:\n{}",
            render_diagnostic(&source, &error)
        )
    });
    let ast = parser::parse(&source, &tokens, FileKind::Module).unwrap_or_else(|error| {
        lang_source::ice!(
            "invalid stdlib AST in {path_str}:\n{}",
            render_diagnostic(&source, &error)
        )
    });
    File::new(source, FileKind::Module, ast, tokens)
}

/// The catalog contains syntax only. Resolving a prelude import while
/// expanding a body must never re-enter this initializer.
pub(super) fn stdlib_modules() -> &'static [StdModule] {
    static MODULES: OnceLock<Vec<StdModule>> = OnceLock::new();
    MODULES.get_or_init(|| {
        STD_SOURCES
            .iter()
            .map(|&(module_name, import_key, path_str, text)| StdModule {
                module_name,
                import_key,
                file: parse_embedded(path_str, text),
            })
            .collect()
    })
}

/// Returns `(stem, module_name)` pairs for all built-in standard library modules
/// (e.g., `("prelude", "Prelude")`, `("array", "Array")`).
pub fn stdlib_module_specs() -> impl Iterator<Item = (&'static str, &'static str)> {
    STD_SOURCES
        .iter()
        .filter_map(|&(module_name, import_key, _, _)| {
            Some((import_key.strip_prefix("std/")?, module_name))
        })
}

/// Returns `(stem, module_name, virtual_path)` triples for all built-in standard library files
/// (e.g., `("prelude", "Prelude", "std/prelude.ril")`, `("fs", "Fs", "std/fs/fs.ril")`).
pub fn stdlib_file_specs() -> impl Iterator<Item = (&'static str, &'static str, &'static str)> {
    STD_SOURCES
        .iter()
        .filter_map(|&(module_name, import_key, virtual_path, _)| {
            Some((import_key.strip_prefix("std/")?, module_name, virtual_path))
        })
}

/// Returns the canonical virtual path (`std/.../*.ril`) of built-in standard library module `stem`.
pub fn stdlib_virtual_path(stem: &str) -> Option<&'static str> {
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(_, _, virtual_path, _)| virtual_path)
}

/// Returns the compile-time embedded source text of built-in standard library module `stem`.
pub fn stdlib_source(stem: &str) -> Option<&'static str> {
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(_, _, _, text)| text)
}

fn normalized_std_path(path: &Path) -> Option<std::borrow::Cow<'_, str>> {
    let raw = path.to_str()?;
    if raw.contains('\\') {
        Some(std::borrow::Cow::Owned(raw.replace('\\', "/")))
    } else {
        Some(std::borrow::Cow::Borrowed(raw))
    }
}

pub(super) fn module(path: &Path) -> Option<&'static str> {
    let norm = normalized_std_path(path)?;
    STD_SOURCES
        .iter()
        .find(|&&(_, _, virtual_path, _)| virtual_path == norm.as_ref())
        .map(|&(module_name, _, _, _)| module_name)
}

pub(super) fn std_import_key(path: &Path) -> Option<&'static str> {
    let norm = normalized_std_path(path)?;
    STD_SOURCES
        .iter()
        .find(|&&(_, _, virtual_path, _)| virtual_path == norm.as_ref())
        .map(|&(_, import_key, _, _)| import_key)
}

pub(super) fn std_type_for(module_name: &str, name: &str) -> Option<StdType> {
    PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
        .map(|spec| spec.std_type)
}

fn registered_module_file<'a>(library: &'a crate::Library, module_name: &str) -> Option<&'a File> {
    stdlib_modules()
        .iter()
        .find(|m| m.module_name == module_name)
        .map(|m| library.module(m))
}

fn signature(
    file: &File,
    start: Span,
    declaration: Span,
    parameters: &[GenericParam],
) -> Vec<String> {
    let mut tokens = Vec::new();
    let mut input = file.token_text(start.join(declaration)).peekable();
    while let Some(token) = input.next() {
        if token == ","
            && input
                .peek()
                .is_some_and(|next| matches!(*next, ")" | ">" | "}"))
        {
            continue;
        }
        if let Some(index) = parameters
            .iter()
            .position(|param| param.name.value == token)
        {
            tokens.push(format!("#{index}"));
        } else {
            tokens.push(token.into());
        }
    }
    tokens
}

pub(super) fn registered_type(
    library: &crate::Library,
    file: &File,
    is_embedded: bool,
    module_name: &'static str,
    declaration: Span,
    actual: &TypeDecl,
) -> Option<Result<TypeRegistration, Diagnostic>> {
    let primitive_phase = PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == actual.name.value)
        .and_then(|spec| spec.primitive_phase);
    let registration = match primitive_phase {
        Some(phase) => TypeRegistration::Primitive(phase),
        None => TypeRegistration::Regular,
    };
    if is_embedded {
        return Some(Ok(registration));
    }
    let (registered, items) = find_registered_module_items(library, module_name)?;
    let (node, expected) = items.iter().find_map(|&item| {
        let node = registered.ast.stmt(item);
        match &node.value.kind {
            StmtKind::Type(ty) if actual.name.value == ty.name.value => Some((node, ty)),
            _ => None,
        }
    })?;
    if actual.kind != expected.kind
        || actual.rep_vis != expected.rep_vis
        || actual.is_linear != expected.is_linear
        || signature(file, actual.name.span, declaration, &actual.generics)
            != signature(
                registered,
                expected.name.span,
                node.span,
                &expected.generics,
            )
    {
        return Some(Err(mismatch(actual.name.span)));
    }
    Some(Ok(registration))
}

fn find_registered_module_items<'a>(
    library: &'a crate::Library,
    module_name: &str,
) -> Option<(&'a File, &'a [StmtId])> {
    let segments: Vec<&str> = module_name.split("::").collect();
    for split in (1..=segments.len()).rev() {
        let candidate = segments.get(..split)?.join("::");
        if let Some(registered) = registered_module_file(library, &candidate) {
            let mut items = registered.ast.items.as_slice();
            for &sub in segments.get(split..)? {
                items =
                    items
                        .iter()
                        .find_map(|&item| match &registered.ast.stmt(item).value.kind {
                            StmtKind::Sub {
                                name: sname, items, ..
                            } if sname.value == sub => Some(items.as_slice()),
                            _ => None,
                        })?;
            }
            return Some((registered, items));
        }
    }
    None
}

pub(super) fn sub_module(parent: &'static str, sub: &str) -> Option<&'static str> {
    match (parent, sub) {
        ("Core", "Panic") => Some("Core::Panic"),
        ("Sys", "Buffer") => Some("Sys::Buffer"),
        ("Sys", "Arena") => Some("Sys::Arena"),
        ("Sys", "Atomic") => Some("Sys::Atomic"),
        ("Fd", "Native") => Some("Fd::Native"),
        ("Sys", "Mmap") => Some("Sys::Mmap"),
        ("Sys", "Mmio") => Some("Sys::Mmio"),
        ("Sys", "Static") => Some("Sys::Static"),
        ("Sys::Static", "IrqRing") => Some("Sys::Static::IrqRing"),
        ("Sync", "Mutex") => Some("Sync::Mutex"),
        ("Sync", "Channel") => Some("Sync::Channel"),
        ("Sync", "SharedCell") => Some("Sync::SharedCell"),
        ("Task", "Notify") => Some("Task::Notify"),
        _ => None,
    }
}

pub(super) fn bodyless(
    library: &crate::Library,
    file: &File,
    is_embedded: bool,
    module_name: &'static str,
    declaration: Span,
    function: &Function,
) -> Result<PrimitivePhase, Diagnostic> {
    let name = function.name.value.as_str();
    let Some(spec) = lookup_primitive(module_name, name) else {
        return Err(missing_body(function.name.span));
    };
    if is_embedded {
        return Ok(spec.phase);
    }
    let Some((registered, items)) = find_registered_module_items(library, module_name) else {
        return Err(missing_body(function.name.span));
    };
    let Some((node, expected)) = items.iter().find_map(|&item| {
        let node = registered.ast.stmt(item);
        match &node.value.kind {
            StmtKind::Function(expected) if expected.name.value == name => Some((node, expected)),
            _ => None,
        }
    }) else {
        return Err(missing_body(function.name.span));
    };
    if function.is_meta == expected.is_meta
        && signature(file, function.name.span, declaration, &function.generics)
            == signature(
                registered,
                expected.name.span,
                node.span,
                &expected.generics,
            )
    {
        Ok(spec.phase)
    } else {
        Err(mismatch(function.name.span))
    }
}

pub(super) fn missing_body(span: Span) -> Diagnostic {
    Diagnostic::error(Code::E0902, span, "function requires a body")
}

fn mismatch(span: Span) -> Diagnostic {
    Diagnostic::error(
        Code::E0909,
        span,
        "declaration differs from the standard library embedded in this compiler",
    )
    .with_help("match the embedded declaration. After editing std, rebuild the compiler with `just build-compiler` and use `target/debug/ril`")
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

    #[test]
    fn binary_builders_expand_without_a_type_checker_or_driver() {
        use lang_syntax::syntax::Expr;

        let source = "pub fn read(word: int) -> int {
    macro(Macro::binary(Macro::BitXor, macro(Macro::binary(Macro::ShiftRight, word, 1)), 0xff))
}";
        let mut file = parse_embedded("std/probe.ril", source);
        assert!(
            file.ast
                .expressions()
                .any(|node| matches!(node.value, Expr::Macro(_)))
        );
        crate::expansion::domain::expand(&mut file, lang_source::target::CompileTarget::Native)
            .expect("closed builder");
        assert_eq!(file.original().source_text(), source);
        assert!(
            !file
                .ast
                .expressions()
                .any(|node| matches!(node.value, Expr::Macro(_)))
        );
        let operators = file
            .ast
            .expressions()
            .filter_map(|node| match &node.value {
                Expr::Binary { op, .. } => Some(op.value.as_str()),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(operators, [">>", "^"]);
        assert!(
            file.ast
                .expressions()
                .any(|node| matches!(&node.value, Expr::Literal(value) if value.text == "0xff"))
        );

        let mut limited = file.original().clone();
        limited.set_expansion_budget(Some(1));
        let rejected = crate::expansion::domain::expand(
            &mut limited,
            lang_source::target::CompileTarget::Native,
        );
        assert!(matches!(rejected, Err(error) if error.code == Some(Code::E0811)));
    }

    #[test]
    fn primitive_manifest_is_unique_and_consistent_with_runtime_op_nogc() {
        let mut seen_names = BTreeSet::new();
        let mut seen_intrinsics = BTreeSet::new();
        for spec in PRIMITIVE_FNS {
            assert!(
                seen_names.insert((spec.module, spec.name)),
                "duplicate PRIMITIVE_FNS entry {}::{}",
                spec.module,
                spec.name
            );
            let intr = spec.intrinsic.unwrap_or_else(|| {
                panic!(
                    "PRIMITIVE_FNS entry {}::{} must bind an Intrinsic",
                    spec.module, spec.name
                )
            });
            assert!(
                seen_intrinsics.insert(intr),
                "duplicate Intrinsic {intr:?} in PRIMITIVE_FNS"
            );
            assert_eq!(primitive_spec_by_intrinsic(intr), Some(spec));

            if spec.phase == PrimitivePhase::Static {
                assert!(
                    spec.runtime_op.is_none(),
                    "static-only primitive {}::{} must not bind a RuntimeOp",
                    spec.module,
                    spec.name
                );
                assert!(
                    !spec.behaviors.contains(BehaviorFlags::MAY_GC),
                    "static-only primitive {}::{} must not set MAY_GC",
                    spec.module,
                    spec.name
                );
            }

            if let Some(op) = spec.runtime_op
                && !op.is_core_rt()
                && !matches!(intr, Intrinsic::UnwindCtl | Intrinsic::ResumeCtl)
            {
                assert!(
                    spec.behaviors.contains(BehaviorFlags::MAY_GC),
                    "primitive {}::{} binds GC-only RuntimeOp::{op:?} but omits BehaviorFlags::MAY_GC",
                    spec.module,
                    spec.name
                );
            }
        }

        // Exhaustive check ensuring every non-proof Intrinsic variant is registered in PRIMITIVE_FNS.
        let check_all = |intr: Intrinsic| match intr {
            Intrinsic::IsTag | Intrinsic::All | Intrinsic::Pre | Intrinsic::ProofLen => {
                assert!(
                    primitive_spec_by_intrinsic(intr).is_none(),
                    "proof type primitive {intr:?} should not be in PRIMITIVE_FNS"
                );
            }
            Intrinsic::Len
            | Intrinsic::Clone
            | Intrinsic::ResumeCtl
            | Intrinsic::UnwindCtl
            | Intrinsic::RecoverPanic
            | Intrinsic::TypeName
            | Intrinsic::Fields
            | Intrinsic::SumCases
            | Intrinsic::CompileError
            | Intrinsic::MetaAssert
            | Intrinsic::MacroInputRun
            | Intrinsic::Panic
            | Intrinsic::Print
            | Intrinsic::Eprint
            | Intrinsic::ReadStdinBytes
            | Intrinsic::ReadStdinLine
            | Intrinsic::ReadStdinExact
            | Intrinsic::EnvArgs
            | Intrinsic::EnvVar
            | Intrinsic::EnvVars
            | Intrinsic::EnvCurrentDir
            | Intrinsic::FsReadBytes
            | Intrinsic::FsWriteBytes
            | Intrinsic::FsReadDir
            | Intrinsic::FsMetadata
            | Intrinsic::FsCanonicalize
            | Intrinsic::FsCreateDirAll
            | Intrinsic::FsRemoveFile
            | Intrinsic::FsRemoveDirAll
            | Intrinsic::FsRename
            | Intrinsic::FsMakeTempDir
            | Intrinsic::ProcRun
            | Intrinsic::ProcExit
            | Intrinsic::ProcSpawn
            | Intrinsic::ProcWait
            | Intrinsic::ProcTryWait
            | Intrinsic::ProcKill
            | Intrinsic::NumericToFloat
            | Intrinsic::NumericF32ToF64
            | Intrinsic::NumericF64ToF32
            | Intrinsic::NumericF32ToBits
            | Intrinsic::NumericF32FromBits
            | Intrinsic::NumericF64ToBits
            | Intrinsic::NumericF64FromBits
            | Intrinsic::NumericTrunc
            | Intrinsic::NumericParseIntRadix
            | Intrinsic::NumericFormatIntRadix
            | Intrinsic::MathFloor
            | Intrinsic::MathCeil
            | Intrinsic::MathRound
            | Intrinsic::MathTrunc
            | Intrinsic::MathSqrt
            | Intrinsic::MathPow
            | Intrinsic::MathExp
            | Intrinsic::MathLn
            | Intrinsic::MathSin
            | Intrinsic::MathCos
            | Intrinsic::MathTan
            | Intrinsic::MathAtan2
            | Intrinsic::MathAsin
            | Intrinsic::MathAcos
            | Intrinsic::MathAtan
            | Intrinsic::MathLog2
            | Intrinsic::MathLog10
            | Intrinsic::MathHypot
            | Intrinsic::MathSinh
            | Intrinsic::MathCosh
            | Intrinsic::MathTanh
            | Intrinsic::MathFma
            | Intrinsic::ArrayWithCapacity
            | Intrinsic::ArraySplitMut
            | Intrinsic::ArrayPush
            | Intrinsic::ArrayPop
            | Intrinsic::ArraySwap
            | Intrinsic::ArrayReverse
            | Intrinsic::ArraySort
            | Intrinsic::MapWithCapacity
            | Intrinsic::MapReplace
            | Intrinsic::MapRemove
            | Intrinsic::MapPopEntry
            | Intrinsic::MapKeys
            | Intrinsic::MapEntries
            | Intrinsic::SetEmpty
            | Intrinsic::SetWithCapacity
            | Intrinsic::SetRawInsert
            | Intrinsic::SetRawRemove
            | Intrinsic::SetRawPopEntry
            | Intrinsic::SetToArray
            | Intrinsic::StringRepr
            | Intrinsic::StringAt
            | Intrinsic::StringEncodeUtf8
            | Intrinsic::StringDecodeUtf8
            | Intrinsic::StringStartsWith
            | Intrinsic::StringEndsWith
            | Intrinsic::StringContains
            | Intrinsic::StringTrim
            | Intrinsic::StringTrimStart
            | Intrinsic::StringTrimEnd
            | Intrinsic::StringSplit
            | Intrinsic::StringReplace
            | Intrinsic::StringJoin
            | Intrinsic::StringRepeat
            | Intrinsic::StringToAsciiLower
            | Intrinsic::StringToAsciiUpper
            | Intrinsic::StringScalars
            | Intrinsic::StringFromScalars
            | Intrinsic::BytesFromArray
            | Intrinsic::BytesFromU8
            | Intrinsic::BytesCopySlice
            | Intrinsic::BytesFromSlice
            | Intrinsic::BytesExtendSlice
            | Intrinsic::BytesExtendStr
            | Intrinsic::BytesConcatAll
            | Intrinsic::BytesToHex
            | Intrinsic::BytesFromHex
            | Intrinsic::ReflectTupleLen
            | Intrinsic::ReflectAttrs
            | Intrinsic::ReflectOps
            | Intrinsic::ReflectFns
            | Intrinsic::ReflectDefaultValue
            | Intrinsic::MetaEmbedStr
            | Intrinsic::MetaEmbedBytes
            | Intrinsic::ReflectTypeKind
            | Intrinsic::ReflectIsWritable
            | Intrinsic::ReflectIsComposite
            | Intrinsic::ReflectIsLinear
            | Intrinsic::ReflectIsFlat
            | Intrinsic::ReflectSizeOf
            | Intrinsic::ReflectAlignOf
            | Intrinsic::ReflectOffsetOf
            | Intrinsic::PlatformTargetOs
            | Intrinsic::PlatformTargetArch
            | Intrinsic::PlatformTargetName
            | Intrinsic::FfiSameHandle
            | Intrinsic::TimeNowMs
            | Intrinsic::TimeNowNs
            | Intrinsic::TimeUnixMs
            | Intrinsic::TimeUnixNs
            | Intrinsic::TimeLocalOffsetSec
            | Intrinsic::TimeSleepMs
            | Intrinsic::SysBufAlloc
            | Intrinsic::SysBufSplitMut
            | Intrinsic::SysBufFree
            | Intrinsic::SysBufGet
            | Intrinsic::SysBufSet
            | Intrinsic::SysBufFill
            | Intrinsic::SysBufCopyFrom
            | Intrinsic::SysBufCopyWithin
            | Intrinsic::SysBufEqual
            | Intrinsic::SysBufResize
            | Intrinsic::SysArenaNew
            | Intrinsic::SysArenaUsed
            | Intrinsic::SysArenaCap
            | Intrinsic::SysArenaFree
            | Intrinsic::SysArenaFixed
            | Intrinsic::SysArenaFrame
            | Intrinsic::SysArenaScoped
            | Intrinsic::SysArenaInRegion
            | Intrinsic::SysWriteBuf
            | Intrinsic::SysReadBuf
            | Intrinsic::SysFdOpen
            | Intrinsic::SysFdClose
            | Intrinsic::SysFdPoll
            | Intrinsic::SysFdIoctl
            | Intrinsic::SysClzU32
            | Intrinsic::SysCtzU32
            | Intrinsic::SysPopcountU32
            | Intrinsic::SysClzU64
            | Intrinsic::SysCtzU64
            | Intrinsic::SysPopcountU64
            | Intrinsic::SysWrappingAddU64
            | Intrinsic::SysWrappingSubU64
            | Intrinsic::SysWrappingMulU64
            | Intrinsic::SysSaturatingAddU64
            | Intrinsic::SysSaturatingSubU64
            | Intrinsic::SysRotlU64
            | Intrinsic::SysRotrU64
            | Intrinsic::SysBswapU64
            | Intrinsic::SysReverseBitsU64
            | Intrinsic::SysExit
            | Intrinsic::NetDnsResolve
            | Intrinsic::NetTcpConnect
            | Intrinsic::NetTcpAccept
            | Intrinsic::NetTcpRead
            | Intrinsic::NetTcpWrite
            | Intrinsic::NetTcpClose
            | Intrinsic::NetTcpListenerClose
            | Intrinsic::NetTcpLocalAddr
            | Intrinsic::NetUdpBind
            | Intrinsic::NetUdpSendTo
            | Intrinsic::NetUdpRecvFrom
            | Intrinsic::NetUdpClose
            | Intrinsic::NetUdpLocalAddr
            | Intrinsic::MetaIsPortable
            | Intrinsic::SyncFenceRaw
            | Intrinsic::AtomicScoped
            | Intrinsic::AtomicAlloc
            | Intrinsic::AtomicFree
            | Intrinsic::AtomicLoad
            | Intrinsic::AtomicStore
            | Intrinsic::AtomicSwap
            | Intrinsic::AtomicFetchAdd
            | Intrinsic::AtomicFetchSub
            | Intrinsic::AtomicCas
            | Intrinsic::AtomicFence
            | Intrinsic::SysMmioRead
            | Intrinsic::SysMmioWrite
            | Intrinsic::AtomicStaticCell
            | Intrinsic::StaticCriticalCell
            | Intrinsic::StaticRingU8
            | Intrinsic::StaticLock
            | Intrinsic::StaticGet
            | Intrinsic::StaticSet
            | Intrinsic::StaticRingPush
            | Intrinsic::StaticRingPop
            | Intrinsic::StaticRingLen
            | Intrinsic::ParJoin
            | Intrinsic::ParAvailable
            | Intrinsic::MutexCreate
            | Intrinsic::MutexScoped
            | Intrinsic::MutexLock
            | Intrinsic::MutexTryLock
            | Intrinsic::MutexGet
            | Intrinsic::MutexSet
            | Intrinsic::MutexFree
            | Intrinsic::ChanBounded
            | Intrinsic::ChanSend
            | Intrinsic::ChanSendNew
            | Intrinsic::ChanTrySend
            | Intrinsic::ChanTrySendNew
            | Intrinsic::ChanRecv
            | Intrinsic::ChanRecvNew
            | Intrinsic::ChanTryRecv
            | Intrinsic::ChanCloseTx
            | Intrinsic::ChanCloseRx
            | Intrinsic::SharedCellCreate
            | Intrinsic::SharedCellLoad
            | Intrinsic::SharedCellStore
            | Intrinsic::SharedCellCas
            | Intrinsic::ConcScopeEnter
            | Intrinsic::ConcScopeExit
            | Intrinsic::ConcSpawn
            | Intrinsic::ConcJoin
            | Intrinsic::TaskJoin
            | Intrinsic::ConcRace
            | Intrinsic::ConcRaceAny
            | Intrinsic::ConcWaitFd
            | Intrinsic::ConcBlocking
            | Intrinsic::ConcNotifyCreate
            | Intrinsic::ConcNotifyEpoch
            | Intrinsic::ConcNotifyNotifyAll
            | Intrinsic::ConcNotifyWaitSince
            | Intrinsic::ConcNotifyClose
            | Intrinsic::ProcSpawnPiped
            | Intrinsic::ProcExec
            | Intrinsic::ProcSignalEnter
            | Intrinsic::ProcSignalWait
            | Intrinsic::ProcSignalExit
            | Intrinsic::SysFdSetNonblocking
            | Intrinsic::SysFdPollMany
            | Intrinsic::SysFdSync
            | Intrinsic::SysFdDatasync
            | Intrinsic::SysFdIoctlBytes
            | Intrinsic::SysFdSeek
            | Intrinsic::SysFdReadAt
            | Intrinsic::SysFdWriteAt
            | Intrinsic::SysFdTruncate
            | Intrinsic::SysFdSize
            | Intrinsic::SysMmapFd
            | Intrinsic::SysMunmap
            | Intrinsic::SysMmapLen
            | Intrinsic::SysMmapReadInto
            | Intrinsic::SysMmapWriteFrom
            | Intrinsic::SysRandomFill
            | Intrinsic::EnvTempDir
            | Intrinsic::EnvHomeDir
            | Intrinsic::EnvExecutablePath
            | Intrinsic::SysStrCopyBytes
            | Intrinsic::SysFormatF64
            | Intrinsic::SysFormatF32
            | Intrinsic::FsReadLink
            | Intrinsic::FsSymlink
            | Intrinsic::FsSync
            | Intrinsic::FsSetMode
            | Intrinsic::FsSymlinkMetadata
            | Intrinsic::FsFileOpen
            | Intrinsic::FsFileReadChunk
            | Intrinsic::FsFileReadAt
            | Intrinsic::FsFileWriteChunk
            | Intrinsic::FsFileWriteAt
            | Intrinsic::FsFileSeek
            | Intrinsic::FsFileSetLen
            | Intrinsic::FsFileFlush
            | Intrinsic::FsFileSync
            | Intrinsic::FsFileMetadata
            | Intrinsic::FsFileClose
            | Intrinsic::NetTcpListenOpts
            | Intrinsic::NetTcpSetOptions
            | Intrinsic::NetTcpIntoFd
            | Intrinsic::NetTcpReadBuf
            | Intrinsic::NetTcpWriteSlice
            | Intrinsic::NetTcpSplit
            | Intrinsic::NetTcpReunite
            | Intrinsic::NetTcpShutdown
            | Intrinsic::NetTcpCloseReader
            | Intrinsic::NetTcpCloseWriter
            | Intrinsic::NetTcpStreamLocalAddr
            | Intrinsic::NetTcpStreamPeerAddr
            | Intrinsic::NetUnixConnect
            | Intrinsic::NetUnixListen
            | Intrinsic::NetUnixAccept
            | Intrinsic::NetUnixRead
            | Intrinsic::NetUnixWrite
            | Intrinsic::NetUnixClose
            | Intrinsic::NetUnixListenerClose
            | Intrinsic::NetUnixIntoFd
            | Intrinsic::ConcSimEnter
            | Intrinsic::ConcSimExit
            | Intrinsic::ConcHostEnter
            | Intrinsic::ConcHostExit
            | Intrinsic::ConcClockMs
            | Intrinsic::ConcClockNs
            | Intrinsic::ConcSleepMs
            | Intrinsic::ConcYieldRaw
            | Intrinsic::AioSubmitRead
            | Intrinsic::AioSubmitWrite
            | Intrinsic::AioWait
            | Intrinsic::AioFinish
            | Intrinsic::AioCancel
            | Intrinsic::PlatformTargetIsLittleEndian
            | Intrinsic::PlatformTargetPointerWidth
            | Intrinsic::ArrayTruncate
            | Intrinsic::StringIndexOfRaw
            | Intrinsic::StringLastIndexOfRaw
            | Intrinsic::FloatParseF64Raw
            | Intrinsic::FloatParseF32Raw => {
                assert!(
                    seen_intrinsics.contains(&intr),
                    "Intrinsic::{intr:?} is missing from PRIMITIVE_FNS"
                );
            }
        };
        for &intr in &seen_intrinsics {
            check_all(intr);
        }
        for proof in [
            Intrinsic::IsTag,
            Intrinsic::All,
            Intrinsic::Pre,
            Intrinsic::ProofLen,
        ] {
            check_all(proof);
        }
    }
}
