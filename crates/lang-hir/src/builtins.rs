use std::{path::Path, sync::OnceLock};

use lang_abi::ops::RuntimeOp;
use lang_source::{
    diag::{Code, Diagnostic},
    span::{FileId, SourceFile, Span},
    target::TargetCapability,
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
        ptype("Prim", "Option", Option, None),
        ptype("Prim", "Result", Result, None),
        ptype("Panic", "Report", PanicReport, None),
        ptype("Panic", "Error", PanicError, None),
        ptype("Meta", "KeyOf", KeyOf, None),
        ptype("Meta", "SumTagOf", SumTagOf, None),
        ptype("Meta", "Access", Access, None),
        ptype("Meta", "Slot", Slot, None),
        ptype("Meta", "Field", Field, None),
        ptype("Meta", "AttrSpec", AttrSpec, None),
        ptype("Prim", "Set", Set, None),
        ptype("Ctl", "Ctl", Ctl, None),
        ptype("Prim", "Buffer", SysBuffer, None),
        ptype("Prim", "Len", Len, None),
        ptype("Prim", "Pre", Pre, None),
        ptype("Prim", "KeyIn", KeyIn, None),
        ptype("Prim", "IsTag", IsTag, None),
        ptype("Prim", "All", All, None),
        ptype("Ffi", "Handle", FfiHandle, None),
        ptype("Ffi", "OwnedHandle", FfiOwnedHandle, None),
        ptype("Ffi", "Cfn", FfiCFn, None),
        ptype("Ffi", "Error", FfiError, None),
        ptype("Ffi", "Fault", FfiFault, None),
        ptype("Ffi", "Async", FfiAsync, None),
        ptype("Sys::Layout", "C", SysLayoutC, None),
        ptype("Sys::Layout", "Align", SysLayoutAlign, None),
        ptype("Sys::Layout", "Packed", SysLayoutPacked, None),
        ptype("Sys", "Interrupt", SysInterrupt, None),
        ptype("Sys", "RegionToken", SysRegionToken, None),
        ptype("Sys::Atomic", "Cell", SysAtomicCell, None),
        ptype("Sys::Static", "CriticalCell", SysStaticCriticalCell, None),
        ptype("Sys::Static", "IrqRing", SysStaticIrqRing, None),
        ptype("Sync::Mutex", "Lock", SyncMutexLock, None),
        ptype("Sync::Channel", "Tx", SyncChanTx, None),
        ptype("Sync::Channel", "Rx", SyncChanRx, None),
        ptype("Sync::SharedCell", "Cell", SyncSharedCell, None),
        ptype("Conc", "Scope", ConcScope, None),
        ptype("Conc", "Task", ConcTask, None),
        ptype("Aio", "IoOp", RingIoOp, None),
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
        prim("Prim", "len", Both, Some(Op::Len), Some(Len), NONE),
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
        prim("Panic", "recover", Runtime, None, Some(RecoverPanic), GC),
        prim(
            "Prim",
            "compile_error_code",
            Static,
            None,
            Some(CompileErrorCode),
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
            "Ffi",
            "same_handle",
            Runtime,
            Some(Op::FfiSameHandle),
            Some(FfiSameHandle),
            NONE,
        ),
        prim("Prim", "panic", Both, Some(Op::Panic), Some(Panic), PANIC),
        // Io / Env / Fs / Process
        prim(
            "Io",
            "print_raw",
            Runtime,
            Some(Op::Print),
            Some(Print),
            GC_BLOCK,
        ),
        prim(
            "Io",
            "eprint_raw",
            Runtime,
            Some(Op::Eprint),
            Some(Eprint),
            GC_BLOCK,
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
            "sleep_ms_raw",
            Runtime,
            Some(Op::TimeSleepMs),
            Some(TimeSleepMs),
            BLOCK_DIV,
        ),
        // Numeric
        prim_float("Numeric", "to_float", Both, NumericToFloat, NONE),
        prim_float("Numeric", "f32_to_f64", Both, NumericF32ToF64, NONE),
        prim_float("Numeric", "f64_to_f32", Both, NumericF64ToF32, NONE),
        prim_float("Numeric", "f32_to_bits", Both, NumericF32ToBits, NONE),
        prim_float("Numeric", "f32_from_bits", Both, NumericF32FromBits, NONE),
        prim_float("Numeric", "f64_to_bits", Both, NumericF64ToBits, NONE),
        prim_float("Numeric", "f64_from_bits", Both, NumericF64FromBits, NONE),
        prim_float("Numeric", "to_int_trunc", Both, NumericTrunc, GC),
        prim_float("Numeric", "parse_float", Both, NumericParseFloat, GC),
        prim(
            "Numeric",
            "parse_int_radix",
            Both,
            Some(Op::ParseIntRadix),
            Some(NumericParseIntRadix),
            GC,
        ),
        prim(
            "Numeric",
            "format_int_radix",
            Both,
            Some(Op::FormatIntRadix),
            Some(NumericFormatIntRadix),
            GC,
        ),
        // Math
        prim_float("Math", "floor", Both, MathFloor, NONE),
        prim_float("Math", "ceil", Both, MathCeil, NONE),
        prim_float("Math", "round", Both, MathRound, NONE),
        prim_float("Math", "trunc", Both, MathTrunc, NONE),
        prim_float("Math", "sqrt", Both, MathSqrt, NONE),
        prim_float("Math", "pow", Both, MathPow, NONE),
        prim_float("Math", "exp", Both, MathExp, NONE),
        prim_float("Math", "ln", Both, MathLn, NONE),
        prim_float("Math", "sin", Both, MathSin, NONE),
        prim_float("Math", "cos", Both, MathCos, NONE),
        prim_float("Math", "tan", Both, MathTan, NONE),
        prim_float("Math", "atan2", Both, MathAtan2, NONE),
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
            "with_split_mut",
            Runtime,
            None,
            Some(ArrayWithSplitMut),
            NONE,
        ),
        // Map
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
        // String
        prim("String", "repr", Both, None, Some(StringRepr), GC),
        prim(
            "String",
            "concat_all",
            Both,
            Some(Op::ConcatMany),
            Some(StringConcatMany),
            GC,
        ),
        prim(
            "String",
            "scalar_at",
            Both,
            Some(Op::StrAt),
            Some(StringAt),
            GC,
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
            GC,
        ),
        prim(
            "String",
            "ends_with",
            Both,
            Some(Op::StrEndsWith),
            Some(StringEndsWith),
            GC,
        ),
        prim(
            "String",
            "contains",
            Both,
            Some(Op::StrContains),
            Some(StringContains),
            GC,
        ),
        prim(
            "String",
            "index_of",
            Both,
            Some(Op::StrIndexOf),
            Some(StringIndexOf),
            GC,
        ),
        prim(
            "String",
            "last_index_of",
            Both,
            Some(Op::StrLastIndexOf),
            Some(StringLastIndexOf),
            GC,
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
            "join",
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
            "concat_all",
            Both,
            Some(Op::BytesConcatAll),
            Some(BytesConcatAll),
            GC,
        ),
        prim(
            "Bytes",
            "slice_utf8",
            Both,
            Some(Op::BytesSliceUtf8),
            Some(BytesSliceUtf8),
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
            "tuple_len",
            Static,
            None,
            Some(ReflectTupleLen),
            NONE,
        ),
        prim("Meta", "sum_cases", Static, None, Some(SumCases), NONE),
        prim("Meta", "dispatch", Both, None, Some(MetaDispatch), NONE),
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
            "is_shared_object",
            Static,
            None,
            Some(ReflectIsSharedObject),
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
        prim(
            "Meta",
            "type_attrs",
            Static,
            None,
            Some(ReflectTypeAttrs),
            NONE,
        ),
        prim(
            "Meta",
            "field_attrs",
            Static,
            None,
            Some(ReflectFieldAttrs),
            NONE,
        ),
        prim(
            "Meta",
            "sum_attrs",
            Static,
            None,
            Some(ReflectSumAttrs),
            NONE,
        ),
        prim("Meta", "fn_attrs", Static, None, Some(ReflectFnAttrs), NONE),
        prim("Meta", "eff_ops", Static, None, Some(ReflectEffOps), NONE),
        prim(
            "Meta",
            "eff_op_attrs",
            Static,
            None,
            Some(ReflectEffOpAttrs),
            NONE,
        ),
        prim(
            "Meta",
            "sub_fn_names",
            Static,
            None,
            Some(ReflectSubFnNames),
            NONE,
        ),
        prim(
            "Meta",
            "sub_fn_attrs",
            Static,
            None,
            Some(ReflectSubFnAttrs),
            NONE,
        ),
        prim(
            "Meta",
            "default_value",
            Static,
            None,
            Some(ReflectDefaultValue),
            NONE,
        ),
        // Sys (zero-GC system primitives)
        prim(
            "Sys::Buf",
            "raw_alloc",
            Runtime,
            Some(Op::SysBufAlloc),
            Some(SysBufAlloc),
            OS_ALLOC,
        ),
        prim(
            "Sys::Buf",
            "raw_from_handle",
            Runtime,
            None,
            Some(SysBufWrap),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_free",
            Runtime,
            Some(Op::SysBufFree),
            Some(SysBufFree),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_get",
            Runtime,
            Some(Op::SysBufGet),
            Some(SysBufGet),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_set",
            Runtime,
            Some(Op::SysBufSet),
            Some(SysBufSet),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_fill",
            Runtime,
            Some(Op::SysBufFill),
            Some(SysBufFill),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_copy_from",
            Runtime,
            Some(Op::SysBufCopyFrom),
            Some(SysBufCopyFrom),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_copy_within",
            Runtime,
            Some(Op::SysBufCopyWithin),
            Some(SysBufCopyWithin),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_equal",
            Runtime,
            Some(Op::SysBufEqual),
            Some(SysBufEqual),
            NONE,
        ),
        prim(
            "Sys::Buf",
            "raw_resize",
            Runtime,
            Some(Op::SysBufResize),
            Some(SysBufResize),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "raw_new",
            Runtime,
            Some(Op::SysArenaNew),
            Some(SysArenaNew),
            OS_ALLOC,
        ),
        prim(
            "Sys::Arena",
            "raw_used",
            Runtime,
            Some(Op::SysArenaUsed),
            Some(SysArenaUsed),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "raw_cap",
            Runtime,
            Some(Op::SysArenaCap),
            Some(SysArenaCap),
            NONE,
        ),
        prim(
            "Sys::Arena",
            "raw_free",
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
            "current",
            Runtime,
            Some(Op::ArenaCurrent),
            Some(SysArenaCurrent),
            NONE,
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
            "Sys::Io",
            "raw_write_bytes",
            Runtime,
            Some(Op::SysWriteBuf),
            Some(SysWriteBuf),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_read_bytes",
            Runtime,
            Some(Op::SysReadBuf),
            Some(SysReadBuf),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_open",
            Runtime,
            Some(Op::SysFdOpen),
            Some(SysFdOpen),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_close",
            Runtime,
            Some(Op::SysFdClose),
            Some(SysFdClose),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_poll",
            Runtime,
            Some(Op::SysFdPoll),
            Some(SysFdPoll),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_set_nonblocking",
            Runtime,
            Some(Op::SysFdSetNonblocking),
            Some(SysFdSetNonblocking),
            NONE,
        ),
        prim(
            "Sys::Io",
            "raw_fd_poll_many",
            Runtime,
            Some(Op::SysFdPollMany),
            Some(SysFdPollMany),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_ioctl",
            Runtime,
            Some(Op::SysFdIoctl),
            Some(SysFdIoctl),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_sync",
            Runtime,
            Some(Op::SysFdSync),
            Some(SysFdSync),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_datasync",
            Runtime,
            Some(Op::SysFdDatasync),
            Some(SysFdDatasync),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_fd_ioctl_bytes",
            Runtime,
            Some(Op::SysFdIoctlBytes),
            Some(SysFdIoctlBytes),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_mmap_fd",
            Runtime,
            Some(Op::SysMmapFd),
            Some(SysMmapFd),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_munmap",
            Runtime,
            Some(Op::SysMunmap),
            Some(SysMunmap),
            BLOCK,
        ),
        prim(
            "Sys::Io",
            "raw_mmap_len",
            Runtime,
            Some(Op::SysMmapLen),
            Some(SysMmapLen),
            NONE,
        ),
        prim(
            "Sys::Io",
            "raw_mmap_read_into",
            Runtime,
            Some(Op::SysMmapReadInto),
            Some(SysMmapReadInto),
            NONE,
        ),
        prim(
            "Sys::Io",
            "raw_mmap_write_from",
            Runtime,
            Some(Op::SysMmapWriteFrom),
            Some(SysMmapWriteFrom),
            NONE,
        ),
        prim(
            "Sys::Random",
            "raw_fill",
            Runtime,
            Some(Op::SysRandomFill),
            Some(SysRandomFill),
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
            "tcp_listen_raw",
            Runtime,
            Some(Op::NetTcpListen),
            Some(NetTcpListen),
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
            "Sys::Bits",
            "clz_u32",
            Runtime,
            Some(Op::SysClzU32),
            Some(SysClzU32),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "ctz_u32",
            Runtime,
            Some(Op::SysCtzU32),
            Some(SysCtzU32),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "popcount_u32",
            Runtime,
            Some(Op::SysPopcountU32),
            Some(SysPopcountU32),
            NONE,
        ),
        prim("Sys::Bits", "clz_u64", Both, None, Some(SysClzU64), NONE),
        prim("Sys::Bits", "ctz_u64", Both, None, Some(SysCtzU64), NONE),
        prim(
            "Sys::Bits",
            "popcount_u64",
            Both,
            None,
            Some(SysPopcountU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "wrapping_add_u64",
            Both,
            None,
            Some(SysWrappingAddU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "wrapping_sub_u64",
            Both,
            None,
            Some(SysWrappingSubU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "wrapping_mul_u64",
            Both,
            None,
            Some(SysWrappingMulU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "saturating_add_u64",
            Both,
            None,
            Some(SysSaturatingAddU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "saturating_sub_u64",
            Both,
            None,
            Some(SysSaturatingSubU64),
            NONE,
        ),
        prim("Sys::Bits", "rotl_u64", Both, None, Some(SysRotlU64), NONE),
        prim("Sys::Bits", "rotr_u64", Both, None, Some(SysRotrU64), NONE),
        prim(
            "Sys::Bits",
            "bswap_u64",
            Both,
            None,
            Some(SysBswapU64),
            NONE,
        ),
        prim(
            "Sys::Bits",
            "reverse_bits_u64",
            Both,
            None,
            Some(SysReverseBitsU64),
            NONE,
        ),
        prim(
            "Sys",
            "exit",
            Runtime,
            Some(Op::SysExit),
            Some(SysExit),
            NONE,
        ),
        // Meta thread-locality classification
        prim(
            "Meta",
            "is_thread_local",
            Static,
            None,
            Some(MetaIsThreadLocal),
            NONE,
        ),
        // Sys::Atomic (generic Cell<T |> AtomicTarget>)
        prim(
            "Sys::Atomic",
            "with_cell",
            Runtime,
            None,
            Some(AtomicWithCell),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_alloc",
            Runtime,
            None,
            Some(AtomicAlloc),
            OS_ALLOC,
        ),
        prim(
            "Sys::Atomic",
            "raw_free",
            Runtime,
            None,
            Some(AtomicFree),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_load",
            Runtime,
            None,
            Some(AtomicLoad),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_store",
            Runtime,
            None,
            Some(AtomicStore),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_swap",
            Runtime,
            None,
            Some(AtomicSwap),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_add",
            Runtime,
            None,
            Some(AtomicFetchAdd),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_sub",
            Runtime,
            None,
            Some(AtomicFetchSub),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_cas",
            Runtime,
            None,
            Some(AtomicCas),
            NONE,
        ),
        prim(
            "Sys::Atomic",
            "raw_fence",
            Runtime,
            None,
            Some(AtomicFence),
            NONE,
        ),
        // Sys::Mmio (volatile peripheral register access)
        prim(
            "Sys::Mmio",
            "read_u8",
            Runtime,
            Some(Op::SysMmioReadU8),
            Some(SysMmioReadU8),
            NONE,
        ),
        prim(
            "Sys::Mmio",
            "write_u8",
            Runtime,
            Some(Op::SysMmioWriteU8),
            Some(SysMmioWriteU8),
            NONE,
        ),
        prim(
            "Sys::Mmio",
            "read_u16",
            Runtime,
            Some(Op::SysMmioReadU16),
            Some(SysMmioReadU16),
            NONE,
        ),
        prim(
            "Sys::Mmio",
            "write_u16",
            Runtime,
            Some(Op::SysMmioWriteU16),
            Some(SysMmioWriteU16),
            NONE,
        ),
        prim(
            "Sys::Mmio",
            "read_u32",
            Runtime,
            Some(Op::SysMmioReadU32),
            Some(SysMmioReadU32),
            NONE,
        ),
        prim(
            "Sys::Mmio",
            "write_u32",
            Runtime,
            Some(Op::SysMmioWriteU32),
            Some(SysMmioWriteU32),
            NONE,
        ),
        // Sys::Static (controlled `.bss` static slots & IRQ-safe rings)
        prim(
            "Sys::Static",
            "atomic",
            Runtime,
            None,
            Some(StaticAtomic),
            NONE,
        ),
        prim(
            "Sys::Static",
            "critical_cell",
            Runtime,
            None,
            Some(StaticCriticalCell),
            NONE,
        ),
        prim(
            "Sys::Static",
            "ring_u8",
            Runtime,
            None,
            Some(StaticRingU8),
            NONE,
        ),
        prim(
            "Sys::Static",
            "with_critical",
            Runtime,
            None,
            Some(StaticWithCritical),
            NONE,
        ),
        prim(
            "Sys::Static",
            "get_critical",
            Runtime,
            None,
            Some(StaticGetCritical),
            NONE,
        ),
        prim(
            "Sys::Static",
            "set_critical",
            Runtime,
            None,
            Some(StaticSetCritical),
            NONE,
        ),
        prim(
            "Sys::Static",
            "ring_push",
            Runtime,
            Some(Op::StaticRingPush),
            Some(StaticRingPush),
            NONE,
        ),
        prim(
            "Sys::Static",
            "ring_pop_raw",
            Runtime,
            Some(Op::StaticRingPop),
            Some(StaticRingPop),
            NONE,
        ),
        prim(
            "Sys::Static",
            "ring_len",
            Runtime,
            Some(Op::StaticRingLen),
            Some(StaticRingLen),
            NONE,
        ),
        // Par
        prim("Par", "join", Runtime, None, Some(ParJoin), NONE),
        prim(
            "Par",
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
            Some(MutexWith),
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
            "bounded",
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
            "recv",
            Runtime,
            None,
            Some(ChanRecv),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "recv_new",
            Runtime,
            None,
            Some(ChanRecvNew),
            BLOCK,
        ),
        prim(
            "Sync::Channel",
            "try_recv",
            Runtime,
            None,
            Some(ChanTryRecv),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "close_tx",
            Runtime,
            None,
            Some(ChanCloseTx),
            NONE,
        ),
        prim(
            "Sync::Channel",
            "close_rx",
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
        // Conc
        prim(
            "Conc",
            "scope_enter_raw",
            Runtime,
            Some(Op::ConcScopeEnter),
            Some(ConcScopeEnter),
            GC,
        ),
        prim(
            "Conc",
            "scope_exit_raw",
            Runtime,
            Some(Op::ConcScopeExit),
            Some(ConcScopeExit),
            GC,
        ),
        prim("Conc", "spawn", Runtime, None, Some(ConcSpawn), GC),
        prim("Conc", "join", Runtime, None, Some(ConcJoin), GC),
        prim("Conc", "race", Runtime, None, Some(ConcRace), GC),
        prim("Conc", "race_any", Runtime, None, Some(ConcRaceAny), GC),
        prim(
            "Conc",
            "wait_fd_raw",
            Runtime,
            Some(Op::ConcWaitFd),
            Some(ConcWaitFd),
            GC,
        ),
        prim("Conc", "blocking", Runtime, None, Some(ConcBlocking), GC),
        prim(
            "Conc::Channel",
            "bounded",
            Runtime,
            None,
            Some(ConcChanBounded),
            GC,
        ),
        prim(
            "Conc::Channel",
            "send",
            Runtime,
            None,
            Some(ConcChanSend),
            GC,
        ),
        prim(
            "Conc::Channel",
            "send_new",
            Runtime,
            None,
            Some(ConcChanSendNew),
            GC,
        ),
        prim(
            "Conc::Channel",
            "try_send",
            Runtime,
            None,
            Some(ConcChanTrySend),
            GC,
        ),
        prim(
            "Conc::Channel",
            "try_send_new",
            Runtime,
            None,
            Some(ConcChanTrySendNew),
            GC,
        ),
        prim(
            "Conc::Channel",
            "recv",
            Runtime,
            None,
            Some(ConcChanRecv),
            GC,
        ),
        prim(
            "Conc::Channel",
            "recv_new",
            Runtime,
            None,
            Some(ConcChanRecvNew),
            GC,
        ),
        prim(
            "Conc::Channel",
            "try_recv",
            Runtime,
            None,
            Some(ConcChanTryRecv),
            GC,
        ),
        prim(
            "Conc::Channel",
            "close_tx",
            Runtime,
            None,
            Some(ConcChanCloseTx),
            NONE,
        ),
        prim(
            "Conc::Channel",
            "close_rx",
            Runtime,
            None,
            Some(ConcChanCloseRx),
            NONE,
        ),
        prim(
            "Conc::Watch",
            "create",
            Runtime,
            None,
            Some(ConcWatchCreate),
            GC,
        ),
        prim(
            "Conc::Watch",
            "send",
            Runtime,
            None,
            Some(ConcWatchSend),
            GC,
        ),
        prim(
            "Conc::Watch",
            "latest",
            Runtime,
            None,
            Some(ConcWatchLatest),
            GC,
        ),
        prim(
            "Conc::Watch",
            "changed_since",
            Runtime,
            None,
            Some(ConcWatchChanged),
            GC,
        ),
        prim(
            "Conc::Watch",
            "close",
            Runtime,
            None,
            Some(ConcWatchClose),
            NONE,
        ),
        prim(
            "Conc",
            "sim_enter_raw",
            Runtime,
            Some(Op::ConcSimEnter),
            Some(ConcSimEnter),
            GC,
        ),
        prim(
            "Conc",
            "sim_exit_raw",
            Runtime,
            Some(Op::ConcSimExit),
            Some(ConcSimExit),
            GC,
        ),
        prim(
            "Conc",
            "host_enter_raw",
            Runtime,
            Some(Op::ConcHostEnter),
            Some(ConcHostEnter),
            GC,
        ),
        prim(
            "Conc",
            "host_exit_raw",
            Runtime,
            Some(Op::ConcHostExit),
            Some(ConcHostExit),
            GC,
        ),
        prim(
            "Conc",
            "clock_ms_raw",
            Runtime,
            Some(Op::ConcClockMs),
            Some(ConcClockMs),
            GC,
        ),
        prim(
            "Conc",
            "clock_ns_raw",
            Runtime,
            Some(Op::ConcClockNs),
            Some(ConcClockNs),
            GC,
        ),
        prim(
            "Conc",
            "sleep_ms_raw",
            Runtime,
            Some(Op::ConcSleepMs),
            Some(ConcSleepMs),
            GC,
        ),
        prim(
            "Conc",
            "yield_raw",
            Runtime,
            Some(Op::ConcYield),
            Some(ConcYieldRaw),
            GC,
        ),
        // Ring
        prim(
            "Aio",
            "submit_read_raw",
            Runtime,
            None,
            Some(AioSubmitRead),
            NONE,
        ),
        prim(
            "Aio",
            "submit_write_raw",
            Runtime,
            None,
            Some(AioSubmitWrite),
            NONE,
        ),
        prim(
            "Aio",
            "wait_raw",
            Runtime,
            Some(Op::AioWait),
            Some(AioWait),
            BLOCK,
        ),
        prim("Aio", "finish_raw", Runtime, None, Some(AioFinish), NONE),
        prim(
            "Aio",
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

/// Returns the target host capability required by a public standard library item
/// (e.g. `Fs::with_host` requires `OsHost`, `Io::with_host` requires `Stdin`,
/// `Time::with_host` requires `SyncSleep`).
pub fn public_std_target_capability(module_name: &str, name: &str) -> TargetCapability {
    match (module_name, name) {
        (
            "Fs",
            "with_host" | "with_read_host" | "temp_dir" | "remove_temp_dir" | "cleanup_temp_dir",
        )
        | ("Env", "with_host")
        | (
            "Process",
            "with_host" | "with_signal_host" | "exit" | "spawn" | "wait" | "try_wait" | "kill"
            | "cleanup" | "exec",
        )
        | ("Os", "with_host")
        | (
            "Net",
            "with_host" | "with_tcp_host" | "with_udp_host" | "with_dns_host" | "with_unix_host",
        ) => TargetCapability::OsHost,
        ("Io", "with_host") => TargetCapability::Stdin,
        ("Time", "with_host" | "with_sleep_host") => TargetCapability::SyncSleep,
        ("Sys::Buf", _)
        | ("Sys::Io", _)
        | ("Sys::Mmio", _)
        | ("Sys::Static", _)
        | ("Sys", "exit")
        | ("Conc", "wait_fd")
        | ("Process", "spawn_piped")
        | ("Net", "tcp_into_fd" | "unix_into_fd") => TargetCapability::NativeSys,
        _ => TargetCapability::All,
    }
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

fn parse_embedded(path_str: &str, text: &str) -> File {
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

/// Returns the compile-time embedded source text of built-in standard library module `stem`.
pub fn stdlib_source(stem: &str) -> Option<&'static str> {
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(_, _, _, text)| text)
}

pub(super) fn module(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw.strip_prefix("std/")?.strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(module_name, _, _, _)| module_name)
}

pub(super) fn std_import_key(path: &Path) -> Option<&'static str> {
    let raw = path.to_str()?;
    let stem = raw.strip_prefix("std/")?.strip_suffix(".ril")?;
    STD_SOURCES
        .iter()
        .find(|&&(_, import_key, _, _)| import_key.strip_prefix("std/") == Some(stem))
        .map(|&(_, import_key, _, _)| import_key)
}

pub(super) fn std_type_for(module_name: &str, name: &str) -> Option<StdType> {
    PRIMITIVE_TYPES
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
        .map(|spec| spec.std_type)
}

fn registered_module_file(module_name: &str) -> Option<&'static File> {
    stdlib_modules()
        .iter()
        .find(|m| m.module_name == module_name)
        .map(|m| &m.file)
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
    let (root_module, sub_name) = match module_name.split_once("::") {
        Some((root, sub)) => (root, Some(sub)),
        None => (module_name, None),
    };
    let registered = registered_module_file(root_module)?;
    let items: &[StmtId] = if let Some(sub) = sub_name {
        registered.ast.items.iter().find_map(|&item| {
            match &registered.ast.stmt(item).value.kind {
                StmtKind::Sub {
                    name: sname, items, ..
                } if sname.value == sub => Some(items.as_slice()),
                _ => None,
            }
        })?
    } else {
        registered.ast.items.as_slice()
    };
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

pub(super) fn sub_module(parent: &'static str, sub: &str) -> Option<&'static str> {
    match (parent, sub) {
        ("Sys", "Buf") => Some("Sys::Buf"),
        ("Sys", "Arena") => Some("Sys::Arena"),
        ("Sys", "Atomic") => Some("Sys::Atomic"),
        ("Sys", "Bits") => Some("Sys::Bits"),
        ("Sys", "Endian") => Some("Sys::Endian"),
        ("Sys", "Fmt") => Some("Sys::Fmt"),
        ("Sys", "Io") => Some("Sys::Io"),
        ("Sys", "Layout") => Some("Sys::Layout"),
        ("Sys", "Mmio") => Some("Sys::Mmio"),
        ("Sys", "Random") => Some("Sys::Random"),
        ("Sys", "Static") => Some("Sys::Static"),
        ("Sync", "Mutex") => Some("Sync::Mutex"),
        ("Sync", "Channel") => Some("Sync::Channel"),
        ("Sync", "SharedCell") => Some("Sync::SharedCell"),
        ("Conc", "Channel") => Some("Conc::Channel"),
        ("Conc", "Watch") => Some("Conc::Watch"),
        _ => None,
    }
}

pub(super) fn bodyless(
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
    let (root_module, sub_name) = match module_name.split_once("::") {
        Some((root, sub)) => (root, Some(sub)),
        None => (module_name, None),
    };
    let Some(registered) = registered_module_file(root_module) else {
        return Err(missing_body(function.name.span));
    };
    let items: &[StmtId] = if let Some(sub) = sub_name {
        let Some(sub_items) = registered.ast.items.iter().find_map(|&item| {
            match &registered.ast.stmt(item).value.kind {
                StmtKind::Sub {
                    name: sname, items, ..
                } if sname.value == sub => Some(items.as_slice()),
                _ => None,
            }
        }) else {
            return Err(missing_body(function.name.span));
        };
        sub_items
    } else {
        registered.ast.items.as_slice()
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
        "declaration differs from the registered primitive signature",
    )
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::*;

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
            Intrinsic::KeyIn
            | Intrinsic::IsTag
            | Intrinsic::All
            | Intrinsic::Pre
            | Intrinsic::ProofLen => {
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
            | Intrinsic::MetaDispatch
            | Intrinsic::CompileErrorCode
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
            | Intrinsic::NumericParseFloat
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
            | Intrinsic::ArrayWithCapacity
            | Intrinsic::ArrayWithSplitMut
            | Intrinsic::ArrayPush
            | Intrinsic::ArrayPop
            | Intrinsic::ArraySwap
            | Intrinsic::ArrayReverse
            | Intrinsic::ArraySort
            | Intrinsic::MapReplace
            | Intrinsic::MapRemove
            | Intrinsic::MapPopEntry
            | Intrinsic::MapKeys
            | Intrinsic::MapEntries
            | Intrinsic::StringRepr
            | Intrinsic::StringConcatMany
            | Intrinsic::StringAt
            | Intrinsic::StringEncodeUtf8
            | Intrinsic::StringDecodeUtf8
            | Intrinsic::StringStartsWith
            | Intrinsic::StringEndsWith
            | Intrinsic::StringContains
            | Intrinsic::StringIndexOf
            | Intrinsic::StringLastIndexOf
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
            | Intrinsic::BytesConcatAll
            | Intrinsic::BytesSliceUtf8
            | Intrinsic::BytesToHex
            | Intrinsic::BytesFromHex
            | Intrinsic::ReflectTupleLen
            | Intrinsic::ReflectTypeAttrs
            | Intrinsic::ReflectFieldAttrs
            | Intrinsic::ReflectSumAttrs
            | Intrinsic::ReflectFnAttrs
            | Intrinsic::ReflectEffOps
            | Intrinsic::ReflectEffOpAttrs
            | Intrinsic::ReflectSubFnNames
            | Intrinsic::ReflectSubFnAttrs
            | Intrinsic::ReflectDefaultValue
            | Intrinsic::ReflectTypeKind
            | Intrinsic::ReflectIsSharedObject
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
            | Intrinsic::TimeSleepMs
            | Intrinsic::SysBufAlloc
            | Intrinsic::SysBufWrap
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
            | Intrinsic::SysArenaCurrent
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
            | Intrinsic::NetTcpListen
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
            | Intrinsic::MetaIsThreadLocal
            | Intrinsic::SyncFenceRaw
            | Intrinsic::AtomicWithCell
            | Intrinsic::AtomicAlloc
            | Intrinsic::AtomicFree
            | Intrinsic::AtomicLoad
            | Intrinsic::AtomicStore
            | Intrinsic::AtomicSwap
            | Intrinsic::AtomicFetchAdd
            | Intrinsic::AtomicFetchSub
            | Intrinsic::AtomicCas
            | Intrinsic::AtomicFence
            | Intrinsic::SysMmioReadU8
            | Intrinsic::SysMmioWriteU8
            | Intrinsic::SysMmioReadU16
            | Intrinsic::SysMmioWriteU16
            | Intrinsic::SysMmioReadU32
            | Intrinsic::SysMmioWriteU32
            | Intrinsic::StaticAtomic
            | Intrinsic::StaticCriticalCell
            | Intrinsic::StaticRingU8
            | Intrinsic::StaticWithCritical
            | Intrinsic::StaticGetCritical
            | Intrinsic::StaticSetCritical
            | Intrinsic::StaticRingPush
            | Intrinsic::StaticRingPop
            | Intrinsic::StaticRingLen
            | Intrinsic::ParJoin
            | Intrinsic::ParAvailable
            | Intrinsic::MutexCreate
            | Intrinsic::MutexWith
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
            | Intrinsic::ConcRace
            | Intrinsic::ConcRaceAny
            | Intrinsic::ConcWaitFd
            | Intrinsic::ConcBlocking
            | Intrinsic::ConcChanBounded
            | Intrinsic::ConcChanSend
            | Intrinsic::ConcChanSendNew
            | Intrinsic::ConcChanTrySend
            | Intrinsic::ConcChanTrySendNew
            | Intrinsic::ConcChanRecv
            | Intrinsic::ConcChanRecvNew
            | Intrinsic::ConcChanTryRecv
            | Intrinsic::ConcChanCloseTx
            | Intrinsic::ConcChanCloseRx
            | Intrinsic::ConcWatchCreate
            | Intrinsic::ConcWatchSend
            | Intrinsic::ConcWatchLatest
            | Intrinsic::ConcWatchChanged
            | Intrinsic::ConcWatchClose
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
            | Intrinsic::SysMmapFd
            | Intrinsic::SysMunmap
            | Intrinsic::SysMmapLen
            | Intrinsic::SysMmapReadInto
            | Intrinsic::SysMmapWriteFrom
            | Intrinsic::SysRandomFill
            | Intrinsic::FsReadLink
            | Intrinsic::FsSymlink
            | Intrinsic::FsSync
            | Intrinsic::FsSetMode
            | Intrinsic::NetTcpListenOpts
            | Intrinsic::NetTcpSetOptions
            | Intrinsic::NetTcpIntoFd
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
            | Intrinsic::AioCancel => {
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
            Intrinsic::KeyIn,
            Intrinsic::IsTag,
            Intrinsic::All,
            Intrinsic::Pre,
            Intrinsic::ProofLen,
        ] {
            check_all(proof);
        }
    }
}
