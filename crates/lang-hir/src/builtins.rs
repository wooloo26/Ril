use std::{path::Path, sync::OnceLock};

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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PrimitiveSpec {
    pub module: &'static str,
    pub name: &'static str,
    pub phase: PrimitivePhase,
    pub runtime_symbol: Option<&'static str>,
    pub intrinsic: Option<Intrinsic>,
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
    runtime_symbol: Option<&'static str>,
    intrinsic: Option<Intrinsic>,
) -> PrimitiveSpec {
    PrimitiveSpec {
        module,
        name,
        phase,
        runtime_symbol,
        intrinsic,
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
        ptype("Panic", "Report", PanicReport, None),
        ptype("Panic", "Error", PanicError, None),
        ptype("Meta", "KeyOf", KeyOf, None),
        ptype("Meta", "SumTagOf", SumTagOf, None),
        ptype("Meta", "Access", Access, None),
        ptype("Meta", "Slot", Slot, None),
        ptype("Meta", "Field", Field, None),
        ptype("Meta", "AttrSpec", AttrSpec, None),
        ptype("Core", "Set", Set, None),
        ptype("Core", "Buffer", SysBuffer, None),
        ptype("Core", "Len", Len, None),
        ptype("Core", "Pre", Pre, None),
        ptype("Core", "KeyIn", KeyIn, None),
        ptype("Core", "IsTag", IsTag, None),
        ptype("Core", "All", All, None),
        ptype("Ffi", "Handle", FfiHandle, None),
        ptype("Ffi", "OwnedHandle", FfiOwnedHandle, None),
        ptype("Ffi", "Cfn", FfiCFn, None),
        ptype("Ffi", "Error", FfiError, None),
        ptype("Ffi", "Fault", FfiFault, None),
        ptype("Ffi", "Async", FfiAsync, None),
        ptype("Sys::Layout", "C", SysLayoutC, None),
        ptype("Sys::Layout", "Align", SysLayoutAlign, None),
        ptype("Sys::Layout", "Packed", SysLayoutPacked, None),
        ptype("Sys", "RegionToken", SysRegionToken, None),
        ptype("Sys::Atomic", "AtomicU64", SysAtomicU64, None),
        ptype("Sys::Atomic", "AtomicI64", SysAtomicI64, None),
        ptype("Sys::Atomic", "AtomicBool", SysAtomicBool, None),
        ptype("Sync::Mutex", "Lock", SyncMutexLock, None),
        ptype("Sync::Channel", "Tx", SyncChanTx, None),
        ptype("Sync::Channel", "Rx", SyncChanRx, None),
        ptype("Sync::SharedCell", "Cell", SyncSharedCell, None),
        ptype("Conc", "Scope", ConcScope, None),
        ptype("Conc", "Task", ConcTask, None),
        ptype("Ring", "IoOp", RingIoOp, None),
    ]
};

/// Single central manifest of all bodyless standard library primitives.
///
/// Ordinary bodied `.ril` functions in `std/*.ril` are NOT listed here and can
/// be added, edited, or moved without touching compiler code.
pub const PRIMITIVE_FNS: &[PrimitiveSpec] = {
    use Intrinsic::*;
    use PrimitivePhase::{Both, Runtime, Static};
    &[
        // Core & Prelude
        prim("Core::NoGc", "len", Both, Some("lrt_len"), Some(Len)),
        prim("Prelude", "clone", Both, Some("lrt_clone"), Some(Clone)),
        prim(
            "Core::Ctl",
            "unwind",
            Runtime,
            Some("lrt_abort_ctl"),
            Some(UnwindCtl),
        ),
        prim("Panic", "recover", Runtime, None, Some(RecoverPanic)),
        prim(
            "Core",
            "compile_error_code",
            Static,
            None,
            Some(CompileErrorCode),
        ),
        prim(
            "Platform",
            "target_os",
            Static,
            None,
            Some(PlatformTargetOs),
        ),
        prim(
            "Platform",
            "target_arch",
            Static,
            None,
            Some(PlatformTargetArch),
        ),
        prim(
            "Platform",
            "target_name",
            Static,
            None,
            Some(PlatformTargetName),
        ),
        prim(
            "Ffi",
            "same_handle",
            Runtime,
            Some("lrt_ffi_same_handle"),
            Some(FfiSameHandle),
        ),
        prim("Core::NoGc", "panic", Both, Some("lrt_panic"), Some(Panic)),
        // Io / Env / Fs / Process
        prim("Io", "print_raw", Runtime, Some("lrt_print"), Some(Print)),
        prim(
            "Io",
            "eprint_raw",
            Runtime,
            Some("lrt_eprint"),
            Some(Eprint),
        ),
        prim(
            "Io",
            "read_stdin_bytes_raw",
            Runtime,
            Some("lrt_read_stdin_bytes"),
            Some(ReadStdinBytes),
        ),
        prim(
            "Io",
            "read_stdin_line_raw",
            Runtime,
            Some("lrt_read_stdin_line"),
            Some(ReadStdinLine),
        ),
        prim(
            "Io",
            "read_stdin_exact_raw",
            Runtime,
            Some("lrt_read_stdin_exact"),
            Some(ReadStdinExact),
        ),
        prim(
            "Env",
            "args_raw",
            Runtime,
            Some("lrt_env_args"),
            Some(EnvArgs),
        ),
        prim("Env", "get_raw", Runtime, Some("lrt_env_var"), Some(EnvVar)),
        prim(
            "Env",
            "vars_raw",
            Runtime,
            Some("lrt_env_vars"),
            Some(EnvVars),
        ),
        prim(
            "Env",
            "current_dir_raw",
            Runtime,
            Some("lrt_env_current_dir"),
            Some(EnvCurrentDir),
        ),
        prim(
            "Fs",
            "read_bytes_raw",
            Runtime,
            Some("lrt_fs_read_bytes"),
            Some(FsReadBytes),
        ),
        prim(
            "Fs",
            "write_bytes_raw",
            Runtime,
            Some("lrt_fs_write_bytes"),
            Some(FsWriteBytes),
        ),
        prim(
            "Fs",
            "read_dir_raw",
            Runtime,
            Some("lrt_fs_read_dir"),
            Some(FsReadDir),
        ),
        prim(
            "Fs",
            "metadata_raw",
            Runtime,
            Some("lrt_fs_metadata"),
            Some(FsMetadata),
        ),
        prim(
            "Fs",
            "canonicalize_raw",
            Runtime,
            Some("lrt_fs_canonicalize"),
            Some(FsCanonicalize),
        ),
        prim(
            "Fs",
            "create_dir_all_raw",
            Runtime,
            Some("lrt_fs_create_dir_all"),
            Some(FsCreateDirAll),
        ),
        prim(
            "Fs",
            "remove_file_raw",
            Runtime,
            Some("lrt_fs_remove_file"),
            Some(FsRemoveFile),
        ),
        prim(
            "Fs",
            "remove_dir_all_raw",
            Runtime,
            Some("lrt_fs_remove_dir_all"),
            Some(FsRemoveDirAll),
        ),
        prim(
            "Fs",
            "rename_raw",
            Runtime,
            Some("lrt_fs_rename"),
            Some(FsRename),
        ),
        prim(
            "Fs",
            "make_temp_dir",
            Runtime,
            Some("lrt_fs_make_temp_dir"),
            Some(FsMakeTempDir),
        ),
        prim(
            "Process",
            "run_raw",
            Runtime,
            Some("lrt_proc_run"),
            Some(ProcRun),
        ),
        prim(
            "Process",
            "exit",
            Runtime,
            Some("lrt_proc_exit"),
            Some(ProcExit),
        ),
        prim(
            "Process",
            "spawn_raw",
            Runtime,
            Some("lrt_proc_spawn"),
            Some(ProcSpawn),
        ),
        prim(
            "Process",
            "wait_raw",
            Runtime,
            Some("lrt_proc_wait"),
            Some(ProcWait),
        ),
        prim(
            "Process",
            "try_wait_raw",
            Runtime,
            Some("lrt_proc_try_wait"),
            Some(ProcTryWait),
        ),
        prim(
            "Process",
            "kill_raw",
            Runtime,
            Some("lrt_proc_kill"),
            Some(ProcKill),
        ),
        // Time
        prim(
            "Time",
            "now_ms_raw",
            Runtime,
            Some("lrt_time_now_ms"),
            Some(TimeNowMs),
        ),
        prim(
            "Time",
            "now_ns_raw",
            Runtime,
            Some("lrt_time_now_ns"),
            Some(TimeNowNs),
        ),
        prim(
            "Time",
            "sleep_ms_raw",
            Runtime,
            Some("lrt_time_sleep_ms"),
            Some(TimeSleepMs),
        ),
        // Numeric
        prim(
            "Numeric::NoGc",
            "to_f64",
            Both,
            Some("lrt_to_f64"),
            Some(NumericToF64),
        ),
        prim(
            "Numeric::NoGc",
            "to_f32",
            Both,
            Some("lrt_to_f32"),
            Some(NumericToF32),
        ),
        prim(
            "Numeric::NoGc",
            "f32_to_f64",
            Both,
            None,
            Some(NumericF32ToF64),
        ),
        prim(
            "Numeric::NoGc",
            "f64_to_f32",
            Both,
            None,
            Some(NumericF64ToF32),
        ),
        prim(
            "Numeric::NoGc",
            "f32_to_bits",
            Both,
            None,
            Some(NumericF32ToBits),
        ),
        prim(
            "Numeric::NoGc",
            "f32_from_bits",
            Both,
            None,
            Some(NumericF32FromBits),
        ),
        prim(
            "Numeric::NoGc",
            "f64_to_bits",
            Both,
            None,
            Some(NumericF64ToBits),
        ),
        prim(
            "Numeric::NoGc",
            "f64_from_bits",
            Both,
            None,
            Some(NumericF64FromBits),
        ),
        prim(
            "Numeric",
            "to_int_trunc",
            Both,
            Some("lrt_trunc"),
            Some(NumericTrunc),
        ),
        prim(
            "Numeric",
            "parse_f64",
            Both,
            Some("lrt_parse_f64"),
            Some(NumericParseF64),
        ),
        prim(
            "Numeric",
            "parse_f32",
            Both,
            Some("lrt_parse_f32"),
            Some(NumericParseF32),
        ),
        prim(
            "Numeric",
            "parse_int_radix",
            Both,
            Some("lrt_parse_int_radix"),
            Some(NumericParseIntRadix),
        ),
        prim(
            "Numeric",
            "format_int_radix",
            Both,
            Some("lrt_format_int_radix"),
            Some(NumericFormatIntRadix),
        ),
        // Math
        prim(
            "Math",
            "floor",
            Both,
            Some("lrt_math_floor"),
            Some(MathFloor),
        ),
        prim("Math", "ceil", Both, Some("lrt_math_ceil"), Some(MathCeil)),
        prim(
            "Math",
            "round",
            Both,
            Some("lrt_math_round"),
            Some(MathRound),
        ),
        prim(
            "Math",
            "trunc",
            Both,
            Some("lrt_math_trunc"),
            Some(MathTrunc),
        ),
        prim("Math", "sqrt", Both, Some("lrt_math_sqrt"), Some(MathSqrt)),
        prim("Math", "pow", Both, Some("lrt_math_pow"), Some(MathPow)),
        prim("Math", "exp", Both, Some("lrt_math_exp"), Some(MathExp)),
        prim("Math", "ln", Both, Some("lrt_math_ln"), Some(MathLn)),
        prim("Math", "sin", Both, Some("lrt_math_sin"), Some(MathSin)),
        prim("Math", "cos", Both, Some("lrt_math_cos"), Some(MathCos)),
        prim("Math", "tan", Both, Some("lrt_math_tan"), Some(MathTan)),
        prim(
            "Math",
            "atan2",
            Both,
            Some("lrt_math_atan2"),
            Some(MathAtan2),
        ),
        // Math::F32
        prim("Math::F32", "floor", Both, None, Some(MathFloorF32)),
        prim("Math::F32", "ceil", Both, None, Some(MathCeilF32)),
        prim("Math::F32", "round", Both, None, Some(MathRoundF32)),
        prim("Math::F32", "trunc", Both, None, Some(MathTruncF32)),
        prim("Math::F32", "sqrt", Both, None, Some(MathSqrtF32)),
        prim("Math::F32", "pow", Both, None, Some(MathPowF32)),
        prim("Math::F32", "exp", Both, None, Some(MathExpF32)),
        prim("Math::F32", "ln", Both, None, Some(MathLnF32)),
        prim("Math::F32", "sin", Both, None, Some(MathSinF32)),
        prim("Math::F32", "cos", Both, None, Some(MathCosF32)),
        prim("Math::F32", "tan", Both, None, Some(MathTanF32)),
        prim("Math::F32", "atan2", Both, None, Some(MathAtan2F32)),
        // Array
        prim(
            "Array",
            "with_capacity",
            Runtime,
            Some("lrt_array_with_capacity"),
            Some(ArrayWithCapacity),
        ),
        prim("Array", "push", Both, Some("lrt_append"), Some(ArrayPush)),
        prim("Array", "pop", Both, Some("lrt_array_pop"), Some(ArrayPop)),
        prim(
            "Array::NoGc",
            "swap",
            Both,
            Some("lrt_array_swap"),
            Some(ArraySwap),
        ),
        prim(
            "Array::NoGc",
            "reverse",
            Both,
            Some("lrt_array_reverse"),
            Some(ArrayReverse),
        ),
        prim(
            "Array::NoGc",
            "sort",
            Both,
            Some("lrt_array_sort"),
            Some(ArraySort),
        ),
        prim(
            "Array::NoGc",
            "with_split_mut",
            Runtime,
            None,
            Some(ArrayWithSplitMut),
        ),
        // Map
        prim(
            "Map",
            "replace",
            Both,
            Some("lrt_map_replace"),
            Some(MapReplace),
        ),
        prim(
            "Map",
            "remove",
            Both,
            Some("lrt_map_remove"),
            Some(MapRemove),
        ),
        prim(
            "Map",
            "pop_entry",
            Both,
            Some("lrt_map_pop_entry"),
            Some(MapPopEntry),
        ),
        prim("Map", "keys", Both, Some("lrt_map_keys"), Some(MapKeys)),
        prim(
            "Map",
            "entries",
            Both,
            Some("lrt_map_entries"),
            Some(MapEntries),
        ),
        // String
        prim("String", "repr", Both, None, Some(StringRepr)),
        prim(
            "String",
            "concat_all",
            Both,
            Some("lrt_concat_many"),
            Some(StringConcatMany),
        ),
        prim(
            "String",
            "scalar_at",
            Both,
            Some("lrt_str_at"),
            Some(StringAt),
        ),
        prim(
            "String",
            "encode_utf8",
            Both,
            Some("lrt_encode_utf8"),
            Some(StringEncodeUtf8),
        ),
        prim(
            "String",
            "decode_utf8",
            Both,
            Some("lrt_decode_utf8"),
            Some(StringDecodeUtf8),
        ),
        prim(
            "String",
            "starts_with",
            Both,
            Some("lrt_str_starts_with"),
            Some(StringStartsWith),
        ),
        prim(
            "String",
            "ends_with",
            Both,
            Some("lrt_str_ends_with"),
            Some(StringEndsWith),
        ),
        prim(
            "String",
            "contains",
            Both,
            Some("lrt_str_contains"),
            Some(StringContains),
        ),
        prim(
            "String",
            "index_of",
            Both,
            Some("lrt_str_index_of"),
            Some(StringIndexOf),
        ),
        prim(
            "String",
            "last_index_of",
            Both,
            Some("lrt_str_last_index_of"),
            Some(StringLastIndexOf),
        ),
        prim(
            "String",
            "trim",
            Both,
            Some("lrt_str_trim"),
            Some(StringTrim),
        ),
        prim(
            "String",
            "trim_start",
            Both,
            Some("lrt_str_trim_start"),
            Some(StringTrimStart),
        ),
        prim(
            "String",
            "trim_end",
            Both,
            Some("lrt_str_trim_end"),
            Some(StringTrimEnd),
        ),
        prim(
            "String",
            "split",
            Both,
            Some("lrt_str_split"),
            Some(StringSplit),
        ),
        prim(
            "String",
            "replace",
            Both,
            Some("lrt_str_replace"),
            Some(StringReplace),
        ),
        prim(
            "String",
            "join",
            Both,
            Some("lrt_str_join"),
            Some(StringJoin),
        ),
        prim(
            "String",
            "repeat",
            Both,
            Some("lrt_str_repeat"),
            Some(StringRepeat),
        ),
        prim(
            "String",
            "to_ascii_lower",
            Both,
            Some("lrt_str_to_ascii_lower"),
            Some(StringToAsciiLower),
        ),
        prim(
            "String",
            "to_ascii_upper",
            Both,
            Some("lrt_str_to_ascii_upper"),
            Some(StringToAsciiUpper),
        ),
        prim(
            "String",
            "scalars",
            Both,
            Some("lrt_str_scalars"),
            Some(StringScalars),
        ),
        prim(
            "String",
            "from_scalars",
            Both,
            Some("lrt_str_from_scalars"),
            Some(StringFromScalars),
        ),
        // Bytes
        prim(
            "Bytes",
            "from_array",
            Both,
            Some("lrt_bytes_from_array"),
            Some(BytesFromArray),
        ),
        prim(
            "Bytes",
            "concat_all",
            Both,
            Some("lrt_bytes_concat_all"),
            Some(BytesConcatAll),
        ),
        prim(
            "Bytes",
            "slice_utf8",
            Both,
            Some("lrt_bytes_slice_utf8"),
            Some(BytesSliceUtf8),
        ),
        prim(
            "Bytes",
            "to_hex",
            Both,
            Some("lrt_bytes_to_hex"),
            Some(BytesToHex),
        ),
        prim(
            "Bytes",
            "from_hex",
            Both,
            Some("lrt_bytes_from_hex"),
            Some(BytesFromHex),
        ),
        // Meta
        prim("Meta", "type_name", Static, None, Some(TypeName)),
        prim("Meta", "fields", Static, None, Some(Fields)),
        prim("Meta", "tuple_len", Static, None, Some(ReflectTupleLen)),
        prim("Meta", "sum_cases", Static, None, Some(SumCases)),
        prim("Meta", "dispatch", Both, None, Some(MetaDispatch)),
        prim("Meta", "type_kind", Static, None, Some(ReflectTypeKind)),
        prim(
            "Meta",
            "is_shared_object",
            Static,
            None,
            Some(ReflectIsSharedObject),
        ),
        prim("Meta", "is_linear", Static, None, Some(ReflectIsLinear)),
        prim("Meta", "is_flat", Static, None, Some(ReflectIsFlat)),
        prim("Meta", "size_of", Static, None, Some(ReflectSizeOf)),
        prim("Meta", "align_of", Static, None, Some(ReflectAlignOf)),
        prim("Meta", "offset_of", Static, None, Some(ReflectOffsetOf)),
        prim("Meta", "type_attrs", Static, None, Some(ReflectTypeAttrs)),
        prim("Meta", "field_attrs", Static, None, Some(ReflectFieldAttrs)),
        prim("Meta", "sum_attrs", Static, None, Some(ReflectSumAttrs)),
        prim("Meta", "fn_attrs", Static, None, Some(ReflectFnAttrs)),
        prim("Meta", "eff_ops", Static, None, Some(ReflectEffOps)),
        prim(
            "Meta",
            "eff_op_attrs",
            Static,
            None,
            Some(ReflectEffOpAttrs),
        ),
        prim(
            "Meta",
            "sub_fn_names",
            Static,
            None,
            Some(ReflectSubFnNames),
        ),
        prim(
            "Meta",
            "sub_fn_attrs",
            Static,
            None,
            Some(ReflectSubFnAttrs),
        ),
        prim(
            "Meta",
            "default_value",
            Static,
            None,
            Some(ReflectDefaultValue),
        ),
        // Sys (zero-GC system primitives)
        prim(
            "Sys::Buf",
            "raw_alloc",
            Runtime,
            Some("lrt_sys_buf_alloc"),
            Some(SysBufAlloc),
        ),
        prim(
            "Sys::Buf",
            "raw_from_handle",
            Runtime,
            None,
            Some(SysBufWrap),
        ),
        prim(
            "Sys::Buf",
            "raw_free",
            Runtime,
            Some("lrt_sys_buf_free"),
            Some(SysBufFree),
        ),
        prim(
            "Sys::Buf",
            "raw_get",
            Runtime,
            Some("lrt_sys_buf_get"),
            Some(SysBufGet),
        ),
        prim(
            "Sys::Buf",
            "raw_set",
            Runtime,
            Some("lrt_sys_buf_set"),
            Some(SysBufSet),
        ),
        prim(
            "Sys::Buf",
            "raw_fill",
            Runtime,
            Some("lrt_sys_buf_fill"),
            Some(SysBufFill),
        ),
        prim(
            "Sys::Buf",
            "raw_copy_from",
            Runtime,
            Some("lrt_sys_buf_copy_from"),
            Some(SysBufCopyFrom),
        ),
        prim(
            "Sys::Buf",
            "raw_copy_within",
            Runtime,
            Some("lrt_sys_buf_copy_within"),
            Some(SysBufCopyWithin),
        ),
        prim(
            "Sys::Buf",
            "raw_equal",
            Runtime,
            Some("lrt_sys_buf_equal"),
            Some(SysBufEqual),
        ),
        prim(
            "Sys::Buf",
            "raw_resize",
            Runtime,
            Some("lrt_sys_buf_resize"),
            Some(SysBufResize),
        ),
        prim(
            "Sys::Arena",
            "raw_new",
            Runtime,
            Some("lrt_sys_arena_new"),
            Some(SysArenaNew),
        ),
        prim(
            "Sys::Arena",
            "raw_used",
            Runtime,
            Some("lrt_sys_arena_used"),
            Some(SysArenaUsed),
        ),
        prim(
            "Sys::Arena",
            "raw_cap",
            Runtime,
            Some("lrt_sys_arena_cap"),
            Some(SysArenaCap),
        ),
        prim(
            "Sys::Arena",
            "raw_free",
            Runtime,
            Some("lrt_sys_arena_free"),
            Some(SysArenaFree),
        ),
        prim("Sys::Arena", "fixed", Runtime, None, Some(SysArenaFixed)),
        prim("Sys::Arena", "frame", Runtime, None, Some(SysArenaFrame)),
        prim("Sys::Arena", "scoped", Runtime, None, Some(SysArenaScoped)),
        prim(
            "Sys::Arena",
            "current",
            Runtime,
            Some("lrt_arena_current"),
            Some(SysArenaCurrent),
        ),
        prim(
            "Sys::Arena",
            "in_region",
            Runtime,
            None,
            Some(SysArenaInRegion),
        ),
        prim(
            "Sys::Io",
            "raw_write_bytes",
            Runtime,
            Some("lrt_sys_write_buf"),
            Some(SysWriteBuf),
        ),
        prim(
            "Sys::Io",
            "raw_read_bytes",
            Runtime,
            Some("lrt_sys_read_buf"),
            Some(SysReadBuf),
        ),
        prim(
            "Sys::Io",
            "raw_fd_open",
            Runtime,
            Some("lrt_sys_fd_open"),
            Some(SysFdOpen),
        ),
        prim(
            "Sys::Io",
            "raw_fd_close",
            Runtime,
            Some("lrt_sys_fd_close"),
            Some(SysFdClose),
        ),
        prim(
            "Sys::Io",
            "raw_fd_poll",
            Runtime,
            Some("lrt_sys_fd_poll"),
            Some(SysFdPoll),
        ),
        prim(
            "Sys::Io",
            "raw_fd_ioctl",
            Runtime,
            Some("lrt_sys_fd_ioctl"),
            Some(SysFdIoctl),
        ),
        prim(
            "Net",
            "dns_resolve_raw",
            Runtime,
            Some("lrt_net_dns_resolve"),
            Some(NetDnsResolve),
        ),
        prim(
            "Net",
            "tcp_connect_raw",
            Runtime,
            Some("lrt_net_tcp_connect"),
            Some(NetTcpConnect),
        ),
        prim(
            "Net",
            "tcp_listen_raw",
            Runtime,
            Some("lrt_net_tcp_listen"),
            Some(NetTcpListen),
        ),
        prim(
            "Net",
            "tcp_accept_raw",
            Runtime,
            Some("lrt_net_tcp_accept"),
            Some(NetTcpAccept),
        ),
        prim(
            "Net",
            "tcp_read_raw",
            Runtime,
            Some("lrt_net_tcp_read"),
            Some(NetTcpRead),
        ),
        prim(
            "Net",
            "tcp_write_raw",
            Runtime,
            Some("lrt_net_tcp_write"),
            Some(NetTcpWrite),
        ),
        prim(
            "Net",
            "tcp_close_raw",
            Runtime,
            Some("lrt_net_tcp_close"),
            Some(NetTcpClose),
        ),
        prim(
            "Net",
            "tcp_listener_close_raw",
            Runtime,
            Some("lrt_net_tcp_listener_close"),
            Some(NetTcpListenerClose),
        ),
        prim(
            "Net",
            "tcp_local_addr_raw",
            Runtime,
            Some("lrt_net_tcp_local_addr"),
            Some(NetTcpLocalAddr),
        ),
        prim(
            "Net",
            "udp_bind_raw",
            Runtime,
            Some("lrt_net_udp_bind"),
            Some(NetUdpBind),
        ),
        prim(
            "Net",
            "udp_send_to_raw",
            Runtime,
            Some("lrt_net_udp_send_to"),
            Some(NetUdpSendTo),
        ),
        prim(
            "Net",
            "udp_recv_from_raw",
            Runtime,
            Some("lrt_net_udp_recv_from"),
            Some(NetUdpRecvFrom),
        ),
        prim(
            "Net",
            "udp_close_raw",
            Runtime,
            Some("lrt_net_udp_close"),
            Some(NetUdpClose),
        ),
        prim(
            "Net",
            "udp_local_addr_raw",
            Runtime,
            Some("lrt_net_udp_local_addr"),
            Some(NetUdpLocalAddr),
        ),
        prim(
            "Sys::Bits",
            "clz_u32",
            Runtime,
            Some("lrt_sys_clz_u32"),
            Some(SysClzU32),
        ),
        prim(
            "Sys::Bits",
            "ctz_u32",
            Runtime,
            Some("lrt_sys_ctz_u32"),
            Some(SysCtzU32),
        ),
        prim(
            "Sys::Bits",
            "popcount_u32",
            Runtime,
            Some("lrt_sys_popcount_u32"),
            Some(SysPopcountU32),
        ),
        prim("Sys::Bits", "clz_u64", Both, None, Some(SysClzU64)),
        prim("Sys::Bits", "ctz_u64", Both, None, Some(SysCtzU64)),
        prim(
            "Sys::Bits",
            "popcount_u64",
            Both,
            None,
            Some(SysPopcountU64),
        ),
        prim(
            "Sys::Bits",
            "wrapping_add_u64",
            Both,
            None,
            Some(SysWrappingAddU64),
        ),
        prim(
            "Sys::Bits",
            "wrapping_sub_u64",
            Both,
            None,
            Some(SysWrappingSubU64),
        ),
        prim(
            "Sys::Bits",
            "wrapping_mul_u64",
            Both,
            None,
            Some(SysWrappingMulU64),
        ),
        prim(
            "Sys::Bits",
            "saturating_add_u64",
            Both,
            None,
            Some(SysSaturatingAddU64),
        ),
        prim(
            "Sys::Bits",
            "saturating_sub_u64",
            Both,
            None,
            Some(SysSaturatingSubU64),
        ),
        prim("Sys::Bits", "rotl_u64", Both, None, Some(SysRotlU64)),
        prim("Sys::Bits", "rotr_u64", Both, None, Some(SysRotrU64)),
        prim("Sys::Bits", "bswap_u64", Both, None, Some(SysBswapU64)),
        prim(
            "Sys::Bits",
            "reverse_bits_u64",
            Both,
            None,
            Some(SysReverseBitsU64),
        ),
        prim("Sys", "exit", Runtime, Some("lrt_sys_exit"), Some(SysExit)),
        // Meta thread-locality classification
        prim(
            "Meta",
            "is_thread_local",
            Static,
            None,
            Some(MetaIsThreadLocal),
        ),
        // Sys::Atomic
        prim(
            "Sys::Atomic",
            "with_u64",
            Runtime,
            None,
            Some(AtomicWithU64),
        ),
        prim(
            "Sys::Atomic",
            "with_i64",
            Runtime,
            None,
            Some(AtomicWithI64),
        ),
        prim(
            "Sys::Atomic",
            "with_bool",
            Runtime,
            None,
            Some(AtomicWithBool),
        ),
        prim(
            "Sys::Atomic",
            "raw_alloc_u64",
            Runtime,
            None,
            Some(AtomicAllocU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_alloc_i64",
            Runtime,
            None,
            Some(AtomicAllocI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_alloc_bool",
            Runtime,
            None,
            Some(AtomicAllocBool),
        ),
        prim("Sys::Atomic", "raw_free", Runtime, None, Some(AtomicFree)),
        prim(
            "Sys::Atomic",
            "raw_load_u64",
            Runtime,
            None,
            Some(AtomicLoadU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_store_u64",
            Runtime,
            None,
            Some(AtomicStoreU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_swap_u64",
            Runtime,
            None,
            Some(AtomicSwapU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_add_u64",
            Runtime,
            None,
            Some(AtomicFetchAddU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_sub_u64",
            Runtime,
            None,
            Some(AtomicFetchSubU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_cas_u64",
            Runtime,
            None,
            Some(AtomicCasU64),
        ),
        prim(
            "Sys::Atomic",
            "raw_load_i64",
            Runtime,
            None,
            Some(AtomicLoadI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_store_i64",
            Runtime,
            None,
            Some(AtomicStoreI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_swap_i64",
            Runtime,
            None,
            Some(AtomicSwapI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_add_i64",
            Runtime,
            None,
            Some(AtomicFetchAddI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_fetch_sub_i64",
            Runtime,
            None,
            Some(AtomicFetchSubI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_cas_i64",
            Runtime,
            None,
            Some(AtomicCasI64),
        ),
        prim(
            "Sys::Atomic",
            "raw_load_bool",
            Runtime,
            None,
            Some(AtomicLoadBool),
        ),
        prim(
            "Sys::Atomic",
            "raw_store_bool",
            Runtime,
            None,
            Some(AtomicStoreBool),
        ),
        prim(
            "Sys::Atomic",
            "raw_swap_bool",
            Runtime,
            None,
            Some(AtomicSwapBool),
        ),
        prim(
            "Sys::Atomic",
            "raw_cas_bool",
            Runtime,
            None,
            Some(AtomicCasBool),
        ),
        prim("Sys::Atomic", "raw_fence", Runtime, None, Some(AtomicFence)),
        // Par
        prim("Par", "join", Runtime, None, Some(ParJoin)),
        prim(
            "Par::NoGc",
            "available_parallelism",
            Runtime,
            Some("lrt_par_available"),
            Some(ParAvailable),
        ),
        // Sync & Sync::Mutex & Sync::Channel
        prim(
            "Sync",
            "sync_fence_raw",
            Runtime,
            Some("lrt_sync_fence"),
            Some(SyncFenceRaw),
        ),
        prim("Sync::Mutex", "create", Runtime, None, Some(MutexCreate)),
        prim("Sync::Mutex", "scoped", Runtime, None, Some(MutexWith)),
        prim("Sync::Mutex", "lock", Runtime, None, Some(MutexLock)),
        prim("Sync::Mutex", "try_lock", Runtime, None, Some(MutexTryLock)),
        prim("Sync::Mutex", "get", Runtime, None, Some(MutexGet)),
        prim("Sync::Mutex", "set", Runtime, None, Some(MutexSet)),
        prim("Sync::Mutex", "free", Runtime, None, Some(MutexFree)),
        prim("Sync::Channel", "bounded", Runtime, None, Some(ChanBounded)),
        prim("Sync::Channel", "send", Runtime, None, Some(ChanSend)),
        prim(
            "Sync::Channel",
            "send_new",
            Runtime,
            None,
            Some(ChanSendNew),
        ),
        prim(
            "Sync::Channel",
            "try_send",
            Runtime,
            None,
            Some(ChanTrySend),
        ),
        prim(
            "Sync::Channel",
            "try_send_new",
            Runtime,
            None,
            Some(ChanTrySendNew),
        ),
        prim("Sync::Channel", "recv", Runtime, None, Some(ChanRecv)),
        prim(
            "Sync::Channel",
            "recv_new",
            Runtime,
            None,
            Some(ChanRecvNew),
        ),
        prim(
            "Sync::Channel",
            "try_recv",
            Runtime,
            None,
            Some(ChanTryRecv),
        ),
        prim(
            "Sync::Channel",
            "close_tx",
            Runtime,
            None,
            Some(ChanCloseTx),
        ),
        prim(
            "Sync::Channel",
            "close_rx",
            Runtime,
            None,
            Some(ChanCloseRx),
        ),
        prim(
            "Sync::SharedCell",
            "create",
            Runtime,
            None,
            Some(SharedCellCreate),
        ),
        prim(
            "Sync::SharedCell",
            "load",
            Runtime,
            None,
            Some(SharedCellLoad),
        ),
        prim(
            "Sync::SharedCell",
            "store",
            Runtime,
            None,
            Some(SharedCellStore),
        ),
        prim(
            "Sync::SharedCell",
            "cas_raw",
            Runtime,
            None,
            Some(SharedCellCas),
        ),
        // Conc
        prim(
            "Conc",
            "scope_enter_raw",
            Runtime,
            Some("lrt_conc_scope_enter"),
            Some(ConcScopeEnter),
        ),
        prim(
            "Conc",
            "scope_exit_raw",
            Runtime,
            Some("lrt_conc_scope_exit"),
            Some(ConcScopeExit),
        ),
        prim("Conc", "spawn", Runtime, None, Some(ConcSpawn)),
        prim("Conc", "join", Runtime, None, Some(ConcJoin)),
        prim("Conc", "race", Runtime, None, Some(ConcRace)),
        prim("Conc", "blocking", Runtime, None, Some(ConcBlocking)),
        prim(
            "Conc",
            "sim_enter_raw",
            Runtime,
            Some("lrt_conc_sim_enter"),
            Some(ConcSimEnter),
        ),
        prim(
            "Conc",
            "sim_exit_raw",
            Runtime,
            Some("lrt_conc_sim_exit"),
            Some(ConcSimExit),
        ),
        prim(
            "Conc",
            "host_enter_raw",
            Runtime,
            Some("lrt_conc_host_enter"),
            Some(ConcHostEnter),
        ),
        prim(
            "Conc",
            "host_exit_raw",
            Runtime,
            Some("lrt_conc_host_exit"),
            Some(ConcHostExit),
        ),
        prim(
            "Conc",
            "clock_ms_raw",
            Runtime,
            Some("lrt_conc_clock_ms"),
            Some(ConcClockMs),
        ),
        prim(
            "Conc",
            "clock_ns_raw",
            Runtime,
            Some("lrt_conc_clock_ns"),
            Some(ConcClockNs),
        ),
        prim(
            "Conc",
            "sleep_ms_raw",
            Runtime,
            Some("lrt_conc_sleep_ms"),
            Some(ConcSleepMs),
        ),
        prim(
            "Conc",
            "yield_raw",
            Runtime,
            Some("lrt_conc_yield"),
            Some(ConcYieldRaw),
        ),
        // Ring
        prim(
            "Ring",
            "submit_read_raw",
            Runtime,
            None,
            Some(RingSubmitRead),
        ),
        prim(
            "Ring",
            "submit_write_raw",
            Runtime,
            None,
            Some(RingSubmitWrite),
        ),
        prim(
            "Ring",
            "wait_raw",
            Runtime,
            Some("lrt_ring_wait"),
            Some(RingWait),
        ),
        prim("Ring", "finish_raw", Runtime, None, Some(RingFinish)),
        prim(
            "Ring",
            "cancel_raw",
            Runtime,
            Some("lrt_ring_cancel"),
            Some(RingCancel),
        ),
    ]
};

pub(crate) fn lookup_primitive(module_name: &str, name: &str) -> Option<&'static PrimitiveSpec> {
    PRIMITIVE_FNS
        .iter()
        .find(|spec| spec.module == module_name && spec.name == name)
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
        | ("Process", "with_host" | "exit" | "spawn" | "wait" | "try_wait" | "kill" | "cleanup")
        | ("Os", "with_host")
        | ("Net", "with_host" | "with_tcp_host" | "with_udp_host" | "with_dns_host") => {
            TargetCapability::OsHost
        }
        ("Io", "with_host") => TargetCapability::Stdin,
        ("Time", "with_host" | "with_sleep_host") => TargetCapability::SyncSleep,
        ("Sys::Buf", _) | ("Sys::Io", _) | ("Sys", "exit") => TargetCapability::NativeSys,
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
        ("Array", "NoGc") => Some("Array::NoGc"),
        ("Core", "Ctl") => Some("Core::Ctl"),
        ("Core", "NoGc") => Some("Core::NoGc"),
        ("Math", "F32") => Some("Math::F32"),
        ("Numeric", "NoGc") => Some("Numeric::NoGc"),
        ("Par", "NoGc") => Some("Par::NoGc"),
        ("Sys", "Buf") => Some("Sys::Buf"),
        ("Sys", "Arena") => Some("Sys::Arena"),
        ("Sys", "Atomic") => Some("Sys::Atomic"),
        ("Sys", "Bits") => Some("Sys::Bits"),
        ("Sys", "Endian") => Some("Sys::Endian"),
        ("Sys", "Fmt") => Some("Sys::Fmt"),
        ("Sys", "Io") => Some("Sys::Io"),
        ("Sys", "Layout") => Some("Sys::Layout"),
        ("Sync", "Mutex") => Some("Sync::Mutex"),
        ("Sync", "Channel") => Some("Sync::Channel"),
        ("Sync", "SharedCell") => Some("Sync::SharedCell"),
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
