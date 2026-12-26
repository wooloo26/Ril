//! Exhaustive typed registry of all `lrt_*` runtime FFI operations.
//!
//! Each `RuntimeOp` variant carries its exact C ABI signature, unwinding behavior,
//! GC allocation/safepoint property, memory-clobber effect, and Cranelift inline class.
//! `lang-rt` verifies in unit tests that `RuntimeOp::ALL` matches `ffi::symbols()` 1:1.

use crate::features::RuntimeFeatures;

/// Scalar C-ABI parameter/return type used by `lrt_*` functions.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum AbiTy {
    /// 64-bit word (`Value`, `u64`, `usize`, `*const u8`, `*mut Runtime`).
    I64,
    /// Unboxed IEEE-754 binary64 (`f64`).
    F64,
    /// Unboxed IEEE-754 binary32 (`f32`).
    F32,
    /// 32-bit signed integer (`i32`, used by `lrt_finish`).
    I32,
    /// Void (`()`).
    Void,
}

/// Memory-clobber class for MIR redundant-load elimination.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum MemEffect {
    /// Never modifies existing arrays, float arrays, records, or collection lengths.
    Pure,
    /// May mutate record fields (`RecordGet` / `RecordGetF64`).
    WriteRecord,
    /// May mutate float-array elements (`F64ArrayGet`).
    WriteF64Array,
    /// May mutate float-array elements and length (`F64ArrayGet` / `Len`).
    WriteF64ArrayLen,
    /// May mutate value-array elements (`ArrayGet`).
    WriteArray,
    /// May mutate array/float-array elements and length (`ArrayGet` / `F64ArrayGet` / `Len`).
    WriteArrayLen,
    /// Conservative barrier: invalidates all cached loads.
    ClobberAll,
}

/// Whether Cranelift lowers this op with an inline fast path.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum InlineKind {
    /// Direct FFI call.
    None,
    /// Inline fast path; cold slow path may allocate / safepoint.
    ColdSafepoint,
    /// Inline fast path; slow path does not allocate.
    FastNoAlloc,
    /// Inline fast path; slow path may allocate on hot path.
    FastHotFallback,
}

/// Static metadata for a single `RuntimeOp`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RuntimeOpMeta {
    pub symbol: &'static str,
    /// Parameter types excluding the implicit leading `rt: *mut Runtime` (empty for `Create`).
    pub params: &'static [AbiTy],
    pub ret: AbiTy,
    /// Whether this op takes `rt: *mut Runtime` as its first C ABI parameter.
    pub takes_rt: bool,
    /// `true` when the runtime function can never set `rt.unwinding`.
    pub nounwind: bool,
    /// `true` when the runtime function may allocate or trigger a GC safepoint.
    pub may_alloc: bool,
    pub mem: MemEffect,
    pub inline: InlineKind,
    pub feature: RuntimeFeatures,
    pub nogc_safe: bool,
}

macro_rules! define_runtime_ops {
    (
        $(
            $variant:ident => {
                sym: $sym:literal,
                takes_rt: $takes_rt:expr,
                params: [$($p:ident),*],
                ret: $ret:ident,
                nounwind: $nw:expr,
                may_alloc: $alloc:expr,
                mem: $mem:ident,
                inline: $inline:ident,
                feat: $feat:ident,
                nogc: $nogc:expr $(,)?
            }
        ),* $(,)?
    ) => {
        /// Exhaustive typed identifier for every `lrt_*` runtime FFI symbol.
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        #[cfg_attr(feature = "serde", derive(serde::Serialize, serde::Deserialize))]
        pub enum RuntimeOp {
            $($variant,)*
        }

        impl RuntimeOp {
            /// Every runtime FFI operation in canonical declaration order.
            pub const ALL: &'static [Self] = &[
                $(Self::$variant,)*
            ];

            /// Returns the static ABI and optimizer metadata for this runtime op.
            pub const fn meta(self) -> RuntimeOpMeta {
                match self {
                    $(
                        Self::$variant => RuntimeOpMeta {
                            symbol: $sym,
                            params: &[$(AbiTy::$p),*],
                            ret: AbiTy::$ret,
                            takes_rt: $takes_rt,
                            nounwind: $nw,
                            may_alloc: $alloc,
                            mem: MemEffect::$mem,
                            inline: InlineKind::$inline,
                            feature: RuntimeFeatures::$feat,
                            nogc_safe: $nogc,
                        },
                    )*
                }
            }

            /// Returns the exact C ABI symbol name (`"lrt_*"`).
            pub const fn symbol(self) -> &'static str {
                self.meta().symbol
            }

            /// Resolves a `"lrt_*"` symbol string back to its typed `RuntimeOp`.
            pub fn from_symbol(sym: &str) -> Option<Self> {
                match sym {
                    $($sym => Some(Self::$variant),)*
                    _ => None,
                }
            }

            /// Returns `true` when this runtime op can never set `rt.unwinding`.
            pub const fn is_nounwind(self) -> bool {
                self.meta().nounwind
            }

            /// Returns `true` when this runtime op may allocate or trigger a GC safepoint.
            pub const fn may_alloc(self) -> bool {
                self.meta().may_alloc
            }

            /// Returns the memory-clobber class for redundant-load elimination.
            pub const fn mem_effect(self) -> MemEffect {
                self.meta().mem
            }

            /// Returns the Cranelift inline fast-path class.
            pub const fn inline_kind(self) -> InlineKind {
                self.meta().inline
            }

            /// Returns the runtime feature bit required by this operation.
            pub const fn feature(self) -> RuntimeFeatures {
                self.meta().feature
            }

            /// Returns `true` if this runtime symbol is provided by the zero-GC `lang-rt-nogc` archive.
            pub const fn is_nogc_safe(self) -> bool {
                self.meta().nogc_safe
            }

            /// Returns `true` if this zero-GC runtime op requires an OS host (forbidden in `--freestanding`).
            pub const fn is_os_host(self) -> bool {
                matches!(
                    self,
                    Self::TimeNowNs
                        | Self::TimeNowMs
                        | Self::TimeSleepMs
                        | Self::SysWriteBuf
                        | Self::SysReadBuf
                        | Self::SysFdOpen
                        | Self::SysFdClose
                        | Self::SysFdPoll
                        | Self::SysFdIoctl
                        | Self::SysExit
                        | Self::AtomicAlloc
                        | Self::AtomicFree
                        | Self::ParAvailable
                        | Self::MutexNew
                        | Self::MutexLock
                        | Self::MutexTryLock
                        | Self::MutexUnlock
                        | Self::MutexSet
                        | Self::MutexFree
                        | Self::ChanNew
                        | Self::ChanSend
                        | Self::ChanRecv
                        | Self::ChanCloseTx
                        | Self::ChanCloseRx
                        | Self::RingSubmitRead
                        | Self::RingSubmitWrite
                        | Self::RingWait
                        | Self::RingFinish
                        | Self::RingCancel
                )
            }

            /// Returns `true` when this runtime op is emitted as a straight-line MIR
            /// `Instruction::RuntimeCall` instead of a block-splitting `Terminator::Invoke`.
            ///
            /// Handler-frame delimiters (`HandlerPushFn`, `HandlerPop`, `HandlerLeaveFn`) remain
            /// `Terminator::Invoke` so `specialize_fn_effects` can track handler regions by block.
            pub const fn is_straight_line(self) -> bool {
                self.is_nounwind()
                    && !matches!(
                        self,
                        Self::Create
                            | Self::Finish
                            | Self::CleanupEnter
                            | Self::CleanupLeave
                            | Self::WriteBarrier
                            | Self::RegisterShape
                            | Self::RegisterTag
                            | Self::HandlerPushFn
                            | Self::HandlerPop
                            | Self::HandlerLeaveFn
                            | Self::TimeSleepMs
                            | Self::ConcScopeExit
                    )
            }

            /// Returns `true` when an unused straight-line `Instruction::RuntimeCall` of this op
            /// has no observable side effects and may be removed by dead-code elimination.
            pub const fn is_dce_safe(self) -> bool {
                self.is_straight_line() && matches!(self.mem_effect(), MemEffect::Pure)
            }
        }
    };
}

define_runtime_ops! {
    // Lifecycle (used by generated `main` wrapper)
    Create => { sym: "lrt_create", takes_rt: false, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    Finish => { sym: "lrt_finish", takes_rt: true, params: [I64], ret: I32, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },

    // Cleanup & GC barriers
    CleanupEnter => { sym: "lrt_cleanup_enter", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: true },
    CleanupLeave => { sym: "lrt_cleanup_leave", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: true },
    WriteBarrier => { sym: "lrt_write_barrier", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },

    // Literals & raw float primitives
    IntLiteral => { sym: "lrt_int_literal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    F64Literal => { sym: "lrt_f64_literal", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    F64Unbox => { sym: "lrt_f64_unbox", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },
    BoxU64 => { sym: "lrt_box_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    UnboxU64 => { sym: "lrt_unbox_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },
    BoxI64 => { sym: "lrt_box_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    UnboxI64 => { sym: "lrt_unbox_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },
    ToF64Raw => { sym: "lrt_to_f64_raw", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    ToF32Raw => { sym: "lrt_to_f32_raw", takes_rt: true, params: [I64], ret: F32, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    F64RemRaw => { sym: "lrt_f64_rem_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    F32RemRaw => { sym: "lrt_f32_rem_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathRoundRaw => { sym: "lrt_math_round_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathPowRaw => { sym: "lrt_math_pow_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathExpRaw => { sym: "lrt_math_exp_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathLnRaw => { sym: "lrt_math_ln_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathSinRaw => { sym: "lrt_math_sin_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathCosRaw => { sym: "lrt_math_cos_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathTanRaw => { sym: "lrt_math_tan_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathAtan2Raw => { sym: "lrt_math_atan2_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathRoundF32Raw => { sym: "lrt_math_round_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathPowF32Raw => { sym: "lrt_math_pow_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathExpF32Raw => { sym: "lrt_math_exp_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathLnF32Raw => { sym: "lrt_math_ln_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathSinF32Raw => { sym: "lrt_math_sin_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathCosF32Raw => { sym: "lrt_math_cos_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathTanF32Raw => { sym: "lrt_math_tan_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    MathAtan2F32Raw => { sym: "lrt_math_atan2_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    StringLit => { sym: "lrt_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    BytesLit => { sym: "lrt_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    StaticString => { sym: "lrt_static_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    StaticBytes => { sym: "lrt_static_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },

    // Arithmetic, bitwise & comparison
    IntAdd => { sym: "lrt_int_add", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntSub => { sym: "lrt_int_sub", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntMul => { sym: "lrt_int_mul", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntDiv => { sym: "lrt_int_div", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntRem => { sym: "lrt_int_rem", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntAnd => { sym: "lrt_int_and", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntOr => { sym: "lrt_int_or", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntXor => { sym: "lrt_int_xor", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntShl => { sym: "lrt_int_shl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    IntShr => { sym: "lrt_int_shr", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Equal => { sym: "lrt_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    NotEqual => { sym: "lrt_not_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Lt => { sym: "lrt_lt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Le => { sym: "lrt_le", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Gt => { sym: "lrt_gt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Ge => { sym: "lrt_ge", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Neg => { sym: "lrt_neg", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Not => { sym: "lrt_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    BitNot => { sym: "lrt_bit_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },

    // Time, stdio, env, fs, process
    TimeNowMs => { sym: "lrt_time_now_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, nogc: true },
    TimeNowNs => { sym: "lrt_time_now_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, nogc: true },
    TimeSleepMs => { sym: "lrt_time_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, nogc: true },
    Eprint => { sym: "lrt_eprint", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO, nogc: false },
    ReadStdinBytes => { sym: "lrt_read_stdin_bytes", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, nogc: false },
    ReadStdinLine => { sym: "lrt_read_stdin_line", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, nogc: false },
    ReadStdinExact => { sym: "lrt_read_stdin_exact", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, nogc: false },
    EnvArgs => { sym: "lrt_env_args", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    EnvVar => { sym: "lrt_env_var", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    EnvVars => { sym: "lrt_env_vars", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    EnvCurrentDir => { sym: "lrt_env_current_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsReadBytes => { sym: "lrt_fs_read_bytes", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsWriteBytes => { sym: "lrt_fs_write_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsReadDir => { sym: "lrt_fs_read_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsMetadata => { sym: "lrt_fs_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsCanonicalize => { sym: "lrt_fs_canonicalize", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsCreateDirAll => { sym: "lrt_fs_create_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsRemoveFile => { sym: "lrt_fs_remove_file", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsRemoveDirAll => { sym: "lrt_fs_remove_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsRename => { sym: "lrt_fs_rename", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    FsMakeTempDir => { sym: "lrt_fs_make_temp_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcRun => { sym: "lrt_proc_run", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcExit => { sym: "lrt_proc_exit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcSpawn => { sym: "lrt_proc_spawn", takes_rt: true, params: [I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcWait => { sym: "lrt_proc_wait", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcTryWait => { sym: "lrt_proc_try_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },
    ProcKill => { sym: "lrt_proc_kill", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: false },

    // Numeric & Math
    ToF64 => { sym: "lrt_to_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    ToF32 => { sym: "lrt_to_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, nogc: true },
    Trunc => { sym: "lrt_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    ParseF64 => { sym: "lrt_parse_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    ParseF32 => { sym: "lrt_parse_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    ParseIntRadix => { sym: "lrt_parse_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    FormatIntRadix => { sym: "lrt_format_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathFloor => { sym: "lrt_math_floor", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathCeil => { sym: "lrt_math_ceil", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathRound => { sym: "lrt_math_round", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathTrunc => { sym: "lrt_math_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathSqrt => { sym: "lrt_math_sqrt", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathPow => { sym: "lrt_math_pow", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathExp => { sym: "lrt_math_exp", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathLn => { sym: "lrt_math_ln", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathSin => { sym: "lrt_math_sin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathCos => { sym: "lrt_math_cos", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathTan => { sym: "lrt_math_tan", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },
    MathAtan2 => { sym: "lrt_math_atan2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, nogc: false },

    // Core I/O, panic, strings & bytes
    Print => { sym: "lrt_print", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO, nogc: false },
    Panic => { sym: "lrt_panic", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: true },
    PanicTake => { sym: "lrt_panic_take", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    Len => { sym: "lrt_len", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    Inspect => { sym: "lrt_inspect", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    InspectTyped => { sym: "lrt_inspect_typed", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Text => { sym: "lrt_text", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    Concat => { sym: "lrt_concat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    ConcatMany => { sym: "lrt_concat_many", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrStartsWith => { sym: "lrt_str_starts_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrEndsWith => { sym: "lrt_str_ends_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrContains => { sym: "lrt_str_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrIndexOf => { sym: "lrt_str_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrLastIndexOf => { sym: "lrt_str_last_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrTrim => { sym: "lrt_str_trim", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrTrimStart => { sym: "lrt_str_trim_start", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrTrimEnd => { sym: "lrt_str_trim_end", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrSplit => { sym: "lrt_str_split", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrReplace => { sym: "lrt_str_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrJoin => { sym: "lrt_str_join", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrRepeat => { sym: "lrt_str_repeat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrToAsciiLower => { sym: "lrt_str_to_ascii_lower", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrToAsciiUpper => { sym: "lrt_str_to_ascii_upper", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrScalars => { sym: "lrt_str_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrFromScalars => { sym: "lrt_str_from_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    StrAt => { sym: "lrt_str_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    BytesFromArray => { sym: "lrt_bytes_from_array", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    BytesConcatAll => { sym: "lrt_bytes_concat_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    BytesSliceUtf8 => { sym: "lrt_bytes_slice_utf8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    BytesToHex => { sym: "lrt_bytes_to_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    BytesFromHex => { sym: "lrt_bytes_from_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    EncodeUtf8 => { sym: "lrt_encode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },
    DecodeUtf8 => { sym: "lrt_decode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, nogc: false },

    // Shape & tag registration
    RegisterShape => { sym: "lrt_register_shape", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    RegisterTag => { sym: "lrt_register_tag", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },

    // Arrays, float arrays, tuples, records, maps & sums
    ArrayNew => { sym: "lrt_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    ArrayWithCapacity => { sym: "lrt_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    ArrayGet => { sym: "lrt_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    ArrayGetProved => { sym: "lrt_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    ArraySet => { sym: "lrt_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    ArraySetProved => { sym: "lrt_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    F64ArrayNew => { sym: "lrt_f64_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    F64ArrayWithCapacity => { sym: "lrt_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    F64ArrayPush => { sym: "lrt_f64_array_push", takes_rt: true, params: [I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64ArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    F64ArrayGet => { sym: "lrt_f64_array_get", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    F64ArrayGetProved => { sym: "lrt_f64_array_get_proved", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    F64ArraySet => { sym: "lrt_f64_array_set", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64Array, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    F64ArraySetProved => { sym: "lrt_f64_array_set_proved", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: WriteF64Array, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    Raw64ArrayNew => { sym: "lrt_raw64_array", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Raw64ArrayWithCapacity => { sym: "lrt_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Raw64ArrayPush => { sym: "lrt_raw64_array_push", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    Raw64ArrayGet => { sym: "lrt_raw64_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    Raw64ArrayGetProved => { sym: "lrt_raw64_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    Raw64ArraySet => { sym: "lrt_raw64_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    Raw64ArraySetProved => { sym: "lrt_raw64_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    RecordGetF64 => { sym: "lrt_record_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },
    RecordSetF64 => { sym: "lrt_record_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    Tuple1 => { sym: "lrt_tuple1", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tuple2 => { sym: "lrt_tuple2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tuple3 => { sym: "lrt_tuple3", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tuple4 => { sym: "lrt_tuple4", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    TupleNew => { sym: "lrt_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Record0 => { sym: "lrt_record0", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Record1 => { sym: "lrt_record1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Record2 => { sym: "lrt_record2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Record3 => { sym: "lrt_record3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Record4 => { sym: "lrt_record4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    RecordNew => { sym: "lrt_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    RecordGet => { sym: "lrt_record_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    RecordSet => { sym: "lrt_record_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS, nogc: true },
    MapNew => { sym: "lrt_map", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    ArrayPop => { sym: "lrt_array_pop", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: false },
    ArraySwap => { sym: "lrt_array_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    ArrayReverse => { sym: "lrt_array_reverse", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    ArraySort => { sym: "lrt_array_sort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    MapReplace => { sym: "lrt_map_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: false },
    MapRemove => { sym: "lrt_map_remove", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: false },
    MapPopEntry => { sym: "lrt_map_pop_entry", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: false },
    MapContains => { sym: "lrt_map_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    MapKeys => { sym: "lrt_map_keys", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    MapEntries => { sym: "lrt_map_entries", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tag1 => { sym: "lrt_tag1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tag2 => { sym: "lrt_tag2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tag3 => { sym: "lrt_tag3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Tag4 => { sym: "lrt_tag4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    TagNNew => { sym: "lrt_tag_n_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    IsTagId => { sym: "lrt_is_tag_id", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, nogc: true },

    // Generic indexing, slicing, cloning
    Append => { sym: "lrt_append", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, nogc: true },
    Store => { sym: "lrt_store", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: true },
    Load => { sym: "lrt_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: FastHotFallback, feat: COLLECTIONS, nogc: true },
    IterAt => { sym: "lrt_iter_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    MapKeyAt => { sym: "lrt_map_key_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    SafeLoad => { sym: "lrt_safe_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Slice => { sym: "lrt_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    SafeSlice => { sym: "lrt_safe_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    SafeMember => { sym: "lrt_safe_member", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },
    Clone => { sym: "lrt_clone", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, nogc: false },

    // Closures
    Closure => { sym: "lrt_closure", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },
    ClosureAddress => { sym: "lrt_closure_address", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },
    ClosureEnvironment => { sym: "lrt_closure_environment", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: false },

    // Dynamic effect handlers & one-shot delimited continuations (`ctl`)
    HandlerPushFn => { sym: "lrt_handler_push_fn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    HandlerPushFnFrame => { sym: "lrt_handler_push_fn_frame", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    HandlerPop => { sym: "lrt_handler_pop", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    HandlerEnterFn => { sym: "lrt_handler_enter_fn", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    HandlerLeaveFn => { sym: "lrt_handler_leave_fn", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    CallFnHandler0 => { sym: "lrt_call_fn_handler0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    CallFnHandler1 => { sym: "lrt_call_fn_handler1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    CallFnHandler2 => { sym: "lrt_call_fn_handler2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    WithCtl => { sym: "lrt_with_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    WithCtlFast => { sym: "lrt_with_ctl_fast", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    PerformCtl => { sym: "lrt_perform_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    PerformCtl0 => { sym: "lrt_perform_ctl0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    PerformCtl1 => { sym: "lrt_perform_ctl1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    PerformCtl2 => { sym: "lrt_perform_ctl2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    ResumeCtl => { sym: "lrt_resume_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },
    AbortCtl => { sym: "lrt_abort_ctl", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, nogc: false },

    // `derive` copy-on-write drafts
    DraftBegin => { sym: "lrt_draft_begin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, nogc: false },
    DraftRead => { sym: "lrt_draft_read", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, nogc: false },
    DraftCommit => { sym: "lrt_draft_commit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, nogc: false },
    DraftAbort => { sym: "lrt_draft_abort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, nogc: false },

    // Native test runner support
    TestIndex => { sym: "lrt_test_index", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, nogc: false },

    // FFI handle identity comparison
    FfiSameHandle => { sym: "lrt_ffi_same_handle", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: FFI, nogc: true },

    // Zero-GC system programming (`std/sys`) manual buffers, bump arenas, bitops, and raw fd I/O
    SysBufAlloc => { sym: "lrt_sys_buf_alloc", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufAllocF64 => { sym: "lrt_sys_buf_alloc_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufFree => { sym: "lrt_sys_buf_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufLen => { sym: "lrt_sys_buf_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF, nogc: true },
    SysBufGet => { sym: "lrt_sys_buf_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, nogc: true },
    SysBufSet => { sym: "lrt_sys_buf_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufGetF64 => { sym: "lrt_sys_buf_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF, nogc: true },
    SysBufSetF64 => { sym: "lrt_sys_buf_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: FastNoAlloc, feat: SYS_BUF, nogc: true },
    SysBufGetWord => { sym: "lrt_sys_buf_get_word", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, nogc: true },
    SysBufGetWordF64 => { sym: "lrt_sys_buf_get_word_f64", takes_rt: true, params: [I64, I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, nogc: true },
    SysBufSetWord => { sym: "lrt_sys_buf_set_word", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufFill => { sym: "lrt_sys_buf_fill", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufFillF64 => { sym: "lrt_sys_buf_fill_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufCopyFrom => { sym: "lrt_sys_buf_copy_from", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufCopyWithin => { sym: "lrt_sys_buf_copy_within", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufEqual => { sym: "lrt_sys_buf_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, nogc: true },
    SysBufResize => { sym: "lrt_sys_buf_resize", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysBufResizeF64 => { sym: "lrt_sys_buf_resize_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, nogc: true },
    SysArenaNew => { sym: "lrt_sys_arena_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    SysArenaUsed => { sym: "lrt_sys_arena_used", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    SysArenaCap => { sym: "lrt_sys_arena_cap", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    SysArenaFree => { sym: "lrt_sys_arena_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    SysWriteBuf => { sym: "lrt_sys_write_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysReadBuf => { sym: "lrt_sys_read_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysFdOpen => { sym: "lrt_sys_fd_open", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysFdClose => { sym: "lrt_sys_fd_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysFdPoll => { sym: "lrt_sys_fd_poll", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysFdIoctl => { sym: "lrt_sys_fd_ioctl", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },
    SysClzU32 => { sym: "lrt_sys_clz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: true },
    SysCtzU32 => { sym: "lrt_sys_ctz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: true },
    SysPopcountU32 => { sym: "lrt_sys_popcount_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, nogc: true },
    SysExit => { sym: "lrt_sys_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, nogc: true },

    // Networking host primitives (`std/net`)
    NetDnsResolve => { sym: "lrt_net_dns_resolve", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpConnect => { sym: "lrt_net_tcp_connect", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpListen => { sym: "lrt_net_tcp_listen", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpAccept => { sym: "lrt_net_tcp_accept", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpRead => { sym: "lrt_net_tcp_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpWrite => { sym: "lrt_net_tcp_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpClose => { sym: "lrt_net_tcp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpListenerClose => { sym: "lrt_net_tcp_listener_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetTcpLocalAddr => { sym: "lrt_net_tcp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetUdpBind => { sym: "lrt_net_udp_bind", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetUdpSendTo => { sym: "lrt_net_udp_send_to", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetUdpRecvFrom => { sym: "lrt_net_udp_recv_from", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetUdpClose => { sym: "lrt_net_udp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, nogc: false },
    NetUdpLocalAddr => { sym: "lrt_net_udp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, nogc: false },

    // Lexical bump-arena boundaries (`FLAG_NON_GC | FLAG_ARENA`) & cross-frame OOM unwind
    ArenaScopeEnter => { sym: "lrt_arena_scope_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaFixedEnter => { sym: "lrt_arena_fixed_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaScopedEnter => { sym: "lrt_arena_scoped_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaScopeExit => { sym: "lrt_arena_scope_exit", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaScopeAbort => { sym: "lrt_arena_scope_abort", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaCurrent => { sym: "lrt_arena_current", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaInRegionEnter => { sym: "lrt_arena_in_region_enter", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaInRegionExit => { sym: "lrt_arena_in_region_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaTakeOom => { sym: "lrt_arena_take_oom", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, nogc: true },
    ArenaArrayNew => { sym: "lrt_arena_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaArrayWithCapacity => { sym: "lrt_arena_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaF64ArrayNew => { sym: "lrt_arena_f64_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaF64ArrayWithCapacity => { sym: "lrt_arena_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaRaw64ArrayNew => { sym: "lrt_arena_raw64_array_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaRaw64ArrayWithCapacity => { sym: "lrt_arena_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaRecordNew => { sym: "lrt_arena_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaTupleNew => { sym: "lrt_arena_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaTagNew => { sym: "lrt_arena_tag_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    ArenaBoxF64 => { sym: "lrt_arena_box_f64", takes_rt: true, params: [F64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, nogc: true },
    SretCopy => { sym: "lrt_sret_copy", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: true },
    NogcToGc => { sym: "lrt_nogc_to_gc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, nogc: false },
    OutBufRead => { sym: "lrt_out_buf_read", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, nogc: true },

    // Disjoint zero-copy array splitting (`Array::with_split_mut`)
    ArraySplitView => { sym: "lrt_array_split_view", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: true },
    ArraySplitCommit => { sym: "lrt_array_split_commit", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS, nogc: true },

    // Hardware atomics (`std/sys::Atomic`)
    SyncFence => { sym: "lrt_sync_fence", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicInitStack => { sym: "lrt_atomic_init_stack", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicAlloc => { sym: "lrt_atomic_alloc", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicFree => { sym: "lrt_atomic_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicLoad => { sym: "lrt_atomic_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicStore => { sym: "lrt_atomic_store", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicSwap => { sym: "lrt_atomic_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicFetchAdd => { sym: "lrt_atomic_fetch_add", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicFetchSub => { sym: "lrt_atomic_fetch_sub", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicCas => { sym: "lrt_atomic_cas", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },
    AtomicFence => { sym: "lrt_atomic_fence", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, nogc: true },

    // Fork-join data parallelism (`std/par`)
    ParAvailable => { sym: "lrt_par_available", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ParJoin => { sym: "lrt_par_join", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },

    // Synchronization primitives (`std/sync`: Mutex & bounded Channel)
    MutexNew => { sym: "lrt_mutex_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    MutexLock => { sym: "lrt_mutex_lock", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    MutexTryLock => { sym: "lrt_mutex_try_lock", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    MutexUnlock => { sym: "lrt_mutex_unlock", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    MutexSet => { sym: "lrt_mutex_set", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    MutexFree => { sym: "lrt_mutex_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ChanNew => { sym: "lrt_chan_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ChanSend => { sym: "lrt_chan_send", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ChanRecv => { sym: "lrt_chan_recv", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ChanCloseTx => { sym: "lrt_chan_close_tx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },
    ChanCloseRx => { sym: "lrt_chan_close_rx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: true },

    // Lock-free RCU atomic snapshot cell (`std/sync::SharedCell`, `@gc` required)
    SharedCellNew => { sym: "lrt_shared_cell_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: false },
    SharedCellLoad => { sym: "lrt_shared_cell_load", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: false },
    SharedCellStore => { sym: "lrt_shared_cell_store", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: false },
    SharedCellCas => { sym: "lrt_shared_cell_cas", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, nogc: false },

    // Structured M:N fiber concurrency & deterministic virtual-time scheduler (`std/conc`)
    ConcSimEnter => { sym: "lrt_conc_sim_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcSimExit => { sym: "lrt_conc_sim_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcHostEnter => { sym: "lrt_conc_host_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcHostExit => { sym: "lrt_conc_host_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcClockMs => { sym: "lrt_conc_clock_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcClockNs => { sym: "lrt_conc_clock_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcSleepMs => { sym: "lrt_conc_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcYield => { sym: "lrt_conc_yield", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcScopeEnter => { sym: "lrt_conc_scope_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcScopeExit => { sym: "lrt_conc_scope_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcSpawn => { sym: "lrt_conc_spawn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcJoin => { sym: "lrt_conc_join", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcRace => { sym: "lrt_conc_race", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, nogc: false },
    ConcBlocking => { sym: "lrt_conc_blocking", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, nogc: false },

    // Zero-copy asynchronous I/O ring (`std/ring`, `@no(gc)` & `@no(alloc)` compatible)
    RingSubmitRead => { sym: "lrt_ring_submit_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING, nogc: true },
    RingSubmitWrite => { sym: "lrt_ring_submit_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING, nogc: true },
    RingWait => { sym: "lrt_ring_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: RING, nogc: true },
    RingFinish => { sym: "lrt_ring_finish", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING, nogc: true },
    RingCancel => { sym: "lrt_ring_cancel", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING, nogc: true },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runtime_op_symbols_are_unique_and_roundtrip() {
        let mut seen = std::collections::BTreeSet::new();
        for &op in RuntimeOp::ALL {
            let sym = op.symbol();
            assert!(seen.insert(sym), "duplicate RuntimeOp symbol {sym}");
            assert_eq!(RuntimeOp::from_symbol(sym), Some(op));
        }
    }
}
