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
                feat: $feat:ident $(,)?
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
    Create => { sym: "lrt_create", takes_rt: false, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    Finish => { sym: "lrt_finish", takes_rt: true, params: [I64], ret: I32, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },

    // Cleanup & GC barriers
    CleanupEnter => { sym: "lrt_cleanup_enter", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    CleanupLeave => { sym: "lrt_cleanup_leave", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    WriteBarrier => { sym: "lrt_write_barrier", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },

    // Literals & raw float primitives
    IntLiteral => { sym: "lrt_int_literal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    F64Literal => { sym: "lrt_f64_literal", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    F64Unbox => { sym: "lrt_f64_unbox", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    BoxU64 => { sym: "lrt_box_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    UnboxU64 => { sym: "lrt_unbox_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    BoxI64 => { sym: "lrt_box_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    UnboxI64 => { sym: "lrt_unbox_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    ToF64Raw => { sym: "lrt_to_f64_raw", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    ToF32Raw => { sym: "lrt_to_f32_raw", takes_rt: true, params: [I64], ret: F32, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    F64RemRaw => { sym: "lrt_f64_rem_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    F32RemRaw => { sym: "lrt_f32_rem_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathRoundRaw => { sym: "lrt_math_round_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathPowRaw => { sym: "lrt_math_pow_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathExpRaw => { sym: "lrt_math_exp_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathLnRaw => { sym: "lrt_math_ln_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathSinRaw => { sym: "lrt_math_sin_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathCosRaw => { sym: "lrt_math_cos_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathTanRaw => { sym: "lrt_math_tan_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathAtan2Raw => { sym: "lrt_math_atan2_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathRoundF32Raw => { sym: "lrt_math_round_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathPowF32Raw => { sym: "lrt_math_pow_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathExpF32Raw => { sym: "lrt_math_exp_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathLnF32Raw => { sym: "lrt_math_ln_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathSinF32Raw => { sym: "lrt_math_sin_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathCosF32Raw => { sym: "lrt_math_cos_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathTanF32Raw => { sym: "lrt_math_tan_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    MathAtan2F32Raw => { sym: "lrt_math_atan2_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    StringLit => { sym: "lrt_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    BytesLit => { sym: "lrt_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    StaticString => { sym: "lrt_static_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    StaticBytes => { sym: "lrt_static_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },

    // Arithmetic, bitwise & comparison
    IntAdd => { sym: "lrt_int_add", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntSub => { sym: "lrt_int_sub", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntMul => { sym: "lrt_int_mul", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntDiv => { sym: "lrt_int_div", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntRem => { sym: "lrt_int_rem", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntAnd => { sym: "lrt_int_and", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntOr => { sym: "lrt_int_or", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntXor => { sym: "lrt_int_xor", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntShl => { sym: "lrt_int_shl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    IntShr => { sym: "lrt_int_shr", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Equal => { sym: "lrt_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    NotEqual => { sym: "lrt_not_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Lt => { sym: "lrt_lt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Le => { sym: "lrt_le", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Gt => { sym: "lrt_gt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Ge => { sym: "lrt_ge", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Neg => { sym: "lrt_neg", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Not => { sym: "lrt_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    BitNot => { sym: "lrt_bit_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },

    // Time, stdio, env, fs, process
    TimeNowMs => { sym: "lrt_time_now_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME },
    TimeNowNs => { sym: "lrt_time_now_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME },
    TimeSleepMs => { sym: "lrt_time_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME },
    Eprint => { sym: "lrt_eprint", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO },
    ReadStdinBytes => { sym: "lrt_read_stdin_bytes", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO },
    ReadStdinLine => { sym: "lrt_read_stdin_line", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO },
    ReadStdinExact => { sym: "lrt_read_stdin_exact", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO },
    EnvArgs => { sym: "lrt_env_args", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    EnvVar => { sym: "lrt_env_var", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    EnvVars => { sym: "lrt_env_vars", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    EnvCurrentDir => { sym: "lrt_env_current_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsReadBytes => { sym: "lrt_fs_read_bytes", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsWriteBytes => { sym: "lrt_fs_write_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsReadDir => { sym: "lrt_fs_read_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsMetadata => { sym: "lrt_fs_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsCanonicalize => { sym: "lrt_fs_canonicalize", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsCreateDirAll => { sym: "lrt_fs_create_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsRemoveFile => { sym: "lrt_fs_remove_file", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsRemoveDirAll => { sym: "lrt_fs_remove_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsRename => { sym: "lrt_fs_rename", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    FsMakeTempDir => { sym: "lrt_fs_make_temp_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcRun => { sym: "lrt_proc_run", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcExit => { sym: "lrt_proc_exit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcSpawn => { sym: "lrt_proc_spawn", takes_rt: true, params: [I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcWait => { sym: "lrt_proc_wait", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcTryWait => { sym: "lrt_proc_try_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },
    ProcKill => { sym: "lrt_proc_kill", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST },

    // Numeric & Math
    ToF64 => { sym: "lrt_to_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    ToF32 => { sym: "lrt_to_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT },
    Trunc => { sym: "lrt_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    ParseF64 => { sym: "lrt_parse_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    ParseF32 => { sym: "lrt_parse_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    ParseIntRadix => { sym: "lrt_parse_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    FormatIntRadix => { sym: "lrt_format_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathFloor => { sym: "lrt_math_floor", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathCeil => { sym: "lrt_math_ceil", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathRound => { sym: "lrt_math_round", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathTrunc => { sym: "lrt_math_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathSqrt => { sym: "lrt_math_sqrt", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathPow => { sym: "lrt_math_pow", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathExp => { sym: "lrt_math_exp", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathLn => { sym: "lrt_math_ln", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathSin => { sym: "lrt_math_sin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathCos => { sym: "lrt_math_cos", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathTan => { sym: "lrt_math_tan", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },
    MathAtan2 => { sym: "lrt_math_atan2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT },

    // Core I/O, panic, strings & bytes
    Print => { sym: "lrt_print", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO },
    Panic => { sym: "lrt_panic", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    PanicTake => { sym: "lrt_panic_take", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    Len => { sym: "lrt_len", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    Inspect => { sym: "lrt_inspect", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    InspectTyped => { sym: "lrt_inspect_typed", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Text => { sym: "lrt_text", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    Concat => { sym: "lrt_concat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    ConcatMany => { sym: "lrt_concat_many", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrStartsWith => { sym: "lrt_str_starts_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES },
    StrEndsWith => { sym: "lrt_str_ends_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES },
    StrContains => { sym: "lrt_str_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES },
    StrIndexOf => { sym: "lrt_str_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrLastIndexOf => { sym: "lrt_str_last_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrTrim => { sym: "lrt_str_trim", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrTrimStart => { sym: "lrt_str_trim_start", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrTrimEnd => { sym: "lrt_str_trim_end", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrSplit => { sym: "lrt_str_split", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrReplace => { sym: "lrt_str_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrJoin => { sym: "lrt_str_join", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrRepeat => { sym: "lrt_str_repeat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrToAsciiLower => { sym: "lrt_str_to_ascii_lower", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrToAsciiUpper => { sym: "lrt_str_to_ascii_upper", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrScalars => { sym: "lrt_str_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrFromScalars => { sym: "lrt_str_from_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    StrAt => { sym: "lrt_str_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    BytesFromArray => { sym: "lrt_bytes_from_array", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    BytesConcatAll => { sym: "lrt_bytes_concat_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    BytesSliceUtf8 => { sym: "lrt_bytes_slice_utf8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    BytesToHex => { sym: "lrt_bytes_to_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    BytesFromHex => { sym: "lrt_bytes_from_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    EncodeUtf8 => { sym: "lrt_encode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },
    DecodeUtf8 => { sym: "lrt_decode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES },

    // Shape & tag registration
    RegisterShape => { sym: "lrt_register_shape", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    RegisterTag => { sym: "lrt_register_tag", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },

    // Arrays, float arrays, tuples, records, maps & sums
    ArrayNew => { sym: "lrt_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    ArrayWithCapacity => { sym: "lrt_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    ArrayGet => { sym: "lrt_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS },
    ArrayGetProved => { sym: "lrt_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    ArraySet => { sym: "lrt_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS },
    ArraySetProved => { sym: "lrt_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS },
    F64ArrayNew => { sym: "lrt_f64_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    F64ArrayWithCapacity => { sym: "lrt_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    F64ArrayPush => { sym: "lrt_f64_array_push", takes_rt: true, params: [I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64ArrayLen, inline: None, feat: COLLECTIONS },
    F64ArrayGet => { sym: "lrt_f64_array_get", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    F64ArrayGetProved => { sym: "lrt_f64_array_get_proved", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    F64ArraySet => { sym: "lrt_f64_array_set", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64Array, inline: ColdSafepoint, feat: COLLECTIONS },
    F64ArraySetProved => { sym: "lrt_f64_array_set_proved", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: WriteF64Array, inline: FastNoAlloc, feat: COLLECTIONS },
    Raw64ArrayNew => { sym: "lrt_raw64_array", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Raw64ArrayWithCapacity => { sym: "lrt_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Raw64ArrayPush => { sym: "lrt_raw64_array_push", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    Raw64ArrayGet => { sym: "lrt_raw64_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    Raw64ArrayGetProved => { sym: "lrt_raw64_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    Raw64ArraySet => { sym: "lrt_raw64_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS },
    Raw64ArraySetProved => { sym: "lrt_raw64_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS },
    RecordGetF64 => { sym: "lrt_record_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },
    RecordSetF64 => { sym: "lrt_record_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS },
    Tuple1 => { sym: "lrt_tuple1", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tuple2 => { sym: "lrt_tuple2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tuple3 => { sym: "lrt_tuple3", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tuple4 => { sym: "lrt_tuple4", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    TupleNew => { sym: "lrt_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Record0 => { sym: "lrt_record0", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Record1 => { sym: "lrt_record1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Record2 => { sym: "lrt_record2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Record3 => { sym: "lrt_record3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Record4 => { sym: "lrt_record4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    RecordNew => { sym: "lrt_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    RecordGet => { sym: "lrt_record_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS },
    RecordSet => { sym: "lrt_record_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS },
    MapNew => { sym: "lrt_map", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    ArrayPop => { sym: "lrt_array_pop", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    ArraySwap => { sym: "lrt_array_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    ArrayReverse => { sym: "lrt_array_reverse", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    ArraySort => { sym: "lrt_array_sort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    MapReplace => { sym: "lrt_map_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS },
    MapRemove => { sym: "lrt_map_remove", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS },
    MapPopEntry => { sym: "lrt_map_pop_entry", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS },
    MapContains => { sym: "lrt_map_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: COLLECTIONS },
    MapKeys => { sym: "lrt_map_keys", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    MapEntries => { sym: "lrt_map_entries", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tag1 => { sym: "lrt_tag1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tag2 => { sym: "lrt_tag2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tag3 => { sym: "lrt_tag3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Tag4 => { sym: "lrt_tag4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    TagNNew => { sym: "lrt_tag_n_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    IsTagId => { sym: "lrt_is_tag_id", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS },

    // Generic indexing, slicing, cloning
    Append => { sym: "lrt_append", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS },
    Store => { sym: "lrt_store", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS },
    Load => { sym: "lrt_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: FastHotFallback, feat: COLLECTIONS },
    IterAt => { sym: "lrt_iter_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    MapKeyAt => { sym: "lrt_map_key_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    SafeLoad => { sym: "lrt_safe_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Slice => { sym: "lrt_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    SafeSlice => { sym: "lrt_safe_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    SafeMember => { sym: "lrt_safe_member", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },
    Clone => { sym: "lrt_clone", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS },

    // Closures
    Closure => { sym: "lrt_closure", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE },
    ClosureAddress => { sym: "lrt_closure_address", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    ClosureEnvironment => { sym: "lrt_closure_environment", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE },

    // Dynamic effect handlers & one-shot delimited continuations (`ctl`)
    HandlerPushFn => { sym: "lrt_handler_push_fn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    HandlerPushFnFrame => { sym: "lrt_handler_push_fn_frame", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    HandlerPop => { sym: "lrt_handler_pop", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    HandlerEnterFn => { sym: "lrt_handler_enter_fn", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    HandlerLeaveFn => { sym: "lrt_handler_leave_fn", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    CallFnHandler0 => { sym: "lrt_call_fn_handler0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    CallFnHandler1 => { sym: "lrt_call_fn_handler1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    CallFnHandler2 => { sym: "lrt_call_fn_handler2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    WithCtl => { sym: "lrt_with_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    WithCtlFast => { sym: "lrt_with_ctl_fast", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    PerformCtl => { sym: "lrt_perform_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    PerformCtl0 => { sym: "lrt_perform_ctl0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    PerformCtl1 => { sym: "lrt_perform_ctl1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    PerformCtl2 => { sym: "lrt_perform_ctl2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    ResumeCtl => { sym: "lrt_resume_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },
    AbortCtl => { sym: "lrt_abort_ctl", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL },

    // `derive` copy-on-write drafts
    DraftBegin => { sym: "lrt_draft_begin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE },
    DraftRead => { sym: "lrt_draft_read", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE },
    DraftCommit => { sym: "lrt_draft_commit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE },
    DraftAbort => { sym: "lrt_draft_abort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE },

    // Native test runner support
    TestIndex => { sym: "lrt_test_index", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE },

    // FFI handle identity comparison
    FfiSameHandle => { sym: "lrt_ffi_same_handle", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: FFI },

    // Zero-GC system programming (`std/sys`) manual buffers, bump arenas, bitops, and raw fd I/O
    SysBufAlloc => { sym: "lrt_sys_buf_alloc", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufAllocF64 => { sym: "lrt_sys_buf_alloc_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufFree => { sym: "lrt_sys_buf_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufLen => { sym: "lrt_sys_buf_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF },
    SysBufGet => { sym: "lrt_sys_buf_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF },
    SysBufSet => { sym: "lrt_sys_buf_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufGetF64 => { sym: "lrt_sys_buf_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF },
    SysBufSetF64 => { sym: "lrt_sys_buf_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: FastNoAlloc, feat: SYS_BUF },
    SysBufGetWord => { sym: "lrt_sys_buf_get_word", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF },
    SysBufGetWordF64 => { sym: "lrt_sys_buf_get_word_f64", takes_rt: true, params: [I64, I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF },
    SysBufSetWord => { sym: "lrt_sys_buf_set_word", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufFill => { sym: "lrt_sys_buf_fill", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufFillF64 => { sym: "lrt_sys_buf_fill_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufCopyFrom => { sym: "lrt_sys_buf_copy_from", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufCopyWithin => { sym: "lrt_sys_buf_copy_within", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufEqual => { sym: "lrt_sys_buf_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF },
    SysBufResize => { sym: "lrt_sys_buf_resize", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysBufResizeF64 => { sym: "lrt_sys_buf_resize_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF },
    SysArenaNew => { sym: "lrt_sys_arena_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    SysArenaUsed => { sym: "lrt_sys_arena_used", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    SysArenaCap => { sym: "lrt_sys_arena_cap", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    SysArenaFree => { sym: "lrt_sys_arena_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    SysWriteBuf => { sym: "lrt_sys_write_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysReadBuf => { sym: "lrt_sys_read_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysFdOpen => { sym: "lrt_sys_fd_open", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysFdClose => { sym: "lrt_sys_fd_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysFdPoll => { sym: "lrt_sys_fd_poll", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysFdIoctl => { sym: "lrt_sys_fd_ioctl", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },
    SysClzU32 => { sym: "lrt_sys_clz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    SysCtzU32 => { sym: "lrt_sys_ctz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    SysPopcountU32 => { sym: "lrt_sys_popcount_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE },
    SysExit => { sym: "lrt_sys_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST },

    // Networking host primitives (`std/net`)
    NetDnsResolve => { sym: "lrt_net_dns_resolve", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpConnect => { sym: "lrt_net_tcp_connect", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpListen => { sym: "lrt_net_tcp_listen", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpAccept => { sym: "lrt_net_tcp_accept", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpRead => { sym: "lrt_net_tcp_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpWrite => { sym: "lrt_net_tcp_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetTcpClose => { sym: "lrt_net_tcp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET },
    NetTcpListenerClose => { sym: "lrt_net_tcp_listener_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET },
    NetTcpLocalAddr => { sym: "lrt_net_tcp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetUdpBind => { sym: "lrt_net_udp_bind", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetUdpSendTo => { sym: "lrt_net_udp_send_to", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetUdpRecvFrom => { sym: "lrt_net_udp_recv_from", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },
    NetUdpClose => { sym: "lrt_net_udp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET },
    NetUdpLocalAddr => { sym: "lrt_net_udp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET },

    // Lexical bump-arena boundaries (`FLAG_NON_GC | FLAG_ARENA`) & cross-frame OOM unwind
    ArenaScopeEnter => { sym: "lrt_arena_scope_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaFixedEnter => { sym: "lrt_arena_fixed_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaScopedEnter => { sym: "lrt_arena_scoped_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaScopeExit => { sym: "lrt_arena_scope_exit", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaScopeAbort => { sym: "lrt_arena_scope_abort", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaCurrent => { sym: "lrt_arena_current", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaInRegionEnter => { sym: "lrt_arena_in_region_enter", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaInRegionExit => { sym: "lrt_arena_in_region_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaTakeOom => { sym: "lrt_arena_take_oom", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA },
    ArenaArrayNew => { sym: "lrt_arena_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaArrayWithCapacity => { sym: "lrt_arena_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaF64ArrayNew => { sym: "lrt_arena_f64_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaF64ArrayWithCapacity => { sym: "lrt_arena_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaRaw64ArrayNew => { sym: "lrt_arena_raw64_array_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaRaw64ArrayWithCapacity => { sym: "lrt_arena_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaRecordNew => { sym: "lrt_arena_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaTupleNew => { sym: "lrt_arena_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    ArenaTagNew => { sym: "lrt_arena_tag_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA },
    SretCopy => { sym: "lrt_sret_copy", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },
    NogcToGc => { sym: "lrt_nogc_to_gc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE },
    OutBufRead => { sym: "lrt_out_buf_read", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE },

    // Disjoint zero-copy array splitting (`Array::with_split_mut`)
    ArraySplitView => { sym: "lrt_array_split_view", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS },
    ArraySplitCommit => { sym: "lrt_array_split_commit", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS },

    // Hardware atomics (`std/sys::Atomic`)
    SyncFence => { sym: "lrt_sync_fence", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicInitStack => { sym: "lrt_atomic_init_stack", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicAlloc => { sym: "lrt_atomic_alloc", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicFree => { sym: "lrt_atomic_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicLoad => { sym: "lrt_atomic_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicStore => { sym: "lrt_atomic_store", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicSwap => { sym: "lrt_atomic_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicFetchAdd => { sym: "lrt_atomic_fetch_add", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicFetchSub => { sym: "lrt_atomic_fetch_sub", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicCas => { sym: "lrt_atomic_cas", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },
    AtomicFence => { sym: "lrt_atomic_fence", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS },

    // Fork-join data parallelism (`std/par`)
    ParAvailable => { sym: "lrt_par_available", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ParJoin => { sym: "lrt_par_join", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },

    // Synchronization primitives (`std/sync`: Mutex & bounded Channel)
    MutexNew => { sym: "lrt_mutex_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    MutexLock => { sym: "lrt_mutex_lock", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    MutexTryLock => { sym: "lrt_mutex_try_lock", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    MutexUnlock => { sym: "lrt_mutex_unlock", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    MutexSet => { sym: "lrt_mutex_set", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    MutexFree => { sym: "lrt_mutex_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ChanNew => { sym: "lrt_chan_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ChanSend => { sym: "lrt_chan_send", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ChanRecv => { sym: "lrt_chan_recv", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ChanCloseTx => { sym: "lrt_chan_close_tx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    ChanCloseRx => { sym: "lrt_chan_close_rx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },

    // Lock-free RCU atomic snapshot cell (`std/sync::SharedCell`, `@gc` required)
    SharedCellNew => { sym: "lrt_shared_cell_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    SharedCellLoad => { sym: "lrt_shared_cell_load", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    SharedCellStore => { sym: "lrt_shared_cell_store", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },
    SharedCellCas => { sym: "lrt_shared_cell_cas", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC },

    // Structured M:N fiber concurrency & deterministic virtual-time scheduler (`std/conc`)
    ConcSimEnter => { sym: "lrt_conc_sim_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcSimExit => { sym: "lrt_conc_sim_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcHostEnter => { sym: "lrt_conc_host_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcHostExit => { sym: "lrt_conc_host_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcClockMs => { sym: "lrt_conc_clock_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcClockNs => { sym: "lrt_conc_clock_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcSleepMs => { sym: "lrt_conc_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcYield => { sym: "lrt_conc_yield", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcScopeEnter => { sym: "lrt_conc_scope_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcScopeExit => { sym: "lrt_conc_scope_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcSpawn => { sym: "lrt_conc_spawn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC },
    ConcJoin => { sym: "lrt_conc_join", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC },
    ConcRace => { sym: "lrt_conc_race", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC },
    ConcBlocking => { sym: "lrt_conc_blocking", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC },

    // Zero-copy asynchronous I/O ring (`std/ring`, `@no(gc)` & `@no(alloc)` compatible)
    RingSubmitRead => { sym: "lrt_ring_submit_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING },
    RingSubmitWrite => { sym: "lrt_ring_submit_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING },
    RingWait => { sym: "lrt_ring_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: RING },
    RingFinish => { sym: "lrt_ring_finish", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING },
    RingCancel => { sym: "lrt_ring_cancel", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: RING },
}

impl RuntimeOp {
    /// Returns `true` if this runtime symbol is provided by the zero-GC `lang-rt-nogc` archive.
    pub const fn is_nogc_safe(self) -> bool {
        matches!(
            self,
            Self::CleanupEnter
                | Self::CleanupLeave
                | Self::Len
                | Self::Append
                | Self::F64ArrayPush
                | Self::ArrayGet
                | Self::ArrayGetProved
                | Self::ArraySet
                | Self::ArraySetProved
                | Self::F64ArrayGet
                | Self::F64ArrayGetProved
                | Self::F64ArraySet
                | Self::F64ArraySetProved
                | Self::Raw64ArrayPush
                | Self::Raw64ArrayGet
                | Self::Raw64ArrayGetProved
                | Self::Raw64ArraySet
                | Self::Raw64ArraySetProved
                | Self::ArraySwap
                | Self::ArrayReverse
                | Self::ArraySort
                | Self::RecordGet
                | Self::RecordSet
                | Self::RecordGetF64
                | Self::RecordSetF64
                | Self::Load
                | Self::Store
                | Self::IsTagId
                | Self::ArenaScopeEnter
                | Self::ArenaFixedEnter
                | Self::ArenaScopedEnter
                | Self::ArenaScopeExit
                | Self::ArenaScopeAbort
                | Self::ArenaCurrent
                | Self::ArenaInRegionEnter
                | Self::ArenaInRegionExit
                | Self::ArenaTakeOom
                | Self::ArenaArrayNew
                | Self::ArenaArrayWithCapacity
                | Self::ArenaF64ArrayNew
                | Self::ArenaF64ArrayWithCapacity
                | Self::ArenaRaw64ArrayNew
                | Self::ArenaRaw64ArrayWithCapacity
                | Self::ArenaRecordNew
                | Self::ArenaTupleNew
                | Self::ArenaTagNew
                | Self::SretCopy
                | Self::OutBufRead
                | Self::ArraySplitView
                | Self::ArraySplitCommit
                | Self::SyncFence
                | Self::AtomicInitStack
                | Self::AtomicAlloc
                | Self::AtomicFree
                | Self::AtomicLoad
                | Self::AtomicStore
                | Self::AtomicSwap
                | Self::AtomicFetchAdd
                | Self::AtomicFetchSub
                | Self::AtomicCas
                | Self::AtomicFence
                | Self::ParAvailable
                | Self::ParJoin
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
                | Self::F64RemRaw
                | Self::MathRoundRaw
                | Self::MathPowRaw
                | Self::MathExpRaw
                | Self::MathLnRaw
                | Self::MathSinRaw
                | Self::MathCosRaw
                | Self::MathTanRaw
                | Self::MathAtan2Raw
                | Self::SysBufAlloc
                | Self::SysBufAllocF64
                | Self::SysBufFree
                | Self::SysBufLen
                | Self::SysBufGet
                | Self::SysBufSet
                | Self::SysBufGetF64
                | Self::SysBufSetF64
                | Self::SysBufGetWord
                | Self::SysBufGetWordF64
                | Self::SysBufSetWord
                | Self::SysBufFill
                | Self::SysBufFillF64
                | Self::SysBufCopyFrom
                | Self::SysBufCopyWithin
                | Self::SysBufEqual
                | Self::SysBufResize
                | Self::SysBufResizeF64
                | Self::SysArenaNew
                | Self::SysArenaUsed
                | Self::SysArenaCap
                | Self::SysArenaFree
                | Self::SysWriteBuf
                | Self::SysReadBuf
                | Self::SysFdOpen
                | Self::SysFdClose
                | Self::SysFdPoll
                | Self::SysFdIoctl
                | Self::SysClzU32
                | Self::SysCtzU32
                | Self::SysPopcountU32
                | Self::SysExit
                | Self::TimeNowMs
                | Self::TimeNowNs
                | Self::TimeSleepMs
                | Self::RingSubmitRead
                | Self::RingSubmitWrite
                | Self::RingWait
                | Self::RingFinish
                | Self::RingCancel
                | Self::FfiSameHandle
                | Self::Panic
        )
    }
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
