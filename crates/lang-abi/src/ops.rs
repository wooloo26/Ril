//! Exhaustive typed registry of all `lrt_*` runtime FFI operations.
//!
//! Each `RuntimeOp` variant carries its exact C ABI signature, unwinding behavior,
//! GC allocation/safepoint property, memory-clobber effect, and Cranelift inline class.
//! `lang-rt` verifies in unit tests that `RuntimeOp::ALL` matches `ffi::symbols()` 1:1.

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
                inline: $inline:ident $(,)?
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
    Create => { sym: "lrt_create", takes_rt: false, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    Finish => { sym: "lrt_finish", takes_rt: true, params: [I64], ret: I32, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Cleanup & GC barriers
    CleanupEnter => { sym: "lrt_cleanup_enter", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    CleanupLeave => { sym: "lrt_cleanup_leave", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    WriteBarrier => { sym: "lrt_write_barrier", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None },

    // Literals & raw float primitives
    IntLiteral => { sym: "lrt_int_literal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    F64Literal => { sym: "lrt_f64_literal", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    F64Unbox => { sym: "lrt_f64_unbox", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    BoxU64 => { sym: "lrt_box_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    UnboxU64 => { sym: "lrt_unbox_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    BoxI64 => { sym: "lrt_box_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    UnboxI64 => { sym: "lrt_unbox_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    ToF64Raw => { sym: "lrt_to_f64_raw", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ToF32Raw => { sym: "lrt_to_f32_raw", takes_rt: true, params: [I64], ret: F32, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    F64RemRaw => { sym: "lrt_f64_rem_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    F32RemRaw => { sym: "lrt_f32_rem_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathRoundRaw => { sym: "lrt_math_round_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathPowRaw => { sym: "lrt_math_pow_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathExpRaw => { sym: "lrt_math_exp_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathLnRaw => { sym: "lrt_math_ln_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathSinRaw => { sym: "lrt_math_sin_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathCosRaw => { sym: "lrt_math_cos_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathTanRaw => { sym: "lrt_math_tan_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathAtan2Raw => { sym: "lrt_math_atan2_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathRoundF32Raw => { sym: "lrt_math_round_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathPowF32Raw => { sym: "lrt_math_pow_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathExpF32Raw => { sym: "lrt_math_exp_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathLnF32Raw => { sym: "lrt_math_ln_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathSinF32Raw => { sym: "lrt_math_sin_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathCosF32Raw => { sym: "lrt_math_cos_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathTanF32Raw => { sym: "lrt_math_tan_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    MathAtan2F32Raw => { sym: "lrt_math_atan2_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    StringLit => { sym: "lrt_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesLit => { sym: "lrt_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StaticString => { sym: "lrt_static_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StaticBytes => { sym: "lrt_static_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },

    // Arithmetic, bitwise & comparison
    IntAdd => { sym: "lrt_int_add", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntSub => { sym: "lrt_int_sub", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntMul => { sym: "lrt_int_mul", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntDiv => { sym: "lrt_int_div", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntRem => { sym: "lrt_int_rem", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntAnd => { sym: "lrt_int_and", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntOr => { sym: "lrt_int_or", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntXor => { sym: "lrt_int_xor", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntShl => { sym: "lrt_int_shl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    IntShr => { sym: "lrt_int_shr", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Equal => { sym: "lrt_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    NotEqual => { sym: "lrt_not_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Lt => { sym: "lrt_lt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Le => { sym: "lrt_le", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Gt => { sym: "lrt_gt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Ge => { sym: "lrt_ge", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Neg => { sym: "lrt_neg", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Not => { sym: "lrt_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BitNot => { sym: "lrt_bit_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },

    // Time, stdio, env, fs, process
    TimeNowMs => { sym: "lrt_time_now_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    TimeNowNs => { sym: "lrt_time_now_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    TimeSleepMs => { sym: "lrt_time_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    Eprint => { sym: "lrt_eprint", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ReadStdinBytes => { sym: "lrt_read_stdin_bytes", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ReadStdinLine => { sym: "lrt_read_stdin_line", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ReadStdinExact => { sym: "lrt_read_stdin_exact", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    EnvArgs => { sym: "lrt_env_args", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    EnvVar => { sym: "lrt_env_var", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    EnvVars => { sym: "lrt_env_vars", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    EnvCurrentDir => { sym: "lrt_env_current_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsReadBytes => { sym: "lrt_fs_read_bytes", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsWriteBytes => { sym: "lrt_fs_write_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsReadDir => { sym: "lrt_fs_read_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsMetadata => { sym: "lrt_fs_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsCanonicalize => { sym: "lrt_fs_canonicalize", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsCreateDirAll => { sym: "lrt_fs_create_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsRemoveFile => { sym: "lrt_fs_remove_file", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsRemoveDirAll => { sym: "lrt_fs_remove_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsRename => { sym: "lrt_fs_rename", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    FsMakeTempDir => { sym: "lrt_fs_make_temp_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcRun => { sym: "lrt_proc_run", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcExit => { sym: "lrt_proc_exit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcSpawn => { sym: "lrt_proc_spawn", takes_rt: true, params: [I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcWait => { sym: "lrt_proc_wait", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcTryWait => { sym: "lrt_proc_try_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ProcKill => { sym: "lrt_proc_kill", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },

    // Numeric & Math
    ToF64 => { sym: "lrt_to_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ToF32 => { sym: "lrt_to_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    Trunc => { sym: "lrt_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ParseF64 => { sym: "lrt_parse_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ParseF32 => { sym: "lrt_parse_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ParseIntRadix => { sym: "lrt_parse_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    FormatIntRadix => { sym: "lrt_format_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathFloor => { sym: "lrt_math_floor", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathCeil => { sym: "lrt_math_ceil", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathRound => { sym: "lrt_math_round", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathTrunc => { sym: "lrt_math_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathSqrt => { sym: "lrt_math_sqrt", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathPow => { sym: "lrt_math_pow", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathExp => { sym: "lrt_math_exp", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathLn => { sym: "lrt_math_ln", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathSin => { sym: "lrt_math_sin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathCos => { sym: "lrt_math_cos", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathTan => { sym: "lrt_math_tan", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MathAtan2 => { sym: "lrt_math_atan2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },

    // Core I/O, panic, strings & bytes
    Print => { sym: "lrt_print", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    Panic => { sym: "lrt_panic", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    PanicTake => { sym: "lrt_panic_take", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    Len => { sym: "lrt_len", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    Inspect => { sym: "lrt_inspect", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    InspectTyped => { sym: "lrt_inspect_typed", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Text => { sym: "lrt_text", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Concat => { sym: "lrt_concat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ConcatMany => { sym: "lrt_concat_many", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrStartsWith => { sym: "lrt_str_starts_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    StrEndsWith => { sym: "lrt_str_ends_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    StrContains => { sym: "lrt_str_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    StrIndexOf => { sym: "lrt_str_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrLastIndexOf => { sym: "lrt_str_last_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrTrim => { sym: "lrt_str_trim", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrTrimStart => { sym: "lrt_str_trim_start", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrTrimEnd => { sym: "lrt_str_trim_end", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrSplit => { sym: "lrt_str_split", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrReplace => { sym: "lrt_str_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrJoin => { sym: "lrt_str_join", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrRepeat => { sym: "lrt_str_repeat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrToAsciiLower => { sym: "lrt_str_to_ascii_lower", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrToAsciiUpper => { sym: "lrt_str_to_ascii_upper", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrScalars => { sym: "lrt_str_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrFromScalars => { sym: "lrt_str_from_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    StrAt => { sym: "lrt_str_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesFromArray => { sym: "lrt_bytes_from_array", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesConcatAll => { sym: "lrt_bytes_concat_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesSliceUtf8 => { sym: "lrt_bytes_slice_utf8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesToHex => { sym: "lrt_bytes_to_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    BytesFromHex => { sym: "lrt_bytes_from_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    EncodeUtf8 => { sym: "lrt_encode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    DecodeUtf8 => { sym: "lrt_decode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },

    // Shape & tag registration
    RegisterShape => { sym: "lrt_register_shape", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    RegisterTag => { sym: "lrt_register_tag", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Arrays, float arrays, tuples, records, maps & sums
    ArrayNew => { sym: "lrt_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    ArrayWithCapacity => { sym: "lrt_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    ArrayGet => { sym: "lrt_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint },
    ArrayGetProved => { sym: "lrt_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    ArraySet => { sym: "lrt_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint },
    ArraySetProved => { sym: "lrt_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc },
    F64ArrayNew => { sym: "lrt_f64_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    F64ArrayWithCapacity => { sym: "lrt_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    F64ArrayPush => { sym: "lrt_f64_array_push", takes_rt: true, params: [I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64ArrayLen, inline: None },
    F64ArrayGet => { sym: "lrt_f64_array_get", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    F64ArrayGetProved => { sym: "lrt_f64_array_get_proved", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    F64ArraySet => { sym: "lrt_f64_array_set", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64Array, inline: ColdSafepoint },
    F64ArraySetProved => { sym: "lrt_f64_array_set_proved", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: WriteF64Array, inline: FastNoAlloc },
    Raw64ArrayNew => { sym: "lrt_raw64_array", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Raw64ArrayWithCapacity => { sym: "lrt_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Raw64ArrayPush => { sym: "lrt_raw64_array_push", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None },
    Raw64ArrayGet => { sym: "lrt_raw64_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    Raw64ArrayGetProved => { sym: "lrt_raw64_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    Raw64ArraySet => { sym: "lrt_raw64_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint },
    Raw64ArraySetProved => { sym: "lrt_raw64_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc },
    RecordGetF64 => { sym: "lrt_record_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    RecordSetF64 => { sym: "lrt_record_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint },
    Tuple1 => { sym: "lrt_tuple1", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tuple2 => { sym: "lrt_tuple2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tuple3 => { sym: "lrt_tuple3", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tuple4 => { sym: "lrt_tuple4", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    TupleNew => { sym: "lrt_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Record0 => { sym: "lrt_record0", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Record1 => { sym: "lrt_record1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Record2 => { sym: "lrt_record2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Record3 => { sym: "lrt_record3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Record4 => { sym: "lrt_record4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    RecordNew => { sym: "lrt_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    RecordGet => { sym: "lrt_record_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint },
    RecordSet => { sym: "lrt_record_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint },
    MapNew => { sym: "lrt_map", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    ArrayPop => { sym: "lrt_array_pop", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None },
    ArraySwap => { sym: "lrt_array_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None },
    ArrayReverse => { sym: "lrt_array_reverse", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None },
    ArraySort => { sym: "lrt_array_sort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None },
    MapReplace => { sym: "lrt_map_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    MapRemove => { sym: "lrt_map_remove", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    MapPopEntry => { sym: "lrt_map_pop_entry", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    MapContains => { sym: "lrt_map_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    MapKeys => { sym: "lrt_map_keys", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MapEntries => { sym: "lrt_map_entries", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Tag1 => { sym: "lrt_tag1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tag2 => { sym: "lrt_tag2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tag3 => { sym: "lrt_tag3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    Tag4 => { sym: "lrt_tag4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    TagNNew => { sym: "lrt_tag_n_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    IsTagId => { sym: "lrt_is_tag_id", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },

    // Generic indexing, slicing, cloning
    Append => { sym: "lrt_append", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None },
    Store => { sym: "lrt_store", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    Load => { sym: "lrt_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: FastHotFallback },
    IterAt => { sym: "lrt_iter_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    MapKeyAt => { sym: "lrt_map_key_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    SafeLoad => { sym: "lrt_safe_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Slice => { sym: "lrt_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    SafeSlice => { sym: "lrt_safe_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    SafeMember => { sym: "lrt_safe_member", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },
    Clone => { sym: "lrt_clone", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None },

    // Closures
    Closure => { sym: "lrt_closure", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },
    ClosureAddress => { sym: "lrt_closure_address", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ClosureEnvironment => { sym: "lrt_closure_environment", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },

    // Dynamic effect handlers & one-shot delimited continuations (`ctl`)
    HandlerPushFn => { sym: "lrt_handler_push_fn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None },
    HandlerPushFnFrame => { sym: "lrt_handler_push_fn_frame", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    HandlerPop => { sym: "lrt_handler_pop", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    HandlerEnterFn => { sym: "lrt_handler_enter_fn", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    HandlerLeaveFn => { sym: "lrt_handler_leave_fn", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    CallFnHandler0 => { sym: "lrt_call_fn_handler0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    CallFnHandler1 => { sym: "lrt_call_fn_handler1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    CallFnHandler2 => { sym: "lrt_call_fn_handler2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    WithCtl => { sym: "lrt_with_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    WithCtlFast => { sym: "lrt_with_ctl_fast", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    PerformCtl => { sym: "lrt_perform_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    PerformCtl0 => { sym: "lrt_perform_ctl0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    PerformCtl1 => { sym: "lrt_perform_ctl1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    PerformCtl2 => { sym: "lrt_perform_ctl2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ResumeCtl => { sym: "lrt_resume_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    AbortCtl => { sym: "lrt_abort_ctl", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },

    // `derive` copy-on-write drafts
    DraftBegin => { sym: "lrt_draft_begin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    DraftRead => { sym: "lrt_draft_read", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    DraftCommit => { sym: "lrt_draft_commit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    DraftAbort => { sym: "lrt_draft_abort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },

    // Native test runner support
    TestIndex => { sym: "lrt_test_index", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None },

    // FFI handle identity comparison
    FfiSameHandle => { sym: "lrt_ffi_same_handle", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },

    // Zero-GC system programming (`std/sys`) manual buffers, bump arenas, bitops, and raw fd I/O
    SysBufAlloc => { sym: "lrt_sys_buf_alloc", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufAllocF64 => { sym: "lrt_sys_buf_alloc_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufFree => { sym: "lrt_sys_buf_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufLen => { sym: "lrt_sys_buf_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    SysBufGet => { sym: "lrt_sys_buf_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysBufSet => { sym: "lrt_sys_buf_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufGetF64 => { sym: "lrt_sys_buf_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc },
    SysBufSetF64 => { sym: "lrt_sys_buf_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: FastNoAlloc },
    SysBufGetWord => { sym: "lrt_sys_buf_get_word", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysBufGetWordF64 => { sym: "lrt_sys_buf_get_word_f64", takes_rt: true, params: [I64, I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysBufSetWord => { sym: "lrt_sys_buf_set_word", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufFill => { sym: "lrt_sys_buf_fill", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufFillF64 => { sym: "lrt_sys_buf_fill_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufCopyFrom => { sym: "lrt_sys_buf_copy_from", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufCopyWithin => { sym: "lrt_sys_buf_copy_within", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufEqual => { sym: "lrt_sys_buf_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysBufResize => { sym: "lrt_sys_buf_resize", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysBufResizeF64 => { sym: "lrt_sys_buf_resize_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysArenaNew => { sym: "lrt_sys_arena_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysArenaUsed => { sym: "lrt_sys_arena_used", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysArenaCap => { sym: "lrt_sys_arena_cap", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysArenaFree => { sym: "lrt_sys_arena_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysWriteBuf => { sym: "lrt_sys_write_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysReadBuf => { sym: "lrt_sys_read_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysFdOpen => { sym: "lrt_sys_fd_open", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysFdClose => { sym: "lrt_sys_fd_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysFdPoll => { sym: "lrt_sys_fd_poll", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysFdIoctl => { sym: "lrt_sys_fd_ioctl", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SysClzU32 => { sym: "lrt_sys_clz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysCtzU32 => { sym: "lrt_sys_ctz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysPopcountU32 => { sym: "lrt_sys_popcount_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    SysExit => { sym: "lrt_sys_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Networking host primitives (`std/net`)
    NetDnsResolve => { sym: "lrt_net_dns_resolve", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpConnect => { sym: "lrt_net_tcp_connect", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpListen => { sym: "lrt_net_tcp_listen", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpAccept => { sym: "lrt_net_tcp_accept", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpRead => { sym: "lrt_net_tcp_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpWrite => { sym: "lrt_net_tcp_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetTcpClose => { sym: "lrt_net_tcp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    NetTcpListenerClose => { sym: "lrt_net_tcp_listener_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    NetTcpLocalAddr => { sym: "lrt_net_tcp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetUdpBind => { sym: "lrt_net_udp_bind", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetUdpSendTo => { sym: "lrt_net_udp_send_to", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetUdpRecvFrom => { sym: "lrt_net_udp_recv_from", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    NetUdpClose => { sym: "lrt_net_udp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    NetUdpLocalAddr => { sym: "lrt_net_udp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },

    // Lexical bump-arena boundaries (`FLAG_NON_GC | FLAG_ARENA`) & cross-frame OOM unwind
    ArenaScopeEnter => { sym: "lrt_arena_scope_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaFixedEnter => { sym: "lrt_arena_fixed_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaScopedEnter => { sym: "lrt_arena_scoped_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaScopeExit => { sym: "lrt_arena_scope_exit", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaScopeAbort => { sym: "lrt_arena_scope_abort", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaCurrent => { sym: "lrt_arena_current", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None },
    ArenaInRegionEnter => { sym: "lrt_arena_in_region_enter", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaInRegionExit => { sym: "lrt_arena_in_region_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaTakeOom => { sym: "lrt_arena_take_oom", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArenaArrayNew => { sym: "lrt_arena_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaArrayWithCapacity => { sym: "lrt_arena_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaF64ArrayNew => { sym: "lrt_arena_f64_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaF64ArrayWithCapacity => { sym: "lrt_arena_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaRaw64ArrayNew => { sym: "lrt_arena_raw64_array_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaRaw64ArrayWithCapacity => { sym: "lrt_arena_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaRecordNew => { sym: "lrt_arena_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaTupleNew => { sym: "lrt_arena_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    ArenaTagNew => { sym: "lrt_arena_tag_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None },
    SretCopy => { sym: "lrt_sret_copy", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    NogcToGc => { sym: "lrt_nogc_to_gc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    OutBufRead => { sym: "lrt_out_buf_read", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Disjoint zero-copy array splitting (`Array::with_split_mut`)
    ArraySplitView => { sym: "lrt_array_split_view", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ArraySplitCommit => { sym: "lrt_array_split_commit", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Hardware atomics (`std/sys::Atomic`)
    SyncFence => { sym: "lrt_sync_fence", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicInitStack => { sym: "lrt_atomic_init_stack", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicAlloc => { sym: "lrt_atomic_alloc", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicFree => { sym: "lrt_atomic_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicLoad => { sym: "lrt_atomic_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicStore => { sym: "lrt_atomic_store", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicSwap => { sym: "lrt_atomic_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicFetchAdd => { sym: "lrt_atomic_fetch_add", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicFetchSub => { sym: "lrt_atomic_fetch_sub", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicCas => { sym: "lrt_atomic_cas", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    AtomicFence => { sym: "lrt_atomic_fence", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Fork-join data parallelism (`std/par`)
    ParAvailable => { sym: "lrt_par_available", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ParJoin => { sym: "lrt_par_join", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },

    // Synchronization primitives (`std/sync`: Mutex & bounded Channel)
    MutexNew => { sym: "lrt_mutex_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    MutexLock => { sym: "lrt_mutex_lock", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    MutexTryLock => { sym: "lrt_mutex_try_lock", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    MutexUnlock => { sym: "lrt_mutex_unlock", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    MutexSet => { sym: "lrt_mutex_set", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    MutexFree => { sym: "lrt_mutex_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ChanNew => { sym: "lrt_chan_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ChanSend => { sym: "lrt_chan_send", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ChanRecv => { sym: "lrt_chan_recv", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ChanCloseTx => { sym: "lrt_chan_close_tx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ChanCloseRx => { sym: "lrt_chan_close_rx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Lock-free RCU atomic snapshot cell (`std/sync::SharedCell`, `@gc` required)
    SharedCellNew => { sym: "lrt_shared_cell_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None },
    SharedCellLoad => { sym: "lrt_shared_cell_load", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SharedCellStore => { sym: "lrt_shared_cell_store", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    SharedCellCas => { sym: "lrt_shared_cell_cas", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },

    // Structured M:N fiber concurrency & deterministic virtual-time scheduler (`std/conc`)
    ConcSimEnter => { sym: "lrt_conc_sim_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcSimExit => { sym: "lrt_conc_sim_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcHostEnter => { sym: "lrt_conc_host_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcHostExit => { sym: "lrt_conc_host_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcClockMs => { sym: "lrt_conc_clock_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcClockNs => { sym: "lrt_conc_clock_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcSleepMs => { sym: "lrt_conc_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ConcYield => { sym: "lrt_conc_yield", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ConcScopeEnter => { sym: "lrt_conc_scope_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcScopeExit => { sym: "lrt_conc_scope_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    ConcSpawn => { sym: "lrt_conc_spawn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ConcJoin => { sym: "lrt_conc_join", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    ConcRace => { sym: "lrt_conc_race", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },
    ConcBlocking => { sym: "lrt_conc_blocking", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None },

    // Zero-copy asynchronous I/O ring (`std/ring`, `@no(gc)` & `@no(alloc)` compatible)
    RingSubmitRead => { sym: "lrt_ring_submit_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    RingSubmitWrite => { sym: "lrt_ring_submit_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    RingWait => { sym: "lrt_ring_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None },
    RingFinish => { sym: "lrt_ring_finish", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
    RingCancel => { sym: "lrt_ring_cancel", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None },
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
