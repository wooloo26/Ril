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
    pub core_rt: bool,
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
                core_rt: $core_rt:expr $(,)?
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
                            core_rt: $core_rt,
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

            /// Returns `true` if this runtime symbol is provided by the zero-GC `lang-rt-core` archive.
            pub const fn is_core_rt(self) -> bool {
                self.meta().core_rt
            }

            /// Returns `true` if this zero-GC runtime op requires an OS host (forbidden in `--freestanding`).
            pub const fn is_os_host(self) -> bool {
                matches!(
                    self,
                    Self::TimeNowNs
                        | Self::TimeNowMs
                        | Self::TimeUnixNs
                        | Self::TimeUnixMs
                        | Self::TimeLocalOffsetSec
                        | Self::TimeSleepMs
                        | Self::Print
                        | Self::Eprint
                        | Self::ParseF64Raw
                        | Self::ParseF32Raw
                        | Self::SysFormatF64
                        | Self::SysFormatF32
                        | Self::SysWriteBuf
                        | Self::SysReadBuf
                        | Self::SysFdOpen
                        | Self::SysFdClose
                        | Self::SysFdPoll
                        | Self::SysFdSetNonblocking
                        | Self::SysFdPollMany
                        | Self::SysFdIoctl
                        | Self::SysFdSync
                        | Self::SysFdDatasync
                        | Self::SysFdIoctlBytes
                        | Self::SysFdSeek
                        | Self::SysFdReadAt
                        | Self::SysFdWriteAt
                        | Self::SysFdTruncate
                        | Self::SysFdSize
                        | Self::SysMmapFd
                        | Self::SysMunmap
                        | Self::SysMmapLen
                        | Self::SysMmapReadInto
                        | Self::SysMmapWriteFrom
                        | Self::SysRandomFill
                        | Self::SysExit
                        | Self::AtomicAlloc8
                        | Self::AtomicAlloc32
                        | Self::AtomicAlloc64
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
                        | Self::AioSubmitRead
                        | Self::AioSubmitWrite
                        | Self::AioWait
                        | Self::AioFinish
                        | Self::AioCancel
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
    Create => { sym: "lrt_create", takes_rt: false, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    Finish => { sym: "lrt_finish", takes_rt: true, params: [I64], ret: I32, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },

    // Cleanup & GC barriers
    CleanupEnter => { sym: "lrt_cleanup_enter", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    CleanupLeave => { sym: "lrt_cleanup_leave", takes_rt: true, params: [], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    WriteBarrier => { sym: "lrt_write_barrier", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: false },

    // Literals & raw float primitives
    IntLiteral => { sym: "lrt_int_literal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    F64Literal => { sym: "lrt_f64_literal", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    F64Unbox => { sym: "lrt_f64_unbox", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    BoxU64 => { sym: "lrt_box_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    UnboxU64 => { sym: "lrt_unbox_u64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: false },
    BoxI64 => { sym: "lrt_box_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    UnboxI64 => { sym: "lrt_unbox_i64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: false },
    ToF64Raw => { sym: "lrt_to_f64_raw", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    ToF32Raw => { sym: "lrt_to_f32_raw", takes_rt: true, params: [I64], ret: F32, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    F64RemRaw => { sym: "lrt_f64_rem_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    F32RemRaw => { sym: "lrt_f32_rem_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathRoundRaw => { sym: "lrt_math_round_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathPowRaw => { sym: "lrt_math_pow_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathExpRaw => { sym: "lrt_math_exp_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLnRaw => { sym: "lrt_math_ln_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathSinRaw => { sym: "lrt_math_sin_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathCosRaw => { sym: "lrt_math_cos_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathTanRaw => { sym: "lrt_math_tan_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAtan2Raw => { sym: "lrt_math_atan2_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAsinRaw => { sym: "lrt_math_asin_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAcosRaw => { sym: "lrt_math_acos_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAtanRaw => { sym: "lrt_math_atan_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLog2Raw => { sym: "lrt_math_log2_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLog10Raw => { sym: "lrt_math_log10_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathHypotRaw => { sym: "lrt_math_hypot_raw", takes_rt: true, params: [F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathSinhRaw => { sym: "lrt_math_sinh_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathCoshRaw => { sym: "lrt_math_cosh_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathTanhRaw => { sym: "lrt_math_tanh_raw", takes_rt: true, params: [F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathFmaRaw => { sym: "lrt_math_fma_raw", takes_rt: true, params: [F64, F64, F64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathRoundF32Raw => { sym: "lrt_math_round_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathPowF32Raw => { sym: "lrt_math_pow_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathExpF32Raw => { sym: "lrt_math_exp_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLnF32Raw => { sym: "lrt_math_ln_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathSinF32Raw => { sym: "lrt_math_sin_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathCosF32Raw => { sym: "lrt_math_cos_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathTanF32Raw => { sym: "lrt_math_tan_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAtan2F32Raw => { sym: "lrt_math_atan2_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAsinF32Raw => { sym: "lrt_math_asin_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAcosF32Raw => { sym: "lrt_math_acos_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathAtanF32Raw => { sym: "lrt_math_atan_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLog2F32Raw => { sym: "lrt_math_log2_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathLog10F32Raw => { sym: "lrt_math_log10_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathHypotF32Raw => { sym: "lrt_math_hypot_f32_raw", takes_rt: true, params: [F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathSinhF32Raw => { sym: "lrt_math_sinh_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathCoshF32Raw => { sym: "lrt_math_cosh_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathTanhF32Raw => { sym: "lrt_math_tanh_f32_raw", takes_rt: true, params: [F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    MathFmaF32Raw => { sym: "lrt_math_fma_f32_raw", takes_rt: true, params: [F32, F32, F32], ret: F32, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    StringLit => { sym: "lrt_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    BytesLit => { sym: "lrt_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    StaticString => { sym: "lrt_static_string", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    StaticBytes => { sym: "lrt_static_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },

    // Arithmetic, bitwise & comparison
    IntAdd => { sym: "lrt_int_add", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntSub => { sym: "lrt_int_sub", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntMul => { sym: "lrt_int_mul", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntDiv => { sym: "lrt_int_div", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntRem => { sym: "lrt_int_rem", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntAnd => { sym: "lrt_int_and", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntOr => { sym: "lrt_int_or", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntXor => { sym: "lrt_int_xor", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntShl => { sym: "lrt_int_shl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    IntShr => { sym: "lrt_int_shr", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Equal => { sym: "lrt_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    NotEqual => { sym: "lrt_not_equal", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Lt => { sym: "lrt_lt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Le => { sym: "lrt_le", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Gt => { sym: "lrt_gt", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Ge => { sym: "lrt_ge", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Neg => { sym: "lrt_neg", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Not => { sym: "lrt_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    BitNot => { sym: "lrt_bit_not", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },

    // Time, stdio, env, fs, process
    TimeNowMs => { sym: "lrt_time_now_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    TimeNowNs => { sym: "lrt_time_now_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    TimeUnixMs => { sym: "lrt_time_unix_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    TimeUnixNs => { sym: "lrt_time_unix_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    TimeLocalOffsetSec => { sym: "lrt_time_local_offset_sec", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    TimeSleepMs => { sym: "lrt_time_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: TIME, core_rt: true },
    Eprint => { sym: "lrt_eprint", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO, core_rt: true },
    ReadStdinBytes => { sym: "lrt_read_stdin_bytes", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, core_rt: false },
    ReadStdinLine => { sym: "lrt_read_stdin_line", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, core_rt: false },
    ReadStdinExact => { sym: "lrt_read_stdin_exact", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: STDIO, core_rt: false },
    EnvArgs => { sym: "lrt_env_args", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvVar => { sym: "lrt_env_var", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvVars => { sym: "lrt_env_vars", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvCurrentDir => { sym: "lrt_env_current_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvTempDir => { sym: "lrt_env_temp_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvHomeDir => { sym: "lrt_env_home_dir", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    EnvExecutablePath => { sym: "lrt_env_executable_path", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsReadBytes => { sym: "lrt_fs_read_bytes", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsWriteBytes => { sym: "lrt_fs_write_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsReadDir => { sym: "lrt_fs_read_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsMetadata => { sym: "lrt_fs_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsCanonicalize => { sym: "lrt_fs_canonicalize", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsCreateDirAll => { sym: "lrt_fs_create_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsRemoveFile => { sym: "lrt_fs_remove_file", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsRemoveDirAll => { sym: "lrt_fs_remove_dir_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsRename => { sym: "lrt_fs_rename", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsMakeTempDir => { sym: "lrt_fs_make_temp_dir", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsReadLink => { sym: "lrt_fs_read_link", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsSymlink => { sym: "lrt_fs_symlink", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsSync => { sym: "lrt_fs_sync", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsSetMode => { sym: "lrt_fs_set_mode", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsSymlinkMetadata => { sym: "lrt_fs_symlink_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileOpen => { sym: "lrt_fs_file_open", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileReadChunk => { sym: "lrt_fs_file_read_chunk", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileReadAt => { sym: "lrt_fs_file_read_at", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileWriteChunk => { sym: "lrt_fs_file_write_chunk", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileWriteAt => { sym: "lrt_fs_file_write_at", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileSeek => { sym: "lrt_fs_file_seek", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileSetLen => { sym: "lrt_fs_file_set_len", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileFlush => { sym: "lrt_fs_file_flush", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileSync => { sym: "lrt_fs_file_sync", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileMetadata => { sym: "lrt_fs_file_metadata", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    FsFileClose => { sym: "lrt_fs_file_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcRun => { sym: "lrt_proc_run", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcExit => { sym: "lrt_proc_exit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcSpawn => { sym: "lrt_proc_spawn", takes_rt: true, params: [I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcWait => { sym: "lrt_proc_wait", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcTryWait => { sym: "lrt_proc_try_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcKill => { sym: "lrt_proc_kill", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcSpawnPiped => { sym: "lrt_proc_spawn_piped", takes_rt: true, params: [I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcExec => { sym: "lrt_proc_exec", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: false },
    ProcSignalEnter => { sym: "lrt_proc_signal_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ProcSignalWait => { sym: "lrt_proc_signal_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ProcSignalExit => { sym: "lrt_proc_signal_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },

    // Numeric & Math
    ToF64 => { sym: "lrt_to_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    ToF32 => { sym: "lrt_to_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    Trunc => { sym: "lrt_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    ParseF64 => { sym: "lrt_parse_f64", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    ParseF32 => { sym: "lrt_parse_f32", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    ParseF64Raw => { sym: "lrt_parse_f64_raw", takes_rt: true, params: [I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    ParseF32Raw => { sym: "lrt_parse_f32_raw", takes_rt: true, params: [I64], ret: F32, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: MATH_FMT, core_rt: true },
    ParseIntRadix => { sym: "lrt_parse_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    FormatIntRadix => { sym: "lrt_format_int_radix", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathFloor => { sym: "lrt_math_floor", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathCeil => { sym: "lrt_math_ceil", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathRound => { sym: "lrt_math_round", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathTrunc => { sym: "lrt_math_trunc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathSqrt => { sym: "lrt_math_sqrt", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathPow => { sym: "lrt_math_pow", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathExp => { sym: "lrt_math_exp", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathLn => { sym: "lrt_math_ln", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathSin => { sym: "lrt_math_sin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathCos => { sym: "lrt_math_cos", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathTan => { sym: "lrt_math_tan", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },
    MathAtan2 => { sym: "lrt_math_atan2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: MATH_FMT, core_rt: false },

    // Core I/O, panic, strings & bytes
    Print => { sym: "lrt_print", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STDIO, core_rt: true },
    Panic => { sym: "lrt_panic", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    PanicTake => { sym: "lrt_panic_take", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    Len => { sym: "lrt_len", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    Inspect => { sym: "lrt_inspect", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    InspectTyped => { sym: "lrt_inspect_typed", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Text => { sym: "lrt_text", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    Concat => { sym: "lrt_concat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    ConcatMany => { sym: "lrt_concat_many", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrStartsWith => { sym: "lrt_str_starts_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    StrEndsWith => { sym: "lrt_str_ends_with", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    StrContains => { sym: "lrt_str_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    StrIndexOf => { sym: "lrt_str_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrLastIndexOf => { sym: "lrt_str_last_index_of", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrIndexOfRaw => { sym: "lrt_str_index_of_raw", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    StrLastIndexOfRaw => { sym: "lrt_str_last_index_of_raw", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    StrTrim => { sym: "lrt_str_trim", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrTrimStart => { sym: "lrt_str_trim_start", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrTrimEnd => { sym: "lrt_str_trim_end", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrSplit => { sym: "lrt_str_split", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrReplace => { sym: "lrt_str_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrJoin => { sym: "lrt_str_join", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrRepeat => { sym: "lrt_str_repeat", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrToAsciiLower => { sym: "lrt_str_to_ascii_lower", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrToAsciiUpper => { sym: "lrt_str_to_ascii_upper", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrScalars => { sym: "lrt_str_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrFromScalars => { sym: "lrt_str_from_scalars", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    StrAt => { sym: "lrt_str_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    BytesEq => { sym: "lrt_bytes_eq", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    BytesCmp => { sym: "lrt_bytes_cmp", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: STR_BYTES, core_rt: true },
    BytesFromArray => { sym: "lrt_bytes_from_array", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesFromU8 => { sym: "lrt_bytes_from_u8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesCopySlice => { sym: "lrt_bytes_copy_slice", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArray, inline: None, feat: STR_BYTES, core_rt: true },
    BytesFromSlice => { sym: "lrt_bytes_from_slice", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesExtendSlice => { sym: "lrt_bytes_extend_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: STR_BYTES, core_rt: false },
    BytesExtendStr => { sym: "lrt_bytes_extend_str", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: STR_BYTES, core_rt: false },
    BytesConcatAll => { sym: "lrt_bytes_concat_all", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesSliceUtf8 => { sym: "lrt_bytes_slice_utf8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesToHex => { sym: "lrt_bytes_to_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    BytesFromHex => { sym: "lrt_bytes_from_hex", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    EncodeUtf8 => { sym: "lrt_encode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },
    DecodeUtf8 => { sym: "lrt_decode_utf8", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: STR_BYTES, core_rt: false },

    // Shape & tag registration
    RegisterShape => { sym: "lrt_register_shape", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    RegisterTag => { sym: "lrt_register_tag", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },

    // Arrays, float arrays, tuples, records, maps & sums
    ArrayNew => { sym: "lrt_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    ArrayWithCapacity => { sym: "lrt_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    ArrayGet => { sym: "lrt_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    ArrayGetProved => { sym: "lrt_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    ArraySet => { sym: "lrt_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    ArraySetProved => { sym: "lrt_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    F64ArrayNew => { sym: "lrt_f64_array", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    F64ArrayWithCapacity => { sym: "lrt_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    F64ArrayPush => { sym: "lrt_f64_array_push", takes_rt: true, params: [I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64ArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    F64ArrayGet => { sym: "lrt_f64_array_get", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    F64ArrayGetProved => { sym: "lrt_f64_array_get_proved", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    F64ArraySet => { sym: "lrt_f64_array_set", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteF64Array, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    F64ArraySetProved => { sym: "lrt_f64_array_set_proved", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: WriteF64Array, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    Raw64ArrayNew => { sym: "lrt_raw64_array", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Raw64ArrayWithCapacity => { sym: "lrt_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Raw64ArrayPush => { sym: "lrt_raw64_array_push", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    Raw64ArrayGet => { sym: "lrt_raw64_array_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    Raw64ArrayGetProved => { sym: "lrt_raw64_array_get_proved", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    Raw64ArraySet => { sym: "lrt_raw64_array_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArray, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    Raw64ArraySetProved => { sym: "lrt_raw64_array_set_proved", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    RecordGetF64 => { sym: "lrt_record_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: false, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },
    RecordSetF64 => { sym: "lrt_record_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    Tuple1 => { sym: "lrt_tuple1", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tuple2 => { sym: "lrt_tuple2", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tuple3 => { sym: "lrt_tuple3", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tuple4 => { sym: "lrt_tuple4", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    TupleNew => { sym: "lrt_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Record0 => { sym: "lrt_record0", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Record1 => { sym: "lrt_record1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Record2 => { sym: "lrt_record2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Record3 => { sym: "lrt_record3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Record4 => { sym: "lrt_record4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    RecordNew => { sym: "lrt_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    RecordGet => { sym: "lrt_record_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    RecordSet => { sym: "lrt_record_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteRecord, inline: ColdSafepoint, feat: COLLECTIONS, core_rt: true },
    MapNew => { sym: "lrt_map", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    MapWithCapacity => { sym: "lrt_map_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    ArrayPop => { sym: "lrt_array_pop", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: false },
    ArrayTruncate => { sym: "lrt_array_truncate", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    ArraySwap => { sym: "lrt_array_swap", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    ArrayReverse => { sym: "lrt_array_reverse", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    ArraySort => { sym: "lrt_array_sort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    MapReplace => { sym: "lrt_map_replace", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: false },
    MapRemove => { sym: "lrt_map_remove", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: false },
    MapPopEntry => { sym: "lrt_map_pop_entry", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: false },
    MapContains => { sym: "lrt_map_contains", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    MapKeys => { sym: "lrt_map_keys", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    MapEntries => { sym: "lrt_map_entries", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tag1 => { sym: "lrt_tag1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tag2 => { sym: "lrt_tag2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tag3 => { sym: "lrt_tag3", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Tag4 => { sym: "lrt_tag4", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    TagNNew => { sym: "lrt_tag_n_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    IsTagId => { sym: "lrt_is_tag_id", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: COLLECTIONS, core_rt: true },

    // Generic indexing, slicing, cloning
    Append => { sym: "lrt_append", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: WriteArrayLen, inline: None, feat: COLLECTIONS, core_rt: true },
    Store => { sym: "lrt_store", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: true },
    Load => { sym: "lrt_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: FastHotFallback, feat: COLLECTIONS, core_rt: true },
    IterAt => { sym: "lrt_iter_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    MapKeyAt => { sym: "lrt_map_key_at", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    SafeLoad => { sym: "lrt_safe_load", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Slice => { sym: "lrt_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    SafeSlice => { sym: "lrt_safe_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    SafeMember => { sym: "lrt_safe_member", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },
    Clone => { sym: "lrt_clone", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: Pure, inline: None, feat: COLLECTIONS, core_rt: false },

    // Closures
    Closure => { sym: "lrt_closure", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: Pure, inline: None, feat: CORE, core_rt: false },
    ClosureAddress => { sym: "lrt_closure_address", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: false },
    ClosureEnvironment => { sym: "lrt_closure_environment", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: false },

    // Dynamic effect handlers & one-shot delimited continuations (`ctl`)
    HandlerPushFn => { sym: "lrt_handler_push_fn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    HandlerPushFnFrame => { sym: "lrt_handler_push_fn_frame", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    HandlerPop => { sym: "lrt_handler_pop", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    HandlerEnterFn => { sym: "lrt_handler_enter_fn", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    HandlerLeaveFn => { sym: "lrt_handler_leave_fn", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    CallFnHandler0 => { sym: "lrt_call_fn_handler0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    CallFnHandler1 => { sym: "lrt_call_fn_handler1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    CallFnHandler2 => { sym: "lrt_call_fn_handler2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    WithCtl => { sym: "lrt_with_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    WithCtlFast => { sym: "lrt_with_ctl_fast", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    PerformCtl => { sym: "lrt_perform_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    PerformCtl0 => { sym: "lrt_perform_ctl0", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    PerformCtl1 => { sym: "lrt_perform_ctl1", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    PerformCtl2 => { sym: "lrt_perform_ctl2", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    ResumeCtl => { sym: "lrt_resume_ctl", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },
    AbortCtl => { sym: "lrt_abort_ctl", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CTL, core_rt: false },

    // `derive` copy-on-write drafts
    DraftBegin => { sym: "lrt_draft_begin", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, core_rt: false },
    DraftRead => { sym: "lrt_draft_read", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, core_rt: false },
    DraftCommit => { sym: "lrt_draft_commit", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, core_rt: false },
    DraftAbort => { sym: "lrt_draft_abort", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: DERIVE, core_rt: false },

    // Native test runner support
    TestIndex => { sym: "lrt_test_index", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },

    // FFI handle identity comparison
    FfiSameHandle => { sym: "lrt_ffi_same_handle", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: FFI, core_rt: true },

    // Zero-GC system programming (`std/sys`) manual buffers, bump arenas, bitops, and raw fd I/O
    SysBufAlloc => { sym: "lrt_sys_buf_alloc", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufAllocF64 => { sym: "lrt_sys_buf_alloc_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufFree => { sym: "lrt_sys_buf_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufLen => { sym: "lrt_sys_buf_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF, core_rt: true },
    SysBufGet => { sym: "lrt_sys_buf_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufSet => { sym: "lrt_sys_buf_set", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufGetF64 => { sym: "lrt_sys_buf_get_f64", takes_rt: true, params: [I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: FastNoAlloc, feat: SYS_BUF, core_rt: true },
    SysBufSetF64 => { sym: "lrt_sys_buf_set_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: FastNoAlloc, feat: SYS_BUF, core_rt: true },
    SysBufGetWord => { sym: "lrt_sys_buf_get_word", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufGetWordF64 => { sym: "lrt_sys_buf_get_word_f64", takes_rt: true, params: [I64, I64, I64], ret: F64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufSetWord => { sym: "lrt_sys_buf_set_word", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufFill => { sym: "lrt_sys_buf_fill", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufFillF64 => { sym: "lrt_sys_buf_fill_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufCopyFrom => { sym: "lrt_sys_buf_copy_from", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufCopyWithin => { sym: "lrt_sys_buf_copy_within", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufEqual => { sym: "lrt_sys_buf_equal", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufResize => { sym: "lrt_sys_buf_resize", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufResizeF64 => { sym: "lrt_sys_buf_resize_f64", takes_rt: true, params: [I64, I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufSplitView => { sym: "lrt_sys_buf_split_view", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysBufSplitCommit => { sym: "lrt_sys_buf_split_commit", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },
    SysArenaNew => { sym: "lrt_sys_arena_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    SysArenaUsed => { sym: "lrt_sys_arena_used", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    SysArenaCap => { sym: "lrt_sys_arena_cap", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    SysArenaFree => { sym: "lrt_sys_arena_free", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    SysWriteBuf => { sym: "lrt_sys_write_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysReadBuf => { sym: "lrt_sys_read_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdOpen => { sym: "lrt_sys_fd_open", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdClose => { sym: "lrt_sys_fd_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdPoll => { sym: "lrt_sys_fd_poll", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdSetNonblocking => { sym: "lrt_sys_fd_set_nonblocking", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdPollMany => { sym: "lrt_sys_fd_poll_many", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdIoctl => { sym: "lrt_sys_fd_ioctl", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdSync => { sym: "lrt_sys_fd_sync", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdDatasync => { sym: "lrt_sys_fd_datasync", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdIoctlBytes => { sym: "lrt_sys_fd_ioctl_bytes", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdSeek => { sym: "lrt_sys_fd_seek", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdReadAt => { sym: "lrt_sys_fd_read_at", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdWriteAt => { sym: "lrt_sys_fd_write_at", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdTruncate => { sym: "lrt_sys_fd_truncate", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysFdSize => { sym: "lrt_sys_fd_size", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysMmapFd => { sym: "lrt_sys_mmap_fd", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysMunmap => { sym: "lrt_sys_munmap", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysMmapLen => { sym: "lrt_sys_mmap_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: OS_HOST, core_rt: true },
    SysMmapReadInto => { sym: "lrt_sys_mmap_read_into", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysMmapWriteFrom => { sym: "lrt_sys_mmap_write_from", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysRandomFill => { sym: "lrt_sys_random_fill", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },
    SysStrCopyBytes => { sym: "lrt_sys_str_copy_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: None, feat: STR_BYTES, core_rt: true },
    SysFormatF64 => { sym: "lrt_sys_format_f64", takes_rt: true, params: [I64, F64], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: None, feat: MATH_FMT, core_rt: true },
    SysFormatF32 => { sym: "lrt_sys_format_f32", takes_rt: true, params: [I64, F32], ret: I64, nounwind: true, may_alloc: false, mem: WriteArray, inline: None, feat: MATH_FMT, core_rt: true },
    SysClzU32 => { sym: "lrt_sys_clz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    SysCtzU32 => { sym: "lrt_sys_ctz_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    SysPopcountU32 => { sym: "lrt_sys_popcount_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: CORE, core_rt: true },
    SysExit => { sym: "lrt_sys_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: OS_HOST, core_rt: true },

    // Networking host primitives (`std/net`)
    NetDnsResolve => { sym: "lrt_net_dns_resolve", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpConnect => { sym: "lrt_net_tcp_connect", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpListen => { sym: "lrt_net_tcp_listen", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpAccept => { sym: "lrt_net_tcp_accept", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpRead => { sym: "lrt_net_tcp_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpWrite => { sym: "lrt_net_tcp_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpClose => { sym: "lrt_net_tcp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpListenerClose => { sym: "lrt_net_tcp_listener_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpLocalAddr => { sym: "lrt_net_tcp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUdpBind => { sym: "lrt_net_udp_bind", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUdpSendTo => { sym: "lrt_net_udp_send_to", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUdpRecvFrom => { sym: "lrt_net_udp_recv_from", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUdpClose => { sym: "lrt_net_udp_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUdpLocalAddr => { sym: "lrt_net_udp_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpListenOpts => { sym: "lrt_net_tcp_listen_opts", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpSetOptions => { sym: "lrt_net_tcp_set_options", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpIntoFd => { sym: "lrt_net_tcp_into_fd", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpReadBuf => { sym: "lrt_net_tcp_read_buf", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpWriteSlice => { sym: "lrt_net_tcp_write_slice", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpSplit => { sym: "lrt_net_tcp_split", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpReunite => { sym: "lrt_net_tcp_reunite", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpShutdown => { sym: "lrt_net_tcp_shutdown", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpCloseReader => { sym: "lrt_net_tcp_close_reader", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpCloseWriter => { sym: "lrt_net_tcp_close_writer", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpStreamLocalAddr => { sym: "lrt_net_tcp_stream_local_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetTcpStreamPeerAddr => { sym: "lrt_net_tcp_stream_peer_addr", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixConnect => { sym: "lrt_net_unix_connect", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixListen => { sym: "lrt_net_unix_listen", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixAccept => { sym: "lrt_net_unix_accept", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixRead => { sym: "lrt_net_unix_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixWrite => { sym: "lrt_net_unix_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixClose => { sym: "lrt_net_unix_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixListenerClose => { sym: "lrt_net_unix_listener_close", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: NET, core_rt: false },
    NetUnixIntoFd => { sym: "lrt_net_unix_into_fd", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: NET, core_rt: false },

    // Lexical bump-arena boundaries (`FLAG_UNMANAGED | FLAG_ARENA`) & cross-frame OOM unwind
    ArenaScopeEnter => { sym: "lrt_arena_scope_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaFixedEnter => { sym: "lrt_arena_fixed_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaScopedEnter => { sym: "lrt_arena_scoped_enter", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaScopeExit => { sym: "lrt_arena_scope_exit", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaScopeAbort => { sym: "lrt_arena_scope_abort", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaCurrent => { sym: "lrt_arena_current", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaInRegionEnter => { sym: "lrt_arena_in_region_enter", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaInRegionExit => { sym: "lrt_arena_in_region_exit", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaTakeOom => { sym: "lrt_arena_take_oom", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ARENA, core_rt: true },
    ArenaArrayNew => { sym: "lrt_arena_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaArrayWithCapacity => { sym: "lrt_arena_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaF64ArrayNew => { sym: "lrt_arena_f64_array_new", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaF64ArrayWithCapacity => { sym: "lrt_arena_f64_array_with_capacity", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaRaw64ArrayNew => { sym: "lrt_arena_raw64_array_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaRaw64ArrayWithCapacity => { sym: "lrt_arena_raw64_array_with_capacity", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaRecordNew => { sym: "lrt_arena_record_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaTupleNew => { sym: "lrt_arena_tuple_new", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaTagNew => { sym: "lrt_arena_tag_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    ArenaBoxF64 => { sym: "lrt_arena_box_f64", takes_rt: true, params: [F64], ret: I64, nounwind: false, may_alloc: false, mem: Pure, inline: None, feat: ARENA, core_rt: true },
    SretCopy => { sym: "lrt_sret_copy", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    PromoteToGc => { sym: "lrt_promote_to_gc", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CORE, core_rt: false },
    OutBufRead => { sym: "lrt_out_buf_read", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },

    // Disjoint zero-copy array splitting (`Array::split_mut`) and borrowed contiguous views (`ref/mut [n]T`)
    ArraySplitView => { sym: "lrt_array_split_view", takes_rt: true, params: [I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: true },
    ArraySplitCommit => { sym: "lrt_array_split_commit", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: true },
    SliceViewFromBytes => { sym: "lrt_slice_view_from_bytes", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: COLLECTIONS, core_rt: true },
    SliceViewFromSysBuf => { sym: "lrt_slice_view_from_sys_buf", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: SYS_BUF, core_rt: true },

    // Hardware atomics (`std/sys::Atomic`, width-specialized 8/32/64-bit)
    SyncFence => { sym: "lrt_sync_fence", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicInitStack8 => { sym: "lrt_atomic_init_stack_8", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicInitStack32 => { sym: "lrt_atomic_init_stack_32", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicInitStack64 => { sym: "lrt_atomic_init_stack_64", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicAlloc8 => { sym: "lrt_atomic_alloc_8", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicAlloc32 => { sym: "lrt_atomic_alloc_32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicAlloc64 => { sym: "lrt_atomic_alloc_64", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFree => { sym: "lrt_atomic_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicLoad8 => { sym: "lrt_atomic_load_8", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicLoad32 => { sym: "lrt_atomic_load_32", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicLoad64 => { sym: "lrt_atomic_load_64", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicStore8 => { sym: "lrt_atomic_store_8", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicStore32 => { sym: "lrt_atomic_store_32", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicStore64 => { sym: "lrt_atomic_store_64", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicSwap8 => { sym: "lrt_atomic_swap_8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicSwap32 => { sym: "lrt_atomic_swap_32", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicSwap64 => { sym: "lrt_atomic_swap_64", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchAdd8 => { sym: "lrt_atomic_fetch_add_8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchAdd32 => { sym: "lrt_atomic_fetch_add_32", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchAdd64 => { sym: "lrt_atomic_fetch_add_64", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchSub8 => { sym: "lrt_atomic_fetch_sub_8", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchSub32 => { sym: "lrt_atomic_fetch_sub_32", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFetchSub64 => { sym: "lrt_atomic_fetch_sub_64", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicCas8 => { sym: "lrt_atomic_cas_8", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicCas32 => { sym: "lrt_atomic_cas_32", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicCas64 => { sym: "lrt_atomic_cas_64", takes_rt: true, params: [I64, I64, I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },
    AtomicFence => { sym: "lrt_atomic_fence", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: ATOMICS, core_rt: true },

    // Volatile MMIO register access (`std/sys::Mmio`, valid on freestanding MCUs)
    SysMmioReadU8 => { sym: "lrt_sys_mmio_read_u8", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    SysMmioWriteU8 => { sym: "lrt_sys_mmio_write_u8", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    SysMmioReadU16 => { sym: "lrt_sys_mmio_read_u16", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    SysMmioWriteU16 => { sym: "lrt_sys_mmio_write_u16", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    SysMmioReadU32 => { sym: "lrt_sys_mmio_read_u32", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },
    SysMmioWriteU32 => { sym: "lrt_sys_mmio_write_u32", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CORE, core_rt: true },

    // Controlled `.bss` static critical sections and IRQ ring buffers (`std/sys::Static`)
    StaticIrqEnter => { sym: "lrt_static_irq_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticIrqExit => { sym: "lrt_static_irq_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticCriticalAddr => { sym: "lrt_static_critical_addr", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticCriticalGet => { sym: "lrt_static_critical_get", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticCriticalSet => { sym: "lrt_static_critical_set", takes_rt: true, params: [I64, I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticRingPush => { sym: "lrt_static_ring_push", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticRingPop => { sym: "lrt_static_ring_pop", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },
    StaticRingLen => { sym: "lrt_static_ring_len", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: STATIC_IRQ, core_rt: true },

    // Fork-join data parallelism (`std/par`)
    ParAvailable => { sym: "lrt_par_available", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ParJoin => { sym: "lrt_par_join", takes_rt: true, params: [I64, I64, I64, I64, I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },

    // Synchronization primitives (`std/sync`: Mutex & bounded Channel)
    MutexNew => { sym: "lrt_mutex_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    MutexLock => { sym: "lrt_mutex_lock", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    MutexTryLock => { sym: "lrt_mutex_try_lock", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    MutexUnlock => { sym: "lrt_mutex_unlock", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    MutexSet => { sym: "lrt_mutex_set", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    MutexFree => { sym: "lrt_mutex_free", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ChanNew => { sym: "lrt_chan_new", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ChanSend => { sym: "lrt_chan_send", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ChanRecv => { sym: "lrt_chan_recv", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ChanCloseTx => { sym: "lrt_chan_close_tx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },
    ChanCloseRx => { sym: "lrt_chan_close_rx", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: true },

    // Lock-free RCU atomic snapshot cell (`std/sync::SharedCell`, `@gc` required)
    SharedCellNew => { sym: "lrt_shared_cell_new", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: false },
    SharedCellLoad => { sym: "lrt_shared_cell_load", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: false },
    SharedCellStore => { sym: "lrt_shared_cell_store", takes_rt: true, params: [I64, I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: false },
    SharedCellCas => { sym: "lrt_shared_cell_cas", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: PAR_SYNC, core_rt: false },

    // Structured M:N fiber concurrency & deterministic virtual-time scheduler (`std/conc`)
    ConcSimEnter => { sym: "lrt_conc_sim_enter", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcSimExit => { sym: "lrt_conc_sim_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcHostEnter => { sym: "lrt_conc_host_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcHostExit => { sym: "lrt_conc_host_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcClockMs => { sym: "lrt_conc_clock_ms", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcClockNs => { sym: "lrt_conc_clock_ns", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcSleepMs => { sym: "lrt_conc_sleep_ms", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcYield => { sym: "lrt_conc_yield", takes_rt: true, params: [], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcScopeEnter => { sym: "lrt_conc_scope_enter", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcScopeExit => { sym: "lrt_conc_scope_exit", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcSpawn => { sym: "lrt_conc_spawn", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcJoin => { sym: "lrt_conc_join", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcRace => { sym: "lrt_conc_race", takes_rt: true, params: [I64, I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcRaceAny => { sym: "lrt_conc_race_any", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcWaitFd => { sym: "lrt_conc_wait_fd", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcBlocking => { sym: "lrt_conc_blocking", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcNotifyNew => { sym: "lrt_conc_notify_new", takes_rt: true, params: [], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcNotifyEpoch => { sym: "lrt_conc_notify_epoch", takes_rt: true, params: [I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcNotifyNotifyAll => { sym: "lrt_conc_notify_notify_all", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcNotifyWaitSince => { sym: "lrt_conc_notify_wait_since", takes_rt: true, params: [I64, I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },
    ConcNotifyClose => { sym: "lrt_conc_notify_close", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: CONC, core_rt: false },

    // Zero-copy asynchronous I/O (`std/async_io`, `@no(gc)` & `@no(alloc)` compatible)
    AioSubmitRead => { sym: "lrt_aio_submit_read", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: AIO, core_rt: true },
    AioSubmitWrite => { sym: "lrt_aio_submit_write", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: AIO, core_rt: true },
    AioWait => { sym: "lrt_aio_wait", takes_rt: true, params: [I64], ret: I64, nounwind: false, may_alloc: true, mem: ClobberAll, inline: None, feat: AIO, core_rt: true },
    AioFinish => { sym: "lrt_aio_finish", takes_rt: true, params: [I64, I64], ret: I64, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: AIO, core_rt: true },
    AioCancel => { sym: "lrt_aio_cancel", takes_rt: true, params: [I64], ret: Void, nounwind: true, may_alloc: false, mem: ClobberAll, inline: None, feat: AIO, core_rt: true },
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
