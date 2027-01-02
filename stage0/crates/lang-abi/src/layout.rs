//! Fixed `#[repr(C)]` byte offsets and sizes shared between `lang-rt` and `lang-cgen-native`.
//!
//! Every constant here is verified against the real Rust struct definitions via `const _`
//! assertions in `lang-rt`.

// `Runtime` and `GcRuntime` (shared prefix verified in both `lang-rt` and `lang-rt-core`)
pub const RT_UNWINDING_OFF: usize = 0;
pub const RT_GC_OFF: usize = 8;
pub const GC_TOP_FRAME_OFF: usize = 0;
pub const GC_HAS_DRAFTS_OFF: usize = 8;
pub const GC_ACTIVE_ARENA_OFF: usize = 16;
pub const RT_TOP_FRAME_OFF: usize = RT_GC_OFF + GC_TOP_FRAME_OFF;
pub const RT_HAS_DRAFTS_OFF: usize = RT_GC_OFF + GC_HAS_DRAFTS_OFF;
pub const RT_ACTIVE_ARENA_OFF: usize = RT_GC_OFF + GC_ACTIVE_ARENA_OFF;
pub const CORE_RT_SIZE: usize = 56;

// `RootFrameHeader`
pub const ROOT_FRAME_PREV_OFF: usize = 0;
pub const ROOT_FRAME_COUNT_OFF: usize = 8;
pub const ROOT_FRAME_HEADER_SIZE: usize = 16;

// `GcHeader`
pub const HDR_NEXT_OFF: usize = 0;
pub const HDR_KIND_OFF: usize = 8;
pub const HDR_FLAGS_OFF: usize = 9;
pub const HDR_AGE_OFF: usize = 10;
pub const HDR_AUX_OFF: usize = 12;
pub const HDR_SIZE: usize = 16;

// `GcTag1` / `GcTag2`
pub const TAG_PAYLOAD_OFF: usize = 16;
pub const TAG2_A_OFF: usize = 16;
pub const TAG2_B_OFF: usize = 24;

// `GcF64`
pub const F64_BITS_OFF: usize = 16;

// `GcClosure`
pub const CLOSURE_FN_OFF: usize = 16;
pub const CLOSURE_ARITY_OFF: usize = 24;
pub const CLOSURE_ENV_OFF: usize = 32;

// `GcRecordHeader` (inline tail starts at `REC_FIELDS_OFF`)
pub const REC_LEN_OFF: usize = 16;
pub const REC_FIELDS_OFF: usize = 24;

// `GcSeqHeader` (`Tuple` / `TagN`, inline tail starts at `SEQ_ITEMS_OFF`)
pub const SEQ_LEN_OFF: usize = 16;
pub const SEQ_ITEMS_OFF: usize = 24;

// `GcRawVec<T>` (`GcArray` / `GcFloatArray`)
pub const ARR_PTR_OFF: usize = 16;
pub const ARR_LEN_OFF: usize = 24;
pub const ARR_CAP_OFF: usize = 32;

// `StaticBytes` (`KIND_STATIC_BYTES`, 32 bytes)
pub const STATIC_BYTES_PTR_OFF: usize = 16;
pub const STATIC_BYTES_LEN_OFF: usize = 24;
pub const STATIC_BYTES_SIZE: usize = 32;

// `SysBufHeader` (24 bytes, verified in `lang-rt-core`)
pub const SYS_BUF_PTR_OFF: usize = 0;
pub const SYS_BUF_LEN_OFF: usize = 8;
pub const SYS_BUF_ELEM_SIZE_OFF: usize = 16;
pub const SYS_BUF_ELEM_KIND_OFF: usize = 20;
pub const SYS_BUF_FLAGS_OFF: usize = 22;
pub const SYS_BUF_HDR_SIZE: usize = 24;
