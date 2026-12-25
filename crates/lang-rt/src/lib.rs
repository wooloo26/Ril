mod conc;
mod ctl;
mod draft;
#[allow(unsafe_code, reason = "the runtime C ABI marshals raw host pointers")]
mod ffi;
mod gc;
mod graph;
mod map;
mod num;
mod sys;
mod text;
mod unwind;

pub use ffi::symbols;
pub use gc::{
    FLAG_IMMIX, FLAG_MARK_MASK, FLAG_REMEMBERED, FLAG_YOUNG, GcArray, GcClosure, GcF64,
    GcFloatArray, GcHeader, GcRecordHeader, GcRuntime, GcSeqHeader, GcTag1, GcTag2, KIND_ARRAY,
    KIND_BOXED, KIND_CLOSURE, KIND_F64, KIND_FLOAT_ARRAY, KIND_RECORD, KIND_TAG_N, KIND_TAG1,
    KIND_TAG2, KIND_TUPLE, ObjRef, Object, RESERVED_TAG_NAMES, RootFrameHeader, Value,
};
pub use map::{RtMap, RtStr};
pub use num::RtInt;
pub use unwind::{FinishOutcome, Runtime};

#[cfg(test)]
mod tests;
