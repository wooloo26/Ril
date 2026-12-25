use std::alloc::Layout;

use num_bigint::BigInt;

use super::{BLOCK_SIZE, FIRST_USABLE_OFFSET};

use crate::map::{RtMap, RtStr};

pub(crate) use lang_abi::heap::{FLAG_NON_GC, KIND_PACKED_ARRAY, PACKED_I64};
pub(crate) use lang_abi::value::{TAG_ERR, TAG_NONE, TAG_OK, TAG_SET, TAG_SOME};
pub use lang_abi::{
    heap::{
        FLAG_IMMIX, FLAG_MARK_MASK, FLAG_REMEMBERED, FLAG_YOUNG, KIND_ARRAY, KIND_BOXED,
        KIND_CLOSURE, KIND_F64, KIND_FLOAT_ARRAY, KIND_RECORD, KIND_TAG_N, KIND_TAG1, KIND_TAG2,
        KIND_TUPLE,
    },
    value::RESERVED_TAG_NAMES,
};

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct Value(pub u64);

impl Value {
    pub const UNIT: Self = Self(lang_abi::value::TAG_UNIT);
    pub const FALSE: Self = Self(lang_abi::value::TAG_FALSE);
    pub const TRUE: Self = Self(lang_abi::value::TAG_TRUE);
    pub const NONE: Self = Self::from_unit_tag(TAG_NONE);

    pub const fn from_unit_tag(tag_id: u32) -> Self {
        Self(((tag_id as u64) << 3) | lang_abi::value::UNIT_TAG_BITS)
    }

    pub const fn unit_tag_id(self) -> Option<u32> {
        if (self.0 & lang_abi::value::IMM_TAG_MASK) == lang_abi::value::UNIT_TAG_BITS {
            Some((self.0 >> 3) as u32)
        } else {
            None
        }
    }

    pub const fn boolean(value: bool) -> Self {
        if value { Self::TRUE } else { Self::FALSE }
    }

    pub fn as_bool(self) -> Option<bool> {
        match self {
            Self::TRUE => Some(true),
            Self::FALSE => Some(false),
            _ => None,
        }
    }

    #[inline]
    pub(crate) fn from_ptr(ptr: *mut GcHeader) -> Self {
        let addr = ptr.expose_provenance() as u64;
        debug_assert!(addr != 0 && (addr & 0b111) == 0);
        Self(addr)
    }

    #[inline]
    pub(crate) fn as_ptr(self) -> Option<*mut GcHeader> {
        if self.is_immediate() {
            None
        } else {
            Some(std::ptr::with_exposed_provenance_mut(self.0 as usize))
        }
    }
}

/// Intrusive Henderson stack-allocated GC root frame linked from `Runtime.gc.top_frame`.
///
/// Immediately followed in memory by `count` contiguous `Value` root slots.
#[repr(C)]
pub struct RootFrameHeader {
    pub prev: *mut RootFrameHeader,
    pub count: usize,
}

/// Compact 16-byte GC object header shared by every heap-allocated Ril object.
///
/// Layout is `#[repr(C, align(8))]` so Cranelift can inline direct loads/stores and write barriers.
#[repr(C, align(8))]
pub struct GcHeader {
    pub next: *mut GcHeader,
    pub kind: u8,
    pub flags: u8,
    pub age: u8,
    pub _pad: u8,
    pub aux: u32,
}

#[repr(C, align(8))]
pub struct GcTag1 {
    pub header: GcHeader,
    pub payload: Value,
}

#[repr(C, align(8))]
pub struct GcTag2 {
    pub header: GcHeader,
    pub a: Value,
    pub b: Value,
}

#[repr(C, align(8))]
pub struct GcF64 {
    pub header: GcHeader,
    pub bits: u64,
}

#[repr(C, align(8))]
pub struct GcClosure {
    pub header: GcHeader,
    pub function: *const u8,
    pub arity: u64,
    pub environment: Value,
}

/// Fixed prefix of a single-allocation inline-tail record: immediately followed in memory
/// by `len` contiguous `Value` words at byte offset `24 + idx * 8`.
#[repr(C, align(8))]
pub struct GcRecordHeader {
    pub header: GcHeader,
    pub len: usize,
}

/// Fixed prefix of a single-allocation inline-tail sequence (`Tuple` or `TagN`):
/// immediately followed in memory by `len` contiguous `Value` words at byte offset `24 + idx * 8`.
/// For `KIND_TAG_N`, `header.aux` stores the tag id; for `KIND_TUPLE`, `header.aux` is `0`.
#[repr(C, align(8))]
pub struct GcSeqHeader {
    pub header: GcHeader,
    pub len: usize,
}

#[repr(C, align(8))]
pub struct GcRawVec<T> {
    pub header: GcHeader,
    pub ptr: *mut T,
    pub len: usize,
    pub cap: usize,
}

pub type GcArray = GcRawVec<Value>;
pub type GcFloatArray = GcRawVec<f64>;
pub(crate) type GcRaw64Array = GcRawVec<u64>;

#[allow(
    unsafe_code,
    reason = "GcRawVec stores raw Vec parts at fixed C offsets for inline Cranelift access"
)]
impl<T> GcRawVec<T> {
    pub(super) fn from_vec(header: GcHeader, vec: Vec<T>) -> Self {
        let mut md = std::mem::ManuallyDrop::new(vec);
        Self {
            header,
            ptr: md.as_mut_ptr(),
            len: md.len(),
            cap: md.capacity(),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[T] {
        if self.len == 0 {
            &[]
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<T>` owned by this `GcRawVec`.
            unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        if self.len == 0 {
            &mut []
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<T>` uniquely borrowed via `&mut self`.
            unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn with_vec<R>(&mut self, f: impl FnOnce(&mut Vec<T>) -> R) -> R {
        // SAFETY: `ptr`, `len`, and `cap` were produced by `Vec<T>` and are written back before returning.
        let mut vec = unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) };
        let res = f(&mut vec);
        let mut md = std::mem::ManuallyDrop::new(vec);
        self.ptr = md.as_mut_ptr();
        self.len = md.len();
        self.cap = md.capacity();
        res
    }

    pub(crate) fn push(&mut self, value: T) {
        if (self.header.flags & lang_abi::heap::FLAG_ARENA) != 0 {
            let owner = self.header.next.cast::<lang_rt_nogc::SysArenaHeader>();
            if self.len == self.cap {
                let new_cap = self.cap.saturating_mul(2).max(4);
                let byte_size = new_cap * std::mem::size_of::<T>();
                let align = std::mem::align_of::<T>().max(8);
                // SAFETY: `owner` is the live owning bump arena of this `FLAG_ARENA` array.
                let new_ptr = unsafe { lang_rt_nogc::arena_alloc_aligned(owner, byte_size, align) }
                    .cast::<T>();
                if self.len > 0 {
                    // SAFETY: `self.ptr` holds `self.len` initialized elements; `new_ptr` does not overlap.
                    unsafe {
                        std::ptr::copy_nonoverlapping(self.ptr, new_ptr, self.len);
                    }
                }
                self.ptr = new_ptr;
                self.cap = new_cap;
            }
            // SAFETY: `self.len < self.cap` and `self.ptr` is valid for `self.cap` elements.
            unsafe {
                self.ptr.add(self.len).write(value);
            }
            self.len += 1;
            return;
        }
        self.with_vec(|v| v.push(value));
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        if (self.header.flags & lang_abi::heap::FLAG_ARENA) != 0 {
            if self.len == 0 {
                return None;
            }
            self.len -= 1;
            // SAFETY: `self.len` was in bounds before decrementing.
            return Some(unsafe { self.ptr.add(self.len).read() });
        }
        self.with_vec(Vec::pop)
    }

    pub(crate) fn swap(&mut self, i: usize, j: usize) {
        self.as_mut_slice().swap(i, j);
    }

    pub(super) fn drop_backing(&mut self) {
        // SAFETY: called exactly once during GC sweep or `GcRuntime::drop`.
        let _ = unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) };
        self.ptr = std::ptr::NonNull::dangling().as_ptr();
        self.len = 0;
        self.cap = 0;
    }
}

pub(crate) enum BoxedObj {
    Int(BigInt),
    Str(RtStr),
    Bytes(std::borrow::Cow<'static, [u8]>),
    Map(RtMap),
    Continuation(u64),
    Draft { copy: Option<Value> },
}

#[repr(C, align(8))]
pub(super) struct GcBoxed {
    pub(super) header: GcHeader,
    pub(super) payload: BoxedObj,
}

const _: () = {
    assert!(std::mem::size_of::<GcHeader>() == 16);
    assert!(std::mem::offset_of!(GcHeader, next) == 0);
    assert!(std::mem::offset_of!(GcHeader, kind) == 8);
    assert!(std::mem::offset_of!(GcHeader, flags) == 9);
    assert!(std::mem::offset_of!(GcHeader, aux) == 12);
    assert!(std::mem::offset_of!(GcTag1, payload) == 16);
    assert!(std::mem::offset_of!(GcTag2, a) == 16);
    assert!(std::mem::offset_of!(GcTag2, b) == 24);
    assert!(std::mem::offset_of!(GcF64, bits) == 16);
    assert!(std::mem::size_of::<GcClosure>() == 40);
    assert!(std::mem::offset_of!(GcClosure, function) == 16);
    assert!(std::mem::offset_of!(GcClosure, arity) == 24);
    assert!(std::mem::offset_of!(GcClosure, environment) == 32);
    assert!(std::mem::offset_of!(GcRecordHeader, len) == 16);
    assert!(std::mem::size_of::<GcRecordHeader>() == 24);
    assert!(std::mem::offset_of!(GcSeqHeader, len) == 16);
    assert!(std::mem::size_of::<GcSeqHeader>() == 24);
    assert!(std::mem::offset_of!(GcArray, ptr) == 16);
    assert!(std::mem::offset_of!(GcArray, len) == 24);
    assert!(std::mem::offset_of!(GcArray, cap) == 32);
    assert!(std::mem::offset_of!(GcFloatArray, ptr) == 16);
    assert!(std::mem::offset_of!(GcFloatArray, len) == 24);
    assert!(std::mem::offset_of!(GcFloatArray, cap) == 32);
    assert!(FIRST_USABLE_OFFSET < BLOCK_SIZE);
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum FieldKind {
    GcValue,
    RawF64,
}

#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub(crate) struct RecordShape {
    pub(crate) names: Vec<String>,
    pub(crate) kinds: Vec<FieldKind>,
}

/// Owned allocation descriptor passed to `GcRuntime::alloc`.
#[derive(Clone, Debug)]
pub enum Object {
    Int(BigInt),
    F64(u64),
    Str(RtStr),
    Bytes(std::borrow::Cow<'static, [u8]>),
    Array(Vec<Value>),
    FloatArray(Vec<f64>),
    Raw64Array {
        kind: u32,
        values: Vec<u64>,
    },
    Tuple(Vec<Value>),
    Record {
        shape: u32,
        fields: Box<[Value]>,
    },
    Map(RtMap),
    Tag1 {
        tag: u32,
        payload: Value,
    },
    Tag2 {
        tag: u32,
        a: Value,
        b: Value,
    },
    TagN {
        tag: u32,
        values: Vec<Value>,
    },
    Closure {
        function: *const u8,
        arity: u64,
        environment: Value,
    },
    Continuation(u64),
    Draft {
        copy: Value,
    },
}

/// Zero-copy read view into any live GC heap object.
pub enum ObjRef<'a> {
    Int(&'a BigInt),
    F64(u64),
    Str(&'a RtStr),
    Bytes(&'a [u8]),
    Array(&'a [Value]),
    FloatArray(&'a [f64]),
    Raw64Array {
        kind: u32,
        items: &'a [u64],
    },
    Tuple(&'a [Value]),
    Record {
        shape: u32,
        fields: &'a [Value],
    },
    Map(&'a RtMap),
    Tag1 {
        tag: u32,
        payload: Value,
    },
    Tag2 {
        tag: u32,
        a: Value,
        b: Value,
    },
    TagN {
        tag: u32,
        values: &'a [Value],
    },
    Closure {
        function: *const u8,
        arity: u64,
        environment: Value,
    },
    Continuation(u64),
    Draft {
        copy: Value,
    },
}

/// Mutable view into a live GC heap object.
pub(crate) enum ObjMut<'a> {
    Array(&'a mut GcArray),
    FloatArray(&'a mut GcFloatArray),
    Raw64Array {
        kind: u32,
        vec: &'a mut GcRaw64Array,
    },
    Tuple(&'a mut [Value]),
    Record {
        fields: &'a mut [Value],
    },
    Map(&'a mut RtMap),
    Tag1 {
        payload: &'a mut Value,
    },
    Tag2 {
        a: &'a mut Value,
        b: &'a mut Value,
    },
    TagN {
        values: &'a mut [Value],
    },
    Draft {
        copy: &'a mut Option<Value>,
    },
    Immutable,
}

pub(super) fn inline_tail_layout(header_size: usize, len: usize) -> Layout {
    let total = len
        .checked_mul(std::mem::size_of::<Value>())
        .and_then(|bytes| header_size.checked_add(bytes))
        .unwrap_or_else(|| std::process::abort());
    Layout::from_size_align(total, 8).unwrap_or_else(|_| std::process::abort())
}

pub(super) fn record_layout(len: usize) -> Layout {
    inline_tail_layout(std::mem::size_of::<GcRecordHeader>(), len)
}

pub(super) fn seq_layout(len: usize) -> Layout {
    inline_tail_layout(std::mem::size_of::<GcSeqHeader>(), len)
}
