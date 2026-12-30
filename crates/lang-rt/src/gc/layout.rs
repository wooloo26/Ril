use std::alloc::Layout;

use num_bigint::BigInt;

use super::{BLOCK_SIZE, FIRST_USABLE_OFFSET};

use crate::map::{RtMap, RtStr, StrRef};

pub(crate) use lang_abi::heap::{
    FLAG_UNMANAGED, KIND_PACKED_ARRAY, PACKED_F32, PACKED_I8, PACKED_I16, PACKED_I32, PACKED_I64,
    PACKED_U8, PACKED_U16, PACKED_U32, packed_elem_size,
};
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
    pub const fn from_f32(value: f32) -> Self {
        Self(lang_abi::value::tag_f32(value.to_bits()))
    }

    #[inline]
    pub fn as_f32(self) -> Option<f32> {
        if lang_abi::value::is_f32_value(self.0) {
            Some(f32::from_bits(lang_abi::value::untag_f32(self.0)))
        } else {
            None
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

/// Tightly packed numeric array (`KIND_PACKED_ARRAY`), storing `U8..U64` / `I8..I64`
/// contiguously with 8-byte aligned backing storage and zero GC pointer tracing.
#[repr(C, align(8))]
pub struct GcPackedArray {
    pub header: GcHeader,
    pub ptr: *mut u8,
    pub len: usize,
    pub cap: usize,
}

#[allow(
    unsafe_code,
    reason = "GcPackedArray stores raw aligned byte backing at fixed C offsets for inline Cranelift access"
)]
impl GcPackedArray {
    #[inline]
    pub const fn elem_kind(&self) -> u32 {
        self.header.aux
    }

    #[inline]
    pub const fn elem_size(&self) -> usize {
        packed_elem_size(self.header.aux)
    }

    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    pub const fn cap(&self) -> usize {
        self.cap
    }

    pub fn new_empty(header: GcHeader) -> Self {
        Self {
            header,
            ptr: std::ptr::null_mut(),
            len: 0,
            cap: 0,
        }
    }

    pub fn from_bytes(header: GcHeader, len: usize, src: &[u8]) -> Self {
        if len == 0 || src.is_empty() {
            return Self::new_empty(header);
        }
        let es = packed_elem_size(header.aux);
        let bytes = len * es;
        debug_assert_eq!(bytes, src.len());
        let layout = Layout::from_size_align(bytes, 8).unwrap_or_else(|_| std::process::abort());
        // SAFETY: `bytes > 0` and 8-byte alignment is valid.
        let ptr = unsafe { std::alloc::alloc(layout) };
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        // SAFETY: `ptr` has `bytes` valid writable bytes; `src` has `bytes` readable bytes.
        unsafe { std::ptr::copy_nonoverlapping(src.as_ptr(), ptr, bytes) };
        Self {
            header,
            ptr,
            len,
            cap: len,
        }
    }

    pub(super) fn with_capacity(header: GcHeader, cap: usize) -> Self {
        let es = packed_elem_size(header.aux);
        let bytes = cap.checked_mul(es).unwrap_or(0);
        if bytes == 0 {
            return Self {
                header,
                ptr: std::ptr::null_mut(),
                len: 0,
                cap: 0,
            };
        }
        let layout = Layout::from_size_align(bytes, 8).unwrap_or_else(|_| std::process::abort());
        // SAFETY: `bytes > 0` and align 8.
        let ptr = unsafe { std::alloc::alloc(layout) };
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Self {
            header,
            ptr,
            len: 0,
            cap,
        }
    }

    #[inline]
    pub fn byte_slice(&self) -> &[u8] {
        let bytes = self.len * self.elem_size();
        if bytes == 0 || self.ptr.is_null() {
            &[]
        } else {
            // SAFETY: `ptr` holds `len * elem_size()` initialized bytes.
            unsafe { std::slice::from_raw_parts(self.ptr, bytes) }
        }
    }

    fn try_reserve_one(&mut self) -> bool {
        if self.len < self.cap {
            return true;
        }
        let es = self.elem_size();
        let new_cap = if self.cap == 0 {
            4
        } else {
            self.cap
                .checked_mul(2)
                .unwrap_or_else(|| std::process::abort())
        };
        if (self.header.flags & lang_abi::heap::FLAG_ARENA) != 0 {
            let owner = self.header.next.cast::<lang_rt_core::SysArenaHeader>();
            let Some(new_bytes) = new_cap.checked_mul(es) else {
                return false;
            };
            // SAFETY: `owner` is the live owning bump arena of this `FLAG_ARENA` packed array.
            let new_ptr = unsafe { lang_rt_core::arena_alloc_aligned(owner, new_bytes, 8) };
            if new_ptr.is_null() {
                return false;
            }
            if self.len > 0 && !self.ptr.is_null() {
                // SAFETY: copies `self.len * es` initialized bytes into disjoint `new_ptr`.
                unsafe { std::ptr::copy_nonoverlapping(self.ptr, new_ptr, self.len * es) };
            }
            self.ptr = new_ptr;
            self.cap = new_cap;
            return true;
        }
        let new_bytes = new_cap
            .checked_mul(es)
            .unwrap_or_else(|| std::process::abort());
        let new_layout =
            Layout::from_size_align(new_bytes, 8).unwrap_or_else(|_| std::process::abort());
        let new_ptr = if self.cap == 0 || self.ptr.is_null() {
            // SAFETY: `new_bytes > 0`.
            unsafe { std::alloc::alloc(new_layout) }
        } else {
            let old_layout =
                Layout::from_size_align(self.cap * es, 8).unwrap_or_else(|_| std::process::abort());
            // SAFETY: `ptr` was allocated with `old_layout`.
            unsafe { std::alloc::realloc(self.ptr, old_layout, new_bytes) }
        };
        if new_ptr.is_null() {
            std::alloc::handle_alloc_error(new_layout);
        }
        self.ptr = new_ptr;
        self.cap = new_cap;
        true
    }

    /// Reserves space for `additional` more elements and copies raw bytes (for `PACKED_U8`).
    pub fn extend_u8_slice(&mut self, bytes: &[u8]) -> bool {
        debug_assert_eq!(self.elem_kind(), lang_abi::heap::PACKED_U8);
        let add = bytes.len();
        if add == 0 {
            return true;
        }
        let Some(needed) = self.len.checked_add(add) else {
            return false;
        };
        if needed > self.cap {
            let mut new_cap = if self.cap == 0 { 16 } else { self.cap };
            while new_cap < needed {
                new_cap = new_cap.checked_mul(2).unwrap_or(needed);
            }
            if (self.header.flags & lang_abi::heap::FLAG_ARENA) != 0 {
                let owner = self.header.next.cast::<lang_rt_core::SysArenaHeader>();
                // SAFETY: `owner` is the live owning bump arena of this `FLAG_ARENA` packed array.
                let new_ptr = unsafe { lang_rt_core::arena_alloc_aligned(owner, new_cap, 8) };
                if new_ptr.is_null() {
                    return false;
                }
                if self.len > 0 && !self.ptr.is_null() {
                    // SAFETY: copies `self.len` initialized bytes into disjoint `new_ptr`.
                    unsafe { std::ptr::copy_nonoverlapping(self.ptr, new_ptr, self.len) };
                }
                self.ptr = new_ptr;
                self.cap = new_cap;
            } else {
                let new_layout =
                    Layout::from_size_align(new_cap, 8).unwrap_or_else(|_| std::process::abort());
                let new_ptr = if self.cap == 0 || self.ptr.is_null() {
                    // SAFETY: `new_cap > 0`.
                    unsafe { std::alloc::alloc(new_layout) }
                } else {
                    let old_layout = Layout::from_size_align(self.cap, 8)
                        .unwrap_or_else(|_| std::process::abort());
                    // SAFETY: `ptr` was allocated with `old_layout`.
                    unsafe { std::alloc::realloc(self.ptr, old_layout, new_cap) }
                };
                if new_ptr.is_null() {
                    std::alloc::handle_alloc_error(new_layout);
                }
                self.ptr = new_ptr;
                self.cap = new_cap;
            }
        }
        // SAFETY: `self.len + add <= self.cap` and `bytes` is disjoint from freshly-reserved tail.
        unsafe {
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), self.ptr.add(self.len), add);
        }
        self.len = needed;
        true
    }

    pub(crate) fn drop_backing(&mut self) {
        if self.cap > 0 && !self.ptr.is_null() && (self.header.flags & FLAG_UNMANAGED) == 0 {
            let layout = Layout::from_size_align(self.cap * self.elem_size(), 8)
                .unwrap_or_else(|_| std::process::abort());
            // SAFETY: `ptr` was allocated with `layout`.
            unsafe { std::alloc::dealloc(self.ptr, layout) };
            self.ptr = std::ptr::null_mut();
            self.len = 0;
            self.cap = 0;
        }
    }

    #[inline]
    pub fn get_i128(&self, idx: usize) -> Option<i128> {
        if idx >= self.len || self.ptr.is_null() {
            return None;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned and sized for `len` elements.
        unsafe {
            Some(match self.header.aux {
                PACKED_U8 => i128::from(self.ptr.add(idx).read()),
                PACKED_I8 => i128::from(self.ptr.add(idx).read() as i8),
                PACKED_U16 => i128::from(self.ptr.cast::<u16>().add(idx).read()),
                PACKED_I16 => i128::from(self.ptr.cast::<i16>().add(idx).read()),
                PACKED_U32 => i128::from(self.ptr.cast::<u32>().add(idx).read()),
                PACKED_I32 => i128::from(self.ptr.cast::<i32>().add(idx).read()),
                PACKED_I64 => i128::from(self.ptr.cast::<i64>().add(idx).read()),
                _ => i128::from(self.ptr.cast::<u64>().add(idx).read()),
            })
        }
    }

    #[inline]
    pub fn get_raw64(&self, idx: usize) -> Option<u64> {
        if idx >= self.len || self.ptr.is_null() {
            return None;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned.
        unsafe {
            Some(match self.header.aux {
                PACKED_U8 => u64::from(self.ptr.add(idx).read()),
                PACKED_I8 => (self.ptr.add(idx).read() as i8) as i64 as u64,
                PACKED_U16 => u64::from(self.ptr.cast::<u16>().add(idx).read()),
                PACKED_I16 => i64::from(self.ptr.cast::<i16>().add(idx).read()) as u64,
                PACKED_U32 => u64::from(self.ptr.cast::<u32>().add(idx).read()),
                PACKED_I32 => i64::from(self.ptr.cast::<i32>().add(idx).read()) as u64,
                _ => self.ptr.cast::<u64>().add(idx).read(),
            })
        }
    }

    #[inline]
    pub fn set_i128(&mut self, idx: usize, v: i128) -> bool {
        if idx >= self.len || self.ptr.is_null() {
            return false;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned.
        unsafe {
            match self.header.aux {
                PACKED_U8 => self.ptr.add(idx).write(v as u8),
                PACKED_I8 => self.ptr.add(idx).write((v as i8) as u8),
                PACKED_U16 => self.ptr.cast::<u16>().add(idx).write(v as u16),
                PACKED_I16 => self.ptr.cast::<i16>().add(idx).write(v as i16),
                PACKED_U32 => self.ptr.cast::<u32>().add(idx).write(v as u32),
                PACKED_I32 => self.ptr.cast::<i32>().add(idx).write(v as i32),
                PACKED_I64 => self.ptr.cast::<i64>().add(idx).write(v as i64),
                _ => self.ptr.cast::<u64>().add(idx).write(v as u64),
            }
        }
        true
    }

    #[inline]
    pub fn set_raw64(&mut self, idx: usize, v: u64) -> bool {
        if idx >= self.len || self.ptr.is_null() {
            return false;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned.
        unsafe {
            match self.header.aux {
                PACKED_U8 | PACKED_I8 => self.ptr.add(idx).write(v as u8),
                PACKED_U16 | PACKED_I16 => self.ptr.cast::<u16>().add(idx).write(v as u16),
                PACKED_U32 | PACKED_I32 => self.ptr.cast::<u32>().add(idx).write(v as u32),
                _ => self.ptr.cast::<u64>().add(idx).write(v),
            }
        }
        true
    }

    #[inline]
    pub fn try_push_i128(&mut self, v: i128) -> bool {
        if !self.try_reserve_one() {
            return false;
        }
        let idx = self.len;
        self.len += 1;
        let _ = self.set_i128(idx, v);
        true
    }

    #[inline]
    pub fn try_push_raw64(&mut self, v: u64) -> bool {
        if !self.try_reserve_one() {
            return false;
        }
        let idx = self.len;
        self.len += 1;
        let _ = self.set_raw64(idx, v);
        true
    }

    #[inline]
    pub fn pop_i128(&mut self) -> Option<i128> {
        if self.len == 0 {
            return None;
        }
        let v = self.get_i128(self.len - 1);
        self.len -= 1;
        v
    }

    #[inline]
    pub fn get_f32(&self, idx: usize) -> Option<f32> {
        if idx >= self.len || self.ptr.is_null() || self.header.aux != PACKED_F32 {
            return None;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned and sized for `len` `f32`s.
        unsafe { Some(f32::from_bits(self.ptr.cast::<u32>().add(idx).read())) }
    }

    #[inline]
    pub fn set_f32(&mut self, idx: usize, v: f32) -> bool {
        if idx >= self.len || self.ptr.is_null() || self.header.aux != PACKED_F32 {
            return false;
        }
        // SAFETY: `idx < self.len`, `ptr` is 8-byte aligned.
        unsafe {
            self.ptr.cast::<u32>().add(idx).write(v.to_bits());
        }
        true
    }

    #[inline]
    pub fn try_push_f32(&mut self, v: f32) -> bool {
        if !self.try_reserve_one() {
            return false;
        }
        let idx = self.len;
        self.len += 1;
        let _ = self.set_f32(idx, v);
        true
    }

    #[inline]
    pub fn pop_f32(&mut self) -> Option<f32> {
        if self.len == 0 || self.header.aux != PACKED_F32 {
            return None;
        }
        let v = self.get_f32(self.len - 1);
        self.len -= 1;
        v
    }

    pub fn swap(&mut self, i: usize, j: usize) {
        if i >= self.len || j >= self.len || i == j {
            return;
        }
        if self.header.aux == PACKED_F32 {
            if let (Some(a), Some(b)) = (self.get_f32(i), self.get_f32(j)) {
                let _ = self.set_f32(i, b);
                let _ = self.set_f32(j, a);
            }
            return;
        }
        let Some(a) = self.get_i128(i) else {
            return;
        };
        let Some(b) = self.get_i128(j) else {
            return;
        };
        let _ = self.set_i128(i, b);
        let _ = self.set_i128(j, a);
    }

    pub fn reverse(&mut self) {
        if self.len <= 1 || self.ptr.is_null() {
            return;
        }
        // SAFETY: `ptr` is 8-byte aligned with `len` valid elements.
        unsafe {
            match self.header.aux {
                PACKED_U8 | PACKED_I8 => {
                    std::slice::from_raw_parts_mut(self.ptr, self.len).reverse();
                }
                PACKED_U16 | PACKED_I16 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u16>(), self.len).reverse();
                }
                PACKED_U32 | PACKED_I32 | PACKED_F32 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u32>(), self.len).reverse();
                }
                _ => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u64>(), self.len).reverse();
                }
            }
        }
    }

    pub fn sort(&mut self) {
        if self.len <= 1 || self.ptr.is_null() {
            return;
        }
        // SAFETY: `ptr` is 8-byte aligned with `len` valid elements.
        unsafe {
            match self.header.aux {
                PACKED_U8 => std::slice::from_raw_parts_mut(self.ptr, self.len).sort_unstable(),
                PACKED_I8 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<i8>(), self.len).sort_unstable();
                }
                PACKED_U16 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u16>(), self.len)
                        .sort_unstable();
                }
                PACKED_I16 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<i16>(), self.len)
                        .sort_unstable();
                }
                PACKED_U32 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u32>(), self.len)
                        .sort_unstable();
                }
                PACKED_I32 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<i32>(), self.len)
                        .sort_unstable();
                }
                PACKED_F32 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<f32>(), self.len).sort_by(
                        |a, b| {
                            a.partial_cmp(b).unwrap_or_else(|| {
                                if a.is_nan() && b.is_nan() {
                                    std::cmp::Ordering::Equal
                                } else if a.is_nan() {
                                    std::cmp::Ordering::Greater
                                } else {
                                    std::cmp::Ordering::Less
                                }
                            })
                        },
                    );
                }
                PACKED_I64 => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<i64>(), self.len)
                        .sort_unstable();
                }
                _ => {
                    std::slice::from_raw_parts_mut(self.ptr.cast::<u64>(), self.len)
                        .sort_unstable();
                }
            }
        }
    }

    #[inline]
    pub fn slice_bytes(&self, start: usize, end: usize) -> Option<&[u8]> {
        if start > end || end > self.len {
            return None;
        }
        let es = self.elem_size();
        self.byte_slice().get(start * es..end * es)
    }
}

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

    pub(crate) fn try_push(&mut self, value: T) -> bool {
        if (self.header.flags & lang_abi::heap::FLAG_ARENA) != 0 {
            let owner = self.header.next.cast::<lang_rt_core::SysArenaHeader>();
            if self.len == self.cap {
                let new_cap = self.cap.saturating_mul(2).max(4);
                let Some(byte_size) = new_cap.checked_mul(std::mem::size_of::<T>()) else {
                    return false;
                };
                let align = std::mem::align_of::<T>().max(8);
                // SAFETY: `owner` is the live owning bump arena of this `FLAG_ARENA` array.
                let raw = unsafe { lang_rt_core::arena_alloc_aligned(owner, byte_size, align) };
                if raw.is_null() {
                    return false;
                }
                let new_ptr = raw.cast::<T>();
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
            return true;
        }
        self.with_vec(|v| v.push(value));
        true
    }

    pub(crate) fn push(&mut self, value: T) {
        let _ = self.try_push(value);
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
    PackedArray {
        kind: u32,
        len: usize,
        bytes: Vec<u8>,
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
    Str(StrRef<'a>),
    Bytes(&'a [u8]),
    Array(&'a [Value]),
    FloatArray(&'a [f64]),
    PackedArray(&'a GcPackedArray),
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
    PackedArray(&'a mut GcPackedArray),
    Tuple(&'a mut [Value]),
    Record { fields: &'a mut [Value] },
    Map(&'a mut RtMap),
    Tag1 { payload: &'a mut Value },
    Tag2 { a: &'a mut Value, b: &'a mut Value },
    TagN { values: &'a mut [Value] },
    Draft { copy: &'a mut Option<Value> },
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
