use std::{
    alloc::{Layout, alloc, dealloc},
    collections::{BTreeMap, HashMap},
};

use num_bigint::BigInt;
use num_traits::ToPrimitive as _;

use crate::{
    draft::DraftNode,
    map::{RtMap, RtStr},
};

pub(crate) const TAG_NONE: u32 = 0;
pub(crate) const TAG_SOME: u32 = 1;
pub(crate) const TAG_OK: u32 = 2;
pub(crate) const TAG_ERR: u32 = 3;
pub(crate) const TAG_SET: u32 = 4;

pub const RESERVED_TAG_NAMES: &[&str] = &["None", "Some", "Ok", "Err", "Set"];

pub const KIND_TAG1: u8 = 1;
pub const KIND_TAG2: u8 = 2;
pub const KIND_F64: u8 = 3;
pub const KIND_RECORD: u8 = 4;
pub const KIND_ARRAY: u8 = 5;
pub const KIND_FLOAT_ARRAY: u8 = 6;
pub const KIND_BOXED: u8 = 7;

const FLAG_MARKED: u8 = 1;

/// Initial byte budget before the first non-stress GC cycle (512 KiB).
const MIN_GC_BYTES: usize = 512 * 1024;

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[repr(transparent)]
pub struct Value(pub u64);

impl Value {
    pub const UNIT: Self = Self(0);
    pub const FALSE: Self = Self(0b010);
    pub const TRUE: Self = Self(0b110);
    pub const NONE: Self = Self::from_unit_tag(TAG_NONE);

    pub const fn from_unit_tag(tag_id: u32) -> Self {
        Self(((tag_id as u64) << 3) | 0b100)
    }

    pub const fn unit_tag_id(self) -> Option<u32> {
        if (self.0 & 0b111) == 0b100 {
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
/// Layout is `#[repr(C, align(8))]` so Cranelift can inline direct loads/stores at fixed offsets.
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

/// Fixed prefix of a single-allocation inline-tail record: immediately followed in memory
/// by `len` contiguous `Value` words at byte offset `24 + idx * 8`.
#[repr(C, align(8))]
pub struct GcRecordHeader {
    pub header: GcHeader,
    pub len: usize,
}

#[repr(C, align(8))]
pub struct GcArray {
    pub header: GcHeader,
    pub ptr: *mut Value,
    pub len: usize,
    pub cap: usize,
}

#[allow(
    unsafe_code,
    reason = "GcArray stores raw Vec parts at fixed C offsets for inline Cranelift access"
)]
impl GcArray {
    fn from_vec(header: GcHeader, vec: Vec<Value>) -> Self {
        let mut md = std::mem::ManuallyDrop::new(vec);
        Self {
            header,
            ptr: md.as_mut_ptr(),
            len: md.len(),
            cap: md.capacity(),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[Value] {
        if self.len == 0 {
            &[]
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<Value>` owned by this `GcArray`.
            unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [Value] {
        if self.len == 0 {
            &mut []
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<Value>` uniquely borrowed via `&mut self`.
            unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn with_vec<R>(&mut self, f: impl FnOnce(&mut Vec<Value>) -> R) -> R {
        // SAFETY: `ptr`, `len`, and `cap` were produced by `Vec<Value>` and are written back before returning.
        let mut vec = unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) };
        let res = f(&mut vec);
        let mut md = std::mem::ManuallyDrop::new(vec);
        self.ptr = md.as_mut_ptr();
        self.len = md.len();
        self.cap = md.capacity();
        res
    }

    pub(crate) fn push(&mut self, value: Value) {
        self.with_vec(|v| v.push(value));
    }

    pub(crate) fn pop(&mut self) -> Option<Value> {
        self.with_vec(Vec::pop)
    }

    pub(crate) fn remove(&mut self, index: usize) -> Value {
        self.with_vec(|v| v.remove(index))
    }

    pub(crate) fn swap(&mut self, i: usize, j: usize) {
        self.as_mut_slice().swap(i, j);
    }

    fn drop_backing(&mut self) {
        // SAFETY: called exactly once during GC sweep or `GcRuntime::drop`.
        let _ = unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) };
        self.ptr = std::ptr::NonNull::dangling().as_ptr();
        self.len = 0;
        self.cap = 0;
    }
}

#[repr(C, align(8))]
pub struct GcFloatArray {
    pub header: GcHeader,
    pub ptr: *mut f64,
    pub len: usize,
    pub cap: usize,
}

#[allow(
    unsafe_code,
    reason = "GcFloatArray stores raw Vec<f64> parts at fixed C offsets for inline Cranelift access"
)]
impl GcFloatArray {
    fn from_vec(header: GcHeader, vec: Vec<f64>) -> Self {
        let mut md = std::mem::ManuallyDrop::new(vec);
        Self {
            header,
            ptr: md.as_mut_ptr(),
            len: md.len(),
            cap: md.capacity(),
        }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[f64] {
        if self.len == 0 {
            &[]
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<f64>` owned by this `GcFloatArray`.
            unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [f64] {
        if self.len == 0 {
            &mut []
        } else {
            // SAFETY: `ptr` and `len` come from a valid `Vec<f64>` uniquely borrowed via `&mut self`.
            unsafe { std::slice::from_raw_parts_mut(self.ptr, self.len) }
        }
    }

    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.len
    }

    pub(crate) fn with_vec<R>(&mut self, f: impl FnOnce(&mut Vec<f64>) -> R) -> R {
        // SAFETY: `ptr`, `len`, and `cap` were produced by `Vec<f64>` and are written back before returning.
        let mut vec = unsafe { Vec::from_raw_parts(self.ptr, self.len, self.cap) };
        let res = f(&mut vec);
        let mut md = std::mem::ManuallyDrop::new(vec);
        self.ptr = md.as_mut_ptr();
        self.len = md.len();
        self.cap = md.capacity();
        res
    }

    pub(crate) fn push(&mut self, value: f64) {
        self.with_vec(|v| v.push(value));
    }

    pub(crate) fn pop(&mut self) -> Option<f64> {
        self.with_vec(Vec::pop)
    }

    pub(crate) fn remove(&mut self, index: usize) -> f64 {
        self.with_vec(|v| v.remove(index))
    }

    pub(crate) fn swap(&mut self, i: usize, j: usize) {
        self.as_mut_slice().swap(i, j);
    }

    fn drop_backing(&mut self) {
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
    Tuple(Vec<Value>),
    TagN {
        tag: u32,
        values: Vec<Value>,
    },
    Map(RtMap),
    Closure {
        function: *const u8,
        arity: u64,
        environment: Value,
    },
    Continuation(u64),
    Draft {
        copy: Option<Value>,
    },
}

#[repr(C, align(8))]
struct GcBoxed {
    header: GcHeader,
    payload: BoxedObj,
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
    assert!(std::mem::offset_of!(GcRecordHeader, len) == 16);
    assert!(std::mem::size_of::<GcRecordHeader>() == 24);
    assert!(std::mem::offset_of!(GcArray, ptr) == 16);
    assert!(std::mem::offset_of!(GcArray, len) == 24);
    assert!(std::mem::offset_of!(GcArray, cap) == 32);
    assert!(std::mem::offset_of!(GcFloatArray, ptr) == 16);
    assert!(std::mem::offset_of!(GcFloatArray, len) == 24);
    assert!(std::mem::offset_of!(GcFloatArray, cap) == 32);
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
    Tuple(&'a mut Vec<Value>),
    Record { fields: &'a mut [Value] },
    Map(&'a mut RtMap),
    Tag1 { payload: &'a mut Value },
    Tag2 { a: &'a mut Value, b: &'a mut Value },
    TagN { values: &'a mut Vec<Value> },
    Draft { copy: &'a mut Option<Value> },
    Immutable,
}

fn record_layout(len: usize) -> Layout {
    let header_size = std::mem::size_of::<GcRecordHeader>();
    let total = len
        .checked_mul(std::mem::size_of::<Value>())
        .and_then(|bytes| header_size.checked_add(bytes))
        .unwrap_or_else(|| std::process::abort());
    Layout::from_size_align(total, 8).unwrap_or_else(|_| std::process::abort())
}

#[derive(Default)]
struct GcStats {
    allocs: u64,
    gc_cycles: u64,
    total_pause_ns: u64,
    max_pause_ns: u64,
    peak_live: usize,
    peak_bytes: usize,
}

#[repr(C)]
pub struct GcRuntime {
    pub top_frame: *mut RootFrameHeader,
    pub has_drafts: u8,
    all_objects: *mut GcHeader,
    live_count: usize,
    allocated_bytes: usize,
    next_gc_bytes: usize,
    pub(crate) draft_nodes: BTreeMap<Value, DraftNode>,
    suspended_top_frames: BTreeMap<u64, *mut RootFrameHeader>,
    roots: HashMap<Value, usize>,
    static_str_cache: HashMap<(usize, usize), Value>,
    tag_names: Vec<String>,
    record_shapes: Vec<RecordShape>,
    mark_stack: Vec<*mut GcHeader>,
    #[cfg(not(miri))]
    active: u64,
    stress: bool,
    stats_enabled: bool,
    stats: GcStats,
}

impl Default for GcRuntime {
    fn default() -> Self {
        Self::new(std::env::var_os("RIL_GC_STRESS").is_some())
    }
}

#[allow(
    unsafe_code,
    reason = "direct-pointer GC frees every node on its intrusive all_objects list"
)]
impl Drop for GcRuntime {
    fn drop(&mut self) {
        let mut cur = self.all_objects;
        self.all_objects = std::ptr::null_mut();
        while !cur.is_null() {
            // SAFETY: every node on `all_objects` was allocated by `GcRuntime` and not yet freed.
            let next = unsafe { std::ptr::read(&raw const (*cur).next) };
            // SAFETY: `cur` is uniquely owned by `GcRuntime` during `Drop` and freed exactly once.
            unsafe { Self::dealloc_node(cur) };
            cur = next;
        }
    }
}

#[allow(
    unsafe_code,
    reason = "direct-pointer GC manages compact repr(C) heap nodes and traverses RootFrameHeader chains"
)]
impl GcRuntime {
    pub fn new(stress: bool) -> Self {
        Self {
            top_frame: std::ptr::null_mut(),
            has_drafts: 0,
            all_objects: std::ptr::null_mut(),
            live_count: 0,
            allocated_bytes: 0,
            next_gc_bytes: MIN_GC_BYTES,
            draft_nodes: BTreeMap::new(),
            suspended_top_frames: BTreeMap::new(),
            roots: HashMap::new(),
            static_str_cache: HashMap::new(),
            tag_names: RESERVED_TAG_NAMES.iter().map(|&s| s.to_owned()).collect(),
            record_shapes: Vec::new(),
            mark_stack: Vec::new(),
            #[cfg(not(miri))]
            active: 0,
            stress,
            stats_enabled: std::env::var_os("RIL_GC_STATS").is_some(),
            stats: GcStats::default(),
        }
    }

    #[inline]
    pub(crate) fn sync_has_drafts(&mut self) {
        self.has_drafts = u8::from(!self.draft_nodes.is_empty());
    }

    pub fn intern_static_str(&mut self, text: &'static str) -> Value {
        let key = (text.as_ptr() as usize, text.len());
        if let Some(&cached) = self.static_str_cache.get(&key) {
            return cached;
        }
        let value = self.alloc_boxed(BoxedObj::Str(RtStr::from_static(text)));
        self.static_str_cache.insert(key, value);
        value
    }

    pub fn register_tag_name(&mut self, id: u32, name: &str) {
        let idx = id as usize;
        if idx >= self.tag_names.len() {
            self.tag_names.resize_with(idx + 1, String::new);
        }
        if let Some(slot) = self.tag_names.get_mut(idx) {
            *slot = name.to_owned();
        }
    }

    pub fn register_tag_names(&mut self, names: &[String]) {
        for (idx, name) in names.iter().enumerate() {
            if let Ok(id) = u32::try_from(idx) {
                self.register_tag_name(id, name);
            }
        }
    }

    #[inline]
    pub fn tag_name(&self, id: u32) -> &str {
        self.tag_names
            .get(id as usize)
            .map(String::as_str)
            .filter(|s| !s.is_empty())
            .unwrap_or("?")
    }

    pub(crate) fn register_record_shape(
        &mut self,
        id: u32,
        names: Vec<String>,
        kinds: Vec<FieldKind>,
    ) {
        let idx = id as usize;
        if idx >= self.record_shapes.len() {
            self.record_shapes
                .resize_with(idx + 1, RecordShape::default);
        }
        if let Some(slot) = self.record_shapes.get_mut(idx) {
            *slot = RecordShape { names, kinds };
        }
    }

    pub fn register_record_shapes(&mut self, shapes: &[Vec<(String, bool)>]) {
        for (idx, fields) in shapes.iter().enumerate() {
            if let Ok(id) = u32::try_from(idx) {
                let names = fields.iter().map(|(n, _)| n.clone()).collect();
                let kinds = fields
                    .iter()
                    .map(|(_, is_f64)| {
                        if *is_f64 {
                            FieldKind::RawF64
                        } else {
                            FieldKind::GcValue
                        }
                    })
                    .collect();
                self.register_record_shape(id, names, kinds);
            }
        }
    }

    #[inline]
    pub fn record_shape_names(&self, id: u32) -> &[String] {
        self.record_shapes
            .get(id as usize)
            .map_or(&[], |s| s.names.as_slice())
    }

    #[inline]
    pub(crate) fn record_field_kind(&self, shape: u32, index: usize) -> FieldKind {
        self.record_shapes
            .get(shape as usize)
            .and_then(|s| s.kinds.get(index).copied())
            .unwrap_or(FieldKind::GcValue)
    }

    #[inline]
    pub fn record_field_index(&self, shape: u32, name: &str) -> Option<usize> {
        self.record_shape_names(shape)
            .binary_search_by(|f| f.as_str().cmp(name))
            .ok()
    }

    pub fn report_stats_if_enabled(&self) {
        if !self.stats_enabled {
            return;
        }
        let pause_ms = (self.stats.total_pause_ns as f64) / 1_000_000.0;
        let max_pause_ms = (self.stats.max_pause_ns as f64) / 1_000_000.0;
        eprintln!(
            "RIL_GC_STATS {{\"allocs\":{},\"gc_cycles\":{},\"gc_pause_ms\":{pause_ms:.3},\"gc_max_pause_ms\":{max_pause_ms:.3},\"peak_live\":{},\"peak_slots\":{}}}",
            self.stats.allocs, self.stats.gc_cycles, self.stats.peak_live, self.stats.peak_bytes
        );
    }

    #[cfg(not(miri))]
    pub(crate) fn switch_coro(&mut self, coro: u64) -> u64 {
        let prev = self.active;
        if coro != prev {
            let next_top = self
                .suspended_top_frames
                .remove(&coro)
                .unwrap_or(std::ptr::null_mut());
            let prev_top = std::mem::replace(&mut self.top_frame, next_top);
            if !prev_top.is_null() {
                self.suspended_top_frames.insert(prev, prev_top);
            }
            self.active = coro;
        }
        prev
    }

    #[cfg(not(miri))]
    pub(crate) fn clear_coro_frames(&mut self, coro: u64) {
        self.suspended_top_frames.remove(&coro);
    }

    pub(crate) fn pin(&mut self, value: Value) {
        if !value.is_immediate() {
            *self.roots.entry(value).or_default() += 1;
        }
    }

    pub(crate) fn unpin(&mut self, value: Value) {
        if !value.is_immediate()
            && let Some(count) = self.roots.get_mut(&value)
        {
            *count -= 1;
            if *count == 0 {
                self.roots.remove(&value);
            }
        }
    }

    #[inline]
    fn should_collect(&self, bytes: usize) -> bool {
        self.stress || self.allocated_bytes.saturating_add(bytes) >= self.next_gc_bytes
    }

    #[inline]
    fn record_alloc(&mut self, hdr: *mut GcHeader, bytes: usize) -> Value {
        self.all_objects = hdr;
        self.live_count += 1;
        self.allocated_bytes = self.allocated_bytes.saturating_add(bytes);
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
            if self.allocated_bytes > self.stats.peak_bytes {
                self.stats.peak_bytes = self.allocated_bytes;
            }
        }
        Value::from_ptr(hdr)
    }

    #[inline]
    pub fn alloc_f64(&mut self, bits: u64) -> Value {
        let bytes = std::mem::size_of::<GcF64>();
        if self.should_collect(bytes) {
            self.collect_slice(&[]);
        }
        let node = Box::new(GcF64 {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_F64,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            bits,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    #[inline]
    pub fn alloc_tag1(&mut self, tag: u32, payload: Value) -> Value {
        let bytes = std::mem::size_of::<GcTag1>();
        if self.should_collect(bytes) {
            self.collect_slice(&[payload]);
        }
        let node = Box::new(GcTag1 {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_TAG1,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: tag,
            },
            payload,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    #[inline]
    pub fn alloc_tag2(&mut self, tag: u32, a: Value, b: Value) -> Value {
        let bytes = std::mem::size_of::<GcTag2>();
        if self.should_collect(bytes) {
            self.collect_slice(&[a, b]);
        }
        let node = Box::new(GcTag2 {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_TAG2,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: tag,
            },
            a,
            b,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    pub fn alloc_record(&mut self, shape: u32, fields: &[Value]) -> Value {
        let layout = record_layout(fields.len());
        let bytes = layout.size();
        if self.should_collect(bytes) {
            let mut extra = Vec::new();
            for (idx, &v) in fields.iter().enumerate() {
                if self.record_field_kind(shape, idx) == FieldKind::GcValue && !v.is_immediate() {
                    extra.push(v);
                }
            }
            self.collect_slice(&extra);
        }
        // SAFETY: `record_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let rec = raw.cast::<GcRecordHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `fields.len()` `Value`s.
        unsafe {
            std::ptr::write(
                rec,
                GcRecordHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind: KIND_RECORD,
                        flags: 0,
                        age: 0,
                        _pad: 0,
                        aux: shape,
                    },
                    len: fields.len(),
                },
            );
            let data = rec.add(1).cast::<Value>();
            for (idx, &val) in fields.iter().enumerate() {
                std::ptr::write(data.add(idx), val);
            }
        }
        self.record_alloc(raw.cast::<GcHeader>(), bytes)
    }

    pub fn alloc_record_zeroed(&mut self, shape: u32, len: usize) -> Value {
        let layout = record_layout(len);
        let bytes = layout.size();
        if self.should_collect(bytes) {
            self.collect_slice(&[]);
        }
        // SAFETY: `record_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let rec = raw.cast::<GcRecordHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `len` `Value`s.
        unsafe {
            std::ptr::write(
                rec,
                GcRecordHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind: KIND_RECORD,
                        flags: 0,
                        age: 0,
                        _pad: 0,
                        aux: shape,
                    },
                    len,
                },
            );
            let data = rec.add(1).cast::<Value>();
            for idx in 0..len {
                std::ptr::write(data.add(idx), Value::UNIT);
            }
        }
        self.record_alloc(raw.cast::<GcHeader>(), bytes)
    }

    pub fn alloc_array(&mut self, values: Vec<Value>) -> Value {
        let bytes =
            std::mem::size_of::<GcArray>() + values.capacity() * std::mem::size_of::<Value>();
        if self.should_collect(bytes) {
            self.collect_slice(&values);
        }
        let node = Box::new(GcArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_ARRAY,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    pub fn alloc_float_array(&mut self, values: Vec<f64>) -> Value {
        let bytes =
            std::mem::size_of::<GcFloatArray>() + values.capacity() * std::mem::size_of::<f64>();
        if self.should_collect(bytes) {
            self.collect_slice(&[]);
        }
        let node = Box::new(GcFloatArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_FLOAT_ARRAY,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    pub(crate) fn alloc_boxed(&mut self, payload: BoxedObj) -> Value {
        let bytes = std::mem::size_of::<GcBoxed>() + Self::boxed_extra_bytes(&payload);
        if self.should_collect(bytes) {
            let mut extra = Vec::new();
            Self::visit_boxed_children(&payload, |child| extra.push(child));
            self.collect_slice(&extra);
        }
        let node = Box::new(GcBoxed {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_BOXED,
                flags: 0,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            payload,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_alloc(hdr, bytes)
    }

    pub fn alloc(&mut self, object: Object) -> Value {
        match object {
            Object::Int(number) => {
                if let Some(value) = number.to_i64().and_then(Value::from_small_int) {
                    return value;
                }
                self.alloc_boxed(BoxedObj::Int(number))
            }
            Object::F64(bits) => self.alloc_f64(bits),
            Object::Str(s) => self.alloc_boxed(BoxedObj::Str(s)),
            Object::Bytes(b) => self.alloc_boxed(BoxedObj::Bytes(b)),
            Object::Array(values) => self.alloc_array(values),
            Object::FloatArray(values) => self.alloc_float_array(values),
            Object::Tuple(values) => self.alloc_boxed(BoxedObj::Tuple(values)),
            Object::Record { shape, fields } => self.alloc_record(shape, &fields),
            Object::Map(map) => self.alloc_boxed(BoxedObj::Map(map)),
            Object::Tag1 { tag, payload } => self.alloc_tag1(tag, payload),
            Object::Tag2 { tag, a, b } => self.alloc_tag2(tag, a, b),
            Object::TagN { tag, values } => self.alloc_boxed(BoxedObj::TagN { tag, values }),
            Object::Closure {
                function,
                arity,
                environment,
            } => self.alloc_boxed(BoxedObj::Closure {
                function,
                arity,
                environment,
            }),
            Object::Continuation(id) => self.alloc_boxed(BoxedObj::Continuation(id)),
            Object::Draft { copy } => self.alloc_boxed(BoxedObj::Draft { copy: Some(copy) }),
        }
    }

    fn boxed_extra_bytes(payload: &BoxedObj) -> usize {
        match payload {
            BoxedObj::Str(s) => s.len(),
            BoxedObj::Bytes(b) => b.len(),
            BoxedObj::Tuple(v) | BoxedObj::TagN { values: v, .. } => {
                v.capacity() * std::mem::size_of::<Value>()
            }
            BoxedObj::Map(m) => m.len() * 24,
            BoxedObj::Int(_)
            | BoxedObj::Closure { .. }
            | BoxedObj::Continuation(_)
            | BoxedObj::Draft { .. } => 0,
        }
    }

    fn visit_boxed_children(payload: &BoxedObj, mut visit: impl FnMut(Value)) {
        match payload {
            BoxedObj::Tuple(values) | BoxedObj::TagN { values, .. } => {
                for &v in values {
                    visit(v);
                }
            }
            BoxedObj::Map(map) => {
                for &(_, k, v) in map.entries() {
                    visit(k);
                    visit(v);
                }
            }
            BoxedObj::Closure { environment, .. } => visit(*environment),
            BoxedObj::Draft { copy: Some(copy) } => visit(*copy),
            BoxedObj::Draft { copy: None }
            | BoxedObj::Continuation(_)
            | BoxedObj::Int(_)
            | BoxedObj::Str(_)
            | BoxedObj::Bytes(_) => {}
        }
    }

    #[inline]
    pub fn object(&self, value: Value) -> Option<ObjRef<'_>> {
        let hdr = value.as_ptr()?;
        // SAFETY: `value` is a live heap pointer managed by `self` and borrowed for `'_`.
        unsafe {
            let kind = std::ptr::read(&raw const (*hdr).kind);
            match kind {
                KIND_TAG1 => {
                    let p = hdr.cast::<GcTag1>();
                    Some(ObjRef::Tag1 {
                        tag: std::ptr::read(&raw const (*p).header.aux),
                        payload: std::ptr::read(&raw const (*p).payload),
                    })
                }
                KIND_TAG2 => {
                    let p = hdr.cast::<GcTag2>();
                    Some(ObjRef::Tag2 {
                        tag: std::ptr::read(&raw const (*p).header.aux),
                        a: std::ptr::read(&raw const (*p).a),
                        b: std::ptr::read(&raw const (*p).b),
                    })
                }
                KIND_F64 => {
                    let p = hdr.cast::<GcF64>();
                    Some(ObjRef::F64(std::ptr::read(&raw const (*p).bits)))
                }
                KIND_RECORD => {
                    let p = hdr.cast::<GcRecordHeader>();
                    let shape = std::ptr::read(&raw const (*p).header.aux);
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let fields = if len == 0 {
                        &[]
                    } else {
                        std::slice::from_raw_parts(data, len)
                    };
                    Some(ObjRef::Record { shape, fields })
                }
                KIND_ARRAY => {
                    let p = &*hdr.cast::<GcArray>();
                    Some(ObjRef::Array(p.as_slice()))
                }
                KIND_FLOAT_ARRAY => {
                    let p = &*hdr.cast::<GcFloatArray>();
                    Some(ObjRef::FloatArray(p.as_slice()))
                }
                KIND_BOXED => {
                    let p = &*hdr.cast::<GcBoxed>();
                    match &p.payload {
                        BoxedObj::Int(n) => Some(ObjRef::Int(n)),
                        BoxedObj::Str(s) => Some(ObjRef::Str(s)),
                        BoxedObj::Bytes(b) => Some(ObjRef::Bytes(b.as_ref())),
                        BoxedObj::Tuple(v) => Some(ObjRef::Tuple(v.as_slice())),
                        BoxedObj::TagN { tag, values } => Some(ObjRef::TagN {
                            tag: *tag,
                            values: values.as_slice(),
                        }),
                        BoxedObj::Map(m) => Some(ObjRef::Map(m)),
                        BoxedObj::Closure {
                            function,
                            arity,
                            environment,
                        } => Some(ObjRef::Closure {
                            function: *function,
                            arity: *arity,
                            environment: *environment,
                        }),
                        BoxedObj::Continuation(id) => Some(ObjRef::Continuation(*id)),
                        BoxedObj::Draft { copy } => copy.map(|copy| ObjRef::Draft { copy }),
                    }
                }
                _ => None,
            }
        }
    }

    #[inline]
    pub(crate) fn object_mut(&mut self, value: Value) -> Option<ObjMut<'_>> {
        let hdr = value.as_ptr()?;
        // SAFETY: `value` is a live heap pointer uniquely borrowed via `&mut self`.
        unsafe {
            let kind = std::ptr::read(&raw const (*hdr).kind);
            match kind {
                KIND_TAG1 => {
                    let p = &mut *hdr.cast::<GcTag1>();
                    Some(ObjMut::Tag1 {
                        payload: &mut p.payload,
                    })
                }
                KIND_TAG2 => {
                    let p = &mut *hdr.cast::<GcTag2>();
                    Some(ObjMut::Tag2 {
                        a: &mut p.a,
                        b: &mut p.b,
                    })
                }
                KIND_RECORD => {
                    let p = hdr.cast::<GcRecordHeader>();
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let fields = if len == 0 {
                        &mut []
                    } else {
                        std::slice::from_raw_parts_mut(data, len)
                    };
                    Some(ObjMut::Record { fields })
                }
                KIND_ARRAY => Some(ObjMut::Array(&mut *hdr.cast::<GcArray>())),
                KIND_FLOAT_ARRAY => Some(ObjMut::FloatArray(&mut *hdr.cast::<GcFloatArray>())),
                KIND_BOXED => {
                    let p = &mut *hdr.cast::<GcBoxed>();
                    match &mut p.payload {
                        BoxedObj::Tuple(v) => Some(ObjMut::Tuple(v)),
                        BoxedObj::TagN { values, .. } => Some(ObjMut::TagN { values }),
                        BoxedObj::Map(m) => Some(ObjMut::Map(m)),
                        BoxedObj::Draft { copy } => Some(ObjMut::Draft { copy }),
                        BoxedObj::Int(_)
                        | BoxedObj::Str(_)
                        | BoxedObj::Bytes(_)
                        | BoxedObj::Closure { .. }
                        | BoxedObj::Continuation(_) => Some(ObjMut::Immutable),
                    }
                }
                KIND_F64 => Some(ObjMut::Immutable),
                _ => None,
            }
        }
    }

    /// Shallow-clones a mutable/shared heap node for `derive` drafts.
    pub(crate) fn shallow_clone_node(&mut self, value: Value) -> Option<Value> {
        let hdr = value.as_ptr()?;
        // SAFETY: `value` is a live GC heap pointer owned by `self`.
        let kind = unsafe { std::ptr::read(&raw const (*hdr).kind) };
        match kind {
            KIND_TAG1 => {
                // SAFETY: `kind == KIND_TAG1` guarantees `hdr` points to a valid `GcTag1`.
                let (tag, payload) = unsafe {
                    let p = hdr.cast::<GcTag1>();
                    (
                        std::ptr::read(&raw const (*p).header.aux),
                        std::ptr::read(&raw const (*p).payload),
                    )
                };
                Some(self.alloc_tag1(tag, payload))
            }
            KIND_TAG2 => {
                // SAFETY: `kind == KIND_TAG2` guarantees `hdr` points to a valid `GcTag2`.
                let (tag, a, b) = unsafe {
                    let p = hdr.cast::<GcTag2>();
                    (
                        std::ptr::read(&raw const (*p).header.aux),
                        std::ptr::read(&raw const (*p).a),
                        std::ptr::read(&raw const (*p).b),
                    )
                };
                Some(self.alloc_tag2(tag, a, b))
            }
            KIND_RECORD => {
                // SAFETY: `kind == KIND_RECORD` guarantees `hdr` points to `GcRecordHeader` + `len` fields.
                let (shape, fields) = unsafe {
                    let p = hdr.cast::<GcRecordHeader>();
                    let shape = std::ptr::read(&raw const (*p).header.aux);
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let slice = if len == 0 {
                        &[]
                    } else {
                        std::slice::from_raw_parts(data, len)
                    };
                    (shape, slice.to_vec())
                };
                Some(self.alloc_record(shape, &fields))
            }
            KIND_ARRAY => {
                // SAFETY: `kind == KIND_ARRAY` guarantees `hdr` points to a valid `GcArray`.
                let items = unsafe { (&*hdr.cast::<GcArray>()).as_slice().to_vec() };
                Some(self.alloc_array(items))
            }
            KIND_FLOAT_ARRAY => {
                // SAFETY: `kind == KIND_FLOAT_ARRAY` guarantees `hdr` points to a valid `GcFloatArray`.
                let items = unsafe { (&*hdr.cast::<GcFloatArray>()).as_slice().to_vec() };
                Some(self.alloc_float_array(items))
            }
            KIND_BOXED => {
                // SAFETY: `kind == KIND_BOXED` guarantees `hdr` points to a valid `GcBoxed`.
                let cloned = unsafe {
                    match &(&*hdr.cast::<GcBoxed>()).payload {
                        BoxedObj::Tuple(v) => Some(BoxedObj::Tuple(v.clone())),
                        BoxedObj::TagN { tag, values } => Some(BoxedObj::TagN {
                            tag: *tag,
                            values: values.clone(),
                        }),
                        BoxedObj::Map(m) => Some(BoxedObj::Map(m.clone())),
                        _ => None,
                    }
                }?;
                Some(self.alloc_boxed(cloned))
            }
            _ => None,
        }
    }

    pub fn safepoint(&mut self) {
        if self.stress || self.allocated_bytes >= self.next_gc_bytes {
            self.collect_slice(&[]);
        }
    }

    fn push_stack_frames(head: *mut RootFrameHeader, pending: &mut Vec<*mut GcHeader>) {
        let mut cursor = head;
        while !cursor.is_null() {
            // SAFETY: every linked RootFrameHeader lives on a live active or suspended
            // fiber stack frame and is followed by `count` initialized `Value` words.
            let (prev, count, slots) = unsafe {
                let prev = std::ptr::read(&raw const (*cursor).prev);
                let count = std::ptr::read(&raw const (*cursor).count);
                let slots_ptr = cursor.add(1).cast::<Value>();
                (prev, count, slots_ptr)
            };
            for i in 0..count {
                // SAFETY: generated prologues zero-initialize all `count` slots before linking.
                let slot = unsafe { std::ptr::read(slots.add(i)) };
                if let Some(ptr) = slot.as_ptr() {
                    pending.push(ptr);
                }
            }
            cursor = prev;
        }
    }

    unsafe fn node_size(hdr: *mut GcHeader) -> usize {
        // SAFETY: caller guarantees `hdr` is a live GC node.
        let kind = unsafe { std::ptr::read(&raw const (*hdr).kind) };
        match kind {
            KIND_TAG1 => std::mem::size_of::<GcTag1>(),
            KIND_TAG2 => std::mem::size_of::<GcTag2>(),
            KIND_F64 => std::mem::size_of::<GcF64>(),
            KIND_RECORD => {
                // SAFETY: `kind == KIND_RECORD` guarantees `hdr` points to `GcRecordHeader`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcRecordHeader>()).len) };
                record_layout(len).size()
            }
            KIND_ARRAY => {
                // SAFETY: `kind == KIND_ARRAY` guarantees `hdr` points to `GcArray`.
                let cap = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcArray>()).cap) };
                std::mem::size_of::<GcArray>() + cap * std::mem::size_of::<Value>()
            }
            KIND_FLOAT_ARRAY => {
                // SAFETY: `kind == KIND_FLOAT_ARRAY` guarantees `hdr` points to `GcFloatArray`.
                let cap = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcFloatArray>()).cap) };
                std::mem::size_of::<GcFloatArray>() + cap * std::mem::size_of::<f64>()
            }
            KIND_BOXED => {
                // SAFETY: `kind == KIND_BOXED` guarantees `hdr` points to `GcBoxed`.
                let boxed = unsafe { &*hdr.cast::<GcBoxed>() };
                std::mem::size_of::<GcBoxed>() + Self::boxed_extra_bytes(&boxed.payload)
            }
            _ => 16,
        }
    }

    unsafe fn dealloc_node(hdr: *mut GcHeader) {
        // SAFETY: caller guarantees `hdr` is uniquely owned and being freed once.
        let kind = unsafe { std::ptr::read(&raw const (*hdr).kind) };
        match kind {
            KIND_TAG1 => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcTag1 { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcTag1>()) };
            }
            KIND_TAG2 => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcTag2 { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcTag2>()) };
            }
            KIND_F64 => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcF64 { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcF64>()) };
            }
            KIND_RECORD => {
                // SAFETY: allocated with `std::alloc::alloc(record_layout(len))`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcRecordHeader>()).len) };
                let layout = record_layout(len);
                // SAFETY: `hdr` and `layout` match the original `alloc` call.
                unsafe { dealloc(hdr.cast::<u8>(), layout) };
            }
            KIND_ARRAY => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcArray { .. }))`.
                let mut boxed = unsafe { Box::from_raw(hdr.cast::<GcArray>()) };
                boxed.drop_backing();
            }
            KIND_FLOAT_ARRAY => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcFloatArray { .. }))`.
                let mut boxed = unsafe { Box::from_raw(hdr.cast::<GcFloatArray>()) };
                boxed.drop_backing();
            }
            KIND_BOXED => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcBoxed { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcBoxed>()) };
            }
            _ => {}
        }
    }

    pub fn collect(&mut self, additional: Vec<Value>) {
        self.collect_slice(&additional);
    }

    fn collect_slice(&mut self, additional: &[Value]) {
        let start = self.stats_enabled.then(std::time::Instant::now);
        let mut pending = std::mem::take(&mut self.mark_stack);
        pending.clear();
        for &v in self.roots.keys() {
            if let Some(p) = v.as_ptr() {
                pending.push(p);
            }
        }
        for &v in self.static_str_cache.values() {
            if let Some(p) = v.as_ptr() {
                pending.push(p);
            }
        }
        for &v in additional {
            if let Some(p) = v.as_ptr() {
                pending.push(p);
            }
        }
        Self::push_stack_frames(self.top_frame, &mut pending);
        for &suspended in self.suspended_top_frames.values() {
            Self::push_stack_frames(suspended, &mut pending);
        }

        while let Some(hdr) = pending.pop() {
            // SAFETY: every pointer in `pending` came from a live root or marked heap object.
            unsafe {
                let flags = std::ptr::read(&raw const (*hdr).flags);
                if (flags & FLAG_MARKED) != 0 {
                    continue;
                }
                std::ptr::write(&raw mut (*hdr).flags, flags | FLAG_MARKED);
                let kind = std::ptr::read(&raw const (*hdr).kind);
                match kind {
                    KIND_TAG1 => {
                        let payload = std::ptr::read(&raw const (*hdr.cast::<GcTag1>()).payload);
                        if let Some(p) = payload.as_ptr() {
                            pending.push(p);
                        }
                    }
                    KIND_TAG2 => {
                        let p = hdr.cast::<GcTag2>();
                        let a = std::ptr::read(&raw const (*p).a);
                        let b = std::ptr::read(&raw const (*p).b);
                        if let Some(pa) = a.as_ptr() {
                            pending.push(pa);
                        }
                        if let Some(pb) = b.as_ptr() {
                            pending.push(pb);
                        }
                    }
                    KIND_RECORD => {
                        let p = hdr.cast::<GcRecordHeader>();
                        let shape = std::ptr::read(&raw const (*p).header.aux);
                        let len = std::ptr::read(&raw const (*p).len);
                        let data = p.add(1).cast::<Value>();
                        let kinds = self
                            .record_shapes
                            .get(shape as usize)
                            .map_or(&[][..], |s| s.kinds.as_slice());
                        for idx in 0..len {
                            if kinds.get(idx).copied().unwrap_or(FieldKind::GcValue)
                                == FieldKind::GcValue
                            {
                                let val = std::ptr::read(data.add(idx));
                                if let Some(child) = val.as_ptr() {
                                    pending.push(child);
                                }
                            }
                        }
                    }
                    KIND_ARRAY => {
                        let arr = &*hdr.cast::<GcArray>();
                        for &val in arr.as_slice() {
                            if let Some(child) = val.as_ptr() {
                                pending.push(child);
                            }
                        }
                    }
                    KIND_BOXED => {
                        let boxed = &*hdr.cast::<GcBoxed>();
                        Self::visit_boxed_children(&boxed.payload, |child| {
                            if let Some(p) = child.as_ptr() {
                                pending.push(p);
                            }
                        });
                    }
                    KIND_F64 | KIND_FLOAT_ARRAY => {}
                    _ => {}
                }
            }
        }

        // Prune dead draft nodes BEFORE sweeping unmarked objects so we never dereference freed pointers.
        if !self.draft_nodes.is_empty() {
            let is_marked = |v: Value| {
                v.as_ptr().is_some_and(|p| {
                    // SAFETY: sweep has not freed any nodes on `all_objects` yet.
                    let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                    (flags & FLAG_MARKED) != 0
                })
            };
            self.draft_nodes
                .retain(|&value, node| is_marked(value) && is_marked(node.draft));
            self.sync_has_drafts();
        }

        // Intrusive sweep over `all_objects`.
        let mut surviving = 0usize;
        let mut surviving_bytes = 0usize;
        let mut head: *mut GcHeader = std::ptr::null_mut();
        let mut cur = self.all_objects;
        while !cur.is_null() {
            // SAFETY: every node on `all_objects` is uniquely owned by `self` during sweep.
            unsafe {
                let next = std::ptr::read(&raw const (*cur).next);
                let flags = std::ptr::read(&raw const (*cur).flags);
                if (flags & FLAG_MARKED) != 0 {
                    std::ptr::write(&raw mut (*cur).flags, flags & !FLAG_MARKED);
                    std::ptr::write(&raw mut (*cur).next, head);
                    head = cur;
                    surviving += 1;
                    surviving_bytes = surviving_bytes.saturating_add(Self::node_size(cur));
                } else {
                    Self::dealloc_node(cur);
                }
                cur = next;
            }
        }
        self.all_objects = head;
        self.live_count = surviving;
        self.allocated_bytes = surviving_bytes;
        self.mark_stack = pending;
        self.next_gc_bytes = surviving_bytes.saturating_mul(2).max(MIN_GC_BYTES);

        if let Some(t0) = start {
            let elapsed = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
            self.stats.gc_cycles += 1;
            self.stats.total_pause_ns = self.stats.total_pause_ns.saturating_add(elapsed);
            if elapsed > self.stats.max_pause_ns {
                self.stats.max_pause_ns = elapsed;
            }
        }
    }

    pub fn live_objects(&self) -> usize {
        self.live_count
    }

    /// Updates a static-layout record field by dynamic string key (binary search on shape names).
    pub fn set_record_field(&mut self, target: Value, key: Value, value: Value) -> bool {
        let Some(ObjRef::Str(key_str)) = self.object(key) else {
            return false;
        };
        let Some(ObjRef::Record { shape, .. }) = self.object(target) else {
            return false;
        };
        let Some(idx) = self.record_field_index(shape, key_str.as_str()) else {
            return false;
        };
        let stored = if self.record_field_kind(shape, idx) == FieldKind::RawF64 {
            let Some(ObjRef::F64(bits)) = self.object(value) else {
                return false;
            };
            Value(bits)
        } else {
            value
        };
        let Some(ObjMut::Record { fields }) = self.object_mut(target) else {
            return false;
        };
        let Some(slot) = fields.get_mut(idx) else {
            return false;
        };
        *slot = stored;
        true
    }
}
