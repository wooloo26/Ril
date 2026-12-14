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
pub const KIND_CLOSURE: u8 = 8;
pub const KIND_TUPLE: u8 = 9;
pub const KIND_TAG_N: u8 = 10;

/// Header flag bits (shared with Cranelift inline write barriers).
/// - Bit 0 (`0x01`): Major GC flip-bit mark parity (matches `GcRuntime.mark_bit` when live).
/// - Bit 1 (`0x02`): Object lives in the young nursery generation.
/// - Bit 2 (`0x04`): Object is allocated inside an Immix 64 KiB block (POD, no Drop).
/// - Bit 3 (`0x08`): Old-Gen object is already queued in `GcRuntime.remembered_set`.
pub const FLAG_MARK_MASK: u8 = 0x01;
pub const FLAG_YOUNG: u8 = 0x02;
pub const FLAG_IMMIX: u8 = 0x04;
pub const FLAG_REMEMBERED: u8 = 0x08;

/// Immix block geometry (64 KiB aligned blocks with 256-byte lines; 4 KiB under Miri).
#[cfg(not(miri))]
const BLOCK_SHIFT: usize = 16;
#[cfg(miri)]
const BLOCK_SHIFT: usize = 12;

const BLOCK_SIZE: usize = 1 << BLOCK_SHIFT;
const BLOCK_MASK: usize = BLOCK_SIZE - 1;

#[cfg(not(miri))]
const LINE_SHIFT: usize = 8;
#[cfg(miri)]
const LINE_SHIFT: usize = 7;

const LINE_SIZE: usize = 1 << LINE_SHIFT;
const LINES_PER_BLOCK: usize = BLOCK_SIZE / LINE_SIZE;

/// Nursery byte budget before triggering a Minor GC (2 MiB; 16 KiB under Miri).
#[cfg(not(miri))]
const NURSERY_BUDGET: usize = 2 * 1024 * 1024;
#[cfg(miri)]
const NURSERY_BUDGET: usize = 16 * 1024;

/// Initial Old-Gen byte budget before the first Major GC (2 MiB; 64 KiB under Miri).
#[cfg(not(miri))]
const MIN_MAJOR_GC_BYTES: usize = 2 * 1024 * 1024;
#[cfg(miri)]
const MIN_MAJOR_GC_BYTES: usize = 64 * 1024;

/// Maximum Immix object size (larger records fall back to the Old-Gen malloc list).
const MAX_IMMIX_OBJ_SIZE: usize = 2048;

/// Maximum number of empty 64 KiB blocks retained in `free_blocks` before returning to OS.
const MAX_CACHED_FREE_BLOCKS: usize = 64;

#[repr(C, align(8))]
struct ImmixBlockHeader {
    line_marks: [u8; LINES_PER_BLOCK],
    live_lines: u16,
    is_old: bool,
    _pad: u8,
    next: *mut ImmixBlockHeader,
}

const FIRST_USABLE_LINE: usize = std::mem::size_of::<ImmixBlockHeader>().div_ceil(LINE_SIZE);
const FIRST_USABLE_OFFSET: usize = FIRST_USABLE_LINE * LINE_SIZE;

fn block_layout() -> Layout {
    Layout::from_size_align(BLOCK_SIZE, BLOCK_SIZE).unwrap_or_else(|_| std::process::abort())
}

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

#[allow(
    unsafe_code,
    reason = "GcRawVec stores raw Vec parts at fixed C offsets for inline Cranelift access"
)]
impl<T> GcRawVec<T> {
    fn from_vec(header: GcHeader, vec: Vec<T>) -> Self {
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
        self.with_vec(|v| v.push(value));
    }

    pub(crate) fn pop(&mut self) -> Option<T> {
        self.with_vec(Vec::pop)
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
    Map(RtMap),
    Continuation(u64),
    Draft { copy: Option<Value> },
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
    Tuple(&'a mut [Value]),
    Record { fields: &'a mut [Value] },
    Map(&'a mut RtMap),
    Tag1 { payload: &'a mut Value },
    Tag2 { a: &'a mut Value, b: &'a mut Value },
    TagN { values: &'a mut [Value] },
    Draft { copy: &'a mut Option<Value> },
    Immutable,
}

fn inline_tail_layout(header_size: usize, len: usize) -> Layout {
    let total = len
        .checked_mul(std::mem::size_of::<Value>())
        .and_then(|bytes| header_size.checked_add(bytes))
        .unwrap_or_else(|| std::process::abort());
    Layout::from_size_align(total, 8).unwrap_or_else(|_| std::process::abort())
}

fn record_layout(len: usize) -> Layout {
    inline_tail_layout(std::mem::size_of::<GcRecordHeader>(), len)
}

fn seq_layout(len: usize) -> Layout {
    inline_tail_layout(std::mem::size_of::<GcSeqHeader>(), len)
}

#[derive(Default)]
struct GcStats {
    allocs: u64,
    gc_cycles: u64,
    minor_cycles: u64,
    total_pause_ns: u64,
    max_pause_ns: u64,
    peak_live: usize,
    peak_bytes: usize,
}

#[repr(C)]
pub struct GcRuntime {
    pub top_frame: *mut RootFrameHeader,
    pub has_drafts: u8,
    /// Current Major GC mark parity bit (`0` or `1`), flipped on each Major GC.
    mark_bit: u8,
    /// Active bump-allocation cursor and end inside the current nursery `ImmixBlock`.
    bump_cursor: *mut u8,
    bump_limit: *mut u8,
    /// Intrusive lists of 64 KiB `ImmixBlockHeader` blocks.
    nursery_blocks: *mut ImmixBlockHeader,
    old_blocks: *mut ImmixBlockHeader,
    free_blocks: *mut ImmixBlockHeader,
    free_block_count: usize,
    /// Non-Immix Old-Gen objects (`GcArray`, `GcFloatArray`, `GcBoxed`, large `GcRecord`).
    all_objects: *mut GcHeader,
    /// Old-Gen objects holding pointers to Young objects (populated by write barriers).
    remembered_set: Vec<*mut GcHeader>,
    live_count: usize,
    nursery_live_allocs: usize,
    nursery_bytes: usize,
    old_malloc_bytes: usize,
    old_immix_bytes: usize,
    next_major_gc_bytes: usize,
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
    reason = "generational Immix GC frees every Immix block and Old-Gen malloc node on Drop"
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
        for list in [
            std::mem::replace(&mut self.nursery_blocks, std::ptr::null_mut()),
            std::mem::replace(&mut self.old_blocks, std::ptr::null_mut()),
            std::mem::replace(&mut self.free_blocks, std::ptr::null_mut()),
        ] {
            let mut blk = list;
            while !blk.is_null() {
                // SAFETY: every block was allocated with `block_layout()` and not yet freed.
                let next = unsafe { std::ptr::read(&raw const (*blk).next) };
                // SAFETY: `blk` matches `block_layout()`.
                unsafe { dealloc(blk.cast::<u8>(), block_layout()) };
                blk = next;
            }
        }
    }
}

#[allow(
    unsafe_code,
    reason = "generational Immix GC manages aligned 64 KiB bump blocks, compact repr(C) nodes, and RootFrameHeader chains"
)]
impl GcRuntime {
    pub fn new(stress: bool) -> Self {
        Self {
            top_frame: std::ptr::null_mut(),
            has_drafts: 0,
            mark_bit: 0,
            bump_cursor: std::ptr::null_mut(),
            bump_limit: std::ptr::null_mut(),
            nursery_blocks: std::ptr::null_mut(),
            old_blocks: std::ptr::null_mut(),
            free_blocks: std::ptr::null_mut(),
            free_block_count: 0,
            all_objects: std::ptr::null_mut(),
            remembered_set: Vec::new(),
            live_count: 0,
            nursery_live_allocs: 0,
            nursery_bytes: 0,
            old_malloc_bytes: 0,
            old_immix_bytes: 0,
            next_major_gc_bytes: MIN_MAJOR_GC_BYTES,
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
            "RIL_GC_STATS {{\"allocs\":{},\"gc_cycles\":{},\"minor_cycles\":{},\"gc_pause_ms\":{pause_ms:.3},\"gc_max_pause_ms\":{max_pause_ms:.3},\"peak_live\":{},\"peak_slots\":{}}}",
            self.stats.allocs,
            self.stats.gc_cycles,
            self.stats.minor_cycles,
            self.stats.peak_live,
            self.stats.peak_bytes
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

    /// Generational write barrier: records an Old-Gen parent when storing a Young child pointer.
    #[inline]
    pub(crate) fn write_barrier(&mut self, parent: Value, child: Value) {
        let (Some(p_hdr), Some(c_hdr)) = (parent.as_ptr(), child.as_ptr()) else {
            return;
        };
        // SAFETY: `parent` and `child` are live GC heap pointers.
        unsafe {
            let p_flags = std::ptr::read(&raw const (*p_hdr).flags);
            if (p_flags & (FLAG_YOUNG | FLAG_REMEMBERED)) == 0 {
                let c_flags = std::ptr::read(&raw const (*c_hdr).flags);
                if (c_flags & FLAG_YOUNG) != 0 {
                    std::ptr::write(&raw mut (*p_hdr).flags, p_flags | FLAG_REMEMBERED);
                    self.remembered_set.push(p_hdr);
                }
            }
        }
    }

    /// Records an Old-Gen parent into `remembered_set` (called from Cranelift inline write barriers).
    #[inline]
    pub(crate) fn remember_parent(&mut self, parent: Value) {
        let Some(p_hdr) = parent.as_ptr() else {
            return;
        };
        // SAFETY: `parent` is a live Old-Gen GC heap pointer.
        unsafe {
            let p_flags = std::ptr::read(&raw const (*p_hdr).flags);
            if (p_flags & (FLAG_YOUNG | FLAG_REMEMBERED)) == 0 {
                std::ptr::write(&raw mut (*p_hdr).flags, p_flags | FLAG_REMEMBERED);
                self.remembered_set.push(p_hdr);
            }
        }
    }

    #[inline]
    fn is_young_value(val: Value) -> bool {
        val.as_ptr().is_some_and(|p| {
            // SAFETY: `val` is a live GC heap pointer.
            (unsafe { std::ptr::read(&raw const (*p).flags) } & FLAG_YOUNG) != 0
        })
    }

    #[inline]
    fn remember_if_young_children(&mut self, parent_hdr: *mut GcHeader, has_young: bool) {
        if has_young {
            // SAFETY: `parent_hdr` was just allocated in Old Gen.
            unsafe {
                let flags = std::ptr::read(&raw const (*parent_hdr).flags);
                if (flags & FLAG_REMEMBERED) == 0 {
                    std::ptr::write(&raw mut (*parent_hdr).flags, flags | FLAG_REMEMBERED);
                    self.remembered_set.push(parent_hdr);
                }
            }
        }
    }

    #[inline]
    fn total_bytes(&self) -> usize {
        self.nursery_bytes
            .saturating_add(self.old_malloc_bytes)
            .saturating_add(self.old_immix_bytes)
    }

    #[inline]
    fn should_collect_old(&self, bytes: usize) -> bool {
        self.stress
            || self
                .old_malloc_bytes
                .saturating_add(self.old_immix_bytes)
                .saturating_add(bytes)
                >= self.next_major_gc_bytes
    }

    /// Fast-path in-bounds bump allocation inside the current nursery block.
    #[inline]
    fn try_bump_fast(&mut self, size: usize) -> Option<*mut u8> {
        if self.stress || self.bump_cursor.is_null() {
            return None;
        }
        // SAFETY: `bump_cursor` and `bump_limit` point into the same active `ImmixBlock`
        // with `bump_cursor <= bump_limit`.
        let remaining = unsafe { self.bump_limit.offset_from(self.bump_cursor) };
        if remaining >= 0 && size <= remaining as usize {
            let ptr = self.bump_cursor;
            // SAFETY: `size <= remaining`, so `ptr.add(size) <= bump_limit` stays in bounds.
            self.bump_cursor = unsafe { ptr.add(size) };
            self.nursery_bytes = self.nursery_bytes.saturating_add(size);
            Some(ptr)
        } else {
            None
        }
    }

    /// Bump-allocates `size` (8-byte aligned, `<= MAX_IMMIX_OBJ_SIZE`) inside the young nursery.
    #[inline]
    fn alloc_immix(&mut self, size: usize, additional: &[Value]) -> *mut u8 {
        debug_assert!(size.is_multiple_of(8) && size <= MAX_IMMIX_OBJ_SIZE);
        if let Some(ptr) = self.try_bump_fast(size) {
            return ptr;
        }
        if self.stress {
            self.collect_major(additional);
        }
        self.alloc_immix_slow(size, additional)
    }

    #[cold]
    #[inline(never)]
    fn alloc_immix_slow(&mut self, size: usize, additional: &[Value]) -> *mut u8 {
        if !self.stress && self.nursery_bytes.saturating_add(size) >= NURSERY_BUDGET {
            self.collect_minor(additional);
        }
        let block = if !self.free_blocks.is_null() {
            let blk = self.free_blocks;
            // SAFETY: `free_blocks` holds valid `ImmixBlockHeader` blocks.
            let next = unsafe { std::ptr::read(&raw const (*blk).next) };
            self.free_blocks = next;
            self.free_block_count = self.free_block_count.saturating_sub(1);
            blk
        } else {
            let layout = block_layout();
            // SAFETY: `block_layout()` is `BLOCK_SIZE` aligned and non-zero.
            let raw = unsafe { alloc(layout) };
            if raw.is_null() {
                std::alloc::handle_alloc_error(layout);
            }
            // Expose the full 64 KiB block's provenance once so `block_of(obj_ptr)` is Miri-clean.
            let _ = raw.expose_provenance();
            raw.cast::<ImmixBlockHeader>()
        };
        // SAFETY: `block` is uniquely owned and `BLOCK_SIZE` bytes wide.
        unsafe {
            std::ptr::write(
                block,
                ImmixBlockHeader {
                    line_marks: [0; LINES_PER_BLOCK],
                    live_lines: 0,
                    is_old: false,
                    _pad: 0,
                    next: self.nursery_blocks,
                },
            );
            self.nursery_blocks = block;
            let base = block.cast::<u8>();
            let start = base.add(FIRST_USABLE_OFFSET);
            self.bump_cursor = start.add(size);
            self.bump_limit = base.add(BLOCK_SIZE);
            self.nursery_bytes = self.nursery_bytes.saturating_add(size);
            start
        }
    }

    #[inline]
    fn record_young_alloc(&mut self, hdr: *mut GcHeader) -> Value {
        self.live_count += 1;
        self.nursery_live_allocs += 1;
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
            let total = self.total_bytes();
            if total > self.stats.peak_bytes {
                self.stats.peak_bytes = total;
            }
        }
        Value::from_ptr(hdr)
    }

    #[inline]
    fn record_old_alloc(&mut self, hdr: *mut GcHeader, bytes: usize) -> Value {
        self.all_objects = hdr;
        self.live_count += 1;
        self.old_malloc_bytes = self.old_malloc_bytes.saturating_add(bytes);
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
            let total = self.total_bytes();
            if total > self.stats.peak_bytes {
                self.stats.peak_bytes = total;
            }
        }
        Value::from_ptr(hdr)
    }

    #[inline]
    fn young_flags(&self) -> u8 {
        self.mark_bit | FLAG_YOUNG | FLAG_IMMIX
    }

    #[inline]
    pub fn alloc_f64(&mut self, bits: u64) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcF64>(), &[]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcF64`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcF64>(),
                GcF64 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_F64,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: 0,
                    },
                    bits,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_tag1(&mut self, tag: u32, payload: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcTag1>(), &[payload]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcTag1`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcTag1>(),
                GcTag1 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_TAG1,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: tag,
                    },
                    payload,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_tag2(&mut self, tag: u32, a: Value, b: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcTag2>(), &[a, b]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcTag2`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcTag2>(),
                GcTag2 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_TAG2,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: tag,
                    },
                    a,
                    b,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_closure(&mut self, function: *const u8, arity: u64, environment: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcClosure>(), &[environment]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcClosure`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcClosure>(),
                GcClosure {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_CLOSURE,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: 0,
                    },
                    function,
                    arity,
                    environment,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    fn alloc_seq(&mut self, kind: u8, aux: u32, values: &[Value]) -> Value {
        let layout = seq_layout(values.len());
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, values);
            let seq = raw.cast::<GcSeqHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `values.len()` `Value`s.
            unsafe {
                std::ptr::write(
                    seq,
                    GcSeqHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux,
                        },
                        len: values.len(),
                    },
                );
                let data = seq.add(1).cast::<Value>();
                for (idx, &val) in values.iter().enumerate() {
                    std::ptr::write(data.add(idx), val);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(values);
        }
        // SAFETY: `seq_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let mut has_young = false;
        let seq = raw.cast::<GcSeqHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `values.len()` `Value`s.
        unsafe {
            std::ptr::write(
                seq,
                GcSeqHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    len: values.len(),
                },
            );
            let data = seq.add(1).cast::<Value>();
            for (idx, &val) in values.iter().enumerate() {
                if Self::is_young_value(val) {
                    has_young = true;
                }
                std::ptr::write(data.add(idx), val);
            }
        }
        let hdr = raw.cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    fn alloc_seq_zeroed(&mut self, kind: u8, aux: u32, len: usize) -> Value {
        let layout = seq_layout(len);
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, &[]);
            let seq = raw.cast::<GcSeqHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `len` `Value`s.
            unsafe {
                std::ptr::write(
                    seq,
                    GcSeqHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux,
                        },
                        len,
                    },
                );
                let data = seq.add(1).cast::<Value>();
                for idx in 0..len {
                    std::ptr::write(data.add(idx), Value::UNIT);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        // SAFETY: `seq_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let seq = raw.cast::<GcSeqHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `len` `Value`s.
        unsafe {
            std::ptr::write(
                seq,
                GcSeqHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    len,
                },
            );
            let data = seq.add(1).cast::<Value>();
            for idx in 0..len {
                std::ptr::write(data.add(idx), Value::UNIT);
            }
        }
        self.record_old_alloc(raw.cast::<GcHeader>(), bytes)
    }

    #[inline]
    pub fn alloc_tuple(&mut self, values: &[Value]) -> Value {
        self.alloc_seq(KIND_TUPLE, 0, values)
    }

    #[inline]
    pub fn alloc_tuple_zeroed(&mut self, len: usize) -> Value {
        self.alloc_seq_zeroed(KIND_TUPLE, 0, len)
    }

    #[inline]
    pub fn alloc_tag_n(&mut self, tag: u32, values: &[Value]) -> Value {
        self.alloc_seq(KIND_TAG_N, tag, values)
    }

    #[inline]
    pub fn alloc_tag_n_zeroed(&mut self, tag: u32, len: usize) -> Value {
        self.alloc_seq_zeroed(KIND_TAG_N, tag, len)
    }

    pub fn alloc_record(&mut self, shape: u32, fields: &[Value]) -> Value {
        let layout = record_layout(fields.len());
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = if let Some(ptr) = self.try_bump_fast(bytes) {
                ptr
            } else {
                let mut extra = Vec::new();
                for (idx, &v) in fields.iter().enumerate() {
                    if self.record_field_kind(shape, idx) == FieldKind::GcValue && !v.is_immediate()
                    {
                        extra.push(v);
                    }
                }
                self.alloc_immix(bytes, &extra)
            };
            let rec = raw.cast::<GcRecordHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `fields.len()` `Value`s.
            unsafe {
                std::ptr::write(
                    rec,
                    GcRecordHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind: KIND_RECORD,
                            flags: self.young_flags(),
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
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        // Large record (> 2 KiB): allocate on Old-Gen malloc list.
        if self.should_collect_old(bytes) {
            let mut extra = Vec::new();
            for (idx, &v) in fields.iter().enumerate() {
                if self.record_field_kind(shape, idx) == FieldKind::GcValue && !v.is_immediate() {
                    extra.push(v);
                }
            }
            self.collect_major(&extra);
        }
        // SAFETY: `record_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let mut has_young = false;
        let rec = raw.cast::<GcRecordHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `fields.len()` `Value`s.
        unsafe {
            std::ptr::write(
                rec,
                GcRecordHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind: KIND_RECORD,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux: shape,
                    },
                    len: fields.len(),
                },
            );
            let data = rec.add(1).cast::<Value>();
            for (idx, &val) in fields.iter().enumerate() {
                if self.record_field_kind(shape, idx) == FieldKind::GcValue
                    && Self::is_young_value(val)
                {
                    has_young = true;
                }
                std::ptr::write(data.add(idx), val);
            }
        }
        let hdr = raw.cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_record_zeroed(&mut self, shape: u32, len: usize) -> Value {
        let layout = record_layout(len);
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, &[]);
            let rec = raw.cast::<GcRecordHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `len` `Value`s.
            unsafe {
                std::ptr::write(
                    rec,
                    GcRecordHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind: KIND_RECORD,
                            flags: self.young_flags(),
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
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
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
                        flags: self.mark_bit,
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
        self.record_old_alloc(raw.cast::<GcHeader>(), bytes)
    }

    pub fn alloc_array(&mut self, values: Vec<Value>) -> Value {
        let bytes =
            std::mem::size_of::<GcArray>() + values.capacity() * std::mem::size_of::<Value>();
        if self.should_collect_old(bytes) {
            self.collect_major(&values);
        }
        let has_young = values.iter().any(|&v| Self::is_young_value(v));
        let node = Box::new(GcArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_float_array(&mut self, values: Vec<f64>) -> Value {
        let bytes =
            std::mem::size_of::<GcFloatArray>() + values.capacity() * std::mem::size_of::<f64>();
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        let node = Box::new(GcFloatArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_FLOAT_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_old_alloc(hdr, bytes)
    }

    pub(crate) fn alloc_boxed(&mut self, payload: BoxedObj) -> Value {
        let bytes = std::mem::size_of::<GcBoxed>() + Self::boxed_extra_bytes(&payload);
        if self.should_collect_old(bytes) {
            let mut extra = Vec::new();
            Self::visit_boxed_children(&payload, |child| extra.push(child));
            self.collect_major(&extra);
        }
        let mut has_young = false;
        Self::visit_boxed_children(&payload, |child| {
            if Self::is_young_value(child) {
                has_young = true;
            }
        });
        let node = Box::new(GcBoxed {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_BOXED,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            payload,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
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
            Object::Tuple(values) => self.alloc_tuple(&values),
            Object::Record { shape, fields } => self.alloc_record(shape, &fields),
            Object::Map(map) => self.alloc_boxed(BoxedObj::Map(map)),
            Object::Tag1 { tag, payload } => self.alloc_tag1(tag, payload),
            Object::Tag2 { tag, a, b } => self.alloc_tag2(tag, a, b),
            Object::TagN { tag, values } => self.alloc_tag_n(tag, &values),
            Object::Closure {
                function,
                arity,
                environment,
            } => self.alloc_closure(function, arity, environment),
            Object::Continuation(id) => self.alloc_boxed(BoxedObj::Continuation(id)),
            Object::Draft { copy } => self.alloc_boxed(BoxedObj::Draft { copy: Some(copy) }),
        }
    }

    fn boxed_extra_bytes(payload: &BoxedObj) -> usize {
        match payload {
            BoxedObj::Str(s) => s.len(),
            BoxedObj::Bytes(b) => b.len(),
            BoxedObj::Map(m) => m.len() * 24,
            BoxedObj::Int(_) | BoxedObj::Continuation(_) | BoxedObj::Draft { .. } => 0,
        }
    }

    fn visit_boxed_children(payload: &BoxedObj, mut visit: impl FnMut(Value)) {
        match payload {
            BoxedObj::Map(map) => {
                for &(_, k, v) in map.entries() {
                    visit(k);
                    visit(v);
                }
            }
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
                KIND_CLOSURE => {
                    let p = hdr.cast::<GcClosure>();
                    Some(ObjRef::Closure {
                        function: std::ptr::read(&raw const (*p).function),
                        arity: std::ptr::read(&raw const (*p).arity),
                        environment: std::ptr::read(&raw const (*p).environment),
                    })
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
                KIND_TUPLE | KIND_TAG_N => {
                    let p = hdr.cast::<GcSeqHeader>();
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let items = if len == 0 {
                        &[]
                    } else {
                        std::slice::from_raw_parts(data, len)
                    };
                    if kind == KIND_TUPLE {
                        Some(ObjRef::Tuple(items))
                    } else {
                        let tag = std::ptr::read(&raw const (*p).header.aux);
                        Some(ObjRef::TagN { tag, values: items })
                    }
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
                        BoxedObj::Map(m) => Some(ObjRef::Map(m)),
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
                KIND_TUPLE | KIND_TAG_N => {
                    let p = hdr.cast::<GcSeqHeader>();
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let items = if len == 0 {
                        &mut []
                    } else {
                        std::slice::from_raw_parts_mut(data, len)
                    };
                    if kind == KIND_TUPLE {
                        Some(ObjMut::Tuple(items))
                    } else {
                        Some(ObjMut::TagN { values: items })
                    }
                }
                KIND_ARRAY => Some(ObjMut::Array(&mut *hdr.cast::<GcArray>())),
                KIND_FLOAT_ARRAY => Some(ObjMut::FloatArray(&mut *hdr.cast::<GcFloatArray>())),
                KIND_BOXED => {
                    let p = &mut *hdr.cast::<GcBoxed>();
                    match &mut p.payload {
                        BoxedObj::Map(m) => Some(ObjMut::Map(m)),
                        BoxedObj::Draft { copy } => Some(ObjMut::Draft { copy }),
                        BoxedObj::Int(_)
                        | BoxedObj::Str(_)
                        | BoxedObj::Bytes(_)
                        | BoxedObj::Continuation(_) => Some(ObjMut::Immutable),
                    }
                }
                KIND_F64 | KIND_CLOSURE => Some(ObjMut::Immutable),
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
            KIND_TUPLE | KIND_TAG_N => {
                // SAFETY: `kind` guarantees `hdr` points to `GcSeqHeader` + `len` `Value`s.
                let (tag, items) = unsafe {
                    let p = hdr.cast::<GcSeqHeader>();
                    let tag = std::ptr::read(&raw const (*p).header.aux);
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let slice = if len == 0 {
                        &[]
                    } else {
                        std::slice::from_raw_parts(data, len)
                    };
                    (tag, slice.to_vec())
                };
                if kind == KIND_TUPLE {
                    Some(self.alloc_tuple(&items))
                } else {
                    Some(self.alloc_tag_n(tag, &items))
                }
            }
            KIND_BOXED => {
                // SAFETY: `kind == KIND_BOXED` guarantees `hdr` points to a valid `GcBoxed`.
                let cloned = unsafe {
                    match &(&*hdr.cast::<GcBoxed>()).payload {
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
        if self.stress {
            self.collect_major(&[]);
        } else if self.nursery_bytes >= NURSERY_BUDGET {
            self.collect_minor(&[]);
        } else if self.old_malloc_bytes.saturating_add(self.old_immix_bytes)
            >= self.next_major_gc_bytes
        {
            self.collect_major(&[]);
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

    #[inline]
    unsafe fn node_size(hdr: *mut GcHeader) -> usize {
        // SAFETY: caller guarantees `hdr` is a live GC node.
        let kind = unsafe { std::ptr::read(&raw const (*hdr).kind) };
        match kind {
            KIND_TAG1 => std::mem::size_of::<GcTag1>(),
            KIND_TAG2 => std::mem::size_of::<GcTag2>(),
            KIND_F64 => std::mem::size_of::<GcF64>(),
            KIND_CLOSURE => std::mem::size_of::<GcClosure>(),
            KIND_RECORD => {
                // SAFETY: `kind == KIND_RECORD` guarantees `hdr` points to `GcRecordHeader`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcRecordHeader>()).len) };
                record_layout(len).size()
            }
            KIND_TUPLE | KIND_TAG_N => {
                // SAFETY: `kind` guarantees `hdr` points to `GcSeqHeader`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcSeqHeader>()).len) };
                seq_layout(len).size()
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

    #[inline]
    unsafe fn mark_immix_lines(hdr: *mut GcHeader) {
        let addr = hdr.addr();
        let block_addr = addr & !BLOCK_MASK;
        let offset = addr & BLOCK_MASK;
        // SAFETY: `hdr` has `FLAG_IMMIX`, so `block_addr` is the exposed base of its `ImmixBlockHeader`.
        let size = unsafe { Self::node_size(hdr) };
        let first_line = offset >> LINE_SHIFT;
        let last_line = (offset + size.saturating_sub(1)) >> LINE_SHIFT;
        let blk = std::ptr::with_exposed_provenance_mut::<ImmixBlockHeader>(block_addr);
        // SAFETY: `blk` is a live `ImmixBlockHeader` and `first_line..=last_line < LINES_PER_BLOCK`.
        unsafe {
            let marks = (&raw mut (*blk).line_marks).cast::<u8>();
            let mut live_added: u16 = 0;
            for line in first_line..=last_line {
                let slot = marks.add(line);
                if std::ptr::read(slot) == 0 {
                    std::ptr::write(slot, 1);
                    live_added += 1;
                }
            }
            if live_added > 0 {
                let cur = std::ptr::read(&raw const (*blk).live_lines);
                std::ptr::write(&raw mut (*blk).live_lines, cur + live_added);
            }
        }
    }

    #[inline]
    unsafe fn push_node_children(
        hdr: *mut GcHeader,
        record_shapes: &[RecordShape],
        pending: &mut Vec<*mut GcHeader>,
        only_young: bool,
    ) {
        let mut push_val = |v: Value| {
            if let Some(child) = v.as_ptr() {
                if !only_young {
                    pending.push(child);
                } else {
                    // SAFETY: `child` is a live GC pointer.
                    let flags = unsafe { std::ptr::read(&raw const (*child).flags) };
                    if (flags & FLAG_YOUNG) != 0 {
                        pending.push(child);
                    }
                }
            }
        };
        // SAFETY: caller guarantees `hdr` is a live GC node.
        unsafe {
            let kind = std::ptr::read(&raw const (*hdr).kind);
            match kind {
                KIND_TAG1 => {
                    let payload = std::ptr::read(&raw const (*hdr.cast::<GcTag1>()).payload);
                    push_val(payload);
                }
                KIND_TAG2 => {
                    let p = hdr.cast::<GcTag2>();
                    push_val(std::ptr::read(&raw const (*p).a));
                    push_val(std::ptr::read(&raw const (*p).b));
                }
                KIND_RECORD => {
                    let p = hdr.cast::<GcRecordHeader>();
                    let shape = std::ptr::read(&raw const (*p).header.aux);
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    let kinds = record_shapes
                        .get(shape as usize)
                        .map_or(&[][..], |s| s.kinds.as_slice());
                    for idx in 0..len {
                        if kinds.get(idx).copied().unwrap_or(FieldKind::GcValue)
                            == FieldKind::GcValue
                        {
                            push_val(std::ptr::read(data.add(idx)));
                        }
                    }
                }
                KIND_ARRAY => {
                    let arr = &*hdr.cast::<GcArray>();
                    for &val in arr.as_slice() {
                        push_val(val);
                    }
                }
                KIND_CLOSURE => {
                    let env = std::ptr::read(&raw const (*hdr.cast::<GcClosure>()).environment);
                    push_val(env);
                }
                KIND_TUPLE | KIND_TAG_N => {
                    let p = hdr.cast::<GcSeqHeader>();
                    let len = std::ptr::read(&raw const (*p).len);
                    let data = p.add(1).cast::<Value>();
                    for idx in 0..len {
                        push_val(std::ptr::read(data.add(idx)));
                    }
                }
                KIND_BOXED => {
                    let boxed = &*hdr.cast::<GcBoxed>();
                    Self::visit_boxed_children(&boxed.payload, push_val);
                }
                KIND_F64 | KIND_FLOAT_ARRAY => {}
                _ => {}
            }
        }
    }

    unsafe fn dealloc_node(hdr: *mut GcHeader) {
        // SAFETY: caller guarantees `hdr` is uniquely owned and not inside an Immix block.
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
            KIND_CLOSURE => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcClosure { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcClosure>()) };
            }
            KIND_RECORD => {
                // SAFETY: allocated with `std::alloc::alloc(record_layout(len))`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcRecordHeader>()).len) };
                let layout = record_layout(len);
                // SAFETY: `hdr` and `layout` match the original `alloc` call.
                unsafe { dealloc(hdr.cast::<u8>(), layout) };
            }
            KIND_TUPLE | KIND_TAG_N => {
                // SAFETY: allocated with `std::alloc::alloc(seq_layout(len))`.
                let len = unsafe { std::ptr::read(&raw const (*hdr.cast::<GcSeqHeader>()).len) };
                let layout = seq_layout(len);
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

    fn recycle_or_free_block(&mut self, blk: *mut ImmixBlockHeader) {
        if self.free_block_count < MAX_CACHED_FREE_BLOCKS {
            // SAFETY: `blk` is uniquely owned and empty.
            unsafe {
                std::ptr::write(&raw mut (*blk).next, self.free_blocks);
            }
            self.free_blocks = blk;
            self.free_block_count += 1;
        } else {
            // SAFETY: `blk` was allocated with `block_layout()`.
            unsafe { dealloc(blk.cast::<u8>(), block_layout()) };
        }
    }

    /// Runs a full Major GC across both nursery and Old-Gen objects.
    pub fn collect(&mut self, additional: Vec<Value>) {
        self.collect_major(&additional);
    }

    /// Generational Minor GC: scans only roots and `remembered_set` for young objects,
    /// promotes survivors in-place, and recycles empty 64 KiB nursery blocks in O(1).
    pub fn collect_minor(&mut self, additional: &[Value]) {
        if !self.draft_nodes.is_empty() {
            self.collect_major(additional);
            return;
        }
        if self.nursery_blocks.is_null() {
            return;
        }
        let start = self.stats_enabled.then(std::time::Instant::now);
        let mut pending = std::mem::take(&mut self.mark_stack);
        pending.clear();

        // Push only young roots.
        for &v in self.roots.keys() {
            if let Some(p) = v.as_ptr() {
                // SAFETY: `v` is a live rooted pointer.
                let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                if (flags & FLAG_YOUNG) != 0 {
                    pending.push(p);
                }
            }
        }
        for &v in additional {
            if let Some(p) = v.as_ptr() {
                // SAFETY: `v` is a live incoming root.
                let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                if (flags & FLAG_YOUNG) != 0 {
                    pending.push(p);
                }
            }
        }
        let frame_start = pending.len();
        Self::push_stack_frames(self.top_frame, &mut pending);
        for &suspended in self.suspended_top_frames.values() {
            Self::push_stack_frames(suspended, &mut pending);
        }
        // Filter stack-frame pointers to young objects only.
        let mut idx = 0usize;
        pending.retain(|&p| {
            let keep = if idx < frame_start {
                true
            } else {
                // SAFETY: `p` came from a live `RootFrameHeader` slot.
                let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                (flags & FLAG_YOUNG) != 0
            };
            idx += 1;
            keep
        });

        // Scan Old-Gen objects in `remembered_set` for young child pointers.
        let remembered = std::mem::take(&mut self.remembered_set);
        for old_hdr in remembered {
            // SAFETY: `old_hdr` is a live Old-Gen object recorded by a write barrier.
            unsafe {
                let flags = std::ptr::read(&raw const (*old_hdr).flags);
                std::ptr::write(&raw mut (*old_hdr).flags, flags & !FLAG_REMEMBERED);
                Self::push_node_children(old_hdr, &self.record_shapes, &mut pending, true);
            }
        }

        // Trace and promote reachable young objects in-place.
        let mut promoted = 0usize;
        while let Some(hdr) = pending.pop() {
            // SAFETY: `hdr` is a live young Immix object.
            unsafe {
                let flags = std::ptr::read(&raw const (*hdr).flags);
                if (flags & FLAG_YOUNG) == 0 {
                    continue;
                }
                std::ptr::write(&raw mut (*hdr).flags, flags & !FLAG_YOUNG);
                promoted += 1;
                Self::mark_immix_lines(hdr);
                Self::push_node_children(hdr, &self.record_shapes, &mut pending, true);
            }
        }

        // Sweep `nursery_blocks`: O(1) recycle empty blocks, move blocks with survivors to `old_blocks`.
        let mut blk = std::mem::replace(&mut self.nursery_blocks, std::ptr::null_mut());
        while !blk.is_null() {
            // SAFETY: every block on `nursery_blocks` is uniquely owned by `self`.
            unsafe {
                let next = std::ptr::read(&raw const (*blk).next);
                let live_lines = std::ptr::read(&raw const (*blk).live_lines);
                if live_lines == 0 {
                    self.recycle_or_free_block(blk);
                } else {
                    std::ptr::write(&raw mut (*blk).is_old, true);
                    std::ptr::write(&raw mut (*blk).next, self.old_blocks);
                    self.old_blocks = blk;
                    self.old_immix_bytes = self
                        .old_immix_bytes
                        .saturating_add(usize::from(live_lines) * LINE_SIZE);
                }
                blk = next;
            }
        }
        let dead_young = self.nursery_live_allocs.saturating_sub(promoted);
        self.live_count = self.live_count.saturating_sub(dead_young);
        self.nursery_live_allocs = 0;
        self.nursery_bytes = 0;
        self.bump_cursor = std::ptr::null_mut();
        self.bump_limit = std::ptr::null_mut();
        self.mark_stack = pending;

        if let Some(t0) = start {
            let elapsed = u64::try_from(t0.elapsed().as_nanos()).unwrap_or(u64::MAX);
            self.stats.gc_cycles += 1;
            self.stats.minor_cycles += 1;
            self.stats.total_pause_ns = self.stats.total_pause_ns.saturating_add(elapsed);
            if elapsed > self.stats.max_pause_ns {
                self.stats.max_pause_ns = elapsed;
            }
        }

        if self.old_malloc_bytes.saturating_add(self.old_immix_bytes) >= self.next_major_gc_bytes {
            self.collect_major(additional);
        }
    }

    fn collect_major(&mut self, additional: &[Value]) {
        let start = self.stats_enabled.then(std::time::Instant::now);

        // Flip Major GC mark parity bit: every previously-live or newly-allocated object is now unmarked.
        self.mark_bit ^= 1;
        let mark_bit = self.mark_bit;

        // Reset line mark bitmaps on all Immix blocks before marking.
        for head in [self.nursery_blocks, self.old_blocks] {
            let mut blk = head;
            while !blk.is_null() {
                // SAFETY: every block is uniquely owned by `self` during GC.
                unsafe {
                    std::ptr::write(&raw mut (*blk).line_marks, [0; LINES_PER_BLOCK]);
                    std::ptr::write(&raw mut (*blk).live_lines, 0);
                    blk = std::ptr::read(&raw const (*blk).next);
                }
            }
        }

        // Clear remembered set (all surviving young objects will be promoted to Old Gen).
        for old_hdr in self.remembered_set.drain(..) {
            // SAFETY: every entry is a valid Old-Gen header (not yet swept).
            unsafe {
                let flags = std::ptr::read(&raw const (*old_hdr).flags);
                std::ptr::write(&raw mut (*old_hdr).flags, flags & !FLAG_REMEMBERED);
            }
        }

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

        let mut surviving_total = 0usize;
        while let Some(hdr) = pending.pop() {
            // SAFETY: every pointer in `pending` came from a live root or marked heap object.
            unsafe {
                let flags = std::ptr::read(&raw const (*hdr).flags);
                if (flags & FLAG_MARK_MASK) == mark_bit {
                    continue;
                }
                let new_flags =
                    (flags & !(FLAG_MARK_MASK | FLAG_YOUNG | FLAG_REMEMBERED)) | mark_bit;
                std::ptr::write(&raw mut (*hdr).flags, new_flags);
                surviving_total += 1;
                if (new_flags & FLAG_IMMIX) != 0 {
                    Self::mark_immix_lines(hdr);
                }
                Self::push_node_children(hdr, &self.record_shapes, &mut pending, false);
            }
        }

        // Prune dead draft nodes BEFORE sweeping unmarked objects so we never dereference freed pointers.
        if !self.draft_nodes.is_empty() {
            let is_marked = |v: Value| {
                v.as_ptr().is_some_and(|p| {
                    // SAFETY: sweep has not freed any nodes yet.
                    let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                    (flags & FLAG_MARK_MASK) == mark_bit
                })
            };
            self.draft_nodes
                .retain(|&value, node| is_marked(value) && is_marked(node.draft));
            self.sync_has_drafts();
        }

        // Sweep non-Immix Old-Gen `all_objects`.
        let mut surviving_malloc_bytes = 0usize;
        let mut head: *mut GcHeader = std::ptr::null_mut();
        let mut cur = self.all_objects;
        while !cur.is_null() {
            // SAFETY: every node on `all_objects` is uniquely owned by `self` during sweep.
            unsafe {
                let next = std::ptr::read(&raw const (*cur).next);
                let flags = std::ptr::read(&raw const (*cur).flags);
                if (flags & FLAG_MARK_MASK) == mark_bit {
                    std::ptr::write(&raw mut (*cur).next, head);
                    head = cur;
                    surviving_malloc_bytes =
                        surviving_malloc_bytes.saturating_add(Self::node_size(cur));
                } else {
                    Self::dealloc_node(cur);
                }
                cur = next;
            }
        }
        self.all_objects = head;

        // Sweep all Immix blocks (`nursery_blocks` + `old_blocks`).
        let mut surviving_immix_bytes = 0usize;
        let mut new_old_blocks: *mut ImmixBlockHeader = std::ptr::null_mut();
        for list in [
            std::mem::replace(&mut self.nursery_blocks, std::ptr::null_mut()),
            std::mem::replace(&mut self.old_blocks, std::ptr::null_mut()),
        ] {
            let mut blk = list;
            while !blk.is_null() {
                // SAFETY: every block is uniquely owned by `self` during sweep.
                unsafe {
                    let next = std::ptr::read(&raw const (*blk).next);
                    let live_lines = std::ptr::read(&raw const (*blk).live_lines);
                    if live_lines == 0 {
                        self.recycle_or_free_block(blk);
                    } else {
                        std::ptr::write(&raw mut (*blk).is_old, true);
                        std::ptr::write(&raw mut (*blk).next, new_old_blocks);
                        new_old_blocks = blk;
                        surviving_immix_bytes = surviving_immix_bytes
                            .saturating_add(usize::from(live_lines) * LINE_SIZE);
                    }
                    blk = next;
                }
            }
        }
        self.old_blocks = new_old_blocks;
        self.bump_cursor = std::ptr::null_mut();
        self.bump_limit = std::ptr::null_mut();
        self.nursery_bytes = 0;
        self.nursery_live_allocs = 0;
        self.live_count = surviving_total;
        self.old_malloc_bytes = surviving_malloc_bytes;
        self.old_immix_bytes = surviving_immix_bytes;
        self.mark_stack = pending;
        let total_old = surviving_malloc_bytes.saturating_add(surviving_immix_bytes);
        self.next_major_gc_bytes = total_old.saturating_mul(2).max(MIN_MAJOR_GC_BYTES);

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
        let is_raw = self.record_field_kind(shape, idx) == FieldKind::RawF64;
        let stored = if is_raw {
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
        if !is_raw {
            self.write_barrier(target, stored);
        }
        true
    }
}
