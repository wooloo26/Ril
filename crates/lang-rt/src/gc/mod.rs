mod alloc;
mod collect;
mod immix;
mod layout;
mod registry;

use std::{
    alloc::dealloc,
    collections::{BTreeMap, HashMap},
};

use crate::{draft::DraftNode, map::RtStr};

use immix::{
    BLOCK_SIZE, FIRST_USABLE_OFFSET, ImmixBlockHeader, LINE_SIZE, LINES_PER_BLOCK,
    MAX_IMMIX_OBJ_SIZE, MIN_MAJOR_GC_BYTES, NURSERY_BUDGET, block_layout,
};
pub(crate) use layout::{
    BoxedObj, FLAG_NON_GC, FieldKind, GcRaw64Array, KIND_PACKED_ARRAY, ObjMut, PACKED_I64,
    RecordShape, TAG_ERR, TAG_OK, TAG_SET, TAG_SOME,
};
pub use layout::{
    FLAG_IMMIX, FLAG_MARK_MASK, FLAG_REMEMBERED, FLAG_YOUNG, GcArray, GcClosure, GcF64,
    GcFloatArray, GcHeader, GcRecordHeader, GcSeqHeader, GcTag1, GcTag2, KIND_ARRAY, KIND_BOXED,
    KIND_CLOSURE, KIND_F64, KIND_FLOAT_ARRAY, KIND_RECORD, KIND_TAG_N, KIND_TAG1, KIND_TAG2,
    KIND_TUPLE, ObjRef, Object, RESERVED_TAG_NAMES, RootFrameHeader, Value,
};
use layout::{GcBoxed, record_layout, seq_layout};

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
    /// Active lexical `Sys::Arena::scope` bump arena pointer (null when none active).
    pub active_arena: *mut std::ffi::c_void,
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
            active_arena: std::ptr::null_mut(),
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
                KIND_PACKED_ARRAY => {
                    let p = &*hdr.cast::<GcRaw64Array>();
                    Some(ObjRef::Raw64Array {
                        kind: p.header.aux,
                        items: p.as_slice(),
                    })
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
                KIND_PACKED_ARRAY => {
                    let p = &mut *hdr.cast::<GcRaw64Array>();
                    let kind = p.header.aux;
                    Some(ObjMut::Raw64Array { kind, vec: p })
                }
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
            KIND_PACKED_ARRAY => {
                // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `hdr` points to a valid `GcRaw64Array`.
                let (elem_kind, items) = unsafe {
                    let p = &*hdr.cast::<GcRaw64Array>();
                    (p.header.aux, p.as_slice().to_vec())
                };
                Some(self.alloc_raw64_array(elem_kind, items))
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
