use std::collections::{BTreeMap, HashMap};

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
    pub(crate) fn from_slot(index: usize, generation: u32) -> Self {
        let low = u32::try_from(index)
            .ok()
            .and_then(|i| i.checked_add(1))
            .and_then(|i| i.checked_shl(3))
            .unwrap_or_else(|| std::process::abort());
        Self((u64::from(generation) << 32) | u64::from(low))
    }

    #[inline]
    pub(crate) fn slot_parts(self) -> Option<(usize, u32)> {
        if self.is_immediate() {
            return None;
        }
        let low = (self.0 as u32) >> 3;
        let index = usize::try_from(low.checked_sub(1)?).ok()?;
        let generation = (self.0 >> 32) as u32;
        Some((index, generation))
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

impl Object {
    pub(crate) fn visit_children(&self, shapes: &[RecordShape], mut visit: impl FnMut(Value)) {
        match self {
            Self::Array(values) | Self::Tuple(values) | Self::TagN { values, .. } => {
                for &v in values {
                    visit(v);
                }
            }
            Self::Tag1 { payload, .. } => visit(*payload),
            Self::Tag2 { a, b, .. } => {
                visit(*a);
                visit(*b);
            }
            Self::Record { shape, fields } => {
                let kinds = shapes
                    .get(*shape as usize)
                    .map_or(&[][..], |s| s.kinds.as_slice());
                for (idx, &v) in fields.iter().enumerate() {
                    if kinds.get(idx).copied().unwrap_or(FieldKind::GcValue) == FieldKind::GcValue {
                        visit(v);
                    }
                }
            }
            Self::Map(map) => {
                for &(_, k, v) in map.entries() {
                    visit(k);
                    visit(v);
                }
            }
            Self::Closure { environment, .. } => {
                visit(*environment);
            }
            Self::Draft { copy } => visit(*copy),
            Self::FloatArray(_)
            | Self::Continuation(_)
            | Self::Int(_)
            | Self::F64(_)
            | Self::Str(_)
            | Self::Bytes(_) => {}
        }
    }
}

struct SlotEntry {
    generation: u32,
    state: SlotState,
}

enum SlotState {
    Free { next: usize },
    Occupied { object: Object, marked: bool },
}

const FREE_END: usize = usize::MAX;

const MIN_COLLECTION_THRESHOLD: usize = 4096;

#[derive(Default)]
struct GcStats {
    allocs: u64,
    gc_cycles: u64,
    total_pause_ns: u64,
    max_pause_ns: u64,
    peak_live: usize,
    peak_slots: usize,
}

#[repr(C)]
pub struct GcRuntime {
    pub top_frame: *mut RootFrameHeader,
    slots: Vec<SlotEntry>,
    free_head: usize,
    live_count: usize,
    pub(crate) draft_nodes: BTreeMap<Value, DraftNode>,
    suspended_top_frames: BTreeMap<u64, *mut RootFrameHeader>,
    roots: BTreeMap<Value, usize>,
    static_str_cache: HashMap<(usize, usize), Value>,
    tag_names: Vec<String>,
    record_shapes: Vec<RecordShape>,
    mark_stack: Vec<Value>,
    #[cfg(not(miri))]
    active: u64,
    next_collection: usize,
    stress: bool,
    stats_enabled: bool,
    stats: GcStats,
}

impl Default for GcRuntime {
    fn default() -> Self {
        Self::new(std::env::var_os("RIL_GC_STRESS").is_some())
    }
}

impl GcRuntime {
    pub fn new(stress: bool) -> Self {
        Self {
            top_frame: std::ptr::null_mut(),
            slots: Vec::new(),
            free_head: FREE_END,
            live_count: 0,
            draft_nodes: BTreeMap::new(),
            suspended_top_frames: BTreeMap::new(),
            roots: BTreeMap::new(),
            static_str_cache: HashMap::new(),
            tag_names: RESERVED_TAG_NAMES.iter().map(|&s| s.to_owned()).collect(),
            record_shapes: Vec::new(),
            mark_stack: Vec::new(),
            #[cfg(not(miri))]
            active: 0,
            next_collection: MIN_COLLECTION_THRESHOLD,
            stress,
            stats_enabled: std::env::var_os("RIL_GC_STATS").is_some(),
            stats: GcStats::default(),
        }
    }

    pub fn intern_static_str(&mut self, text: &'static str) -> Value {
        let key = (text.as_ptr() as usize, text.len());
        if let Some(&cached) = self.static_str_cache.get(&key) {
            return cached;
        }
        let value = self.alloc(Object::Str(RtStr::from_static(text)));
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
            self.stats.allocs, self.stats.gc_cycles, self.stats.peak_live, self.stats.peak_slots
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
        *self.roots.entry(value).or_default() += 1;
    }

    pub(crate) fn unpin(&mut self, value: Value) {
        if let Some(count) = self.roots.get_mut(&value) {
            *count -= 1;
            if *count == 0 {
                self.roots.remove(&value);
            }
        }
    }

    pub fn alloc(&mut self, object: Object) -> Value {
        // Normalize integers here so equality can compare inline values by word.
        if let Object::Int(number) = &object
            && let Some(value) = number.to_i64().and_then(Value::from_small_int)
        {
            return value;
        }
        if self.stress || self.live_count >= self.next_collection {
            let mut extra = Vec::new();
            object.visit_children(&self.record_shapes, |child| extra.push(child));
            self.collect(extra);
        }
        self.alloc_rooted(object)
    }

    fn alloc_rooted(&mut self, object: Object) -> Value {
        self.live_count += 1;
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
        }
        if self.free_head != FREE_END {
            let index = self.free_head;
            if let Some(entry) = self.slots.get_mut(index) {
                let next = match entry.state {
                    SlotState::Free { next } => next,
                    SlotState::Occupied { .. } => std::process::abort(),
                };
                self.free_head = next;
                entry.state = SlotState::Occupied {
                    object,
                    marked: false,
                };
                return Value::from_slot(index, entry.generation);
            }
        }
        let index = self.slots.len();
        self.slots.push(SlotEntry {
            generation: 0,
            state: SlotState::Occupied {
                object,
                marked: false,
            },
        });
        if self.stats_enabled && self.slots.len() > self.stats.peak_slots {
            self.stats.peak_slots = self.slots.len();
        }
        Value::from_slot(index, 0)
    }

    #[inline]
    pub fn object(&self, value: Value) -> Option<&Object> {
        let (index, generation) = value.slot_parts()?;
        match self.slots.get(index) {
            Some(SlotEntry {
                generation: slot_gen,
                state: SlotState::Occupied { object, .. },
            }) if *slot_gen == generation => Some(object),
            _ => None,
        }
    }

    #[inline]
    pub fn object_mut(&mut self, value: Value) -> Option<&mut Object> {
        let (index, generation) = value.slot_parts()?;
        match self.slots.get_mut(index) {
            Some(SlotEntry {
                generation: slot_gen,
                state: SlotState::Occupied { object, .. },
            }) if *slot_gen == generation => Some(object),
            _ => None,
        }
    }

    pub fn safepoint(&mut self) {
        if self.stress || self.live_count >= self.next_collection {
            self.collect(Vec::new());
        }
    }

    #[allow(
        unsafe_code,
        reason = "traverse intrusive stack-allocated RootFrameHeader chains published by generated code"
    )]
    fn push_stack_frames(head: *mut RootFrameHeader, pending: &mut Vec<Value>) {
        let mut cursor = head;
        while !cursor.is_null() {
            // SAFETY: every linked RootFrameHeader lives on a live active or suspended
            // fiber stack frame and is followed by `count` initialized `Value` words.
            // Use raw field reads without creating a `&RootFrameHeader` so provenance
            // over the trailing `[Value; count]` slots is preserved under Stacked Borrows.
            let (prev, count, slots) = unsafe {
                let prev = std::ptr::read(&raw const (*cursor).prev);
                let count = std::ptr::read(&raw const (*cursor).count);
                let slots_ptr = cursor.add(1).cast::<Value>();
                (prev, count, slots_ptr)
            };
            for i in 0..count {
                // SAFETY: generated prologues zero-initialize all `count` slots before linking.
                let slot = unsafe { std::ptr::read(slots.add(i)) };
                if !slot.is_immediate() {
                    pending.push(slot);
                }
            }
            cursor = prev;
        }
    }

    pub fn collect(&mut self, additional: Vec<Value>) {
        let start = self.stats_enabled.then(std::time::Instant::now);
        let mut pending = std::mem::take(&mut self.mark_stack);
        pending.clear();
        pending.extend(self.roots.keys().copied());
        pending.extend(self.static_str_cache.values().copied());
        pending.extend(additional.into_iter().filter(|v| !v.is_immediate()));
        Self::push_stack_frames(self.top_frame, &mut pending);
        for &suspended in self.suspended_top_frames.values() {
            Self::push_stack_frames(suspended, &mut pending);
        }

        while let Some(value) = pending.pop() {
            let Some((index, generation)) = value.slot_parts() else {
                continue;
            };
            let Some(SlotEntry {
                generation: slot_gen,
                state: SlotState::Occupied { object, marked },
            }) = self.slots.get_mut(index)
            else {
                continue;
            };
            if *slot_gen == generation && !*marked {
                *marked = true;
                object.visit_children(&self.record_shapes, |child| {
                    if !child.is_immediate() {
                        pending.push(child);
                    }
                });
            }
        }

        let mut surviving = 0usize;
        for index in 0..self.slots.len() {
            let Some(entry) = self.slots.get_mut(index) else {
                continue;
            };
            match &mut entry.state {
                SlotState::Occupied { marked, .. } if *marked => {
                    *marked = false;
                    surviving += 1;
                }
                SlotState::Occupied { .. } => {
                    entry.generation = entry.generation.wrapping_add(1);
                    entry.state = SlotState::Free {
                        next: self.free_head,
                    };
                    self.free_head = index;
                }
                SlotState::Free { .. } => {}
            }
        }
        self.live_count = surviving;
        if !self.draft_nodes.is_empty() {
            let slots = &self.slots;
            let is_live = |v: Value| {
                v.slot_parts()
                    .and_then(|(idx, generation)| {
                        slots.get(idx).map(|entry| {
                            entry.generation == generation
                                && matches!(entry.state, SlotState::Occupied { .. })
                        })
                    })
                    .unwrap_or(false)
            };
            self.draft_nodes
                .retain(|&value, node| is_live(value) && is_live(node.draft));
        }
        self.mark_stack = pending;
        self.next_collection = self
            .live_count
            .saturating_mul(2)
            .max(MIN_COLLECTION_THRESHOLD);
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
        let Some(Object::Str(key_str)) = self.object(key) else {
            return false;
        };
        let Some(Object::Record { shape, .. }) = self.object(target) else {
            return false;
        };
        let shape = *shape;
        let Some(idx) = self.record_field_index(shape, key_str.as_str()) else {
            return false;
        };
        let stored = if self.record_field_kind(shape, idx) == FieldKind::RawF64 {
            let Some(Object::F64(bits)) = self.object(value) else {
                return false;
            };
            Value(*bits)
        } else {
            value
        };
        let Some(Object::Record { fields, .. }) = self.object_mut(target) else {
            return false;
        };
        let Some(slot) = fields.get_mut(idx) else {
            return false;
        };
        *slot = stored;
        true
    }
}
