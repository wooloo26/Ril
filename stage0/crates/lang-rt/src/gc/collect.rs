use std::alloc::dealloc;

use lang_abi::heap::FLAG_SLICE_VIEW;

use super::{
    BoxedObj, FLAG_IMMIX, FLAG_MARK_MASK, FLAG_REMEMBERED, FLAG_UNMANAGED, FLAG_YOUNG, FieldKind,
    GcArray, GcBoxed, GcClosure, GcF64, GcFloatArray, GcHeader, GcPackedArray, GcRecordHeader,
    GcRuntime, GcSeqHeader, GcTag1, GcTag2, ImmixBlockHeader, KIND_ARRAY, KIND_BOXED, KIND_CLOSURE,
    KIND_F64, KIND_FLOAT_ARRAY, KIND_PACKED_ARRAY, KIND_RECORD, KIND_TAG_N, KIND_TAG1, KIND_TAG2,
    KIND_TUPLE, LINE_SIZE, LINES_PER_BLOCK, MIN_MAJOR_GC_BYTES, NURSERY_BUDGET, RecordShape,
    RootFrameHeader, Value, record_layout, seq_layout,
};

#[allow(
    unsafe_code,
    reason = "generational Immix collector traces RootFrameHeader chains, remembers Old->Young edges, and sweeps blocks"
)]
impl GcRuntime {
    /// Generational write barrier: records an Old-Gen parent when storing a Young child pointer.
    #[inline]
    pub(crate) fn write_barrier(&mut self, parent: Value, child: Value) {
        let (Some(p_hdr), Some(c_hdr)) = (parent.as_ptr(), child.as_ptr()) else {
            return;
        };
        // SAFETY: `parent` and `child` are live GC heap pointers (or a slice view whose `next`
        // points to the live owning GC array header).
        unsafe {
            let p_flags = std::ptr::read(&raw const (*p_hdr).flags);
            let target_hdr = if (p_flags & FLAG_SLICE_VIEW) != 0 {
                let owner = std::ptr::read(&raw const (*p_hdr).next);
                if owner.is_null() {
                    return;
                }
                owner
            } else {
                p_hdr
            };
            let t_flags = std::ptr::read(&raw const (*target_hdr).flags);
            if (t_flags & (FLAG_YOUNG | FLAG_REMEMBERED | FLAG_UNMANAGED)) == 0 {
                let c_flags = std::ptr::read(&raw const (*c_hdr).flags);
                if (c_flags & FLAG_YOUNG) != 0 {
                    std::ptr::write(&raw mut (*target_hdr).flags, t_flags | FLAG_REMEMBERED);
                    self.remembered_set.push(target_hdr);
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
        // SAFETY: `parent` is a live Old-Gen GC heap pointer (or a slice view whose `next` points
        // to the live owning GC array header).
        unsafe {
            let p_flags = std::ptr::read(&raw const (*p_hdr).flags);
            let target_hdr = if (p_flags & FLAG_SLICE_VIEW) != 0 {
                let owner = std::ptr::read(&raw const (*p_hdr).next);
                if owner.is_null() {
                    return;
                }
                owner
            } else {
                p_hdr
            };
            let t_flags = std::ptr::read(&raw const (*target_hdr).flags);
            if (t_flags & (FLAG_YOUNG | FLAG_REMEMBERED | FLAG_UNMANAGED)) == 0 {
                std::ptr::write(&raw mut (*target_hdr).flags, t_flags | FLAG_REMEMBERED);
                self.remembered_set.push(target_hdr);
            }
        }
    }

    #[inline]
    pub(super) fn is_young_value(val: Value) -> bool {
        val.as_ptr().is_some_and(|p| {
            // SAFETY: `val` is a live GC heap pointer.
            (unsafe { std::ptr::read(&raw const (*p).flags) } & FLAG_YOUNG) != 0
        })
    }

    #[inline]
    pub(super) fn remember_if_young_children(
        &mut self,
        parent_hdr: *mut GcHeader,
        has_young: bool,
    ) {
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
    pub(super) fn total_bytes(&self) -> usize {
        self.nursery_bytes
            .saturating_add(self.old_malloc_bytes)
            .saturating_add(self.old_immix_bytes)
    }

    #[inline]
    pub(super) fn should_collect_old(&self, bytes: usize) -> bool {
        self.stress
            || self
                .old_malloc_bytes
                .saturating_add(self.old_immix_bytes)
                .saturating_add(bytes)
                >= self.next_major_gc_bytes
    }

    pub(super) fn visit_boxed_children(payload: &BoxedObj, mut visit: impl FnMut(Value)) {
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
    pub(super) unsafe fn node_size(hdr: *mut GcHeader) -> usize {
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
            KIND_PACKED_ARRAY => {
                // SAFETY: `kind == KIND_PACKED_ARRAY` guarantees `hdr` points to `GcPackedArray`.
                let arr = unsafe { &*hdr.cast::<GcPackedArray>() };
                std::mem::size_of::<GcPackedArray>() + arr.cap() * arr.elem_size()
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
                KIND_F64 | KIND_FLOAT_ARRAY | KIND_PACKED_ARRAY => {}
                _ => {}
            }
        }
    }

    pub(super) unsafe fn dealloc_node(hdr: *mut GcHeader) {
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
            KIND_PACKED_ARRAY => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcPackedArray { .. }))`.
                let mut boxed = unsafe { Box::from_raw(hdr.cast::<GcPackedArray>()) };
                boxed.drop_backing();
            }
            KIND_BOXED => {
                // SAFETY: allocated with `Box::into_raw(Box::new(GcBoxed { .. }))`.
                let _ = unsafe { Box::from_raw(hdr.cast::<GcBoxed>()) };
            }
            _ => {}
        }
    }

    /// Runs a full Major GC across both nursery and Old-Gen objects.
    pub fn collect(&mut self, additional: Vec<Value>) {
        self.collect_major(&additional);
    }

    /// Generational Minor GC: scans only roots and `remembered_set` for young objects,
    /// promotes survivors in-place, and recycles empty 64 KiB nursery blocks in O(1).
    pub fn collect_minor(&mut self, additional: &[Value]) {
        if self
            .shared
            .active_workers
            .load(std::sync::atomic::Ordering::Acquire)
            > 0
        {
            return;
        }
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
        // Keep GC objects stored inside active `Sync::Mutex`, `Sync::Channel`, and `Sync::SharedCell` rooted.
        // SAFETY: `visit_sync_roots` walks live sync structures under its registry lock.
        unsafe {
            lang_rt_core::visit_sync_roots(|raw| {
                if let Some(p) = Value(raw).as_ptr() {
                    let flags = std::ptr::read(&raw const (*p).flags);
                    if (flags & FLAG_YOUNG) != 0 {
                        pending.push(p);
                    }
                }
            });
        }
        self.shared.visit_cell_roots(|v| {
            if let Some(p) = v.as_ptr() {
                // SAFETY: `v` is a live GC value stored in a `SharedCell`.
                let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
                if (flags & FLAG_YOUNG) != 0 {
                    pending.push(p);
                }
            }
        });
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

    pub(super) fn collect_major(&mut self, additional: &[Value]) {
        if self
            .shared
            .active_workers
            .load(std::sync::atomic::Ordering::Acquire)
            > 0
        {
            return;
        }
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
        // Keep GC objects stored inside active `Sync::Mutex`, `Sync::Channel`, and `Sync::SharedCell` rooted.
        // SAFETY: `visit_sync_roots` walks live sync structures under its registry lock.
        unsafe {
            lang_rt_core::visit_sync_roots(|raw| {
                if let Some(p) = Value(raw).as_ptr() {
                    pending.push(p);
                }
            });
        }
        self.shared.visit_cell_roots(|v| {
            if let Some(p) = v.as_ptr() {
                pending.push(p);
            }
        });
        Self::push_stack_frames(self.top_frame, &mut pending);
        for &suspended in self.suspended_top_frames.values() {
            Self::push_stack_frames(suspended, &mut pending);
        }

        let mut surviving_total = 0usize;
        while let Some(hdr) = pending.pop() {
            // SAFETY: every pointer in `pending` came from a live root or marked heap object.
            unsafe {
                let flags = std::ptr::read(&raw const (*hdr).flags);
                if (flags & FLAG_UNMANAGED) != 0 || (flags & FLAG_MARK_MASK) == mark_bit {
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
}
