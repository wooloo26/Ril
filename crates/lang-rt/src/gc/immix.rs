use std::alloc::{Layout, alloc, dealloc};

use super::{GcHeader, GcRuntime, Value};

/// Immix block geometry (64 KiB aligned blocks with 256-byte lines; 4 KiB under Miri).
#[cfg(not(miri))]
pub(super) const BLOCK_SHIFT: usize = 16;
#[cfg(miri)]
pub(super) const BLOCK_SHIFT: usize = 12;

pub(super) const BLOCK_SIZE: usize = 1 << BLOCK_SHIFT;
pub(super) const BLOCK_MASK: usize = BLOCK_SIZE - 1;

#[cfg(not(miri))]
pub(super) const LINE_SHIFT: usize = 8;
#[cfg(miri)]
pub(super) const LINE_SHIFT: usize = 7;

pub(super) const LINE_SIZE: usize = 1 << LINE_SHIFT;
pub(super) const LINES_PER_BLOCK: usize = BLOCK_SIZE / LINE_SIZE;

/// Nursery byte budget before triggering a Minor GC (2 MiB; 16 KiB under Miri).
#[cfg(not(miri))]
pub(super) const NURSERY_BUDGET: usize = 2 * 1024 * 1024;
#[cfg(miri)]
pub(super) const NURSERY_BUDGET: usize = 16 * 1024;

/// Initial Old-Gen byte budget before the first Major GC (2 MiB; 64 KiB under Miri).
#[cfg(not(miri))]
pub(super) const MIN_MAJOR_GC_BYTES: usize = 2 * 1024 * 1024;
#[cfg(miri)]
pub(super) const MIN_MAJOR_GC_BYTES: usize = 64 * 1024;

/// Maximum Immix object size (larger records fall back to the Old-Gen malloc list).
pub(super) const MAX_IMMIX_OBJ_SIZE: usize = 2048;

/// Maximum number of empty 64 KiB blocks retained in `free_blocks` before returning to OS.
pub(super) const MAX_CACHED_FREE_BLOCKS: usize = 64;

#[repr(C, align(8))]
pub(super) struct ImmixBlockHeader {
    pub(super) line_marks: [u8; LINES_PER_BLOCK],
    pub(super) live_lines: u16,
    pub(super) is_old: bool,
    _pad: u8,
    pub(super) next: *mut ImmixBlockHeader,
}

pub(super) const FIRST_USABLE_LINE: usize =
    std::mem::size_of::<ImmixBlockHeader>().div_ceil(LINE_SIZE);
pub(super) const FIRST_USABLE_OFFSET: usize = FIRST_USABLE_LINE * LINE_SIZE;

pub(super) fn block_layout() -> Layout {
    Layout::from_size_align(BLOCK_SIZE, BLOCK_SIZE).unwrap_or_else(|_| std::process::abort())
}

#[allow(
    unsafe_code,
    reason = "Immix bump allocator manages aligned 64 KiB blocks and line-mark bitmaps"
)]
impl GcRuntime {
    /// Fast-path in-bounds bump allocation inside the current nursery block.
    #[inline]
    pub(super) fn try_bump_fast(&mut self, size: usize) -> Option<*mut u8> {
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
    pub(super) fn alloc_immix(&mut self, size: usize, additional: &[Value]) -> *mut u8 {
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
        if !self.stress
            && self
                .shared
                .active_workers
                .load(std::sync::atomic::Ordering::Acquire)
                == 0
            && self.nursery_bytes.saturating_add(size) >= NURSERY_BUDGET
        {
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

    pub(super) unsafe fn mark_immix_lines(hdr: *mut GcHeader) {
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

    pub(super) fn recycle_or_free_block(&mut self, blk: *mut ImmixBlockHeader) {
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
}
