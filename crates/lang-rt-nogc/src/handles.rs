use core::ffi::c_void;

use lang_abi::{
    heap::KIND_RECORD,
    value::{TAG_FALSE, TAG_TRUE},
};

use crate::{
    NogcSeqHeader,
    os::{alloc, realloc_mem},
};

#[derive(Clone, Copy)]
struct HandleEntry {
    ptr: usize,
    generation: u32,
    type_tag: u32,
    occupied: bool,
}

#[allow(
    unsafe_code,
    reason = "no_std spinlock-guarded global FFI handle table"
)]
mod handle_store {
    use core::alloc::Layout;
    use core::sync::atomic::{AtomicBool, Ordering};

    use super::{HandleEntry, alloc, realloc_mem};

    struct HandleTable {
        ptr: *mut HandleEntry,
        len: usize,
        cap: usize,
    }

    static LOCK: AtomicBool = AtomicBool::new(false);
    static mut TABLE: HandleTable = HandleTable {
        ptr: core::ptr::null_mut(),
        len: 0,
        cap: 0,
    };

    pub(super) fn with_table<R>(f: impl FnOnce(&mut [HandleEntry], &mut HandleTableRaw) -> R) -> R {
        while LOCK
            .compare_exchange_weak(false, true, Ordering::Acquire, Ordering::Relaxed)
            .is_err()
        {
            core::hint::spin_loop();
        }
        // SAFETY: guarded by `LOCK`.
        let res = unsafe {
            let tbl_ptr = &raw mut TABLE;
            let tbl = &mut *tbl_ptr;
            let mut raw = HandleTableRaw { tbl: tbl_ptr };
            let slice = if tbl.len == 0 {
                &mut [][..]
            } else {
                core::slice::from_raw_parts_mut(tbl.ptr, tbl.len)
            };
            f(slice, &mut raw)
        };
        LOCK.store(false, Ordering::Release);
        res
    }

    pub(super) struct HandleTableRaw {
        tbl: *mut HandleTable,
    }

    impl HandleTableRaw {
        pub(super) fn push(&mut self, entry: HandleEntry) -> Option<u32> {
            // SAFETY: caller holds `LOCK`.
            unsafe {
                let tbl = &mut *self.tbl;
                if tbl.len >= tbl.cap {
                    let new_cap = if tbl.cap == 0 {
                        16
                    } else {
                        tbl.cap.checked_mul(2)?
                    };
                    let new_bytes = new_cap.checked_mul(core::mem::size_of::<HandleEntry>())?;
                    let align = core::mem::align_of::<HandleEntry>();
                    let new_ptr = if tbl.cap == 0 {
                        let lay = Layout::from_size_align(new_bytes, align).ok()?;
                        alloc(lay).cast::<HandleEntry>()
                    } else {
                        let old_bytes = tbl.cap.checked_mul(core::mem::size_of::<HandleEntry>())?;
                        let old_lay = Layout::from_size_align(old_bytes, align).ok()?;
                        realloc_mem(tbl.ptr.cast::<u8>(), old_lay, new_bytes).cast::<HandleEntry>()
                    };
                    if new_ptr.is_null() {
                        return None;
                    }
                    tbl.ptr = new_ptr;
                    tbl.cap = new_cap;
                }
                let slot = u32::try_from(tbl.len).ok()?;
                tbl.ptr.add(tbl.len).write(entry);
                tbl.len += 1;
                Some(slot)
            }
        }
    }
}

/// Registers an opaque host pointer in the generation-checked handle table.
/// Returns `((generation as u64) << 32) | (slot as u64)`, or `0` on null/failure.
pub fn sys_handle_alloc(ptr: *mut c_void, type_tag: u32) -> u64 {
    if ptr.is_null() {
        return 0;
    }
    let addr = ptr as usize;
    handle_store::with_table(|slice, raw| {
        for (i, entry) in slice.iter_mut().enumerate() {
            if !entry.occupied {
                let mut next_gen = entry.generation.wrapping_add(1);
                if next_gen == 0 {
                    next_gen = 1;
                }
                entry.ptr = addr;
                entry.generation = next_gen;
                entry.type_tag = type_tag;
                entry.occupied = true;
                let Ok(slot) = u32::try_from(i) else {
                    return 0;
                };
                return (u64::from(next_gen) << 32) | u64::from(slot);
            }
        }
        let Some(slot) = raw.push(HandleEntry {
            ptr: addr,
            generation: 1,
            type_tag,
            occupied: true,
        }) else {
            return 0;
        };
        (1u64 << 32) | u64::from(slot)
    })
}

/// Validates `(slot, generation, expected_tag)` and returns the live host pointer (or null).
pub fn sys_handle_get(packed: u64, expected_tag: u32) -> *mut c_void {
    let slot = (packed & 0xFFFF_FFFF) as usize;
    let generation = (packed >> 32) as u32;
    if generation == 0 {
        return core::ptr::null_mut();
    }
    handle_store::with_table(|slice, _| {
        let Some(entry) = slice.get(slot) else {
            return core::ptr::null_mut();
        };
        if !entry.occupied
            || entry.generation != generation
            || (expected_tag != 0 && entry.type_tag != expected_tag)
        {
            return core::ptr::null_mut();
        }
        entry.ptr as *mut c_void
    })
}

/// Validates and removes `(slot, generation, expected_tag)` from the handle table (preventing double-free).
pub fn sys_handle_take(packed: u64, expected_tag: u32) -> *mut c_void {
    let slot = (packed & 0xFFFF_FFFF) as usize;
    let generation = (packed >> 32) as u32;
    if generation == 0 {
        return core::ptr::null_mut();
    }
    handle_store::with_table(|slice, _| {
        let Some(entry) = slice.get_mut(slot) else {
            return core::ptr::null_mut();
        };
        if !entry.occupied
            || entry.generation != generation
            || (expected_tag != 0 && entry.type_tag != expected_tag)
        {
            return core::ptr::null_mut();
        }
        let addr = entry.ptr;
        entry.ptr = 0;
        entry.occupied = false;
        addr as *mut c_void
    })
}

/// Compares two `Ffi::Handle` values by identity or `(slot, gen)` record fields.
#[allow(
    unsafe_code,
    reason = "inspects two-field KIND_RECORD layout shared between GC and nogc runtimes"
)]
pub fn sys_ffi_same_handle(a: u64, b: u64) -> u64 {
    if a == b {
        return TAG_TRUE;
    }
    if a == 0 || b == 0 || (a & 7) != 0 || (b & 7) != 0 {
        return TAG_FALSE;
    }
    // SAFETY: non-zero 8-byte aligned ABI words point to live objects with `NogcHeader` prefix.
    unsafe {
        let sa = &*(a as *const NogcSeqHeader);
        let sb = &*(b as *const NogcSeqHeader);
        if sa.header.kind != KIND_RECORD || sb.header.kind != KIND_RECORD {
            return TAG_FALSE;
        }
        if sa.len != 2 || sb.len != 2 {
            return TAG_FALSE;
        }
        let fa = (a as *const u8)
            .add(core::mem::size_of::<NogcSeqHeader>())
            .cast::<u64>();
        let fb = (b as *const u8)
            .add(core::mem::size_of::<NogcSeqHeader>())
            .cast::<u64>();
        if *fa == *fb && *fa.add(1) == *fb.add(1) {
            TAG_TRUE
        } else {
            TAG_FALSE
        }
    }
}
