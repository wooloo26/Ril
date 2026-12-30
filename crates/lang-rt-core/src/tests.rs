//! Unit, Miri, ASan, and TSan test suite for `lang-rt-core` (`sret`, `buf`, `arena`, `handles`, `sync`).

#![allow(
    unsafe_code,
    clippy::undocumented_unsafe_blocks,
    reason = "unit tests exercise raw ABI memory primitives under Miri, ASan, and TSan"
)]

use core::ffi::c_void;

use lang_abi::{
    heap::{FLAG_HAS_NESTED_PTRS, FLAG_UNMANAGED, KIND_F64, KIND_RECORD, KIND_TAG1, KIND_TUPLE},
    value::{TAG_FALSE, TAG_TRUE, TAG_UNIT},
};

use crate::{
    ArenaFixedState, ObjHeader, ObjRawVec, ObjSeqHeader, ObjTag1, SysBufHeader,
    arena_alloc_aligned, arena_box_f64, arena_fixed_enter, arena_record_new, arena_scope_abort,
    arena_scope_enter, arena_scope_exit_nogc, arena_scoped_enter, arena_tag_new,
    arena_vec_push_u64, decode_handle, encode_handle, is_owned_by_arena, sret_copy,
    sync::{
        StaticIrqRing, array_split_view, atomic_alloc_8, atomic_alloc_32, atomic_alloc_64,
        atomic_cas_8, atomic_cas_32, atomic_cas_64, atomic_fetch_add_8, atomic_fetch_add_32,
        atomic_fetch_add_64, atomic_fetch_sub_64, atomic_free, atomic_load_8, atomic_load_64,
        atomic_store_32, atomic_swap_64, chan_close_rx, chan_close_tx, chan_new, chan_recv_raw,
        chan_send, mutex_free, mutex_lock, mutex_new, mutex_set, mutex_try_lock, mutex_unlock,
        slice_view_from_sys_buf, static_ring_len, static_ring_pop, static_ring_push,
        visit_sync_roots,
    },
    sys_arena_cap, sys_arena_free, sys_arena_new, sys_arena_used, sys_buf_alloc, sys_buf_alloc_f64,
    sys_buf_copy_from, sys_buf_copy_within, sys_buf_equal, sys_buf_fill, sys_buf_fill_f64,
    sys_buf_free, sys_buf_get, sys_buf_get_f64, sys_buf_len, sys_buf_resize, sys_buf_resize_f64,
    sys_buf_set, sys_buf_set_f64, sys_buf_split_view, sys_ffi_same_handle, sys_handle_alloc,
    sys_handle_get, sys_handle_take, tag_small_int, untag_small_int,
};

#[repr(C, align(8))]
struct AlignedBuf<const N: usize>([u8; N]);

#[repr(C, align(8))]
struct StackBoxF64 {
    header: ObjHeader,
    bits: u64,
}

#[repr(C, align(8))]
struct StackTuple2WithMask {
    ptr_mask: u64,
    seq: ObjSeqHeader,
    fields: [u64; 2],
}

#[test]
fn sret_copy_deep_copies_nested_stack_graph_and_preserves_immediates() {
    // Immediates and null destination pass through untouched.
    let smi = tag_small_int(123);
    assert_eq!(unsafe { sret_copy(core::ptr::null_mut(), smi) }, smi);
    let mut dst = AlignedBuf([0u8; 256]);
    assert_eq!(unsafe { sret_copy(dst.0.as_mut_ptr(), smi) }, smi);
    assert_eq!(unsafe { sret_copy(dst.0.as_mut_ptr(), TAG_UNIT) }, TAG_UNIT);

    // Construct a nested flat graph: Tuple2(small_int(7), BoxF64(3.25)) with `ptr_mask = 0b10`.
    let mut boxed_f = StackBoxF64 {
        header: ObjHeader {
            next: core::ptr::null_mut(),
            kind: KIND_F64,
            flags: FLAG_UNMANAGED,
            age: 0,
            _pad: 0,
            aux: 0,
        },
        bits: 3.25f64.to_bits(),
    };
    let mut tup = StackTuple2WithMask {
        ptr_mask: 0b10,
        seq: ObjSeqHeader {
            header: ObjHeader {
                next: core::ptr::null_mut(),
                kind: KIND_TUPLE,
                flags: FLAG_UNMANAGED | FLAG_HAS_NESTED_PTRS,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            len: 2,
        },
        fields: [tag_small_int(7), (&raw mut boxed_f) as u64],
    };
    // Expose provenance over the entire `StackTuple2WithMask` allocation (including `ptr_mask` at offset 0),
    // matching how Cranelift/C11 emit `StackCompositeInit` (`slot_base + 8`).
    let src_addr = unsafe { (&raw mut tup).cast::<u8>().add(8) } as u64;
    let copied = unsafe { sret_copy(dst.0.as_mut_ptr(), src_addr) };
    assert_ne!(copied, src_addr);

    // Overwrite source to confirm deep copy independence.
    boxed_f.bits = (-999.0f64).to_bits();
    tup.fields[0] = tag_small_int(0);
    assert_eq!(tup.fields[0], tag_small_int(0));

    // Verify copied tuple header, immediate field 0, and deeply copied f64 field 1.
    unsafe {
        let out_seq = &*(copied as *const ObjSeqHeader);
        assert_eq!(out_seq.header.kind, KIND_TUPLE);
        assert_eq!(out_seq.len, 2);
        let out_fields = (copied as *const u8)
            .add(core::mem::size_of::<ObjSeqHeader>())
            .cast::<u64>();
        assert_eq!(*out_fields, tag_small_int(7));
        let f_ptr = *out_fields.add(1);
        assert_ne!(f_ptr, (&raw mut boxed_f) as u64);
        let f_bits = (f_ptr as *const u8)
            .add(lang_abi::layout::F64_BITS_OFF)
            .cast::<u64>()
            .read();
        assert_eq!(f64::from_bits(f_bits), 3.25);
    }

    // Re-copying into the same destination returns `copied` immediately (no overlap UB).
    assert_eq!(unsafe { sret_copy(dst.0.as_mut_ptr(), copied) }, copied);
}

#[test]
fn sys_buf_lifecycle_resize_copy_equal_and_split_view() {
    // 1. Packed U8 buffer: alloc, get/set, fill, copy_within, copy_from, resize, equal.
    let h = sys_buf_alloc(
        tag_small_int(4),
        tag_small_int(10),
        tag_small_int(1),
        tag_small_int(0),
    );
    assert_ne!(h, tag_small_int(0));
    assert_eq!(untag_small_int(sys_buf_len(h)), Some(4));
    assert_eq!(untag_small_int(sys_buf_get(h, tag_small_int(0))), Some(10));
    assert_eq!(
        sys_buf_set(h, tag_small_int(1), tag_small_int(20)),
        TAG_UNIT
    );
    assert_eq!(
        sys_buf_set(h, tag_small_int(2), tag_small_int(30)),
        TAG_UNIT
    );
    assert_eq!(
        sys_buf_copy_within(h, tag_small_int(1), tag_small_int(2), tag_small_int(2)),
        TAG_TRUE
    );
    assert_eq!(untag_small_int(sys_buf_get(h, tag_small_int(2))), Some(20));
    assert_eq!(untag_small_int(sys_buf_get(h, tag_small_int(3))), Some(30));

    assert_eq!(
        sys_buf_resize(h, tag_small_int(6), tag_small_int(99)),
        TAG_TRUE
    );
    assert_eq!(untag_small_int(sys_buf_len(h)), Some(6));
    assert_eq!(untag_small_int(sys_buf_get(h, tag_small_int(5))), Some(99));

    let h2 = sys_buf_alloc(
        tag_small_int(6),
        tag_small_int(0),
        tag_small_int(1),
        tag_small_int(0),
    );
    assert_eq!(
        sys_buf_copy_from(h2, tag_small_int(0), h, tag_small_int(0), tag_small_int(6),),
        TAG_TRUE
    );
    assert_eq!(sys_buf_equal(h, h2, 0), TAG_TRUE);
    assert_eq!(sys_buf_fill(h2, tag_small_int(7)), TAG_UNIT);
    assert_eq!(sys_buf_equal(h, h2, 0), TAG_FALSE);

    // Split view over subrange [2..5) + slice_view_from_sys_buf.
    let mut view_hdr_buf = AlignedBuf([0u8; 64]);
    let vh = sys_buf_split_view(
        h,
        tag_small_int(2),
        tag_small_int(3),
        view_hdr_buf.0.as_mut_ptr() as u64,
    );
    assert_eq!(untag_small_int(sys_buf_len(vh)), Some(3));
    assert_eq!(untag_small_int(sys_buf_get(vh, tag_small_int(0))), Some(20));
    assert_eq!(untag_small_int(sys_buf_get(vh, tag_small_int(2))), Some(99));
    // External split view must NOT free backing storage when passed to sys_buf_free.
    assert_eq!(sys_buf_free(vh), TAG_UNIT);

    let mut slice_buf = AlignedBuf([0u8; 64]);
    let sv = unsafe { slice_view_from_sys_buf(h, slice_buf.0.as_mut_ptr() as u64) };
    assert_eq!(sv, slice_buf.0.as_mut_ptr() as u64);
    unsafe {
        let raw_vec = &*(sv as *const ObjRawVec<u8>);
        assert_eq!(raw_vec.len, 6);
    }

    assert_eq!(sys_buf_free(h), TAG_UNIT);
    assert_eq!(sys_buf_free(h2), TAG_UNIT);

    // 2. Unboxed f64 buffer + resize + fill.
    let hf = sys_buf_alloc_f64(tag_small_int(3), 1.5);
    assert_ne!(hf, tag_small_int(0));
    assert_eq!(sys_buf_get_f64(hf, tag_small_int(0)), 1.5);
    assert_eq!(sys_buf_set_f64(hf, tag_small_int(1), 4.25), TAG_UNIT);
    assert_eq!(sys_buf_resize_f64(hf, tag_small_int(5), 8.0), TAG_TRUE);
    assert_eq!(sys_buf_get_f64(hf, tag_small_int(1)), 4.25);
    assert_eq!(sys_buf_get_f64(hf, tag_small_int(4)), 8.0);
    assert_eq!(sys_buf_fill_f64(hf, -2.5), TAG_UNIT);
    assert_eq!(sys_buf_get_f64(hf, tag_small_int(0)), -2.5);
    assert_eq!(sys_buf_free(hf), TAG_UNIT);

    // 3. Zero-length buffer allocation & free.
    let hz = sys_buf_alloc(
        tag_small_int(0),
        tag_small_int(0),
        tag_small_int(4),
        tag_small_int(0),
    );
    assert_ne!(hz, tag_small_int(0));
    assert_eq!(untag_small_int(sys_buf_len(hz)), Some(0));
    assert_eq!(sys_buf_free(hz), TAG_UNIT);
}

#[test]
fn arena_chunk_growth_nested_evacuation_and_fixed_oom() {
    let mut active_arena: usize = 0;

    // 1. Outer arena + inner scoped arena with overflow chunks & evacuation.
    let outer = sys_arena_new(tag_small_int(128));
    assert_ne!(outer, tag_small_int(0));
    assert!(untag_small_int(sys_arena_cap(outer)).unwrap_or(0) >= 128);

    let outer_tok = unsafe { arena_scope_enter(&raw mut active_arena, outer) };
    assert_ne!(outer_tok, 0);

    let inner_tok = unsafe { arena_scoped_enter(&raw mut active_arena, tag_small_int(64)) };
    assert_ne!(inner_tok, 0);
    let inner_hdr = active_arena as *mut crate::SysArenaHeader;

    // Force overflow chunk growth inside inner arena.
    let big = unsafe { arena_alloc_aligned(inner_hdr, 256, 16) };
    assert!(!big.is_null());

    // Build nested arena value: Tag1(Record(2: small_int(42), BoxF64(6.5))).
    let rec = unsafe { arena_record_new(active_arena, 0, 2) };
    let bf = unsafe { arena_box_f64(active_arena, 6.5) };
    unsafe {
        let fields = (rec as *mut u8)
            .add(lang_abi::layout::REC_FIELDS_OFF)
            .cast::<u64>();
        *fields = tag_small_int(42);
        *fields.add(1) = bf;
    }
    let tag = unsafe { arena_tag_new(active_arena, 1, 1) };
    unsafe {
        (*(tag as *mut ObjTag1)).payload = rec;
    }
    assert!(unsafe { is_owned_by_arena(tag, inner_hdr) });

    // Exit inner scope: evacuates `tag` into `outer` and frees inner arena + overflow chunk!
    let evacuated = unsafe { arena_scope_exit_nogc(&raw mut active_arena, inner_tok, tag) }
        .expect("evacuation into outer arena must succeed");
    let outer_hdr = decode_handle::<crate::SysArenaHeader>(outer);
    assert_eq!(active_arena, outer_hdr as usize);
    assert!(unsafe { is_owned_by_arena(evacuated, outer_hdr) });
    unsafe {
        let out_tag = &*(evacuated as *const ObjTag1);
        assert_eq!(out_tag.header.kind, KIND_TAG1);
        let out_rec = out_tag.payload;
        assert!(is_owned_by_arena(out_rec, outer_hdr));
        let fields = (out_rec as *const u8)
            .add(lang_abi::layout::REC_FIELDS_OFF)
            .cast::<u64>();
        assert_eq!(*fields, tag_small_int(42));
        let out_bf = *fields.add(1);
        assert!(is_owned_by_arena(out_bf, outer_hdr));
        let bits = (out_bf as *const u8)
            .add(lang_abi::layout::F64_BITS_OFF)
            .cast::<u64>()
            .read();
        assert_eq!(f64::from_bits(bits), 6.5);
    }

    // Rewind outer scope back to 0 used and free.
    unsafe { arena_scope_abort(&raw mut active_arena, outer_tok) };
    assert_eq!(active_arena, 0);
    assert_eq!(untag_small_int(sys_arena_used(outer)), Some(0));
    assert_eq!(sys_arena_free(outer), TAG_UNIT);

    // 2. Fixed stack-backed arena: succeeds within capacity, returns null on overflow.
    let backing = sys_buf_alloc(
        tag_small_int(128),
        tag_small_int(0),
        tag_small_int(1),
        tag_small_int(0),
    );
    let mut fixed_state = AlignedBuf([0u8; core::mem::size_of::<ArenaFixedState>()]);
    let ftok = unsafe {
        arena_fixed_enter(
            &raw mut active_arena,
            fixed_state.0.as_mut_ptr() as u64,
            backing,
        )
    };
    assert_ne!(ftok, 0);
    let arr = unsafe { crate::arena_array_with_capacity(active_arena, 2) };
    assert_ne!(arr, 0);
    assert!(unsafe { arena_vec_push_u64(arr as *mut u8, tag_small_int(11)) });
    assert!(unsafe { arena_vec_push_u64(arr as *mut u8, tag_small_int(22)) });

    // Split view over arena array.
    let mut split_buf = AlignedBuf([0u8; 64]);
    let sv = unsafe {
        array_split_view(
            arr,
            tag_small_int(1),
            tag_small_int(1),
            split_buf.0.as_mut_ptr() as u64,
        )
    };
    unsafe {
        let view = &*(sv as *const ObjRawVec<u64>);
        assert_eq!(view.len, 1);
        assert_eq!(*view.ptr, tag_small_int(22));
    }

    // Request larger than remaining fixed backing returns null (clean OOM).
    let oom = unsafe { arena_alloc_aligned(active_arena as *mut crate::SysArenaHeader, 1024, 8) };
    assert!(oom.is_null());

    unsafe { arena_scope_abort(&raw mut active_arena, ftok) };
    assert_eq!(active_arena, 0);
    assert_eq!(sys_buf_free(backing), TAG_UNIT);
}

#[test]
fn ffi_handle_table_generations_tags_and_same_handle() {
    let mut payload_a: u64 = 0x1111;
    let mut payload_b: u64 = 0x2222;
    let ptr_a = (&raw mut payload_a).cast::<c_void>();
    let ptr_b = (&raw mut payload_b).cast::<c_void>();

    let h1 = sys_handle_alloc(ptr_a, 0xCAFE);
    assert_ne!(h1, 0);
    assert_eq!(sys_handle_get(h1, 0xCAFE), ptr_a);
    assert!(sys_handle_get(h1, 0xBEEF).is_null(), "wrong tag must fail");
    assert_eq!(sys_handle_take(h1, 0xCAFE), ptr_a);
    assert!(
        sys_handle_get(h1, 0xCAFE).is_null(),
        "taken handle must be invalid"
    );
    assert!(
        sys_handle_take(h1, 0xCAFE).is_null(),
        "double take must return null"
    );

    // Slot reuse must bump generation so stale `h1` stays rejected.
    let h2 = sys_handle_alloc(ptr_b, 0xCAFE);
    assert_ne!(h2, 0);
    assert_ne!(h1, h2);
    assert!(sys_handle_get(h1, 0xCAFE).is_null());
    assert_eq!(sys_handle_get(h2, 0xCAFE), ptr_b);
    assert_eq!(sys_handle_take(h2, 0xCAFE), ptr_b);

    // `sys_ffi_same_handle` compares two-field KIND_RECORD values by `(slot, gen)`.
    #[repr(C, align(8))]
    struct HandleRec {
        seq: ObjSeqHeader,
        fields: [u64; 2],
    }
    let r1 = HandleRec {
        seq: ObjSeqHeader {
            header: ObjHeader {
                next: core::ptr::null_mut(),
                kind: KIND_RECORD,
                flags: FLAG_UNMANAGED,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            len: 2,
        },
        fields: [tag_small_int(3), tag_small_int(7)],
    };
    let r2 = HandleRec {
        seq: ObjSeqHeader {
            header: ObjHeader {
                next: core::ptr::null_mut(),
                kind: KIND_RECORD,
                flags: FLAG_UNMANAGED,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            len: 2,
        },
        fields: [tag_small_int(3), tag_small_int(7)],
    };
    let r3 = HandleRec {
        seq: ObjSeqHeader {
            header: ObjHeader {
                next: core::ptr::null_mut(),
                kind: KIND_RECORD,
                flags: FLAG_UNMANAGED,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            len: 2,
        },
        fields: [tag_small_int(3), tag_small_int(8)],
    };
    assert_eq!(
        sys_ffi_same_handle((&raw const r1) as u64, (&raw const r2) as u64),
        TAG_TRUE
    );
    assert_eq!(
        sys_ffi_same_handle((&raw const r1) as u64, (&raw const r3) as u64),
        TAG_FALSE
    );
}

#[test]
fn atomics_mutex_and_static_ring_miri_clean() {
    // 1. 8/32/64-bit atomics.
    let a8 = atomic_alloc_8(5);
    assert_eq!(unsafe { atomic_fetch_add_8(a8, 3, 4) }, 5);
    assert_eq!(unsafe { atomic_load_8(a8, 4) }, 8);
    let mut prev8 = 0u64;
    assert_eq!(
        unsafe { atomic_cas_8(a8, 8, 12, 4 | (4 << 8), (&raw mut prev8) as u64) },
        TAG_TRUE
    );
    assert_eq!(prev8, 8);
    unsafe { atomic_free(a8) };

    let a32 = atomic_alloc_32(100);
    unsafe { atomic_store_32(a32, 200, 4) };
    assert_eq!(unsafe { atomic_fetch_add_32(a32, 50, 4) }, 200);
    let mut prev32 = 0u64;
    assert_eq!(
        unsafe { atomic_cas_32(a32, 999, 1, 4 | (4 << 8), (&raw mut prev32) as u64) },
        TAG_FALSE
    );
    assert_eq!(prev32, 250);
    unsafe { atomic_free(a32) };

    let a64 = atomic_alloc_64(10);
    assert_eq!(unsafe { atomic_swap_64(a64, 40, 4) }, 10);
    assert_eq!(unsafe { atomic_fetch_add_64(a64, 5, 4) }, 40);
    assert_eq!(unsafe { atomic_fetch_sub_64(a64, 15, 4) }, 45);
    assert_eq!(unsafe { atomic_load_64(a64, 4) }, 30);
    let mut prev64 = 0u64;
    assert_eq!(
        unsafe { atomic_cas_64(a64, 30, 77, 4 | (4 << 8), (&raw mut prev64) as u64) },
        TAG_TRUE
    );
    assert_eq!(prev64, 30);
    assert_eq!(unsafe { atomic_load_64(a64, 4) }, 77);
    unsafe { atomic_free(a64) };

    // 2. MutexBox + root registration.
    let m = unsafe { mutex_new(tag_small_int(11), 0) };
    assert_ne!(m, tag_small_int(0));
    let mut try_out = 0u64;
    assert_eq!(
        unsafe { mutex_try_lock(m, (&raw mut try_out) as u64) },
        TAG_TRUE
    );
    assert_eq!(try_out, tag_small_int(11));
    unsafe { mutex_unlock(m) };
    unsafe { mutex_set(m, tag_small_int(99)) };
    let mut saw_99 = false;
    unsafe {
        visit_sync_roots(|v| {
            if v == tag_small_int(99) {
                saw_99 = true;
            }
        });
    }
    assert!(saw_99);
    assert_eq!(unsafe { mutex_lock(m) }, tag_small_int(99));
    unsafe { mutex_unlock(m) };
    unsafe { mutex_free(m) };

    // 3. StaticIrqRing FIFO wrap-around & full/empty semantics.
    let mut ring_storage = [0u8; 3];
    let mut ring = StaticIrqRing {
        data: ring_storage.as_mut_ptr(),
        cap: 3,
        head: 0,
        tail: 0,
        len: 0,
    };
    let rh = encode_handle(&raw mut ring);
    assert_eq!(untag_small_int(unsafe { static_ring_len(rh) }), Some(0));
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(-1));
    assert_eq!(unsafe { static_ring_push(rh, tag_small_int(10)) }, TAG_TRUE);
    assert_eq!(unsafe { static_ring_push(rh, tag_small_int(20)) }, TAG_TRUE);
    assert_eq!(unsafe { static_ring_push(rh, tag_small_int(30)) }, TAG_TRUE);
    assert_eq!(
        unsafe { static_ring_push(rh, tag_small_int(40)) },
        TAG_FALSE
    );
    assert_eq!(untag_small_int(unsafe { static_ring_len(rh) }), Some(3));
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(10));
    assert_eq!(unsafe { static_ring_push(rh, tag_small_int(40)) }, TAG_TRUE);
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(20));
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(30));
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(40));
    assert_eq!(untag_small_int(unsafe { static_ring_pop(rh) }), Some(-1));
    assert_eq!(untag_small_int(unsafe { static_ring_len(rh) }), Some(0));
}

#[cfg(not(miri))]
#[test]
fn concurrent_atomics_mutex_and_channel_stress_for_tsan() {
    use std::thread;

    // 1. Multi-threaded atomic fetch_add contention.
    let counter = atomic_alloc_64(0);
    let threads: Vec<_> = (0..4)
        .map(|_| {
            thread::spawn(move || {
                for _ in 0..2_000 {
                    unsafe { atomic_fetch_add_64(counter, 1, 4) };
                }
            })
        })
        .collect();
    for t in threads {
        t.join().expect("atomic thread join");
    }
    assert_eq!(unsafe { atomic_load_64(counter, 4) }, 8_000);
    unsafe { atomic_free(counter) };

    // 2. Multi-threaded Mutex lock/set/unlock contention.
    let mu = unsafe { mutex_new(tag_small_int(0), 0) };
    let mu_threads: Vec<_> = (0..4)
        .map(|_| {
            thread::spawn(move || {
                for _ in 0..500 {
                    let cur = untag_small_int(unsafe { mutex_lock(mu) }).unwrap_or(0);
                    unsafe { mutex_unlock(mu) };
                    unsafe { mutex_set(mu, tag_small_int(cur + 1)) };
                }
            })
        })
        .collect();
    for t in mu_threads {
        t.join().expect("mutex thread join");
    }
    let final_v = untag_small_int(unsafe { mutex_lock(mu) }).unwrap_or(-1);
    unsafe { mutex_unlock(mu) };
    assert!(final_v >= 500);
    unsafe { mutex_free(mu) };

    // 3. Multi-threaded MPMC bounded channel blocking send/recv stress.
    let ch = unsafe { chan_new(tag_small_int(8), 0) };
    assert_ne!(ch, tag_small_int(0));
    let producers: Vec<_> = (0..4i64)
        .map(|tid| {
            thread::spawn(move || {
                for i in 1..=250i64 {
                    let val = tag_small_int(tid * 1_000 + i);
                    let st = untag_small_int(unsafe { chan_send(ch, val, 0) });
                    assert_eq!(st, Some(0));
                }
            })
        })
        .collect();
    let consumer = thread::spawn(move || {
        let mut total: i64 = 0;
        let mut count: usize = 0;
        while count < 1_000 {
            let mut out = 0u64;
            let (st, _) = unsafe { chan_recv_raw(ch, (&raw mut out) as u64, 0) };
            assert_eq!(untag_small_int(st), Some(0));
            total += untag_small_int(out).unwrap_or(0);
            count += 1;
        }
        total
    });
    for p in producers {
        p.join().expect("producer join");
    }
    unsafe { chan_close_tx(ch) };
    let total = consumer.join().expect("consumer join");
    let expected: i64 = (0..4i64)
        .flat_map(|tid| (1..=250i64).map(move |i| tid * 1_000 + i))
        .sum();
    assert_eq!(total, expected);
    unsafe { chan_close_rx(ch) };

    // 4. Verify `SysBufHeader` alignment helper stays unused-warning-free.
    let _ = core::mem::size_of::<SysBufHeader>();
}
