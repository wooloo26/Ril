use crate::{GcRuntime, ObjRef, Object, Runtime, Value, gc::ObjMut};
use num_bigint::BigInt;

#[test]
fn runtime_op_abi_table_matches_ffi_symbols_bijectively() {
    use std::collections::BTreeSet;
    let abi_syms: BTreeSet<&'static str> = lang_abi::ops::RuntimeOp::ALL
        .iter()
        .map(|op| op.symbol())
        .collect();
    let ffi_syms: BTreeSet<&'static str> = crate::ffi::symbols()
        .into_iter()
        .map(|(name, _)| name)
        .collect();
    assert_eq!(
        abi_syms.len(),
        lang_abi::ops::RuntimeOp::ALL.len(),
        "duplicate symbol in RuntimeOp::ALL"
    );
    assert_eq!(
        abi_syms, ffi_syms,
        "lang-abi RuntimeOp::ALL drifted from lang-rt ffi::symbols()"
    );
}

#[test]
fn small_int_arithmetic_promotes_and_demotes_without_allocating_in_range() {
    let mut gc = GcRuntime::new(true);
    let minimum: Value = gc.int(BigInt::from(-(1_i64 << 62))).into();
    let maximum: Value = gc.int(BigInt::from((1_i64 << 62) - 1)).into();
    let one: Value = gc.int(BigInt::from(1)).into();
    assert_eq!(minimum.small_int(), Some(-(1_i64 << 62)));
    assert_eq!(maximum.small_int(), Some((1_i64 << 62) - 1));
    assert_eq!(
        gc.binary("+", minimum, maximum).unwrap().small_int(),
        Some(-1)
    );
    assert_eq!(gc.binary("/", minimum, one).unwrap(), minimum);
    assert_eq!(gc.unary("~", minimum).unwrap(), maximum);
    assert_eq!(gc.live_objects(), 0);

    let promoted = gc.binary("+", maximum, one).unwrap();
    assert!(
        matches!(gc.object(promoted), Some(ObjRef::Int(number)) if *number == BigInt::from(1_i64 << 62))
    );
    assert_eq!(gc.binary("-", promoted, one).unwrap(), maximum);
    let demoted = gc.binary(">>", promoted, one).unwrap();
    assert_eq!(demoted.small_int(), Some(1_i64 << 61));
    gc.safepoint();
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn rooted_cycle_survives_allocations_and_reclaims_after_unpin() {
    let mut gc = GcRuntime::new(true);
    let first = gc.alloc(Object::Array(Vec::new()));
    gc.pin(first);
    let second = gc.alloc(Object::Array(vec![first]));
    if let Some(ObjMut::Array(values)) = gc.object_mut(first) {
        values.push(second);
    } else {
        panic!("cycle root was collected while rooted");
    }
    gc.safepoint();
    assert_eq!(gc.live_objects(), 2);
    let copy = gc.clone_graph(first).unwrap();
    gc.pin(copy);
    assert_ne!(copy, first);
    assert!(gc.equal(copy, first).unwrap());
    let Some(ObjRef::Array(parts)) = gc.object(copy) else {
        panic!("no copy after cloning")
    };
    let [other] = parts else {
        panic!("invalid clone shape")
    };
    assert_ne!(*other, second);
    let Some(ObjRef::Array(children)) = gc.object(*other) else {
        panic!("no interior copy")
    };
    assert_eq!(children, &[copy]);
    assert_eq!(gc.inspect(copy), "[[...]]");
    gc.unpin(first);
    gc.unpin(copy);
    gc.safepoint();
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn deep_graph_clone_and_equality_use_explicit_worklists() {
    let mut gc = GcRuntime::new(false);
    let mut root = Value::UNIT;
    let depth = if cfg!(miri) { 64 } else { 4096 };
    for _ in 0..depth {
        root = gc.alloc(Object::Array(vec![root]));
    }
    let copy = gc.clone_graph(root).unwrap();
    assert_ne!(root, copy);
    assert!(gc.equal(root, copy).unwrap());
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn cloned_data_keeps_a_callable_and_its_environment_alive() {
    let mut gc = GcRuntime::new(true);
    let captured = gc.alloc(Object::Tuple(vec![Value::TRUE]));
    let closure = gc.alloc(Object::Closure {
        function: std::ptr::without_provenance(2),
        arity: 0,
        environment: captured,
    });
    assert!(gc.clone_graph(closure).is_err());
    let original = gc.alloc(Object::Array(vec![closure]));
    let copy = gc.clone_graph(original).unwrap();
    gc.pin(copy);
    gc.safepoint();
    assert_eq!(gc.live_objects(), 3);
    assert!(matches!(gc.object(copy), Some(ObjRef::Array(values)) if values == [closure]));
    assert!(gc.object(captured).is_some());
    gc.unpin(copy);
    gc.safepoint();
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn drafts_update_an_isolated_graph() {
    let mut gc = GcRuntime::new(true);
    let base = gc.alloc(Object::Array(vec![Value::TRUE]));
    gc.pin(base);
    let draft = gc.draft_begin(base).unwrap();
    gc.pin(draft);
    let copy = gc.draft_read(draft).unwrap();
    let Some(ObjMut::Array(items)) = gc.object_mut(copy) else {
        panic!("draft is not a copy of the array")
    };
    items.push(Value::FALSE);
    let committed = gc.draft_commit(draft).unwrap();
    gc.pin(committed);
    gc.safepoint();
    assert_eq!(gc.inspect(base), "[true]");
    assert_eq!(gc.inspect(committed), "[true, false]");
    assert!(gc.draft_read(draft).is_err());
    gc.unpin(base);
    gc.unpin(draft);
    gc.unpin(committed);
}

#[test]
fn draft_copy_through_a_cycle_keeps_the_original_suffix() {
    use crate::draft::DraftSlot;

    let mut gc = GcRuntime::new(true);
    let base = gc.alloc(Object::Tuple(vec![Value::UNIT, Value::FALSE]));
    gc.pin(base);
    let Some(ObjMut::Tuple(slots)) = gc.object_mut(base) else {
        panic!("base is not a tuple");
    };
    slots[0] = base;

    let draft = gc.draft_begin(base).unwrap();
    gc.pin(draft);
    let root = gc.draft_read(draft).unwrap();
    let nested = gc.draft_child(root, DraftSlot::Element(0), base).unwrap();
    assert_ne!(root, nested);
    assert_ne!(base, nested);
    assert_eq!(
        gc.draft_child(root, DraftSlot::Element(0), nested),
        Some(nested)
    );
    let Some(ObjMut::Tuple(slots)) = gc.object_mut(nested) else {
        panic!("updated occurrence is not a tuple");
    };
    slots[1] = Value::TRUE;

    let published = gc.draft_commit(draft).unwrap();
    gc.pin(published);
    gc.safepoint();
    assert!(matches!(gc.object(base), Some(ObjRef::Tuple(slots)) if slots == [base, Value::FALSE]));
    assert!(
        matches!(gc.object(nested), Some(ObjRef::Tuple(slots)) if slots == [base, Value::TRUE])
    );
    assert!(
        matches!(gc.object(published), Some(ObjRef::Tuple(slots)) if slots == [nested, Value::FALSE])
    );
    assert!(gc.draft_nodes.is_empty());
    gc.unpin(base);
    gc.unpin(draft);
    gc.unpin(published);
}

#[test]
fn cleanup_can_run_with_a_suspended_unwind() {
    let mut runtime = Runtime::default();
    runtime.raise("first");
    runtime.enter_cleanup();
    assert_eq!(runtime.unwinding, 0);
    runtime.enter_cleanup();
    runtime.leave_cleanup();
    assert_eq!(runtime.unwinding, 0);
    runtime.leave_cleanup();
    assert_eq!(runtime.unwinding, 1);
    assert_eq!(runtime.take_panic().as_deref(), Some("first"));
}

#[test]
#[allow(
    unsafe_code,
    reason = "verify intrusive stack RootFrameHeader tracing under Miri"
)]
fn intrusive_stack_root_frame_preserves_heap_objects_and_low_bit_tags() {
    #[repr(C)]
    struct Frame2 {
        header: crate::RootFrameHeader,
        slots: [Value; 2],
    }

    let mut gc = GcRuntime::new(true);
    let min_small = -(1_i64 << 62);
    let max_small = (1_i64 << 62) - 1;
    assert_eq!(
        Value::from_small_int(min_small).and_then(Value::small_int),
        Some(min_small)
    );
    assert_eq!(
        Value::from_small_int(max_small).and_then(Value::small_int),
        Some(max_small)
    );
    assert_eq!(Value::from_small_int(min_small - 1), None);
    assert_eq!(Value::from_small_int(max_small + 1), None);
    assert_eq!(Value::UNIT.0 & 0b111, 0);
    assert_eq!(Value::FALSE.0 & 0b111, 0b010);
    assert_eq!(Value::TRUE.0 & 0b111, 0b110);

    let keep = gc.alloc(Object::Str("kept".into()));
    assert_eq!(keep.0 & 0b111, 0);
    assert_ne!(keep.0, 0);
    let mut frame = Frame2 {
        header: crate::RootFrameHeader {
            prev: std::ptr::null_mut(),
            count: 2,
        },
        slots: [keep, Value::UNIT],
    };
    gc.top_frame = (&raw mut frame).cast::<crate::RootFrameHeader>();
    let _garbage = gc.alloc(Object::Str("ephemeral".into()));
    gc.collect(Vec::new());
    assert!(matches!(gc.object(keep), Some(ObjRef::Str(s)) if s.as_str() == "kept"));
    gc.top_frame = std::ptr::null_mut();
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn bisimulation_invariant_map_hash_and_slab_recycling() {
    let mut gc = GcRuntime::new(false);

    // 1-node cycle `a = [a]` and 2-node cycle `b1 = [b2], b2 = [b1]` are coinductively equal.
    let a = gc.alloc(Object::Array(Vec::new()));
    gc.pin(a);
    if let Some(ObjMut::Array(items)) = gc.object_mut(a) {
        items.push(a);
    }
    let b1 = gc.alloc(Object::Array(Vec::new()));
    gc.pin(b1);
    let b2 = gc.alloc(Object::Array(Vec::new()));
    gc.pin(b2);
    if let Some(ObjMut::Array(items)) = gc.object_mut(b1) {
        items.push(b2);
    }
    if let Some(ObjMut::Array(items)) = gc.object_mut(b2) {
        items.push(b1);
    }

    assert_eq!(gc.equal(a, b1), Ok(true));
    assert_eq!(gc.bisim_hash(a), gc.bisim_hash(b1));

    // Inserting under `a` and looking up with `b1` MUST hit the exact same bucket in RtMap!
    let mut map = crate::RtMap::new();
    let ha = gc.bisim_hash(a);
    let val = gc.int_i64(42);
    map.push_new(ha, a, val);
    let hb = gc.bisim_hash(b1);
    let found = map.find_index(hb, |stored| gc.equal(stored, b1).unwrap_or(false));
    assert_eq!(found, Some(0));
    assert_eq!(map.get_entry(0), Some((a, val)));

    // Verify O(1) RtStr metadata cache for ASCII and multi-byte UTF-8.
    let ascii = crate::RtStr::new("hello world".into());
    assert!(ascii.is_ascii());
    assert_eq!(ascii.scalar_len(), 11);
    assert_eq!(ascii.scalar_at(6), Some('w'));
    assert_eq!(ascii.slice_scalars(0, 5).as_deref(), Some("hello"));

    let utf8 = crate::RtStr::new("a中b".into());
    assert!(!utf8.is_ascii());
    assert_eq!(utf8.scalar_len(), 3);
    assert_eq!(utf8.scalar_at(1), Some('中'));
    assert_eq!(utf8.slice_scalars(1, 3).as_deref(), Some("中b"));

    // Verify slab slot recycling reclaims unreachable objects without unbounded growth.
    gc.unpin(a);
    gc.unpin(b1);
    gc.unpin(b2);
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
    for _ in 0..200 {
        let _ = gc.alloc(Object::Str("ephemeral".into()));
    }
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn ctl_fn_handler_stack_and_frame_decoding_under_miri() {
    let mut rt = crate::Runtime::new_captured(true);
    let h1 = rt.gc.alloc(Object::Str("handler1".into()));
    let h2 = rt.gc.alloc(Object::Str("handler2".into()));

    // Single-op push, lookup, temporary detach on enter, and restore on leave.
    crate::ctl::push_fn_handler(&mut rt, 10, h1);
    crate::ctl::push_fn_handler(&mut rt, 10, h2);
    assert_eq!(crate::ctl::enter_fn_handler(&mut rt, 10), h2);
    // While inside h2, looking up op 10 dispatches to outer h1 (dynamic scoping).
    assert_eq!(crate::ctl::enter_fn_handler(&mut rt, 10), h1);
    crate::ctl::leave_fn_handler(&mut rt);
    crate::ctl::leave_fn_handler(&mut rt);
    crate::ctl::pop_handler_frame(&mut rt);
    assert_eq!(crate::ctl::enter_fn_handler(&mut rt, 10), h1);
    crate::ctl::leave_fn_handler(&mut rt);
    crate::ctl::pop_handler_frame(&mut rt);

    // Multi-arm frame decode (`[op, kind, handler, ...]`).
    let h3 = rt.gc.alloc(Object::Str("handler3".into()));
    let entries = rt.gc.alloc(Object::Array(vec![
        Value::from_small_int(42).expect("small int"),
        Value::FALSE,
        h3,
    ]));
    crate::ctl::push_fn_frame(&mut rt, entries);
    assert_eq!(crate::ctl::enter_fn_handler(&mut rt, 42), h3);
    crate::ctl::leave_fn_handler(&mut rt);
    crate::ctl::pop_handler_frame(&mut rt);

    // Malformed frame descriptor (length not multiple of 3) raises a clean panic.
    let bad = rt.gc.alloc(Object::Array(vec![Value::UNIT]));
    crate::ctl::push_fn_frame(&mut rt, bad);
    assert_eq!(
        rt.take_panic().as_deref(),
        Some("invalid handler frame descriptor")
    );

    // Missing dynamic handler raises a clean panic.
    let _ = crate::ctl::enter_fn_handler(&mut rt, 999);
    assert_eq!(
        rt.take_panic().as_deref(),
        Some("missing dynamic fn effect handler")
    );

    // Unpinned handlers are reclaimed cleanly after frames pop.
    rt.gc.collect(Vec::new());
    assert_eq!(rt.gc.live_objects(), 0);
}

#[test]
fn deterministic_prng_gc_and_bigint_property_check() {
    struct SplitMix64(u64);
    impl SplitMix64 {
        fn next(&mut self) -> u64 {
            self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
            let mut z = self.0;
            z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
            z ^ (z >> 31)
        }
    }

    let mut rng = SplitMix64(0x5249_4c5f_5445_5354);
    let mut gc = GcRuntime::new(false);
    let mut pinned = Vec::new();
    for step in 0..64 {
        let a = (rng.next() as i64) >> 1;
        let b = (rng.next() as i64) >> 1;
        let va = gc.int_i64(a);
        let vb = gc.int_i64(b);
        let sum = gc.binary("+", va, vb).expect("add");
        let diff = gc.binary("-", sum, vb).expect("sub");
        assert_eq!(gc.equal(diff, va), Ok(true), "step {step}: (a+b)-b == a");
        if step % 3 == 0 {
            let arr = gc.alloc(Object::Array(vec![va, vb, sum]));
            gc.pin(arr);
            pinned.push(arr);
        }
        if step % 8 == 0 {
            gc.collect(Vec::new());
        }
    }
    for v in pinned {
        gc.unpin(v);
    }
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn generational_immix_minor_gc_and_write_barrier() {
    let mut gc = GcRuntime::new(false);
    // Old-gen Array holding initially only UNIT.
    let old_arr = gc.alloc_array(vec![Value::UNIT]);
    gc.pin(old_arr);

    // Young Tag2 tree allocated inside the Immix nursery.
    let leaf_a = gc.alloc_f64(1.25_f64.to_bits());
    let leaf_b = gc.alloc_f64(2.50_f64.to_bits());
    let young_node = gc.alloc_tag2(10, leaf_a, leaf_b);

    // Store young object into old-gen Array and fire the write barrier.
    if let Some(ObjMut::Array(items)) = gc.object_mut(old_arr) {
        items.as_mut_slice()[0] = young_node;
    } else {
        panic!("expected array");
    }
    gc.write_barrier(old_arr, young_node);

    // Churn enough young nursery allocations to trigger multiple minor GCs and block recycles.
    let churn = if cfg!(miri) { 600 } else { 120_000 };
    for i in 0..churn {
        let f = gc.alloc_f64((i as f64).to_bits());
        let _ = gc.alloc_tag2(11, f, Value::UNIT);
    }

    // Verify the remembered young_node and both of its young leaves survived minor GC intact!
    let Some(ObjRef::Array(items)) = gc.object(old_arr) else {
        panic!("old_arr disappeared");
    };
    assert_eq!(items[0], young_node);
    let Some(ObjRef::Tag2 { tag: 10, a, b }) = gc.object(young_node) else {
        panic!("young_node lost during minor GC");
    };
    assert!(matches!(gc.object(a), Some(ObjRef::F64(bits)) if f64::from_bits(bits) == 1.25));
    assert!(matches!(gc.object(b), Some(ObjRef::F64(bits)) if f64::from_bits(bits) == 2.50));

    // Unpin and major-collect: everything including promoted Immix blocks must reclaim cleanly.
    gc.unpin(old_arr);
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn minor_gc_chaining_to_major_gc_preserves_additional_roots() {
    let mut gc = GcRuntime::new(false);
    // Keep enough pinned nursery survivors so that minor GC promotion pushes
    // `old_malloc_bytes + old_immix_bytes` over `next_major_gc_bytes` and chains
    // directly into `collect_major(additional)`.
    let keep = gc.alloc_array(Vec::new());
    gc.pin(keep);

    let rounds = if cfg!(miri) { 400 } else { 90_000 };
    for i in 0..rounds {
        let node = gc.alloc_f64((i as f64).to_bits());
        if i % 8 == 0
            && let Some(ObjMut::Array(items)) = gc.object_mut(keep)
        {
            items.push(node);
            gc.write_barrier(keep, node);
        }
        // Unrooted Old-Gen `Bytes` wrapped immediately in young `Tag1`: if `alloc_tag1`
        // triggers `collect_minor` -> `collect_major`, `payload` must remain live!
        let payload = gc.alloc(Object::Bytes(std::borrow::Cow::Owned(vec![
            b'r', b'i', b'l',
        ])));
        let wrapped = gc.alloc_tag1(crate::gc::TAG_SOME, payload);
        let Some(ObjRef::Tag1 {
            tag: crate::gc::TAG_SOME,
            payload: inner,
        }) = gc.object(wrapped)
        else {
            panic!("wrapped Tag1 corrupted at step {i}");
        };
        assert!(
            matches!(gc.object(inner), Some(ObjRef::Bytes(b)) if b == b"ril"),
            "additional root was swept during minor->major GC chain at step {i}"
        );
    }

    gc.unpin(keep);
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn immix_closure_survives_minor_and_major_gc_and_traces_environment() {
    let mut gc = GcRuntime::new(false);
    let leaf = gc.alloc_f64(3.5_f64.to_bits());
    let env = gc.alloc_tag1(crate::gc::TAG_SOME, leaf);
    let closure = gc.alloc_closure(std::ptr::without_provenance(16), 2, env);
    gc.pin(closure);

    let churn = if cfg!(miri) { 400 } else { 80_000 };
    for i in 0..churn {
        let tmp = gc.alloc_f64((i as f64).to_bits());
        let _ = gc.alloc_closure(std::ptr::without_provenance(32), 1, tmp);
    }

    let Some(ObjRef::Closure {
        function,
        arity: 2,
        environment,
    }) = gc.object(closure)
    else {
        panic!("pinned Immix closure lost during minor GC");
    };
    assert_eq!(function, std::ptr::without_provenance(16));
    let Some(ObjRef::Tag1 {
        tag: crate::gc::TAG_SOME,
        payload,
    }) = gc.object(environment)
    else {
        panic!("closure environment lost during minor GC");
    };
    assert!(matches!(gc.object(payload), Some(ObjRef::F64(bits)) if f64::from_bits(bits) == 3.5));

    gc.unpin(closure);
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}

#[test]
fn immix_and_large_old_gen_tuples_and_tag_n_survive_gc() {
    let mut gc = GcRuntime::new(false);
    let a = gc.alloc_f64(1.5_f64.to_bits());
    let b = gc.alloc_f64(2.5_f64.to_bits());
    let c = gc.alloc_f64(3.5_f64.to_bits());
    let tup = gc.alloc_tuple(&[a, b, c]);
    let tag_n = gc.alloc_tag_n(42, &[tup, b, c]);
    // Also exercise the Old-Gen >2048 B fallback with a 300-element tuple holding young children.
    let mut big_elems = vec![Value::UNIT; 300];
    big_elems[0] = a;
    big_elems[299] = tag_n;
    let big_tup = gc.alloc_tuple(&big_elems);
    gc.pin(big_tup);

    let churn = if cfg!(miri) { 300 } else { 60_000 };
    for i in 0..churn {
        let f = gc.alloc_f64((i as f64).to_bits());
        let _ = gc.alloc_tuple(&[f, Value::TRUE]);
        let _ = gc.alloc_tag_n(7, &[f, Value::FALSE, Value::UNIT]);
    }

    let Some(ObjRef::Tuple(big_items)) = gc.object(big_tup) else {
        panic!("large Old-Gen tuple missing");
    };
    assert_eq!(big_items.len(), 300);
    assert!(
        matches!(gc.object(big_items[0]), Some(ObjRef::F64(bits)) if f64::from_bits(bits) == 1.5)
    );
    let Some(ObjRef::TagN { tag: 42, values }) = gc.object(big_items[299]) else {
        panic!("Immix TagN lost during minor GC");
    };
    assert_eq!(values.len(), 3);
    let Some(ObjRef::Tuple(inner)) = gc.object(values[0]) else {
        panic!("Immix Tuple lost during minor GC");
    };
    assert_eq!(inner.len(), 3);
    assert!(matches!(gc.object(inner[2]), Some(ObjRef::F64(bits)) if f64::from_bits(bits) == 3.5));

    gc.unpin(big_tup);
    gc.collect(Vec::new());
    assert_eq!(gc.live_objects(), 0);
}
