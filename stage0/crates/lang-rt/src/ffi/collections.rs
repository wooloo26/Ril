use num_traits::ToPrimitive as _;

use crate::{
    ObjRef, Object, RtMap, Value,
    draft::DraftSlot,
    gc::{FieldKind, ObjMut},
    text,
};

use super::raw_bytes;

crate::__define_runtime_functions! {
    fn lrt_register_shape(rt, id: u64, data: *const u8, len: usize) {
        // SAFETY: generated startup passes a rodata symbol alive for the program lifetime.
        let data = unsafe { raw_bytes(data, len) };
        if let Ok(shape_id) = u32::try_from(id) {
            let mut names = Vec::new();
            let mut kinds = Vec::new();
            if !data.is_empty() {
                for part in data.split(|&b| b == 0) {
                    if let Some((&tag, rest)) = part.split_first() {
                        kinds.push(if tag == b'F' {
                            FieldKind::RawF64
                        } else {
                            FieldKind::GcValue
                        });
                        names.push(std::str::from_utf8(rest).unwrap_or("").to_owned());
                    }
                }
            }
            rt.gc.register_record_shape(shape_id, names, kinds);
        }
    }
    fn lrt_array(rt) -> Value { rt.gc.alloc_array(Vec::new()) }
    fn lrt_array_with_capacity(rt, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        rt.gc.alloc_array(Vec::with_capacity(n))
    }
    fn lrt_array_get(rt, target: Value, key: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        let value = match rt.gc.object(target) {
            Some(ObjRef::Array(values)) => match values.get(idx) {
                Some(&v) => v,
                None => {
                    rt.raise("index out of bounds");
                    return Value::UNIT;
                }
            },
            Some(ObjRef::PackedArray(arr)) => {
                if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                    match arr.get_f32(idx) {
                        Some(f) => return Value::from_f32(f),
                        None => {
                            rt.raise("index out of bounds");
                            return Value::UNIT;
                        }
                    }
                }
                match arr.get_i128(idx) {
                    Some(v) => return rt.gc.int_i128(v),
                    None => {
                        rt.raise("index out of bounds");
                        return Value::UNIT;
                    }
                }
            }
            _ => {
                rt.raise("expected array");
                return Value::UNIT;
            }
        };
        if !has_drafts {
            return value;
        }
        let child = rt.gc.draft_child(target, DraftSlot::Element(idx), value);
        rt.checked(child.ok_or("index out of bounds"))
    }
    fn lrt_array_get_proved(rt, target: Value, key: Value) -> Value {
        // SAFETY: delegates directly to `lrt_array_get` for the rare `has_drafts != 0` fallback.
        unsafe { lrt_array_get(rt, target, key) }
    }
    fn lrt_array_set(rt, target: Value, key: Value, value: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(v) => v,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        if let Some(ObjRef::PackedArray(arr)) = rt.gc.object(target) {
            if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                let Some(f) = value.as_f32() else {
                    rt.raise("expected f32");
                    return Value::UNIT;
                };
                if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                    && !arr.set_f32(idx, f)
                {
                    rt.raise("index out of bounds");
                }
                return Value::UNIT;
            }
            let Some(v) = rt.gc.integer(value).and_then(|n| n.to_i128()) else {
                rt.raise("expected integer");
                return Value::UNIT;
            };
            if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                && !arr.set_i128(idx, v)
            {
                rt.raise("index out of bounds");
            }
            return Value::UNIT;
        }
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => {
                if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                    *slot = value;
                    rt.gc.write_barrier(target, value);
                } else {
                    rt.raise("index out of bounds");
                }
            }
            _ => rt.raise("expected array"),
        }
        Value::UNIT
    }
    fn lrt_array_set_proved(rt, target: Value, key: Value, value: Value) -> Value {
        // SAFETY: delegates directly to `lrt_array_set` for the rare `has_drafts != 0` fallback.
        unsafe { lrt_array_set(rt, target, key, value) }
    }
    fn lrt_f64_array(rt) -> Value { rt.gc.alloc_float_array(Vec::new()) }
    fn lrt_f64_array_with_capacity(rt, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        rt.gc.alloc_float_array(Vec::with_capacity(n))
    }
    fn lrt_f64_array_push(rt, target: Value, val: f64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::FloatArray(values)) => {
                if !values.try_push(val) {
                    rt.begin_oom();
                }
            }
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.alloc_f64(val.to_bits());
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    if !values.try_push(boxed) {
                        rt.begin_oom();
                    } else {
                        rt.gc.write_barrier(target, boxed);
                    }
                }
            }
            _ => rt.raise("f64 array push requires an array"),
        }
        Value::UNIT
    }
    fn lrt_f64_array_get(rt, target: Value, key: Value) -> f64 {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return 0.0;
        };
        match rt.gc.object(target) {
            Some(ObjRef::FloatArray(values)) => {
                if let Some(&val) = values.get(idx) {
                    return val;
                }
                rt.raise("index out of bounds");
                0.0
            }
            Some(ObjRef::Array(values)) => {
                if let Some(&val) = values.get(idx)
                    && let Some(ObjRef::F64(bits)) = rt.gc.object(val)
                {
                    return f64::from_bits(bits);
                }
                rt.raise("index out of bounds");
                0.0
            }
            _ => {
                rt.raise("expected array");
                0.0
            }
        }
    }
    fn lrt_f64_array_get_proved(rt, target: Value, key: Value) -> f64 {
        // SAFETY: delegates directly to `lrt_f64_array_get` for the rare fallback path.
        unsafe { lrt_f64_array_get(rt, target, key) }
    }
    fn lrt_f64_array_set(rt, target: Value, key: Value, val: f64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::FloatArray(values)) => {
                if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                    *slot = val;
                } else {
                    rt.raise("index out of bounds");
                }
            }
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.alloc_f64(val.to_bits());
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                        *slot = boxed;
                        rt.gc.write_barrier(target, boxed);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
            }
            _ => rt.raise("expected array"),
        }
        Value::UNIT
    }
    fn lrt_f64_array_set_proved(rt, target: Value, key: Value, val: f64) -> Value {
        // SAFETY: delegates directly to `lrt_f64_array_set` for the rare fallback path.
        unsafe { lrt_f64_array_set(rt, target, key, val) }
    }
    fn lrt_raw64_array(rt, elem_kind: u64) -> Value {
        rt.gc.alloc_packed_array(elem_kind as u32, 0, &[])
    }
    fn lrt_raw64_array_with_capacity(rt, elem_kind: u64, cap: Value) -> Value {
        let n = cap
            .small_int()
            .and_then(|v| usize::try_from(v).ok())
            .or_else(|| rt.gc.integer(cap).and_then(|v| v.to_usize()))
            .unwrap_or(0);
        rt.gc.alloc_packed_array_with_capacity(elem_kind as u32, n)
    }
    fn lrt_raw64_array_push(rt, target: Value, val: u64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::PackedArray(arr)) => {
                if !arr.try_push_raw64(val) {
                    rt.begin_oom();
                }
            }
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.int_u64(val);
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    if !values.try_push(boxed) {
                        rt.begin_oom();
                    } else {
                        rt.gc.write_barrier(target, boxed);
                    }
                }
            }
            _ => rt.raise("raw64 array push requires an array"),
        }
        Value::UNIT
    }
    fn lrt_raw64_array_get(rt, target: Value, key: Value) -> u64 {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return 0;
        };
        match rt.gc.object(target) {
            Some(ObjRef::PackedArray(arr)) => {
                if let Some(val) = arr.get_raw64(idx) {
                    return val;
                }
                rt.raise("index out of bounds");
                0
            }
            Some(ObjRef::Array(values)) => {
                if let Some(&val) = values.get(idx)
                    && let Some(num) = rt.gc.integer(val)
                {
                    if let Some(u) = num.to_u64() {
                        return u;
                    }
                    if let Some(i) = num.to_i64() {
                        return i as u64;
                    }
                }
                rt.raise("index out of bounds");
                0
            }
            _ => {
                rt.raise("expected array");
                0
            }
        }
    }
    fn lrt_raw64_array_get_proved(rt, target: Value, key: Value) -> u64 {
        // SAFETY: delegates directly to `lrt_raw64_array_get` for the rare fallback path.
        unsafe { lrt_raw64_array_get(rt, target, key) }
    }
    fn lrt_raw64_array_set(rt, target: Value, key: Value, val: u64) -> Value {
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let index = key
            .small_int()
            .and_then(|n| usize::try_from(n).ok())
            .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
        let Some(idx) = index else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::PackedArray(arr)) => {
                if !arr.set_raw64(idx, val) {
                    rt.raise("index out of bounds");
                }
            }
            Some(ObjMut::Array(_)) => {
                let boxed = rt.gc.int_u64(val);
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    if let Some(slot) = values.as_mut_slice().get_mut(idx) {
                        *slot = boxed;
                        rt.gc.write_barrier(target, boxed);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
            }
            _ => rt.raise("expected array"),
        }
        Value::UNIT
    }
    fn lrt_raw64_array_set_proved(rt, target: Value, key: Value, val: u64) -> Value {
        // SAFETY: delegates directly to `lrt_raw64_array_set` for the rare fallback path.
        unsafe { lrt_raw64_array_set(rt, target, key, val) }
    }
    fn lrt_record_get_f64(rt, target: Value, idx: u64) -> f64 {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let Some(ObjRef::Record { shape, fields }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return 0.0;
        };
        let Some(&value) = fields.get(idx) else {
            rt.raise("record field index out of bounds");
            return 0.0;
        };
        if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
            f64::from_bits(value.0)
        } else if let Some(ObjRef::F64(bits)) = rt.gc.object(value) {
            f64::from_bits(bits)
        } else {
            rt.raise("expected f64 record field");
            0.0
        }
    }
    fn lrt_record_set_f64(rt, target: Value, idx: u64, val: f64) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let target = if rt.gc.has_drafts == 0 {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        let Some(ObjRef::Record { shape, .. }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let is_raw = rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64;
        let stored = if is_raw {
            Value(val.to_bits())
        } else {
            rt.gc.alloc_f64(val.to_bits())
        };
        if let Some(ObjMut::Record { fields }) = rt.gc.object_mut(target) {
            if let Some(slot) = fields.get_mut(idx) {
                *slot = stored;
                if !is_raw {
                    rt.gc.write_barrier(target, stored);
                }
            } else {
                rt.raise("record field index out of bounds");
            }
        }
        Value::UNIT
    }
    fn lrt_tuple1(rt, v0: Value) -> Value { rt.gc.alloc_tuple(&[v0]) }
    fn lrt_tuple2(rt, v0: Value, v1: Value) -> Value { rt.gc.alloc_tuple(&[v0, v1]) }
    fn lrt_tuple3(rt, v0: Value, v1: Value, v2: Value) -> Value { rt.gc.alloc_tuple(&[v0, v1, v2]) }
    fn lrt_tuple4(rt, v0: Value, v1: Value, v2: Value, v3: Value) -> Value { rt.gc.alloc_tuple(&[v0, v1, v2, v3]) }
    fn lrt_tuple_new(rt, len: u64) -> Value {
        let len = usize::try_from(len).unwrap_or(0);
        rt.gc.alloc_tuple_zeroed(len)
    }
    fn lrt_record0(rt, shape: u64) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[])
    }
    fn lrt_record1(rt, shape: u64, f0: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0])
    }
    fn lrt_record2(rt, shape: u64, f0: Value, f1: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1])
    }
    fn lrt_record3(rt, shape: u64, f0: Value, f1: Value, f2: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1, f2])
    }
    fn lrt_record4(rt, shape: u64, f0: Value, f1: Value, f2: Value, f3: Value) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        rt.gc.alloc_record(shape, &[f0, f1, f2, f3])
    }
    fn lrt_record_new(rt, shape: u64, len: u64) -> Value {
        let shape = u32::try_from(shape).unwrap_or(0);
        let len = usize::try_from(len).unwrap_or(0);
        rt.gc.alloc_record_zeroed(shape, len)
    }
    fn lrt_record_get(rt, target: Value, idx: u64) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let Some(ObjRef::Record { shape, fields }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let Some(&value) = fields.get(idx) else {
            rt.raise("record field index out of bounds");
            return Value::UNIT;
        };
        if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
            return rt.gc.alloc_f64(value.0);
        }
        if !has_drafts {
            return value;
        }
        let child = rt.gc.draft_child(target, DraftSlot::RecordSlot(idx), value);
        rt.checked(child.ok_or("record field missing"))
    }
    fn lrt_record_set(rt, target: Value, idx: u64, value: Value) -> Value {
        let idx = usize::try_from(idx).unwrap_or(usize::MAX);
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(v) => v,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        let Some(ObjRef::Record { shape, .. }) = rt.gc.object(target) else {
            rt.raise("expected record");
            return Value::UNIT;
        };
        let is_raw = rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64;
        let stored = if is_raw {
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            Value(bits)
        } else {
            value
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Record { fields }) => {
                if let Some(slot) = fields.get_mut(idx) {
                    *slot = stored;
                    if !is_raw {
                        rt.gc.write_barrier(target, stored);
                    }
                } else {
                    rt.raise("record field index out of bounds");
                }
            }
            _ => rt.raise("expected record"),
        }
        Value::UNIT
    }
    fn lrt_map(rt) -> Value { rt.gc.alloc(Object::Map(RtMap::new())) }
    fn lrt_map_with_capacity(rt, cap: Value) -> Value {
        let n = rt.gc.integer(cap).and_then(|v| v.to_usize()).unwrap_or(0);
        rt.gc.alloc(Object::Map(RtMap::with_capacity(n)))
    }
    fn lrt_array_pop(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        if let Some(p) = target.as_ptr() {
            // SAFETY: live heap or stack-view array header.
            let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
            if (flags & lang_abi::heap::FLAG_SLICE_VIEW) != 0 {
                rt.raise("cannot resize a fixed split slice view");
                return Value::UNIT;
            }
        }
        let item = match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => values.pop(),
            Some(ObjMut::FloatArray(values)) => {
                let popped = values.pop();
                popped.map(|f| rt.gc.alloc_f64(f.to_bits()))
            }
            Some(ObjMut::PackedArray(arr)) => {
                if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                    arr.pop_f32().map(Value::from_f32)
                } else {
                    let popped = arr.pop_i128();
                    popped.map(|v| rt.gc.int_i128(v))
                }
            }
            _ => return rt.checked(Err("Array::pop requires an array")),
        };
        text::option(&mut rt.gc, item)
    }
    fn lrt_array_truncate(rt, target: Value, new_len: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        if let Some(p) = target.as_ptr() {
            // SAFETY: live heap or stack-view array header.
            let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
            if (flags & lang_abi::heap::FLAG_SLICE_VIEW) != 0 {
                rt.raise("cannot resize a fixed split slice view");
                return Value::UNIT;
            }
        }
        let Some(limit) = rt.gc.integer(new_len).and_then(|n| n.to_usize()) else {
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => {
                if limit < values.len {
                    values.len = limit;
                }
                Value::UNIT
            }
            Some(ObjMut::FloatArray(values)) => {
                if limit < values.len {
                    values.len = limit;
                }
                Value::UNIT
            }
            Some(ObjMut::PackedArray(values)) => {
                if limit < values.len {
                    values.len = limit;
                }
                Value::UNIT
            }
            _ => rt.checked(Err("Array::truncate requires an array")),
        }
    }
    fn lrt_array_swap(rt, target: Value, i: Value, j: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let (Some(i), Some(j)) = (
            rt.gc.integer(i).and_then(|n| n.to_usize()),
            rt.gc.integer(j).and_then(|n| n.to_usize()),
        ) else {
            rt.raise("index out of bounds");
            return Value::UNIT;
        };
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) if i < values.len() && j < values.len() => {
                values.swap(i, j);
            }
            Some(ObjMut::FloatArray(values)) if i < values.len() && j < values.len() => {
                values.swap(i, j);
            }
            Some(ObjMut::PackedArray(arr)) if i < arr.len() && j < arr.len() => {
                arr.swap(i, j);
            }
            Some(ObjMut::Array(_) | ObjMut::FloatArray(_) | ObjMut::PackedArray(_)) => {
                rt.raise("index out of bounds");
            }
            _ => rt.raise("Array::swap requires an array"),
        }
        Value::UNIT
    }
    fn lrt_array_reverse(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => values.as_mut_slice().reverse(),
            Some(ObjMut::FloatArray(values)) => values.as_mut_slice().reverse(),
            Some(ObjMut::PackedArray(arr)) => arr.reverse(),
            _ => rt.raise("Array::reverse requires an array"),
        }
        Value::UNIT
    }
    fn lrt_array_sort(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        match rt.gc.object_mut(target) {
            Some(ObjMut::FloatArray(values)) => {
                values.as_mut_slice().sort_by(|&a, &b| cmp_f64_nan_last(a, b));
            }
            Some(ObjMut::PackedArray(arr)) => {
                arr.sort();
            }
            Some(ObjMut::Array(values)) => {
                if values.len() <= 1 {
                    return Value::UNIT;
                }
                let mut vec = values.with_vec(std::mem::take);
                vec.sort_by(|&a, &b| cmp_orderable(&rt.gc, a, b));
                if let Some(ObjMut::Array(values)) = rt.gc.object_mut(target) {
                    values.with_vec(|slot| *slot = vec);
                }
            }
            _ => rt.raise("Array::sort requires an array"),
        }
        Value::UNIT
    }
    fn lrt_map_replace(rt, target: Value, key: Value, value: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        let existing = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => {
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
            }
            _ => return rt.checked(Err("Map::replace requires a map")),
        };
        let previous = match existing {
            Some(index) => {
                let prev = if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                    map.value_mut(index).map(|slot| std::mem::replace(slot, value))
                } else {
                    None
                };
                rt.gc.write_barrier(target, value);
                prev
            }
            None => {
                let inserted = match rt.gc.draft_insertion(target, value) {
                    Ok(v) => v,
                    Err(message) => return rt.checked(Err(message)),
                };
                if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                    map.push_new(hash, key, inserted);
                }
                rt.gc.write_barrier(target, key);
                rt.gc.write_barrier(target, inserted);
                None
            }
        };
        text::option(&mut rt.gc, previous)
    }
    fn lrt_map_remove(rt, target: Value, key: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        let existing = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => {
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
            }
            _ => return rt.checked(Err("Map::remove requires a map")),
        };
        let removed = existing.and_then(|index| {
            if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                map.remove_at(index).map(|(_, v)| v)
            } else {
                None
            }
        });
        text::option(&mut rt.gc, removed)
    }
    fn lrt_map_pop_entry(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let removed = match rt.gc.object_mut(target) {
            Some(ObjMut::Map(map)) if !map.is_empty() => map.remove_at(map.len() - 1),
            Some(ObjMut::Map(_)) => None,
            _ => return rt.checked(Err("Map::pop_entry requires a map")),
        };
        let item = removed.map(|(k, v)| rt.gc.alloc_tuple(&[k, v]));
        text::option(&mut rt.gc, item)
    }
    fn lrt_map_contains(rt, target: Value, key: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let hash = rt.gc.bisim_hash(key);
        match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => Value::boolean(
                map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))
                    .is_some(),
            ),
            _ => rt.checked(Err("in(...) requires a map or set")),
        }
    }
    fn lrt_map_keys(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let keys: Vec<Value> = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => map.entries().iter().map(|&(_, k, _)| k).collect(),
            _ => return rt.checked(Err("Map::keys requires a map")),
        };
        rt.gc.alloc_array(keys)
    }
    fn lrt_map_entries(rt, target: Value) -> Value {
        let target = rt.gc.draft_read(target).unwrap_or(target);
        let pairs: Vec<(Value, Value)> = match rt.gc.object(target) {
            Some(ObjRef::Map(map)) => map.entries().iter().map(|&(_, k, v)| (k, v)).collect(),
            _ => return rt.checked(Err("Map::entries requires a map")),
        };
        let out = rt.gc.alloc_array(Vec::with_capacity(pairs.len()));
        rt.gc.pin(out);
        rt.gc.pin(target);
        for (k, v) in pairs {
            let pair = rt.gc.alloc_tuple(&[k, v]);
            if let Some(ObjMut::Array(items)) = rt.gc.object_mut(out) {
                items.push(pair);
            }
        }
        rt.gc.unpin(target);
        rt.gc.unpin(out);
        out
    }
    fn lrt_register_tag(rt, id: u64, data: *const u8, len: usize) {
        // SAFETY: generated startup passes a rodata symbol alive for the program lifetime.
        let data = unsafe { raw_bytes(data, len) };
        if let Ok(name) = std::str::from_utf8(data)
            && let Ok(tag_id) = u32::try_from(id)
        {
            rt.gc.register_tag_name(tag_id, name);
        }
    }
    fn lrt_tag1(rt, tag_id: u64, v0: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag1(tag, v0)
    }
    fn lrt_tag2(rt, tag_id: u64, v0: Value, v1: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag2(tag, v0, v1)
    }
    fn lrt_tag3(rt, tag_id: u64, v0: Value, v1: Value, v2: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag_n(tag, &[v0, v1, v2])
    }
    fn lrt_tag4(rt, tag_id: u64, v0: Value, v1: Value, v2: Value, v3: Value) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        rt.gc.alloc_tag_n(tag, &[v0, v1, v2, v3])
    }
    fn lrt_tag_n_new(rt, tag_id: u64, len: u64) -> Value {
        let tag = u32::try_from(tag_id).unwrap_or(0);
        let len = usize::try_from(len).unwrap_or(0);
        rt.gc.alloc_tag_n_zeroed(tag, len)
    }
    fn lrt_is_tag_id(rt, object: Value, expected: u64) -> Value {
        let Ok(expected) = u32::try_from(expected) else {
            return Value::FALSE;
        };
        let object = if rt.gc.has_drafts == 0 {
            object
        } else {
            rt.gc.draft_read(object).unwrap_or(object)
        };
        if let Some(unit_id) = object.unit_tag_id() {
            return Value::boolean(unit_id == expected);
        }
        Value::boolean(matches!(
            rt.gc.object(object),
            Some(
                ObjRef::Tag1 { tag, .. }
                    | ObjRef::Tag2 { tag, .. }
                    | ObjRef::TagN { tag, .. }
            ) if tag == expected
        ))
    }
}

fn cmp_f64_nan_last(a: f64, b: f64) -> std::cmp::Ordering {
    match (a.is_nan(), b.is_nan()) {
        (true, true) => std::cmp::Ordering::Equal,
        (true, false) => std::cmp::Ordering::Greater,
        (false, true) => std::cmp::Ordering::Less,
        (false, false) => a.partial_cmp(&b).unwrap_or(std::cmp::Ordering::Equal),
    }
}

fn cmp_orderable(gc: &crate::GcRuntime, a: Value, b: Value) -> std::cmp::Ordering {
    if let (Some(x), Some(y)) = (a.small_int(), b.small_int()) {
        return x.cmp(&y);
    }
    if let (Some(fa), Some(fb)) = (a.as_f32(), b.as_f32()) {
        return cmp_f64_nan_last(f64::from(fa), f64::from(fb));
    }
    if let (Some(x), Some(y)) = (gc.integer(a), gc.integer(b)) {
        return x.compare(y);
    }
    match (gc.object(a), gc.object(b)) {
        (Some(ObjRef::F64(ab)), Some(ObjRef::F64(bb))) => {
            cmp_f64_nan_last(f64::from_bits(ab), f64::from_bits(bb))
        }
        (Some(ObjRef::Str(x)), Some(ObjRef::Str(y))) => x.as_str().cmp(y.as_str()),
        (Some(ObjRef::Bytes(x)), Some(ObjRef::Bytes(y))) => x.cmp(y),
        _ => std::cmp::Ordering::Equal,
    }
}
