use num_traits::ToPrimitive as _;

use crate::{
    ObjRef, Object, RtStr, Runtime, Value,
    draft::DraftSlot,
    gc::{FieldKind, ObjMut},
    text,
};

use super::borrow_str;

crate::__define_runtime_functions! {
    fn lrt_append(rt, target: Value, value: Value) -> Value {
        let has_drafts = rt.gc.has_drafts != 0;
        let target = if has_drafts {
            rt.gc.draft_read(target).unwrap_or(target)
        } else {
            target
        };
        if let Some(p) = target.as_ptr() {
            // SAFETY: live heap or stack-view array header.
            let flags = unsafe { std::ptr::read(&raw const (*p).flags) };
            if (flags & lang_abi::heap::FLAG_SLICE_VIEW) != 0 {
                rt.raise("cannot resize a fixed split slice view");
                return Value::UNIT;
            }
        }
        let value = if has_drafts {
            match rt.gc.draft_insertion(target, value) {
                Ok(value) => value,
                Err(message) => return rt.checked(Err(message)),
            }
        } else {
            value
        };
        if let Some(ObjRef::PackedArray(arr)) = rt.gc.object(target) {
            if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                let Some(f) = value.as_f32() else {
                    rt.raise("expected f32");
                    return Value::UNIT;
                };
                if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                    && !arr.try_push_f32(f)
                {
                    rt.begin_oom();
                }
                return Value::UNIT;
            }
            let Some(v) = rt.gc.integer(value).and_then(|n| n.to_i128()) else {
                rt.raise("expected integer");
                return Value::UNIT;
            };
            if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                && !arr.try_push_i128(v)
            {
                rt.begin_oom();
            }
            return Value::UNIT;
        }
        if matches!(rt.gc.object(target), Some(ObjRef::FloatArray(_))) {
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            let f = f64::from_bits(bits);
            if let Some(ObjMut::FloatArray(values)) = rt.gc.object_mut(target)
                && !values.try_push(f)
            {
                rt.begin_oom();
            }
            return Value::UNIT;
        }
        match rt.gc.object_mut(target) {
            Some(ObjMut::Array(values)) => {
                if !values.try_push(value) {
                    rt.begin_oom();
                } else {
                    rt.gc.write_barrier(target, value);
                }
            }
            _ => rt.raise("append destination is not a sequence"),
        }
        Value::UNIT
    }
    fn lrt_store(rt, target: Value, key: Value, value: Value) -> Value {
        store(rt, target, key, value)
    }
    fn lrt_load(rt, target: Value, key: Value) -> Value {
        let value = load(rt, target, key);
        rt.checked(value.ok_or("index or member is missing"))
    }
    fn lrt_iter_at(rt, target: Value, position: Value) -> Value {
        let value = iter_at(rt, target, position);
        rt.checked(value.ok_or("iteration position is outside the collection"))
    }
    fn lrt_map_key_at(rt, target: Value, position: Value) -> Value {
        let value = map_key_at(rt, target, position);
        rt.checked(value.ok_or("iteration position is outside the collection"))
    }
    fn lrt_safe_load(rt, target: Value, key: Value) -> Value {
        let value = load(rt, target, key);
        text::option(&mut rt.gc, value)
    }
    fn lrt_slice(rt, target: Value, start: Value, end: Value, inclusive: Value) -> Value {
        let result = slice(rt, target, start, end, inclusive == Value::TRUE).ok_or("slice bounds are outside the collection");
        rt.checked(result)
    }
    fn lrt_safe_slice(rt, target: Value, start: Value, end: Value, inclusive: Value) -> Value {
        let result = slice(rt, target, start, end, inclusive == Value::TRUE);
        text::option(&mut rt.gc, result)
    }
    fn lrt_safe_member(rt, target: Value, key: Value) -> Value {
        let target = if rt.gc.draft_nodes.is_empty() {
            target
        } else {
            rt.gc.draft_read(target).unwrap_or(target)
        };
        if target == Value::NONE {
            return target;
        }
        let payload = match rt.gc.object(target) {
            Some(ObjRef::Tag1 {
                tag: crate::gc::TAG_SOME,
                payload,
            }) => Some(payload),
            _ => {
                rt.raise("safe member requires an Option");
                return Value::UNIT;
            }
        };
        if let Some(raw) = payload
            && let Some(payload) = rt.gc.draft_child(target, DraftSlot::Element(0), raw)
            && let Some(value) = load(rt, payload, key)
        {
            rt.gc.alloc_tag1(crate::gc::TAG_SOME, value)
        } else {
            rt.raise("invalid optional member");
            Value::UNIT
        }
    }
    fn lrt_clone(rt, value: Value) -> Value {
        rt.gc.safepoint();
        let result = rt.gc.clone_graph(value);
        rt.checked(result)
    }
}

fn store(rt: &mut Runtime, target: Value, key: Value, value: Value) -> Value {
    let has_drafts = rt.gc.has_drafts != 0;
    let target = if has_drafts {
        rt.gc.draft_read(target).unwrap_or(target)
    } else {
        target
    };
    let value = if has_drafts {
        match rt.gc.draft_insertion(target, value) {
            Ok(value) => value,
            Err(message) => return rt.checked(Err(message)),
        }
    } else {
        value
    };
    match rt.gc.object(target) {
        Some(ObjRef::PackedArray(arr)) => {
            let is_f32 = arr.elem_kind() == lang_abi::heap::PACKED_F32;
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
            if is_f32 {
                let Some(f) = value.as_f32() else {
                    rt.raise("expected f32");
                    return Value::UNIT;
                };
                if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                    && !index.is_some_and(|i| arr.set_f32(i, f))
                {
                    rt.raise("index out of bounds");
                }
            } else {
                let Some(v) = rt.gc.integer(value).and_then(|n| n.to_i128()) else {
                    rt.raise("expected integer");
                    return Value::UNIT;
                };
                if let Some(ObjMut::PackedArray(arr)) = rt.gc.object_mut(target)
                    && !index.is_some_and(|i| arr.set_i128(i, v))
                {
                    rt.raise("index out of bounds");
                }
            }
        }
        Some(ObjRef::FloatArray(_)) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
            let Some(ObjRef::F64(bits)) = rt.gc.object(value) else {
                rt.raise("expected f64");
                return Value::UNIT;
            };
            let f = f64::from_bits(bits);
            if let Some(ObjMut::FloatArray(items)) = rt.gc.object_mut(target) {
                if let Some(slot) = index.and_then(|i| items.as_mut_slice().get_mut(i)) {
                    *slot = f;
                } else {
                    rt.raise("index out of bounds");
                }
            }
        }
        Some(
            ObjRef::Array(_)
            | ObjRef::Tuple(_)
            | ObjRef::Tag1 { .. }
            | ObjRef::Tag2 { .. }
            | ObjRef::TagN { .. },
        ) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key).and_then(|k| k.to_usize()));
            match rt.gc.object_mut(target) {
                Some(ObjMut::Array(items)) => {
                    if let Some(slot) = index.and_then(|i| items.as_mut_slice().get_mut(i)) {
                        *slot = value;
                        rt.gc.write_barrier(target, value);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
                Some(ObjMut::Tuple(items) | ObjMut::TagN { values: items }) => {
                    if let Some(slot) = index.and_then(|i| items.get_mut(i)) {
                        *slot = value;
                        rt.gc.write_barrier(target, value);
                    } else {
                        rt.raise("index out of bounds");
                    }
                }
                Some(ObjMut::Tag1 { payload }) if index == Some(0) => {
                    *payload = value;
                    rt.gc.write_barrier(target, value);
                }
                Some(ObjMut::Tag2 { a, .. }) if index == Some(0) => {
                    *a = value;
                    rt.gc.write_barrier(target, value);
                }
                Some(ObjMut::Tag2 { b, .. }) if index == Some(1) => {
                    *b = value;
                    rt.gc.write_barrier(target, value);
                }
                _ => rt.raise("index out of bounds"),
            }
        }
        Some(ObjRef::Record { .. }) => {
            if !rt.gc.set_record_field(target, key, value) {
                rt.raise("invalid destination for object update");
            }
        }
        Some(ObjRef::Map(map)) => {
            let hash = rt.gc.bisim_hash(key);
            let existing = map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false));
            if let Some(ObjMut::Map(map)) = rt.gc.object_mut(target) {
                if let Some(slot) = existing.and_then(|idx| map.value_mut(idx)) {
                    *slot = value;
                    rt.gc.write_barrier(target, value);
                } else {
                    map.push_new(hash, key, value);
                    rt.gc.write_barrier(target, key);
                    rt.gc.write_barrier(target, value);
                }
            }
        }
        _ => rt.raise("invalid destination for object update"),
    }
    Value::UNIT
}

fn load(rt: &mut Runtime, target: Value, key: Value) -> Option<Value> {
    let has_drafts = rt.gc.has_drafts != 0;
    let target = if has_drafts {
        rt.gc.draft_read(target).unwrap_or(target)
    } else {
        target
    };
    let (slot, value) = match rt.gc.object(target)? {
        ObjRef::Record { shape, fields } => {
            let key_str = borrow_str(rt, key)?;
            let idx = rt.gc.record_field_index(shape, key_str)?;
            let value = fields.get(idx).copied()?;
            if rt.gc.record_field_kind(shape, idx) == FieldKind::RawF64 {
                return Some(rt.gc.alloc_f64(value.0));
            }
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::RecordSlot(idx), value)
        }
        ObjRef::FloatArray(values) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let f = *values.get(index)?;
            return Some(rt.gc.alloc_f64(f.to_bits()));
        }
        ObjRef::PackedArray(arr) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                return Some(Value::from_f32(arr.get_f32(index)?));
            }
            let v = arr.get_i128(index)?;
            return Some(rt.gc.int_i128(v));
        }
        ObjRef::Array(values) | ObjRef::Tuple(values) | ObjRef::TagN { values, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let value = values.get(index).copied()?;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(index), value)
        }
        ObjRef::Tag1 { payload, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            if index != 0 {
                return None;
            }
            let value = payload;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(0), value)
        }
        ObjRef::Tag2 { a, b, .. } => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let value = match index {
                0 => a,
                1 => b,
                _ => return None,
            };
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::Element(index), value)
        }
        ObjRef::Map(map) => {
            let hash = rt.gc.bisim_hash(key);
            let index = map.find_index(hash, |stored| rt.gc.equal(stored, key).unwrap_or(false))?;
            let (_, value) = map.get_entry(index)?;
            if !has_drafts {
                return Some(value);
            }
            (DraftSlot::MapValue(index), value)
        }
        ObjRef::Str(text) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let item = text.scalar_at(index)?.to_string();
            return Some(rt.gc.alloc(Object::Str(RtStr::new(item))));
        }
        ObjRef::Bytes(bytes) => {
            let index = key
                .small_int()
                .and_then(|n| usize::try_from(n).ok())
                .or_else(|| rt.gc.integer(key)?.to_usize())?;
            let byte = *bytes.get(index)?;
            return Some(rt.gc.int_i64(i64::from(byte)));
        }
        _ => return None,
    };
    rt.gc.draft_child(target, slot, value)
}

fn iter_at(rt: &mut Runtime, target: Value, position: Value) -> Option<Value> {
    let target = rt.gc.draft_read(target).unwrap_or(target);
    let Some(ObjRef::Map(map)) = rt.gc.object(target) else {
        return load(rt, target, position);
    };
    let index = rt.gc.integer(position)?.to_usize()?;
    let (key, value) = map.get_entry(index)?;
    rt.gc.pin(key);
    let value = rt.gc.draft_child(target, DraftSlot::MapValue(index), value);
    rt.gc.unpin(key);
    let value = value?;
    Some(rt.gc.alloc(Object::Tuple(vec![key, value])))
}

fn map_key_at(rt: &mut Runtime, target: Value, position: Value) -> Option<Value> {
    let target = rt.gc.draft_read(target).unwrap_or(target);
    let Some(ObjRef::Map(map)) = rt.gc.object(target) else {
        return None;
    };
    let index = position
        .small_int()
        .and_then(|n| usize::try_from(n).ok())
        .or_else(|| rt.gc.integer(position)?.to_usize())?;
    let (key, _) = map.get_entry(index)?;
    Some(key)
}

fn slice(
    rt: &mut Runtime,
    target: Value,
    start: Value,
    end: Value,
    inclusive: bool,
) -> Option<Value> {
    let target = rt.gc.draft_read(target).unwrap_or(target);
    let length = match rt.gc.object(target)? {
        ObjRef::Str(text) => text.scalar_len(),
        ObjRef::Bytes(bytes) => bytes.len(),
        ObjRef::Array(items) => items.len(),
        ObjRef::FloatArray(items) => items.len(),
        ObjRef::PackedArray(arr) => arr.len(),
        _ => return None,
    };
    let start = if start == Value::UNIT {
        0
    } else {
        rt.gc.integer(start)?.to_usize()?
    };
    let end = if end == Value::UNIT {
        length
    } else {
        rt.gc
            .integer(end)?
            .to_usize()?
            .checked_add(usize::from(inclusive))?
    };
    if start > end || end > length {
        return None;
    }
    let result = match rt.gc.object(target)? {
        ObjRef::Array(items) => {
            let mut values = items.get(start..end)?.to_vec();
            for (index, value) in values.iter_mut().enumerate() {
                *value = rt
                    .gc
                    .draft_child(target, DraftSlot::Element(start + index), *value)?;
            }
            return Some(rt.gc.alloc_array(values));
        }
        ObjRef::FloatArray(items) => {
            return Some(rt.gc.alloc_float_array(items.get(start..end)?.to_vec()));
        }
        ObjRef::PackedArray(arr) => {
            let kind = arr.elem_kind();
            let bytes = arr.slice_bytes(start, end)?.to_vec();
            return Some(rt.gc.alloc_packed_array(kind, end - start, &bytes));
        }
        ObjRef::Bytes(bytes) => {
            Object::Bytes(std::borrow::Cow::Owned(bytes.get(start..end)?.to_vec()))
        }
        ObjRef::Str(text) => Object::Str(RtStr::new(text.slice_scalars(start, end)?)),
        _ => return None,
    };
    Some(rt.gc.alloc(result))
}
