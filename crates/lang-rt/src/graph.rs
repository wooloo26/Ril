use std::collections::{BTreeMap, BTreeSet};

use num_traits::ToPrimitive;

use crate::{
    GcRuntime, ObjRef, Value,
    gc::{BoxedObj, FieldKind, ObjMut},
    text,
};

impl GcRuntime {
    pub fn equal(&self, a: Value, b: Value) -> Result<bool, &'static str> {
        if a.is_immediate() || b.is_immediate() {
            if let (Some(fa), Some(fb)) = (a.as_f32(), b.as_f32()) {
                return Ok(fa == fb);
            }
            return Ok(a == b);
        }
        // Fast path for non-recursive leaf objects (avoids BTreeSet + Vec allocation).
        match (self.object(a), self.object(b)) {
            (Some(ObjRef::Str(x)), Some(ObjRef::Str(y))) => return Ok(a == b || x == y),
            (Some(ObjRef::Bytes(x)), Some(ObjRef::Bytes(y))) => return Ok(a == b || x == y),
            (Some(ObjRef::F64(x)), Some(ObjRef::F64(y))) => {
                return Ok(f64::from_bits(x) == f64::from_bits(y));
            }
            (Some(ObjRef::Int(x)), Some(ObjRef::Int(y))) => return Ok(a == b || x == y),
            (
                Some(ObjRef::Tag1 {
                    tag: tx,
                    payload: px,
                }),
                Some(ObjRef::Tag1 {
                    tag: ty,
                    payload: py,
                }),
            ) => {
                if tx != ty {
                    return Ok(false);
                }
                if px.is_immediate() || py.is_immediate() {
                    return Ok(px == py);
                }
            }
            (Some(ObjRef::FloatArray(x)), Some(ObjRef::FloatArray(y))) => {
                return Ok(x == y);
            }
            (Some(ObjRef::PackedArray(x)), Some(ObjRef::PackedArray(y))) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                if x.elem_kind() == lang_abi::heap::PACKED_F32
                    || y.elem_kind() == lang_abi::heap::PACKED_F32
                {
                    if x.elem_kind() != y.elem_kind() {
                        return Ok(false);
                    }
                    for i in 0..x.len() {
                        if x.get_f32(i) != y.get_f32(i) {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                if x.elem_kind() == y.elem_kind() {
                    return Ok(x.byte_slice() == y.byte_slice());
                }
                for i in 0..x.len() {
                    if x.get_i128(i) != y.get_i128(i) {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Some(ObjRef::PackedArray(x)), Some(ObjRef::Array(y)))
            | (Some(ObjRef::Array(y)), Some(ObjRef::PackedArray(x))) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                if x.elem_kind() == lang_abi::heap::PACKED_F32 {
                    for (i, &vy) in y.iter().enumerate() {
                        let Some(fy) = vy.as_f32() else {
                            return Ok(false);
                        };
                        if x.get_f32(i) != Some(fy) {
                            return Ok(false);
                        }
                    }
                    return Ok(true);
                }
                for (i, &vy) in y.iter().enumerate() {
                    let Some(int_y) = self.integer(vy).and_then(|n| n.to_i128()) else {
                        return Ok(false);
                    };
                    if x.get_i128(i) != Some(int_y) {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Some(ObjRef::FloatArray(x)), Some(ObjRef::Array(y)))
            | (Some(ObjRef::Array(y)), Some(ObjRef::FloatArray(x))) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (&fx, &vy) in x.iter().zip(y.iter()) {
                    let Some(ObjRef::F64(bits)) = self.object(vy) else {
                        return Ok(false);
                    };
                    if fx != f64::from_bits(bits) {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Some(ObjRef::Closure { .. } | ObjRef::Continuation(_) | ObjRef::Draft { .. }), _)
            | (_, Some(ObjRef::Closure { .. } | ObjRef::Continuation(_) | ObjRef::Draft { .. })) => {
                return Err("object does not support equality");
            }
            (Some(obj_a), Some(obj_b))
                if std::mem::discriminant(&obj_a) != std::mem::discriminant(&obj_b) =>
            {
                return Ok(false);
            }
            _ => {}
        }
        self.equal_from(a, b, &mut BTreeSet::new())
    }

    fn equal_from(
        &self,
        a: Value,
        b: Value,
        seen: &mut BTreeSet<(Value, Value)>,
    ) -> Result<bool, &'static str> {
        let mut pending = vec![(a, b)];
        while let Some((a, b)) = pending.pop() {
            if a.is_immediate() || b.is_immediate() {
                if let (Some(fa), Some(fb)) = (a.as_f32(), b.as_f32()) {
                    if fa != fb {
                        return Ok(false);
                    }
                    continue;
                }
                if a != b {
                    return Ok(false);
                }
                continue;
            }
            if !seen.insert((a, b)) {
                continue;
            }
            match (self.object(a), self.object(b)) {
                (Some(ObjRef::Int(a)), Some(ObjRef::Int(b))) if a == b => {}
                (Some(ObjRef::F64(a)), Some(ObjRef::F64(b)))
                    if f64::from_bits(a) == f64::from_bits(b) => {}
                (Some(ObjRef::Str(a)), Some(ObjRef::Str(b))) if a == b => {}
                (Some(ObjRef::Bytes(a)), Some(ObjRef::Bytes(b))) if a == b => {}
                (Some(ObjRef::FloatArray(a)), Some(ObjRef::FloatArray(b))) if a == b => {}
                (Some(ObjRef::PackedArray(a)), Some(ObjRef::PackedArray(b)))
                    if a.len() == b.len() =>
                {
                    if a.elem_kind() == lang_abi::heap::PACKED_F32
                        || b.elem_kind() == lang_abi::heap::PACKED_F32
                    {
                        if a.elem_kind() != b.elem_kind() {
                            return Ok(false);
                        }
                        for i in 0..a.len() {
                            if a.get_f32(i) != b.get_f32(i) {
                                return Ok(false);
                            }
                        }
                    } else if a.elem_kind() == b.elem_kind() {
                        if a.byte_slice() != b.byte_slice() {
                            return Ok(false);
                        }
                    } else {
                        for i in 0..a.len() {
                            if a.get_i128(i) != b.get_i128(i) {
                                return Ok(false);
                            }
                        }
                    }
                }
                (Some(ObjRef::PackedArray(x)), Some(ObjRef::Array(y)))
                | (Some(ObjRef::Array(y)), Some(ObjRef::PackedArray(x)))
                    if x.len() == y.len() =>
                {
                    if x.elem_kind() == lang_abi::heap::PACKED_F32 {
                        for (i, &vy) in y.iter().enumerate() {
                            let Some(fy) = vy.as_f32() else {
                                return Ok(false);
                            };
                            if x.get_f32(i) != Some(fy) {
                                return Ok(false);
                            }
                        }
                    } else {
                        for (i, &vy) in y.iter().enumerate() {
                            let Some(int_y) = self.integer(vy).and_then(|n| n.to_i128()) else {
                                return Ok(false);
                            };
                            if x.get_i128(i) != Some(int_y) {
                                return Ok(false);
                            }
                        }
                    }
                }
                (Some(ObjRef::FloatArray(x)), Some(ObjRef::Array(y)))
                | (Some(ObjRef::Array(y)), Some(ObjRef::FloatArray(x)))
                    if x.len() == y.len() =>
                {
                    for (&fx, &vy) in x.iter().zip(y.iter()) {
                        let Some(ObjRef::F64(bits)) = self.object(vy) else {
                            return Ok(false);
                        };
                        if fx != f64::from_bits(bits) {
                            return Ok(false);
                        }
                    }
                }
                (Some(ObjRef::Array(a)), Some(ObjRef::Array(b)))
                | (Some(ObjRef::Tuple(a)), Some(ObjRef::Tuple(b)))
                    if a.len() == b.len() =>
                {
                    pending.extend(a.iter().copied().zip(b.iter().copied()));
                }
                (
                    Some(ObjRef::Tag1 {
                        tag: ta,
                        payload: pa,
                    }),
                    Some(ObjRef::Tag1 {
                        tag: tb,
                        payload: pb,
                    }),
                ) if ta == tb => {
                    pending.push((pa, pb));
                }
                (
                    Some(ObjRef::Tag2 {
                        tag: ta,
                        a: a0,
                        b: a1,
                    }),
                    Some(ObjRef::Tag2 {
                        tag: tb,
                        a: b0,
                        b: b1,
                    }),
                ) if ta == tb => {
                    pending.push((a0, b0));
                    pending.push((a1, b1));
                }
                (
                    Some(ObjRef::TagN {
                        tag: ta,
                        values: aa,
                    }),
                    Some(ObjRef::TagN {
                        tag: tb,
                        values: bb,
                    }),
                ) if ta == tb && aa.len() == bb.len() => {
                    pending.extend(aa.iter().copied().zip(bb.iter().copied()));
                }
                (
                    Some(ObjRef::Record {
                        shape: sa,
                        fields: fa,
                    }),
                    Some(ObjRef::Record {
                        shape: sb,
                        fields: fb,
                    }),
                ) if fa.len() == fb.len()
                    && (sa == sb || self.record_shape_names(sa) == self.record_shape_names(sb)) =>
                {
                    for (idx, (&va, &vb)) in fa.iter().zip(fb.iter()).enumerate() {
                        match (
                            self.record_field_kind(sa, idx),
                            self.record_field_kind(sb, idx),
                        ) {
                            (FieldKind::RawF64, FieldKind::RawF64) => {
                                if f64::from_bits(va.0) != f64::from_bits(vb.0) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::RawF64, FieldKind::GcValue) => {
                                let Some(ObjRef::F64(bits)) = self.object(vb) else {
                                    return Ok(false);
                                };
                                if f64::from_bits(va.0) != f64::from_bits(bits) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::GcValue, FieldKind::RawF64) => {
                                let Some(ObjRef::F64(bits)) = self.object(va) else {
                                    return Ok(false);
                                };
                                if f64::from_bits(bits) != f64::from_bits(vb.0) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::GcValue, FieldKind::GcValue) => {
                                pending.push((va, vb));
                            }
                        }
                    }
                }
                (Some(ObjRef::Map(a)), Some(ObjRef::Map(b))) if a.len() == b.len() => {
                    for &(hash, key, value) in a.entries() {
                        let mut found = false;
                        for cand_idx in b.indices_with_hash(hash) {
                            let Some((other, candidate)) = b.get_entry(cand_idx) else {
                                continue;
                            };
                            let mut trial = seen.clone();
                            if self.equal_from(key, other, &mut trial)?
                                && self.equal_from(value, candidate, &mut trial)?
                            {
                                *seen = trial;
                                found = true;
                                break;
                            }
                        }
                        if !found {
                            return Ok(false);
                        }
                    }
                }
                (
                    Some(ObjRef::Closure { .. } | ObjRef::Continuation(_) | ObjRef::Draft { .. }),
                    _,
                )
                | (
                    _,
                    Some(ObjRef::Closure { .. } | ObjRef::Continuation(_) | ObjRef::Draft { .. }),
                ) => {
                    return Err("object does not support equality");
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn collect_non_gc_boundary_gc_roots(&self, root: Value) -> Vec<Value> {
        if root.is_immediate() || !self.is_non_gc(root) {
            return Vec::new();
        }
        let mut gc_roots = Vec::new();
        let mut visited = BTreeSet::new();
        let mut stack = vec![root];
        while let Some(cur) = stack.pop() {
            if cur.is_immediate() || !visited.insert(cur) {
                continue;
            }
            if !self.is_non_gc(cur) {
                gc_roots.push(cur);
                continue;
            }
            match self.object(cur) {
                Some(
                    ObjRef::Array(items)
                    | ObjRef::Tuple(items)
                    | ObjRef::TagN { values: items, .. },
                ) => {
                    stack.extend(items.iter().copied());
                }
                Some(ObjRef::Tag1 { payload, .. }) => stack.push(payload),
                Some(ObjRef::Tag2 { a, b, .. }) => {
                    stack.push(a);
                    stack.push(b);
                }
                Some(ObjRef::Record { shape, fields }) => {
                    for (idx, &v) in fields.iter().enumerate() {
                        if self.record_field_kind(shape, idx) != FieldKind::RawF64 {
                            stack.push(v);
                        }
                    }
                }
                _ => {}
            }
        }
        gc_roots
    }

    pub fn clone_graph(&mut self, root: Value) -> Result<Value, &'static str> {
        if matches!(
            self.object(root),
            Some(ObjRef::Closure { .. } | ObjRef::Continuation(_))
        ) {
            return Err("object cannot be cloned");
        }
        let non_gc_children = self.collect_non_gc_boundary_gc_roots(root);
        self.pin(root);
        for &child in &non_gc_children {
            self.pin(child);
        }
        let mut copied = BTreeMap::new();
        let result = self.copy_graph(root, &mut copied);
        for value in copied.into_values() {
            self.unpin(value);
        }
        for child in non_gc_children {
            self.unpin(child);
        }
        self.unpin(root);
        result
    }

    fn copy_graph(
        &mut self,
        root: Value,
        copied: &mut BTreeMap<Value, Value>,
    ) -> Result<Value, &'static str> {
        let mut pending = Vec::new();
        let root = self.queue_copy(root, copied, &mut pending)?;
        while let Some((source, target)) = pending.pop() {
            enum PendingKind {
                Array(Vec<Value>),
                Tuple(Vec<Value>),
                Tag1(Value),
                Tag2(Value, Value),
                TagN(Vec<Value>),
                Record(u32, Vec<Value>),
                Map(Vec<(u64, Value, Value)>),
            }
            let kind = match self.object(source).ok_or("invalid object identity")? {
                ObjRef::Array(v) => PendingKind::Array(v.to_vec()),
                ObjRef::Tuple(v) => PendingKind::Tuple(v.to_vec()),
                ObjRef::Tag1 { payload, .. } => PendingKind::Tag1(payload),
                ObjRef::Tag2 { a, b, .. } => PendingKind::Tag2(a, b),
                ObjRef::TagN { values, .. } => PendingKind::TagN(values.to_vec()),
                ObjRef::Record { shape, fields } => PendingKind::Record(shape, fields.to_vec()),
                ObjRef::Map(map) => PendingKind::Map(map.entries().to_vec()),
                _ => return Err("object cannot be cloned"),
            };
            match kind {
                PendingKind::Array(values) => {
                    let cloned: Vec<Value> = values
                        .into_iter()
                        .map(|v| self.queue_copy(v, copied, &mut pending))
                        .collect::<Result<_, _>>()?;
                    if let Some(ObjMut::Array(arr)) = self.object_mut(target) {
                        arr.as_mut_slice().copy_from_slice(&cloned);
                    }
                    for v in cloned {
                        self.write_barrier(target, v);
                    }
                }
                PendingKind::Tuple(values) => {
                    let cloned: Vec<Value> = values
                        .into_iter()
                        .map(|v| self.queue_copy(v, copied, &mut pending))
                        .collect::<Result<_, _>>()?;
                    if let Some(ObjMut::Tuple(dst)) = self.object_mut(target) {
                        dst.copy_from_slice(&cloned);
                    }
                    for v in cloned {
                        self.write_barrier(target, v);
                    }
                }
                PendingKind::Tag1(payload) => {
                    let p = self.queue_copy(payload, copied, &mut pending)?;
                    if let Some(ObjMut::Tag1 { payload: dst }) = self.object_mut(target) {
                        *dst = p;
                    }
                    self.write_barrier(target, p);
                }
                PendingKind::Tag2(a, b) => {
                    let ca = self.queue_copy(a, copied, &mut pending)?;
                    let cb = self.queue_copy(b, copied, &mut pending)?;
                    if let Some(ObjMut::Tag2 { a: da, b: db }) = self.object_mut(target) {
                        *da = ca;
                        *db = cb;
                    }
                    self.write_barrier(target, ca);
                    self.write_barrier(target, cb);
                }
                PendingKind::TagN(values) => {
                    let cloned: Vec<Value> = values
                        .into_iter()
                        .map(|v| self.queue_copy(v, copied, &mut pending))
                        .collect::<Result<_, _>>()?;
                    if let Some(ObjMut::TagN { values: dst }) = self.object_mut(target) {
                        dst.copy_from_slice(&cloned);
                    }
                    for v in cloned {
                        self.write_barrier(target, v);
                    }
                }
                PendingKind::Record(shape, fields) => {
                    let mut cloned = Vec::with_capacity(fields.len());
                    for (idx, value) in fields.into_iter().enumerate() {
                        if self.record_field_kind(shape, idx) == FieldKind::RawF64 {
                            cloned.push(value);
                        } else {
                            cloned.push(self.queue_copy(value, copied, &mut pending)?);
                        }
                    }
                    if let Some(ObjMut::Record { fields: dst }) = self.object_mut(target) {
                        dst.copy_from_slice(&cloned);
                    }
                    for (idx, v) in cloned.into_iter().enumerate() {
                        if self.record_field_kind(shape, idx) != FieldKind::RawF64 {
                            self.write_barrier(target, v);
                        }
                    }
                }
                PendingKind::Map(entries) => {
                    let mut cloned = crate::RtMap::new();
                    for (hash, key, value) in entries {
                        let k = self.queue_copy(key, copied, &mut pending)?;
                        let v = self.queue_copy(value, copied, &mut pending)?;
                        self.write_barrier(target, k);
                        self.write_barrier(target, v);
                        cloned.push_new(hash, k, v);
                    }
                    if let Some(ObjMut::Map(dst)) = self.object_mut(target) {
                        *dst = cloned;
                    }
                }
            }
        }
        Ok(root)
    }

    fn queue_copy(
        &mut self,
        value: Value,
        copied: &mut BTreeMap<Value, Value>,
        pending: &mut Vec<(Value, Value)>,
    ) -> Result<Value, &'static str> {
        if value.is_immediate() {
            return Ok(value);
        }
        if let Some(&copy) = copied.get(&value) {
            return Ok(copy);
        }
        enum Shell {
            Reuse,
            F64(u64),
            Str(String),
            Bytes(Vec<u8>),
            FloatArray(Vec<f64>),
            PackedArray(u32, usize, Vec<u8>),
            Array(usize),
            Tuple(usize),
            Tag1(u32),
            Tag2(u32),
            TagN(u32, usize),
            Record(u32, usize),
            Map,
        }
        // Stack/arena `FLAG_UNMANAGED` leaves (`KIND_F64`, `KIND_STATIC_BYTES`, etc.) must be
        // copied onto the GC heap rather than reused by pointer identity.
        let is_non_gc = self.is_non_gc(value);
        let shell = match self.object(value).ok_or("invalid object identity")? {
            ObjRef::F64(bits) if is_non_gc => Shell::F64(bits),
            ObjRef::Bytes(bytes) if is_non_gc => Shell::Bytes(bytes.to_vec()),
            ObjRef::Str(s) if is_non_gc => Shell::Str(s.as_str().to_owned()),
            ObjRef::Int(_) | ObjRef::F64(_) | ObjRef::Str(_) | ObjRef::Bytes(_) => Shell::Reuse,
            // A contained callable is a value with its original immutable environment.
            ObjRef::Closure { .. } => Shell::Reuse,
            ObjRef::FloatArray(items) => Shell::FloatArray(items.to_vec()),
            ObjRef::PackedArray(arr) => {
                Shell::PackedArray(arr.elem_kind(), arr.len(), arr.byte_slice().to_vec())
            }
            ObjRef::Array(items) => Shell::Array(items.len()),
            ObjRef::Tuple(items) => Shell::Tuple(items.len()),
            ObjRef::Tag1 { tag, .. } => Shell::Tag1(tag),
            ObjRef::Tag2 { tag, .. } => Shell::Tag2(tag),
            ObjRef::TagN { tag, values } => Shell::TagN(tag, values.len()),
            ObjRef::Record { shape, fields } => Shell::Record(shape, fields.len()),
            ObjRef::Map(_) => Shell::Map,
            _ => return Err("object cannot be cloned"),
        };
        let copy = match shell {
            Shell::Reuse => return Ok(value),
            Shell::F64(bits) => {
                let copy = self.alloc_f64(bits);
                self.pin(copy);
                copied.insert(value, copy);
                return Ok(copy);
            }
            Shell::Str(s) => {
                let copy = self.alloc(crate::Object::Str(s.into()));
                self.pin(copy);
                copied.insert(value, copy);
                return Ok(copy);
            }
            Shell::Bytes(b) => {
                let copy = self.alloc(crate::Object::Bytes(std::borrow::Cow::Owned(b)));
                self.pin(copy);
                copied.insert(value, copy);
                return Ok(copy);
            }
            Shell::FloatArray(items) => {
                let copy = self.alloc_float_array(items);
                self.pin(copy);
                copied.insert(value, copy);
                return Ok(copy);
            }
            Shell::PackedArray(kind, len, bytes) => {
                let copy = self.alloc_packed_array(kind, len, &bytes);
                self.pin(copy);
                copied.insert(value, copy);
                return Ok(copy);
            }
            Shell::Array(len) => self.alloc_array(vec![Value::UNIT; len]),
            Shell::Tuple(len) => self.alloc_tuple_zeroed(len),
            Shell::Tag1(tag) => self.alloc_tag1(tag, Value::UNIT),
            Shell::Tag2(tag) => self.alloc_tag2(tag, Value::UNIT, Value::UNIT),
            Shell::TagN(tag, len) => self.alloc_tag_n_zeroed(tag, len),
            Shell::Record(shape, len) => self.alloc_record_zeroed(shape, len),
            Shell::Map => self.alloc_boxed(BoxedObj::Map(crate::RtMap::new())),
        };
        self.pin(copy);
        copied.insert(value, copy);
        pending.push((value, copy));
        Ok(copy)
    }

    pub fn inspect(&self, value: Value) -> String {
        self.inspect_from(value, &[], Value::UNIT, &mut BTreeSet::new(), 0)
    }

    pub(crate) fn inspect_typed(&self, value: Value, plan: Value) -> String {
        let Some(ObjRef::Array(nodes)) = self.object(plan) else {
            return self.inspect(value);
        };
        let root = nodes.get(1).copied().unwrap_or(Value::UNIT);
        self.inspect_from(value, nodes, root, &mut BTreeSet::new(), 0)
    }

    fn inspect_from(
        &self,
        value: Value,
        nodes: &[Value],
        descriptor: Value,
        active: &mut BTreeSet<Value>,
        depth: usize,
    ) -> String {
        let descriptor_handle = descriptor;
        let descriptor = self.object(descriptor_handle);
        if let Some(ObjRef::Str(text)) = descriptor {
            return text.as_str().to_owned();
        }
        if depth > 96 {
            return "...".into();
        }
        if let Some(integer) = value.small_int() {
            return integer.to_string();
        }
        if let Some(float) = value.as_f32() {
            return format!("{float:?}");
        }
        if !active.insert(value) {
            return "...".into();
        }
        let mut render = |value, index: Option<Value>| {
            let next = index
                .and_then(|index| self.integer(index))
                .and_then(|index| index.to_usize())
                .and_then(|index| nodes.get(index).copied())
                .unwrap_or(Value::UNIT);
            self.inspect_from(value, nodes, next, active, depth + 1)
        };
        let index_at = |index| match descriptor {
            Some(ObjRef::Tuple(ids)) => ids.get(index).copied(),
            _ => None,
        };
        let field = |name: &str| match descriptor {
            Some(ObjRef::Record { shape, fields }) => self
                .record_field_index(shape, name)
                .and_then(|idx| fields.get(idx).copied()),
            _ => None,
        };
        let result = match value {
            Value::UNIT => "()".into(),
            Value::TRUE => "true".into(),
            Value::FALSE => "false".into(),
            _ if let Some(tag_id) = value.unit_tag_id() => self.tag_name(tag_id).to_owned(),
            _ => match self.object(value) {
                Some(ObjRef::Int(i)) => i.to_string(),
                Some(ObjRef::F64(f)) => format!("{:?}", f64::from_bits(f)),
                Some(ObjRef::Str(value)) => text::inspect_string(value.as_str()),
                Some(ObjRef::Closure { .. }) => "<fn>".into(),
                Some(ObjRef::Continuation(_)) => "<ctl>".into(),
                Some(ObjRef::Draft { .. }) => "<Derived>".into(),
                Some(ObjRef::Bytes(bytes)) => text::inspect_bytes(bytes),
                Some(ObjRef::FloatArray(items)) => format!(
                    "[{}]",
                    items
                        .iter()
                        .map(|&f| format!("{f:?}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(ObjRef::PackedArray(arr)) => {
                    if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                        format!(
                            "[{}]",
                            (0..arr.len())
                                .filter_map(|i| arr.get_f32(i).map(|v| format!("{v:?}")))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    } else {
                        format!(
                            "[{}]",
                            (0..arr.len())
                                .filter_map(|i| arr.get_i128(i).map(|v| v.to_string()))
                                .collect::<Vec<_>>()
                                .join(", ")
                        )
                    }
                }
                Some(ObjRef::Array(items)) => {
                    let index = self.integer(descriptor_handle).map(|_| descriptor_handle);
                    format!(
                        "[{}]",
                        items
                            .iter()
                            .map(|&value| render(value, index))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                Some(ObjRef::Tuple(items)) => format!(
                    "({})",
                    items
                        .iter()
                        .enumerate()
                        .map(|(index, &value)| render(value, index_at(index)))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(ObjRef::Record { shape, fields }) => format!(
                    ".{{ {} }}",
                    self.record_shape_names(shape)
                        .iter()
                        .zip(fields.iter())
                        .enumerate()
                        .map(|(idx, (name, &value))| {
                            let rendered =
                                if self.record_field_kind(shape, idx) == FieldKind::RawF64 {
                                    format!("{:?}", f64::from_bits(value.0))
                                } else {
                                    render(value, field(name))
                                };
                            format!("{name}: {rendered}")
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(ObjRef::Map(map))
                    if let Some(ObjRef::Tag1 {
                        tag: crate::gc::TAG_SET,
                        payload,
                    }) = descriptor =>
                {
                    let elem_desc = Some(payload);
                    format!(
                        "Set([{}])",
                        map.entries()
                            .iter()
                            .map(|&(_, key, _)| render(key, elem_desc))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                Some(ObjRef::Map(map)) => format!(
                    "[{}]",
                    map.entries()
                        .iter()
                        .map(|&(_, key, value)| format!(
                            "{}: {}",
                            render(key, index_at(0)),
                            render(value, index_at(1))
                        ))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(ObjRef::Tag1 { tag, payload }) => {
                    let name = self.tag_name(tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(ObjRef::Tuple(ids)) => ids,
                        _ => &[],
                    };
                    format!("{name}({})", render(payload, ids.first().copied()))
                }
                Some(ObjRef::Tag2 { tag, a, b }) => {
                    let name = self.tag_name(tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(ObjRef::Tuple(ids)) => ids,
                        _ => &[],
                    };
                    format!(
                        "{name}({}, {})",
                        render(a, ids.first().copied()),
                        render(b, ids.get(1).copied())
                    )
                }
                Some(ObjRef::TagN { tag, values: [] }) => self.tag_name(tag).to_owned(),
                Some(ObjRef::TagN { tag, values }) => {
                    let name = self.tag_name(tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(ObjRef::Tuple(ids)) => ids,
                        _ => &[],
                    };
                    format!(
                        "{name}({})",
                        values
                            .iter()
                            .enumerate()
                            .map(|(index, &value)| render(value, ids.get(index).copied()))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                _ => "<object>".into(),
            },
        };
        active.remove(&value);
        result
    }
}
