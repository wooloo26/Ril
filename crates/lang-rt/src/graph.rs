use std::collections::{BTreeMap, BTreeSet};

use num_traits::ToPrimitive;

use crate::{GcRuntime, Object, Value, gc::FieldKind, text};

impl GcRuntime {
    pub fn equal(&self, a: Value, b: Value) -> Result<bool, &'static str> {
        if a.is_immediate() || b.is_immediate() {
            return Ok(a == b);
        }
        // Fast path for non-recursive leaf objects (avoids BTreeSet + Vec allocation).
        match (self.object(a), self.object(b)) {
            (Some(Object::Str(x)), Some(Object::Str(y))) => return Ok(a == b || x == y),
            (Some(Object::Bytes(x)), Some(Object::Bytes(y))) => return Ok(a == b || x == y),
            (Some(Object::F64(x)), Some(Object::F64(y))) => {
                return Ok(f64::from_bits(*x) == f64::from_bits(*y));
            }
            (Some(Object::Int(x)), Some(Object::Int(y))) => return Ok(a == b || x == y),
            (
                Some(Object::Tag1 {
                    tag: tx,
                    payload: px,
                }),
                Some(Object::Tag1 {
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
            (Some(Object::FloatArray(x)), Some(Object::FloatArray(y))) => {
                return Ok(x == y);
            }
            (Some(Object::FloatArray(x)), Some(Object::Array(y)))
            | (Some(Object::Array(y)), Some(Object::FloatArray(x))) => {
                if x.len() != y.len() {
                    return Ok(false);
                }
                for (&fx, &vy) in x.iter().zip(y.iter()) {
                    let Some(Object::F64(bits)) = self.object(vy) else {
                        return Ok(false);
                    };
                    if fx != f64::from_bits(*bits) {
                        return Ok(false);
                    }
                }
                return Ok(true);
            }
            (Some(Object::Closure { .. } | Object::Continuation(_) | Object::Draft { .. }), _)
            | (_, Some(Object::Closure { .. } | Object::Continuation(_) | Object::Draft { .. })) => {
                return Err("object does not support equality");
            }
            (Some(obj_a), Some(obj_b))
                if std::mem::discriminant(obj_a) != std::mem::discriminant(obj_b) =>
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
                if a != b {
                    return Ok(false);
                }
                continue;
            }
            if !seen.insert((a, b)) {
                continue;
            }
            match (self.object(a), self.object(b)) {
                (Some(Object::Int(a)), Some(Object::Int(b))) if a == b => {}
                (Some(Object::F64(a)), Some(Object::F64(b)))
                    if f64::from_bits(*a) == f64::from_bits(*b) => {}
                (Some(Object::Str(a)), Some(Object::Str(b))) if a == b => {}
                (Some(Object::Bytes(a)), Some(Object::Bytes(b))) if a == b => {}
                (Some(Object::FloatArray(a)), Some(Object::FloatArray(b))) if a == b => {}
                (Some(Object::FloatArray(x)), Some(Object::Array(y)))
                | (Some(Object::Array(y)), Some(Object::FloatArray(x)))
                    if x.len() == y.len() =>
                {
                    for (&fx, &vy) in x.iter().zip(y.iter()) {
                        let Some(Object::F64(bits)) = self.object(vy) else {
                            return Ok(false);
                        };
                        if fx != f64::from_bits(*bits) {
                            return Ok(false);
                        }
                    }
                }
                (Some(Object::Array(a)), Some(Object::Array(b)))
                | (Some(Object::Tuple(a)), Some(Object::Tuple(b)))
                    if a.len() == b.len() =>
                {
                    pending.extend(a.iter().copied().zip(b.iter().copied()));
                }
                (
                    Some(Object::Tag1 {
                        tag: ta,
                        payload: pa,
                    }),
                    Some(Object::Tag1 {
                        tag: tb,
                        payload: pb,
                    }),
                ) if ta == tb => {
                    pending.push((*pa, *pb));
                }
                (
                    Some(Object::Tag2 {
                        tag: ta,
                        a: a0,
                        b: a1,
                    }),
                    Some(Object::Tag2 {
                        tag: tb,
                        a: b0,
                        b: b1,
                    }),
                ) if ta == tb => {
                    pending.push((*a0, *b0));
                    pending.push((*a1, *b1));
                }
                (
                    Some(Object::TagN {
                        tag: ta,
                        values: aa,
                    }),
                    Some(Object::TagN {
                        tag: tb,
                        values: bb,
                    }),
                ) if ta == tb && aa.len() == bb.len() => {
                    pending.extend(aa.iter().copied().zip(bb.iter().copied()));
                }
                (
                    Some(Object::Record {
                        shape: sa,
                        fields: fa,
                    }),
                    Some(Object::Record {
                        shape: sb,
                        fields: fb,
                    }),
                ) if fa.len() == fb.len()
                    && (*sa == *sb
                        || self.record_shape_names(*sa) == self.record_shape_names(*sb)) =>
                {
                    for (idx, (&va, &vb)) in fa.iter().zip(fb.iter()).enumerate() {
                        match (
                            self.record_field_kind(*sa, idx),
                            self.record_field_kind(*sb, idx),
                        ) {
                            (FieldKind::RawF64, FieldKind::RawF64) => {
                                if f64::from_bits(va.0) != f64::from_bits(vb.0) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::RawF64, FieldKind::GcValue) => {
                                let Some(Object::F64(bits)) = self.object(vb) else {
                                    return Ok(false);
                                };
                                if f64::from_bits(va.0) != f64::from_bits(*bits) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::GcValue, FieldKind::RawF64) => {
                                let Some(Object::F64(bits)) = self.object(va) else {
                                    return Ok(false);
                                };
                                if f64::from_bits(*bits) != f64::from_bits(vb.0) {
                                    return Ok(false);
                                }
                            }
                            (FieldKind::GcValue, FieldKind::GcValue) => {
                                pending.push((va, vb));
                            }
                        }
                    }
                }
                (Some(Object::Map(a)), Some(Object::Map(b))) if a.len() == b.len() => {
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
                    Some(Object::Closure { .. } | Object::Continuation(_) | Object::Draft { .. }),
                    _,
                )
                | (
                    _,
                    Some(Object::Closure { .. } | Object::Continuation(_) | Object::Draft { .. }),
                ) => {
                    return Err("object does not support equality");
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    pub fn clone_graph(&mut self, root: Value) -> Result<Value, &'static str> {
        if matches!(
            self.object(root),
            Some(Object::Closure { .. } | Object::Continuation(_))
        ) {
            return Err("object cannot be cloned");
        }
        self.pin(root);
        let mut copied = BTreeMap::new();
        let result = self.copy_graph(root, &mut copied);
        for value in copied.into_values() {
            self.unpin(value);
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
            let original = self
                .object(source)
                .cloned()
                .ok_or("invalid object identity")?;
            let mut copy = |value| self.queue_copy(value, copied, &mut pending);
            let result = match original {
                Object::Array(values) => {
                    Object::Array(values.into_iter().map(copy).collect::<Result<_, _>>()?)
                }
                Object::FloatArray(values) => Object::FloatArray(values),
                Object::Tuple(values) => {
                    Object::Tuple(values.into_iter().map(copy).collect::<Result<_, _>>()?)
                }
                Object::Tag1 { tag, payload } => Object::Tag1 {
                    tag,
                    payload: copy(payload)?,
                },
                Object::Tag2 { tag, a, b } => Object::Tag2 {
                    tag,
                    a: copy(a)?,
                    b: copy(b)?,
                },
                Object::TagN { tag, values } => Object::TagN {
                    tag,
                    values: values.into_iter().map(copy).collect::<Result<_, _>>()?,
                },
                Object::Record { shape, fields } => {
                    let mut cloned = Vec::with_capacity(fields.len());
                    for (idx, value) in fields.into_iter().enumerate() {
                        if self.record_field_kind(shape, idx) == FieldKind::RawF64 {
                            cloned.push(value);
                        } else {
                            cloned.push(self.queue_copy(value, copied, &mut pending)?);
                        }
                    }
                    Object::Record {
                        shape,
                        fields: cloned.into_boxed_slice(),
                    }
                }
                Object::Map(map) => {
                    let mut cloned = crate::RtMap::new();
                    for &(hash, key, value) in map.entries() {
                        let k = copy(key)?;
                        let v = copy(value)?;
                        cloned.push_new(hash, k, v);
                    }
                    Object::Map(cloned)
                }
                _ => return Err("object cannot be cloned"),
            };
            *self.object_mut(target).ok_or("missing pinned graph copy")? = result;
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
        match self.object(value).ok_or("invalid object identity")? {
            Object::Int(_) | Object::F64(_) | Object::Str(_) | Object::Bytes(_) => Ok(value),
            // A contained callable is a value with its original immutable
            // environment and lexical dispatch evidence. Sema checks that
            // it retains no live capture or stateful handler.
            Object::Closure { .. } => Ok(value),
            Object::Array(_)
            | Object::FloatArray(_)
            | Object::Tuple(_)
            | Object::Tag1 { .. }
            | Object::Tag2 { .. }
            | Object::TagN { .. }
            | Object::Record { .. }
            | Object::Map(_) => {
                // Pin unfinished copies until every incoming edge has been rebuilt.
                let copy = self.alloc(Object::Array(Vec::new()));
                self.pin(copy);
                copied.insert(value, copy);
                pending.push((value, copy));
                Ok(copy)
            }
            _ => Err("object cannot be cloned"),
        }
    }

    pub fn inspect(&self, value: Value) -> String {
        self.inspect_from(value, &[], Value::UNIT, &mut BTreeSet::new(), 0)
    }

    pub(crate) fn inspect_typed(&self, value: Value, plan: Value) -> String {
        let Some(Object::Array(nodes)) = self.object(plan) else {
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
        if let Some(Object::Str(text)) = descriptor {
            return text.as_str().to_owned();
        }
        if depth > 96 {
            return "...".into();
        }
        if let Some(integer) = value.small_int() {
            return integer.to_string();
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
            Some(Object::Tuple(ids)) => ids.get(index).copied(),
            _ => None,
        };
        let field = |name: &str| match descriptor {
            Some(Object::Record { shape, fields }) => self
                .record_field_index(*shape, name)
                .and_then(|idx| fields.get(idx).copied()),
            _ => None,
        };
        let result = match value {
            Value::UNIT => "()".into(),
            Value::TRUE => "true".into(),
            Value::FALSE => "false".into(),
            _ if let Some(tag_id) = value.unit_tag_id() => self.tag_name(tag_id).to_owned(),
            _ => match self.object(value) {
                Some(Object::Int(i)) => i.to_string(),
                Some(Object::F64(f)) => format!("{:?}", f64::from_bits(*f)),
                Some(Object::Str(value)) => text::inspect_string(value),
                Some(Object::Closure { .. }) => "<fn>".into(),
                Some(Object::Continuation(_)) => "<ctl>".into(),
                Some(Object::Draft { .. }) => "<Derived>".into(),
                Some(Object::Bytes(bytes)) => text::inspect_bytes(bytes),
                Some(Object::FloatArray(items)) => format!(
                    "[{}]",
                    items
                        .iter()
                        .map(|&f| format!("{f:?}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(Object::Array(items)) => {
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
                Some(Object::Tuple(items)) => format!(
                    "({})",
                    items
                        .iter()
                        .enumerate()
                        .map(|(index, &value)| render(value, index_at(index)))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(Object::Record { shape, fields }) => format!(
                    ".{{ {} }}",
                    self.record_shape_names(*shape)
                        .iter()
                        .zip(fields.iter())
                        .enumerate()
                        .map(|(idx, (name, &value))| {
                            let rendered =
                                if self.record_field_kind(*shape, idx) == FieldKind::RawF64 {
                                    format!("{:?}", f64::from_bits(value.0))
                                } else {
                                    render(value, field(name))
                                };
                            format!("{name}: {rendered}")
                        })
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
                Some(Object::Map(map))
                    if let Some(Object::Tag1 {
                        tag: crate::gc::TAG_SET,
                        payload,
                    }) = descriptor =>
                {
                    let elem_desc = Some(*payload);
                    format!(
                        "Set([{}])",
                        map.entries()
                            .iter()
                            .map(|&(_, key, _)| render(key, elem_desc))
                            .collect::<Vec<_>>()
                            .join(", ")
                    )
                }
                Some(Object::Map(map)) => format!(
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
                Some(Object::Tag1 { tag, payload }) => {
                    let name = self.tag_name(*tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(Object::Tuple(ids)) => ids.as_slice(),
                        _ => &[],
                    };
                    format!("{name}({})", render(*payload, ids.first().copied()))
                }
                Some(Object::Tag2 { tag, a, b }) => {
                    let name = self.tag_name(*tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(Object::Tuple(ids)) => ids.as_slice(),
                        _ => &[],
                    };
                    format!(
                        "{name}({}, {})",
                        render(*a, ids.first().copied()),
                        render(*b, ids.get(1).copied())
                    )
                }
                Some(Object::TagN { tag, values }) if values.is_empty() => {
                    self.tag_name(*tag).to_owned()
                }
                Some(Object::TagN { tag, values }) => {
                    let name = self.tag_name(*tag);
                    let ids = match field(name).and_then(|child| self.object(child)) {
                        Some(Object::Tuple(ids)) => ids.as_slice(),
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
