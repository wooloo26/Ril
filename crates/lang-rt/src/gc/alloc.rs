use std::alloc::alloc;

use num_traits::ToPrimitive as _;

use super::{
    BoxedObj, FLAG_IMMIX, FLAG_YOUNG, FieldKind, GcArray, GcBoxed, GcClosure, GcF64, GcFloatArray,
    GcHeader, GcPackedArray, GcRecordHeader, GcRuntime, GcSeqHeader, GcTag1, GcTag2, KIND_ARRAY,
    KIND_BOXED, KIND_CLOSURE, KIND_F64, KIND_FLOAT_ARRAY, KIND_PACKED_ARRAY, KIND_RECORD,
    KIND_TAG_N, KIND_TAG1, KIND_TAG2, KIND_TUPLE, MAX_IMMIX_OBJ_SIZE, Object, Value, record_layout,
    seq_layout,
};

#[allow(
    unsafe_code,
    reason = "GC allocation writes compact repr(C) nodes into Immix nursery and Old-Gen heap blocks"
)]
impl GcRuntime {
    #[inline]
    fn record_young_alloc(&mut self, hdr: *mut GcHeader) -> Value {
        self.live_count += 1;
        self.nursery_live_allocs += 1;
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
            let total = self.total_bytes();
            if total > self.stats.peak_bytes {
                self.stats.peak_bytes = total;
            }
        }
        Value::from_ptr(hdr)
    }

    #[inline]
    fn record_old_alloc(&mut self, hdr: *mut GcHeader, bytes: usize) -> Value {
        self.all_objects = hdr;
        self.live_count += 1;
        self.old_malloc_bytes = self.old_malloc_bytes.saturating_add(bytes);
        if self.stats_enabled {
            self.stats.allocs += 1;
            if self.live_count > self.stats.peak_live {
                self.stats.peak_live = self.live_count;
            }
            let total = self.total_bytes();
            if total > self.stats.peak_bytes {
                self.stats.peak_bytes = total;
            }
        }
        Value::from_ptr(hdr)
    }

    #[inline]
    fn young_flags(&self) -> u8 {
        self.mark_bit | FLAG_YOUNG | FLAG_IMMIX
    }

    #[inline]
    pub fn alloc_f64(&mut self, bits: u64) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcF64>(), &[]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcF64`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcF64>(),
                GcF64 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_F64,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: 0,
                    },
                    bits,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_tag1(&mut self, tag: u32, payload: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcTag1>(), &[payload]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcTag1`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcTag1>(),
                GcTag1 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_TAG1,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: tag,
                    },
                    payload,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_tag2(&mut self, tag: u32, a: Value, b: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcTag2>(), &[a, b]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcTag2`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcTag2>(),
                GcTag2 {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_TAG2,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: tag,
                    },
                    a,
                    b,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    #[inline]
    pub fn alloc_closure(&mut self, function: *const u8, arity: u64, environment: Value) -> Value {
        let raw = self.alloc_immix(std::mem::size_of::<GcClosure>(), &[environment]);
        let hdr = raw.cast::<GcHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcClosure`.
        unsafe {
            std::ptr::write(
                raw.cast::<GcClosure>(),
                GcClosure {
                    header: GcHeader {
                        next: std::ptr::null_mut(),
                        kind: KIND_CLOSURE,
                        flags: self.young_flags(),
                        age: 0,
                        _pad: 0,
                        aux: 0,
                    },
                    function,
                    arity,
                    environment,
                },
            );
        }
        self.record_young_alloc(hdr)
    }

    fn alloc_seq(&mut self, kind: u8, aux: u32, values: &[Value]) -> Value {
        let layout = seq_layout(values.len());
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, values);
            let seq = raw.cast::<GcSeqHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `values.len()` `Value`s.
            unsafe {
                std::ptr::write(
                    seq,
                    GcSeqHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux,
                        },
                        len: values.len(),
                    },
                );
                let data = seq.add(1).cast::<Value>();
                for (idx, &val) in values.iter().enumerate() {
                    std::ptr::write(data.add(idx), val);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(values);
        }
        // SAFETY: `seq_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let mut has_young = false;
        let seq = raw.cast::<GcSeqHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `values.len()` `Value`s.
        unsafe {
            std::ptr::write(
                seq,
                GcSeqHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    len: values.len(),
                },
            );
            let data = seq.add(1).cast::<Value>();
            for (idx, &val) in values.iter().enumerate() {
                if Self::is_young_value(val) {
                    has_young = true;
                }
                std::ptr::write(data.add(idx), val);
            }
        }
        let hdr = raw.cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    fn alloc_seq_zeroed(&mut self, kind: u8, aux: u32, len: usize) -> Value {
        let layout = seq_layout(len);
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, &[]);
            let seq = raw.cast::<GcSeqHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `len` `Value`s.
            unsafe {
                std::ptr::write(
                    seq,
                    GcSeqHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux,
                        },
                        len,
                    },
                );
                let data = seq.add(1).cast::<Value>();
                for idx in 0..len {
                    std::ptr::write(data.add(idx), Value::UNIT);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        // SAFETY: `seq_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let seq = raw.cast::<GcSeqHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcSeqHeader` + `len` `Value`s.
        unsafe {
            std::ptr::write(
                seq,
                GcSeqHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux,
                    },
                    len,
                },
            );
            let data = seq.add(1).cast::<Value>();
            for idx in 0..len {
                std::ptr::write(data.add(idx), Value::UNIT);
            }
        }
        self.record_old_alloc(raw.cast::<GcHeader>(), bytes)
    }

    #[inline]
    pub fn alloc_tuple(&mut self, values: &[Value]) -> Value {
        self.alloc_seq(KIND_TUPLE, 0, values)
    }

    #[inline]
    pub fn alloc_tuple_zeroed(&mut self, len: usize) -> Value {
        self.alloc_seq_zeroed(KIND_TUPLE, 0, len)
    }

    #[inline]
    pub fn alloc_tag_n(&mut self, tag: u32, values: &[Value]) -> Value {
        self.alloc_seq(KIND_TAG_N, tag, values)
    }

    #[inline]
    pub fn alloc_tag_n_zeroed(&mut self, tag: u32, len: usize) -> Value {
        self.alloc_seq_zeroed(KIND_TAG_N, tag, len)
    }

    pub fn alloc_record(&mut self, shape: u32, fields: &[Value]) -> Value {
        let layout = record_layout(fields.len());
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = if let Some(ptr) = self.try_bump_fast(bytes) {
                ptr
            } else {
                let mut extra = Vec::new();
                for (idx, &v) in fields.iter().enumerate() {
                    if self.record_field_kind(shape, idx) == FieldKind::GcValue && !v.is_immediate()
                    {
                        extra.push(v);
                    }
                }
                self.alloc_immix(bytes, &extra)
            };
            let rec = raw.cast::<GcRecordHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `fields.len()` `Value`s.
            unsafe {
                std::ptr::write(
                    rec,
                    GcRecordHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind: KIND_RECORD,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux: shape,
                        },
                        len: fields.len(),
                    },
                );
                let data = rec.add(1).cast::<Value>();
                for (idx, &val) in fields.iter().enumerate() {
                    std::ptr::write(data.add(idx), val);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        // Large record (> 2 KiB): allocate on Old-Gen malloc list.
        if self.should_collect_old(bytes) {
            let mut extra = Vec::new();
            for (idx, &v) in fields.iter().enumerate() {
                if self.record_field_kind(shape, idx) == FieldKind::GcValue && !v.is_immediate() {
                    extra.push(v);
                }
            }
            self.collect_major(&extra);
        }
        // SAFETY: `record_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let mut has_young = false;
        let rec = raw.cast::<GcRecordHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `fields.len()` `Value`s.
        unsafe {
            std::ptr::write(
                rec,
                GcRecordHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind: KIND_RECORD,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux: shape,
                    },
                    len: fields.len(),
                },
            );
            let data = rec.add(1).cast::<Value>();
            for (idx, &val) in fields.iter().enumerate() {
                if self.record_field_kind(shape, idx) == FieldKind::GcValue
                    && Self::is_young_value(val)
                {
                    has_young = true;
                }
                std::ptr::write(data.add(idx), val);
            }
        }
        let hdr = raw.cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_record_zeroed(&mut self, shape: u32, len: usize) -> Value {
        let layout = record_layout(len);
        let bytes = layout.size();
        if bytes <= MAX_IMMIX_OBJ_SIZE {
            let raw = self.alloc_immix(bytes, &[]);
            let rec = raw.cast::<GcRecordHeader>();
            // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `len` `Value`s.
            unsafe {
                std::ptr::write(
                    rec,
                    GcRecordHeader {
                        header: GcHeader {
                            next: std::ptr::null_mut(),
                            kind: KIND_RECORD,
                            flags: self.young_flags(),
                            age: 0,
                            _pad: 0,
                            aux: shape,
                        },
                        len,
                    },
                );
                let data = rec.add(1).cast::<Value>();
                for idx in 0..len {
                    std::ptr::write(data.add(idx), Value::UNIT);
                }
            }
            return self.record_young_alloc(raw.cast::<GcHeader>());
        }
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        // SAFETY: `record_layout` guarantees non-zero size (`>= 24`) and 8-byte alignment.
        let raw = unsafe { alloc(layout) };
        if raw.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        let rec = raw.cast::<GcRecordHeader>();
        // SAFETY: `raw` is 8-byte aligned and sized for `GcRecordHeader` + `len` `Value`s.
        unsafe {
            std::ptr::write(
                rec,
                GcRecordHeader {
                    header: GcHeader {
                        next: self.all_objects,
                        kind: KIND_RECORD,
                        flags: self.mark_bit,
                        age: 0,
                        _pad: 0,
                        aux: shape,
                    },
                    len,
                },
            );
            let data = rec.add(1).cast::<Value>();
            for idx in 0..len {
                std::ptr::write(data.add(idx), Value::UNIT);
            }
        }
        self.record_old_alloc(raw.cast::<GcHeader>(), bytes)
    }

    pub fn alloc_array(&mut self, values: Vec<Value>) -> Value {
        let bytes =
            std::mem::size_of::<GcArray>() + values.capacity() * std::mem::size_of::<Value>();
        if self.should_collect_old(bytes) {
            self.collect_major(&values);
        }
        let has_young = values.iter().any(|&v| Self::is_young_value(v));
        let node = Box::new(GcArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_float_array(&mut self, values: Vec<f64>) -> Value {
        let bytes =
            std::mem::size_of::<GcFloatArray>() + values.capacity() * std::mem::size_of::<f64>();
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        let node = Box::new(GcFloatArray::from_vec(
            GcHeader {
                next: self.all_objects,
                kind: KIND_FLOAT_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            values,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_packed_array_with_capacity(&mut self, elem_kind: u32, cap: usize) -> Value {
        let es = lang_abi::heap::packed_elem_size(elem_kind);
        let bytes = std::mem::size_of::<GcPackedArray>() + cap.saturating_mul(es);
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        let node = Box::new(GcPackedArray::with_capacity(
            GcHeader {
                next: self.all_objects,
                kind: KIND_PACKED_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: elem_kind,
            },
            cap,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc_packed_array(&mut self, elem_kind: u32, len: usize, raw_bytes: &[u8]) -> Value {
        let bytes = std::mem::size_of::<GcPackedArray>() + raw_bytes.len();
        if self.should_collect_old(bytes) {
            self.collect_major(&[]);
        }
        let node = Box::new(GcPackedArray::from_bytes(
            GcHeader {
                next: self.all_objects,
                kind: KIND_PACKED_ARRAY,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: elem_kind,
            },
            len,
            raw_bytes,
        ));
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.record_old_alloc(hdr, bytes)
    }

    pub fn int_i128(&mut self, value: i128) -> Value {
        if let Ok(v) = i64::try_from(value)
            && let Some(small) = Value::from_small_int(v)
        {
            return small;
        }
        self.alloc_boxed(BoxedObj::Int(num_bigint::BigInt::from(value)))
    }

    pub(crate) fn alloc_boxed(&mut self, payload: BoxedObj) -> Value {
        let bytes = std::mem::size_of::<GcBoxed>() + Self::boxed_extra_bytes(&payload);
        if self.should_collect_old(bytes) {
            let mut extra = Vec::new();
            Self::visit_boxed_children(&payload, |child| extra.push(child));
            self.collect_major(&extra);
        }
        let mut has_young = false;
        Self::visit_boxed_children(&payload, |child| {
            if Self::is_young_value(child) {
                has_young = true;
            }
        });
        let node = Box::new(GcBoxed {
            header: GcHeader {
                next: self.all_objects,
                kind: KIND_BOXED,
                flags: self.mark_bit,
                age: 0,
                _pad: 0,
                aux: 0,
            },
            payload,
        });
        let hdr = Box::into_raw(node).cast::<GcHeader>();
        self.remember_if_young_children(hdr, has_young);
        self.record_old_alloc(hdr, bytes)
    }

    pub fn alloc(&mut self, object: Object) -> Value {
        match object {
            Object::Int(number) => {
                if let Some(value) = number.to_i64().and_then(Value::from_small_int) {
                    return value;
                }
                self.alloc_boxed(BoxedObj::Int(number))
            }
            Object::F64(bits) => self.alloc_f64(bits),
            Object::Str(s) => self.alloc_boxed(BoxedObj::Str(s)),
            Object::Bytes(b) => self.alloc_boxed(BoxedObj::Bytes(b)),
            Object::Array(values) => self.alloc_array(values),
            Object::FloatArray(values) => self.alloc_float_array(values),
            Object::PackedArray { kind, len, bytes } => self.alloc_packed_array(kind, len, &bytes),
            Object::Tuple(values) => self.alloc_tuple(&values),
            Object::Record { shape, fields } => self.alloc_record(shape, &fields),
            Object::Map(map) => self.alloc_boxed(BoxedObj::Map(map)),
            Object::Tag1 { tag, payload } => self.alloc_tag1(tag, payload),
            Object::Tag2 { tag, a, b } => self.alloc_tag2(tag, a, b),
            Object::TagN { tag, values } => self.alloc_tag_n(tag, &values),
            Object::Closure {
                function,
                arity,
                environment,
            } => self.alloc_closure(function, arity, environment),
            Object::Continuation(id) => self.alloc_boxed(BoxedObj::Continuation(id)),
            Object::Draft { copy } => self.alloc_boxed(BoxedObj::Draft { copy: Some(copy) }),
        }
    }

    pub(super) fn boxed_extra_bytes(payload: &BoxedObj) -> usize {
        match payload {
            BoxedObj::Str(s) => s.len(),
            BoxedObj::Bytes(b) => b.len(),
            BoxedObj::Map(m) => m.len() * 24,
            BoxedObj::Int(_) | BoxedObj::Continuation(_) | BoxedObj::Draft { .. } => 0,
        }
    }
}
