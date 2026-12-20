use super::{BoxedObj, FieldKind, GcRuntime, RecordShape, RtStr, Value};

impl GcRuntime {
    pub fn intern_static_str(&mut self, text: &'static str) -> Value {
        let key = (text.as_ptr() as usize, text.len());
        if let Some(&cached) = self.static_str_cache.get(&key) {
            return cached;
        }
        let value = self.alloc_boxed(BoxedObj::Str(RtStr::from_static(text)));
        self.static_str_cache.insert(key, value);
        value
    }

    pub fn register_tag_name(&mut self, id: u32, name: &str) {
        let idx = id as usize;
        if idx >= self.tag_names.len() {
            self.tag_names.resize_with(idx + 1, String::new);
        }
        if let Some(slot) = self.tag_names.get_mut(idx) {
            *slot = name.to_owned();
        }
    }

    pub fn register_tag_names(&mut self, names: &[String]) {
        for (idx, name) in names.iter().enumerate() {
            if let Ok(id) = u32::try_from(idx) {
                self.register_tag_name(id, name);
            }
        }
    }

    #[inline]
    pub fn tag_name(&self, id: u32) -> &str {
        self.tag_names
            .get(id as usize)
            .map(String::as_str)
            .filter(|s| !s.is_empty())
            .unwrap_or("?")
    }

    pub(crate) fn register_record_shape(
        &mut self,
        id: u32,
        names: Vec<String>,
        kinds: Vec<FieldKind>,
    ) {
        let idx = id as usize;
        if idx >= self.record_shapes.len() {
            self.record_shapes
                .resize_with(idx + 1, RecordShape::default);
        }
        if let Some(slot) = self.record_shapes.get_mut(idx) {
            *slot = RecordShape { names, kinds };
        }
    }

    pub fn register_record_shapes(&mut self, shapes: &[Vec<(String, bool)>]) {
        for (idx, fields) in shapes.iter().enumerate() {
            if let Ok(id) = u32::try_from(idx) {
                let names = fields.iter().map(|(n, _)| n.clone()).collect();
                let kinds = fields
                    .iter()
                    .map(|(_, is_f64)| {
                        if *is_f64 {
                            FieldKind::RawF64
                        } else {
                            FieldKind::GcValue
                        }
                    })
                    .collect();
                self.register_record_shape(id, names, kinds);
            }
        }
    }

    #[inline]
    pub fn record_shape_names(&self, id: u32) -> &[String] {
        self.record_shapes
            .get(id as usize)
            .map_or(&[], |s| s.names.as_slice())
    }

    #[inline]
    pub(crate) fn record_field_kind(&self, shape: u32, index: usize) -> FieldKind {
        self.record_shapes
            .get(shape as usize)
            .and_then(|s| s.kinds.get(index).copied())
            .unwrap_or(FieldKind::GcValue)
    }

    #[inline]
    pub fn record_field_index(&self, shape: u32, name: &str) -> Option<usize> {
        self.record_shape_names(shape)
            .binary_search_by(|f| f.as_str().cmp(name))
            .ok()
    }
}
