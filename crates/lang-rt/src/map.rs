use std::{borrow::Cow, ops::Deref};

use crate::{GcRuntime, ObjRef, Value};

/// Immutable Ril string with cached UTF-8 scalar length and ASCII fast-path flag.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RtStr {
    text: Cow<'static, str>,
    scalar_len: usize,
    is_ascii: bool,
}

impl RtStr {
    pub fn new(text: String) -> Self {
        let is_ascii = text.is_ascii();
        let scalar_len = if is_ascii {
            text.len()
        } else {
            text.chars().count()
        };
        Self {
            text: Cow::Owned(text),
            scalar_len,
            is_ascii,
        }
    }

    pub fn from_static(text: &'static str) -> Self {
        let is_ascii = text.is_ascii();
        let scalar_len = if is_ascii {
            text.len()
        } else {
            text.chars().count()
        };
        Self {
            text: Cow::Borrowed(text),
            scalar_len,
            is_ascii,
        }
    }

    pub fn as_str(&self) -> &str {
        self.text.as_ref()
    }

    pub const fn scalar_len(&self) -> usize {
        self.scalar_len
    }

    pub const fn is_ascii(&self) -> bool {
        self.is_ascii
    }

    pub fn scalar_at(&self, index: usize) -> Option<char> {
        if index >= self.scalar_len {
            return None;
        }
        if self.is_ascii {
            self.text.as_bytes().get(index).map(|&b| char::from(b))
        } else {
            self.text.chars().nth(index)
        }
    }

    pub fn slice_scalars(&self, start: usize, end: usize) -> Option<String> {
        if start > end || end > self.scalar_len {
            return None;
        }
        if self.is_ascii {
            self.text.get(start..end).map(str::to_owned)
        } else {
            Some(self.text.chars().skip(start).take(end - start).collect())
        }
    }
}

impl Deref for RtStr {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        &self.text
    }
}

impl From<String> for RtStr {
    fn from(text: String) -> Self {
        Self::new(text)
    }
}

/// Borrowed view over either a GC-allocated [`RtStr`] or a zero-GC `KIND_STATIC_STR`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StrRef<'a> {
    text: &'a str,
    scalar_len: usize,
    is_ascii: bool,
}

impl<'a> StrRef<'a> {
    #[inline]
    pub fn from_rt(s: &'a RtStr) -> Self {
        Self {
            text: s.as_str(),
            scalar_len: s.scalar_len(),
            is_ascii: s.is_ascii(),
        }
    }

    #[inline]
    pub fn from_static(text: &'a str, cached_scalar_len: u32) -> Self {
        let scalar_len = if cached_scalar_len == u32::MAX {
            text.chars().count()
        } else {
            cached_scalar_len as usize
        };
        let is_ascii = scalar_len == text.len();
        Self {
            text,
            scalar_len,
            is_ascii,
        }
    }

    #[inline]
    pub const fn as_str(&self) -> &'a str {
        self.text
    }

    #[inline]
    pub const fn scalar_len(&self) -> usize {
        self.scalar_len
    }

    #[inline]
    pub const fn is_ascii(&self) -> bool {
        self.is_ascii
    }

    pub fn scalar_at(&self, index: usize) -> Option<char> {
        if index >= self.scalar_len {
            return None;
        }
        if self.is_ascii {
            self.text.as_bytes().get(index).map(|&b| char::from(b))
        } else {
            self.text.chars().nth(index)
        }
    }

    pub fn slice_scalars(&self, start: usize, end: usize) -> Option<String> {
        if start > end || end > self.scalar_len {
            return None;
        }
        if self.is_ascii {
            self.text.get(start..end).map(str::to_owned)
        } else {
            Some(self.text.chars().skip(start).take(end - start).collect())
        }
    }
}

impl Deref for StrRef<'_> {
    type Target = str;

    fn deref(&self) -> &Self::Target {
        self.text
    }
}

impl From<&str> for RtStr {
    fn from(text: &str) -> Self {
        Self::new(text.to_owned())
    }
}

const EMPTY_BUCKET: u32 = u32::MAX;

/// Insertion-ordered hash map (`IndexMap` layout) with O(1) lookup, O(1) insert,
/// O(1) dense positional iteration (`lrt_iter_at`), and bisimulation-invariant hashing.
#[derive(Clone, Debug, Default)]
pub struct RtMap {
    entries: Vec<(u64, Value, Value)>,
    table: Vec<u32>,
}

impl RtMap {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let cap = capacity.min(1 << 24);
        Self {
            entries: Vec::with_capacity(cap),
            table: Vec::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn entries(&self) -> &[(u64, Value, Value)] {
        &self.entries
    }

    pub fn get_entry(&self, index: usize) -> Option<(Value, Value)> {
        self.entries.get(index).map(|&(_, k, v)| (k, v))
    }

    pub fn value_mut(&mut self, index: usize) -> Option<&mut Value> {
        self.entries.get_mut(index).map(|(_, _, v)| v)
    }

    /// Finds the dense entry index matching `hash` and `matches_key(stored_key)`.
    pub fn find_index(
        &self,
        hash: u64,
        mut matches_key: impl FnMut(Value) -> bool,
    ) -> Option<usize> {
        if self.entries.is_empty() {
            return None;
        }
        if self.table.is_empty() {
            return self
                .entries
                .iter()
                .position(|&(h, k, _)| h == hash && matches_key(k));
        }
        let mask = self.table.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let bucket = *self.table.get(slot)?;
            if bucket == EMPTY_BUCKET {
                return None;
            }
            let idx = bucket as usize;
            if let Some(&(h, k, _)) = self.entries.get(idx)
                && h == hash
                && matches_key(k)
            {
                return Some(idx);
            }
            slot = (slot + 1) & mask;
        }
    }

    /// Iterates candidate dense entry indices that share `hash`.
    pub fn indices_with_hash<'a>(&'a self, hash: u64) -> HashCandidates<'a> {
        let mask = self.table.len().saturating_sub(1);
        HashCandidates {
            map: self,
            hash,
            slot: if self.table.is_empty() {
                0
            } else {
                (hash as usize) & mask
            },
            linear_pos: 0,
        }
    }

    /// Inserts a new `(hash, key, value)` entry assuming the caller verified `key` is absent.
    pub fn push_new(&mut self, hash: u64, key: Value, value: Value) {
        let idx = self.entries.len();
        self.entries.push((hash, key, value));
        if self.entries.len() > 8 || !self.table.is_empty() {
            if self.table.is_empty() || self.entries.len() * 4 >= self.table.len() * 3 {
                self.rehash();
            } else if let Ok(idx_u32) = u32::try_from(idx) {
                self.insert_bucket(hash, idx_u32);
            }
        }
    }

    /// Removes the entry at dense `index`, preserving insertion order of remaining entries.
    pub fn remove_at(&mut self, index: usize) -> Option<(Value, Value)> {
        if index >= self.entries.len() {
            return None;
        }
        let is_last = index + 1 == self.entries.len();
        let (hash, key, value) = if is_last {
            self.entries.pop()?
        } else {
            self.entries.remove(index)
        };
        if !self.table.is_empty() {
            if self.entries.len() <= 8 {
                self.table.clear();
            } else if is_last {
                self.remove_last_bucket(hash, index);
            } else {
                self.rehash();
            }
        }
        Some((key, value))
    }

    fn remove_last_bucket(&mut self, hash: u64, removed_idx: usize) {
        let Ok(target_u32) = u32::try_from(removed_idx) else {
            self.rehash();
            return;
        };
        let mask = self.table.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let Some(&cell) = self.table.get(slot) else {
                return;
            };
            if cell == EMPTY_BUCKET {
                return;
            }
            if cell == target_u32 {
                break;
            }
            slot = (slot + 1) & mask;
        }
        // Backward-shift deletion preserves linear-probing chains with zero tombstones.
        let mut hole = slot;
        let mut cur = (hole + 1) & mask;
        while let Some(&entry_idx) = self.table.get(cur) {
            if entry_idx == EMPTY_BUCKET {
                if let Some(cell) = self.table.get_mut(hole) {
                    *cell = EMPTY_BUCKET;
                }
                break;
            }
            let Some(&(entry_hash, _, _)) = self.entries.get(entry_idx as usize) else {
                self.rehash();
                return;
            };
            let natural = (entry_hash as usize) & mask;
            let dist_cur = cur.wrapping_sub(natural) & mask;
            let dist_hole = hole.wrapping_sub(natural) & mask;
            if dist_hole < dist_cur {
                if let Some(cell) = self.table.get_mut(hole) {
                    *cell = entry_idx;
                }
                hole = cur;
            }
            cur = (cur + 1) & mask;
        }
    }

    /// Removes all entries from the map.
    pub fn clear(&mut self) {
        self.entries.clear();
        self.table.clear();
    }

    fn rehash(&mut self) {
        let cap = (self.entries.len() * 2).next_power_of_two().max(16);
        self.table.clear();
        self.table.resize(cap, EMPTY_BUCKET);
        let mask = cap - 1;
        for (idx, &(hash, _, _)) in self.entries.iter().enumerate() {
            let Ok(idx_u32) = u32::try_from(idx) else {
                break;
            };
            let mut slot = (hash as usize) & mask;
            while self.table.get(slot).copied() != Some(EMPTY_BUCKET) {
                slot = (slot + 1) & mask;
            }
            if let Some(cell) = self.table.get_mut(slot) {
                *cell = idx_u32;
            }
        }
    }

    fn insert_bucket(&mut self, hash: u64, idx_u32: u32) {
        let mask = self.table.len() - 1;
        let mut slot = (hash as usize) & mask;
        while self.table.get(slot).copied() != Some(EMPTY_BUCKET) {
            slot = (slot + 1) & mask;
        }
        if let Some(cell) = self.table.get_mut(slot) {
            *cell = idx_u32;
        }
    }
}

pub struct HashCandidates<'a> {
    map: &'a RtMap,
    hash: u64,
    slot: usize,
    linear_pos: usize,
}

impl Iterator for HashCandidates<'_> {
    type Item = usize;

    fn next(&mut self) -> Option<Self::Item> {
        if self.map.table.is_empty() {
            while let Some(&(h, _, _)) = self.map.entries.get(self.linear_pos) {
                let idx = self.linear_pos;
                self.linear_pos += 1;
                if h == self.hash {
                    return Some(idx);
                }
            }
            return None;
        }
        let mask = self.map.table.len() - 1;
        loop {
            let bucket = *self.map.table.get(self.slot)?;
            if bucket == EMPTY_BUCKET {
                return None;
            }
            self.slot = (self.slot + 1) & mask;
            let idx = bucket as usize;
            if self
                .map
                .entries
                .get(idx)
                .is_some_and(|&(h, _, _)| h == self.hash)
            {
                return Some(idx);
            }
        }
    }
}

const fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn hash_bytes(tag: u64, bytes: &[u8]) -> u64 {
    let mut h = mix64(tag ^ (bytes.len() as u64));
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        if let Ok(arr) = <[u8; 8]>::try_from(chunk) {
            h = mix64(h ^ u64::from_le_bytes(arr));
        }
    }
    let rem = chunks.remainder();
    if !rem.is_empty() {
        let mut tail = 0u64;
        for (i, &b) in rem.iter().enumerate() {
            tail |= u64::from(b) << (i * 8);
        }
        h = mix64(h ^ tail);
    }
    h
}

const BISIM_MAX_DEPTH: usize = 8;
const DEPTH_SENTINEL: u64 = 0x9e37_79b9_7f4a_7c15;

fn hash_f64_bits(bits: u64) -> u64 {
    let f = f64::from_bits(bits);
    let canonical = if f == 0.0 {
        0.0_f64.to_bits()
    } else if f.is_nan() {
        f64::NAN.to_bits()
    } else {
        bits
    };
    mix64(0x1020_u64 ^ canonical)
}

impl GcRuntime {
    /// Bisimulation-invariant structural hash (`equal(a, b) => bisim_hash(a) == bisim_hash(b)`).
    ///
    /// Uses fixed-depth tree unfolding (`D = 8`) without pointer addresses or visited sets,
    /// so bisimilar cyclic graphs (e.g. a 1-node cycle and a 2-node cycle) always hash identically.
    pub fn bisim_hash(&self, value: Value) -> u64 {
        self.bisim_hash_depth(value, BISIM_MAX_DEPTH)
    }

    fn bisim_hash_depth(&self, value: Value, depth: usize) -> u64 {
        if depth == 0 {
            return DEPTH_SENTINEL;
        }
        if let Some(n) = value.small_int() {
            return mix64(0x1001_u64 ^ u64::from_ne_bytes(n.to_ne_bytes()));
        }
        if let Some(f) = value.as_f32() {
            return hash_f64_bits(f64::from(f).to_bits());
        }
        if let Some(tag_id) = value.unit_tag_id() {
            return mix64(0x2003_u64 ^ u64::from(tag_id));
        }
        match value {
            Value::UNIT => return mix64(0x1000),
            Value::FALSE => return mix64(0x1002),
            Value::TRUE => return mix64(0x1003),
            _ => {}
        }
        match self.object(value) {
            Some(ObjRef::Int(big)) => {
                let tag: u64 = match big.sign() {
                    num_bigint::Sign::Minus => 0x1011,
                    num_bigint::Sign::NoSign => 0x1012,
                    num_bigint::Sign::Plus => 0x1013,
                };
                let mut h = mix64(tag);
                for limb in big.iter_u64_digits() {
                    h = mix64(h ^ limb);
                }
                h
            }
            Some(ObjRef::F64(bits)) => hash_f64_bits(bits),
            Some(ObjRef::Str(s)) => hash_bytes(0x1030, s.as_bytes()),
            Some(ObjRef::Bytes(b)) => hash_bytes(0x1040, b),
            Some(ObjRef::Array(items)) => {
                let mut h = mix64(0x2001_u64 ^ (items.len() as u64));
                for &item in items {
                    h = mix64(h.wrapping_add(self.bisim_hash_depth(item, depth - 1)));
                }
                h
            }
            Some(ObjRef::FloatArray(items)) => {
                let mut h = mix64(0x2001_u64 ^ (items.len() as u64));
                for &item in items {
                    let elem_h = if depth <= 1 {
                        DEPTH_SENTINEL
                    } else {
                        hash_f64_bits(item.to_bits())
                    };
                    h = mix64(h.wrapping_add(elem_h));
                }
                h
            }
            Some(ObjRef::PackedArray(arr)) => {
                let mut h = mix64(0x2001_u64 ^ (arr.len() as u64));
                if arr.elem_kind() == lang_abi::heap::PACKED_F32 {
                    for i in 0..arr.len() {
                        let elem_h = if depth <= 1 {
                            DEPTH_SENTINEL
                        } else if let Some(f) = arr.get_f32(i) {
                            hash_f64_bits(f64::from(f).to_bits())
                        } else {
                            0
                        };
                        h = mix64(h.wrapping_add(elem_h));
                    }
                    return h;
                }
                let hash_big = |big: &num_bigint::BigInt| -> u64 {
                    let tag: u64 = match big.sign() {
                        num_bigint::Sign::Minus => 0x1011,
                        num_bigint::Sign::NoSign => 0x1012,
                        num_bigint::Sign::Plus => 0x1013,
                    };
                    let mut bh = mix64(tag);
                    for limb in big.iter_u64_digits() {
                        bh = mix64(bh ^ limb);
                    }
                    bh
                };
                for i in 0..arr.len() {
                    let elem_h = if depth <= 1 {
                        DEPTH_SENTINEL
                    } else if let Some(v128) = arr.get_i128(i) {
                        if let Ok(v64) = i64::try_from(v128)
                            && Value::from_small_int(v64).is_some()
                        {
                            mix64(0x1001_u64 ^ u64::from_ne_bytes(v64.to_ne_bytes()))
                        } else {
                            hash_big(&num_bigint::BigInt::from(v128))
                        }
                    } else {
                        0
                    };
                    h = mix64(h.wrapping_add(elem_h));
                }
                h
            }
            Some(ObjRef::Tuple(items)) => {
                let mut h = mix64(0x2002_u64 ^ (items.len() as u64));
                for &item in items {
                    h = mix64(h.wrapping_add(self.bisim_hash_depth(item, depth - 1)));
                }
                h
            }
            Some(ObjRef::Tag1 { tag, payload }) => {
                let h = mix64(0x2003_u64 ^ u64::from(tag) ^ 1);
                mix64(h.wrapping_add(self.bisim_hash_depth(payload, depth - 1)))
            }
            Some(ObjRef::Tag2 { tag, a, b }) => {
                let mut h = mix64(0x2003_u64 ^ u64::from(tag) ^ 2);
                h = mix64(h.wrapping_add(self.bisim_hash_depth(a, depth - 1)));
                mix64(h.wrapping_add(self.bisim_hash_depth(b, depth - 1)))
            }
            Some(ObjRef::TagN { tag, values }) => {
                let mut h = mix64(0x2003_u64 ^ u64::from(tag) ^ (values.len() as u64));
                for &item in values {
                    h = mix64(h.wrapping_add(self.bisim_hash_depth(item, depth - 1)));
                }
                h
            }
            Some(ObjRef::Record { shape, fields }) => {
                let mut h = mix64(0x2004_u64 ^ (fields.len() as u64));
                for (idx, &val) in fields.iter().enumerate() {
                    let fh = if self.record_field_kind(shape, idx) == crate::gc::FieldKind::RawF64 {
                        if depth <= 1 {
                            DEPTH_SENTINEL
                        } else {
                            hash_f64_bits(val.0)
                        }
                    } else {
                        self.bisim_hash_depth(val, depth - 1)
                    };
                    h = mix64(h.wrapping_add(fh));
                }
                h
            }
            Some(ObjRef::Map(map)) => {
                // Commutative combination over entries so map equality implies equal hash.
                let mut acc = 0_u64;
                for &(_, k, v) in map.entries() {
                    let kh = self.bisim_hash_depth(k, depth - 1);
                    let vh = self.bisim_hash_depth(v, depth - 1);
                    acc = acc.wrapping_add(mix64(kh ^ vh.rotate_left(17)));
                }
                mix64(0x2006_u64 ^ (map.len() as u64) ^ acc)
            }
            _ => mix64(0x3000),
        }
    }
}
