use std::{
    borrow::Borrow,
    collections::{BTreeMap, HashMap, HashSet},
    hash::Hash,
};

/// Borrowed-base + local-overlay hash map.
///
/// During primary type checking (`base == None`), all operations hit `local` directly with
/// zero overhead and `into_owned()` moves `local` out in O(1).
/// During post-check static evaluation (`base == Some(&program.table)`), construction is O(1)
/// with zero allocations, lookups check `local` only if non-empty before falling back to `base`,
/// and `insert` writes into `local` without cloning `base`. In-place mutators (`entry`, `get_mut`,
/// `remove`, `retain`) lazily materialize `base` only if ever invoked on a borrowed map.
pub(crate) struct CowMap<'a, K, V> {
    base: Option<&'a HashMap<K, V>>,
    local: HashMap<K, V>,
}

impl<K, V> Default for CowMap<'_, K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, K, V> CowMap<'a, K, V> {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            local: HashMap::new(),
        }
    }

    pub(crate) fn borrowed(base: &'a HashMap<K, V>) -> Self {
        Self {
            base: Some(base),
            local: HashMap::new(),
        }
    }

    pub(crate) fn into_local(self) -> HashMap<K, V> {
        self.local
    }

    pub(crate) fn take_local(&mut self) -> HashMap<K, V> {
        std::mem::take(&mut self.local)
    }

    pub(crate) fn local_entries(&self) -> impl Iterator<Item = (&K, &V)> {
        self.local.iter()
    }
}

impl<K: Eq + Hash, V> CowMap<'_, K, V> {
    #[inline]
    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if !self.local.is_empty()
            && let Some(v) = self.local.get(key)
        {
            return Some(v);
        }
        self.base.and_then(|b| b.get(key))
    }

    #[inline]
    pub(crate) fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if !self.local.is_empty() && self.local.contains_key(key) {
            return true;
        }
        self.base.is_some_and(|b| b.contains_key(key))
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.local.insert(key, value)
    }
}

impl<K: Eq + Hash + Clone, V: Clone> CowMap<'_, K, V> {
    fn materialize(&mut self) -> &mut HashMap<K, V> {
        if let Some(base) = self.base.take() {
            let mut merged = base.clone();
            merged.extend(std::mem::take(&mut self.local));
            self.local = merged;
        }
        &mut self.local
    }

    #[inline]
    pub(crate) fn remove<Q>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.materialize().remove(key)
    }

    pub(crate) fn into_owned(mut self) -> HashMap<K, V> {
        if self.base.is_some() {
            self.materialize();
        }
        self.local
    }

    pub(crate) fn take_owned(&mut self) -> HashMap<K, V> {
        if self.base.is_some() {
            self.materialize();
        }
        std::mem::take(&mut self.local)
    }
}

/// Borrowed-base + local-overlay `BTreeMap`.
pub(crate) struct CowBTreeMap<'a, K, V> {
    base: Option<&'a BTreeMap<K, V>>,
    local: BTreeMap<K, V>,
}

impl<K, V> Default for CowBTreeMap<'_, K, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, K, V> CowBTreeMap<'a, K, V> {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            local: BTreeMap::new(),
        }
    }

    pub(crate) fn borrowed(base: &'a BTreeMap<K, V>) -> Self {
        Self {
            base: Some(base),
            local: BTreeMap::new(),
        }
    }
}

impl<K: Ord, V> CowBTreeMap<'_, K, V> {
    #[inline]
    pub(crate) fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        if !self.local.is_empty()
            && let Some(v) = self.local.get(key)
        {
            return Some(v);
        }
        self.base.and_then(|b| b.get(key))
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.local.insert(key, value)
    }

    pub(crate) fn for_each_value(&self, mut f: impl FnMut(&V)) {
        if let Some(base) = self.base {
            for (k, v) in base {
                if !self.local.contains_key(k) {
                    f(v);
                }
            }
        }
        for v in self.local.values() {
            f(v);
        }
    }
}

impl<K: Ord + Clone, V: Clone> CowBTreeMap<'_, K, V> {
    pub(crate) fn into_owned(mut self) -> BTreeMap<K, V> {
        if let Some(base) = self.base.take() {
            let mut merged = base.clone();
            merged.extend(std::mem::take(&mut self.local));
            return merged;
        }
        self.local
    }
}

/// Borrowed-base + local-overlay `HashSet`.
pub(crate) struct CowSet<'a, K> {
    base: Option<&'a HashSet<K>>,
    local: HashSet<K>,
}

impl<K> Default for CowSet<'_, K> {
    fn default() -> Self {
        Self::new()
    }
}

impl<'a, K> CowSet<'a, K> {
    pub(crate) fn new() -> Self {
        Self {
            base: None,
            local: HashSet::new(),
        }
    }

    pub(crate) fn borrowed(base: &'a HashSet<K>) -> Self {
        Self {
            base: Some(base),
            local: HashSet::new(),
        }
    }

    pub(crate) fn into_local(self) -> HashSet<K> {
        self.local
    }
}

impl<K: Eq + Hash> CowSet<'_, K> {
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.local.is_empty() && self.base.is_none_or(HashSet::is_empty)
    }

    #[inline]
    pub(crate) fn contains<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if !self.local.is_empty() && self.local.contains(key) {
            return true;
        }
        self.base.is_some_and(|b| b.contains(key))
    }

    #[inline]
    pub(crate) fn insert(&mut self, key: K) -> bool {
        if self.base.is_some_and(|b| b.contains(&key)) {
            return false;
        }
        self.local.insert(key)
    }
}

impl<K: Eq + Hash + Clone> CowSet<'_, K> {
    pub(crate) fn into_owned(mut self) -> HashSet<K> {
        if let Some(base) = self.base.take() {
            let mut merged = base.clone();
            merged.extend(std::mem::take(&mut self.local));
            return merged;
        }
        self.local
    }
}
