use std::{
    cmp::Ordering,
    collections::HashMap,
    fmt,
    hash::{DefaultHasher, Hash, Hasher},
    num::NonZeroU32,
    sync::{OnceLock, RwLock},
};

use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// A compact, 4-byte interned identifier with niche optimization (`Option<Symbol>` is 4 bytes).
///
/// Equality and hashing operate directly on the 4-byte handle; ordering compares resolved
/// UTF-8 text deterministically (with an O(1) `self == other` fast path), independent of
/// interning order.
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub struct Symbol(NonZeroU32);

impl Symbol {
    pub const fn as_u32(self) -> u32 {
        self.0.get()
    }

    /// Returns the interned static UTF-8 slice for this symbol.
    pub fn as_str(self) -> &'static str {
        let guard = global_interner()
            .read()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        guard.resolve(self).unwrap_or("")
    }
}

impl fmt::Debug for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("Symbol").field(&self.as_str()).finish()
    }
}

impl fmt::Display for Symbol {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl PartialOrd for Symbol {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Symbol {
    fn cmp(&self, other: &Self) -> Ordering {
        if self == other {
            Ordering::Equal
        } else {
            self.as_str().cmp(other.as_str())
        }
    }
}

impl PartialEq<str> for Symbol {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Symbol {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl PartialEq<String> for Symbol {
    fn eq(&self, other: &String) -> bool {
        self.as_str() == other.as_str()
    }
}

impl From<&str> for Symbol {
    fn from(value: &str) -> Self {
        intern(value)
    }
}

impl From<String> for Symbol {
    fn from(value: String) -> Self {
        intern(&value)
    }
}

impl Serialize for Symbol {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for Symbol {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        Ok(intern(&text))
    }
}

/// Pre-interned language keywords, primitive types, and common standard-library names.
pub const PREINTERNED: &[&str] = &[
    // Keywords & contextual keywords
    "let",
    "var",
    "mut",
    "ref",
    "new",
    "via",
    "fn",
    "ctl",
    "defer",
    "meta",
    "type",
    "linear",
    "sub",
    "eff",
    "with",
    "use",
    "where",
    "if",
    "else",
    "match",
    "for",
    "loop",
    "recur",
    "break",
    "continue",
    "in",
    "as",
    "return",
    "ffi",
    "pub",
    "pkg",
    "true",
    "false",
    "clone",
    "derive",
    // Primitive types & never
    "bool",
    "int",
    "f32",
    "f64",
    "str",
    "bytes",
    "never",
    // Common stdlib names
    "Option",
    "Some",
    "None",
    "Result",
    "Ok",
    "Err",
    "String",
    "Array",
    "Map",
    "Set",
    "Access",
    "Slot",
    "Field",
    "SumCase",
    "AttrTarget",
    "AttrSpec",
    "TypeKind",
    "Type",
    "type_kind",
    "sum_tags",
    "sum_cases",
    "dispatch",
    "fn_attrs",
    "eff_ops",
    "eff_op_attrs",
    "sub_fn_names",
    "sub_fn_attrs",
    "Super",
    "Self",
    "main",
    "println",
    "len",
    "assert",
    "panic",
    "unwind",
    "inspect",
];

fn hash_str(text: &str) -> u64 {
    let mut hasher = DefaultHasher::new();
    text.hash(&mut hasher);
    hasher.finish()
}

/// Process-lifetime string interner handing out zero-copy `&'static str` slices.
pub struct Interner {
    strings: Vec<&'static str>,
    buckets: HashMap<u64, Vec<Symbol>>,
}

impl Default for Interner {
    fn default() -> Self {
        Self::new()
    }
}

impl Interner {
    pub fn new() -> Self {
        let mut interner = Self {
            strings: Vec::with_capacity(128),
            buckets: HashMap::with_capacity(128),
        };
        for &word in PREINTERNED {
            let _ = interner.intern_static(word);
        }
        interner
    }

    pub fn intern_static(&mut self, name: &'static str) -> Symbol {
        let hash = hash_str(name);
        if let Some(candidates) = self.buckets.get(&hash) {
            for &sym in candidates {
                if self.resolve(sym) == Some(name) {
                    return sym;
                }
            }
        }
        self.strings.push(name);
        let raw = u32::try_from(self.strings.len()).unwrap_or(u32::MAX);
        let sym = Symbol(NonZeroU32::new(raw).unwrap_or(NonZeroU32::MIN));
        self.buckets.entry(hash).or_default().push(sym);
        sym
    }

    pub fn intern(&mut self, name: &str) -> Symbol {
        let hash = hash_str(name);
        if let Some(candidates) = self.buckets.get(&hash) {
            for &sym in candidates {
                if self.resolve(sym) == Some(name) {
                    return sym;
                }
            }
        }
        let leaked: &'static str = Box::leak(name.to_owned().into_boxed_str());
        self.strings.push(leaked);
        let raw = u32::try_from(self.strings.len()).unwrap_or(u32::MAX);
        let sym = Symbol(NonZeroU32::new(raw).unwrap_or(NonZeroU32::MIN));
        self.buckets.entry(hash).or_default().push(sym);
        sym
    }

    pub fn resolve(&self, symbol: Symbol) -> Option<&'static str> {
        let idx = usize::try_from(symbol.0.get().checked_sub(1)?).ok()?;
        self.strings.get(idx).copied()
    }

    pub fn cmp(&self, a: Symbol, b: Symbol) -> Ordering {
        if a == b {
            return Ordering::Equal;
        }
        self.resolve(a).cmp(&self.resolve(b))
    }

    pub fn len(&self) -> usize {
        self.strings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.strings.is_empty()
    }
}

fn global_interner() -> &'static RwLock<Interner> {
    static GLOBAL: OnceLock<RwLock<Interner>> = OnceLock::new();
    GLOBAL.get_or_init(|| RwLock::new(Interner::new()))
}

pub fn intern(name: &str) -> Symbol {
    let lock = global_interner();
    if let Ok(guard) = lock.read() {
        let hash = hash_str(name);
        if let Some(candidates) = guard.buckets.get(&hash) {
            for &sym in candidates {
                if guard.resolve(sym) == Some(name) {
                    return sym;
                }
            }
        }
    }
    let mut guard = lock
        .write()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    guard.intern(name)
}

pub fn with_str<R>(symbol: Symbol, f: impl FnOnce(&str) -> R) -> R {
    f(symbol.as_str())
}

pub fn resolve_owned(symbol: Symbol) -> String {
    symbol.as_str().to_owned()
}

pub fn cmp_str(a: Symbol, b: Symbol) -> Ordering {
    a.cmp(&b)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn symbol_is_four_bytes_with_option_niche() {
        assert_eq!(std::mem::size_of::<Symbol>(), 4);
        assert_eq!(std::mem::size_of::<Option<Symbol>>(), 4);
    }

    #[test]
    fn interner_roundtrips_and_orders_by_string_deterministically() {
        let mut interner = Interner::new();
        let z = interner.intern("zebra_field");
        let a = interner.intern("alpha_field");
        assert_eq!(interner.intern("zebra_field"), z);
        assert_eq!(interner.resolve(z), Some("zebra_field"));
        assert_eq!(interner.resolve(a), Some("alpha_field"));
        assert_eq!(interner.cmp(a, z), Ordering::Less);
        assert_eq!(interner.cmp(z, a), Ordering::Greater);
        assert_eq!(interner.cmp(a, a), Ordering::Equal);
    }

    #[test]
    fn global_interner_preinterns_keywords_and_roundtrips() {
        let s1 = intern("let");
        let s2 = intern("let");
        assert_eq!(s1, s2);
        assert_eq!(s1.as_str(), "let");
        assert_eq!(resolve_owned(s1), "let");
        let custom = intern("r1_test_custom_ident");
        assert_eq!(
            cmp_str(intern("alpha_cmp"), intern("beta_cmp")),
            Ordering::Less
        );
        assert_eq!(custom.as_str(), "r1_test_custom_ident");
        assert!(intern("alpha_cmp") < intern("beta_cmp"));
    }
}
