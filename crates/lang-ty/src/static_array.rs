//! Immutable snapshots of compile-time arrays. Readers see logical values
//! independent of storage. Only a write requires a private, dense vector.
use crate::{Value, macro_tokens::TokenView};
use std::{borrow::Cow, ops::Range, sync::Arc};

#[derive(Clone)]
pub struct StaticArray(Storage);

#[derive(Clone)]
enum Storage {
    Values(Arc<Vec<Value>>),
    Tokens(TokenView),
}

impl StaticArray {
    pub(crate) fn tokens(view: TokenView) -> Self {
        Self(Storage::Tokens(view))
    }

    pub(crate) fn token_view(&self) -> Option<&TokenView> {
        match &self.0 {
            Storage::Tokens(view) => Some(view),
            Storage::Values(_) => None,
        }
    }

    pub fn len(&self) -> usize {
        match &self.0 {
            Storage::Values(items) => items.len(),
            Storage::Tokens(view) => view.len(),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, index: usize) -> Option<Cow<'_, Value>> {
        match &self.0 {
            Storage::Values(items) => items.get(index).map(Cow::Borrowed),
            Storage::Tokens(view) => view.get(index),
        }
    }

    pub fn slice(&self, range: Range<usize>) -> Option<Self> {
        if range.start > range.end || range.end > self.len() {
            return None;
        }
        if range == (0..self.len()) {
            return Some(self.clone());
        }
        Some(match &self.0 {
            Storage::Values(items) => items.get(range)?.to_vec().into(),
            Storage::Tokens(view) => Self::tokens(view.slice(range)),
        })
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = Cow<'_, Value>> + '_ {
        (0..self.len()).map(|index| {
            self.get(index)
                .unwrap_or_else(|| lang_source::ice!("missing static array item"))
        })
    }

    pub fn as_values(&self) -> Cow<'_, [Value]> {
        match &self.0 {
            Storage::Values(items) => Cow::Borrowed(items),
            Storage::Tokens(_) => Cow::Owned(self.iter().map(Cow::into_owned).collect()),
        }
    }

    pub fn into_vec(self) -> Vec<Value> {
        match self.0 {
            Storage::Values(items) => Arc::unwrap_or_clone(items),
            Storage::Tokens(_) => self.as_values().into_owned(),
        }
    }

    pub(crate) fn make_mut(&mut self) -> &mut Vec<Value> {
        if let Storage::Tokens(_) = self.0 {
            *self = self.as_values().into_owned().into();
        }
        let Storage::Values(items) = &mut self.0 else {
            unreachable!()
        };
        Arc::make_mut(items)
    }
}

impl std::fmt::Debug for StaticArray {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for StaticArray {
    fn eq(&self, other: &Self) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}
impl Eq for StaticArray {}

impl From<Vec<Value>> for StaticArray {
    fn from(items: Vec<Value>) -> Self {
        Self(Storage::Values(Arc::new(items)))
    }
}

impl FromIterator<Value> for StaticArray {
    fn from_iter<I: IntoIterator<Item = Value>>(iter: I) -> Self {
        Self::from(iter.into_iter().collect::<Vec<_>>())
    }
}

// Move out of an unshared buffer. Shared snapshots and token groups yield
// one item at a time, even when a loop stops at its first element.
pub enum IntoValues {
    Owned(std::vec::IntoIter<Value>),
    Shared(StaticArray, Range<usize>),
}

impl Iterator for IntoValues {
    type Item = Value;

    fn next(&mut self) -> Option<Value> {
        match self {
            Self::Owned(items) => items.next(),
            Self::Shared(items, indices) => Some(items.get(indices.next()?)?.into_owned()),
        }
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        match self {
            Self::Owned(items) => items.size_hint(),
            Self::Shared(_, indices) => indices.size_hint(),
        }
    }
}
impl ExactSizeIterator for IntoValues {}

impl IntoIterator for StaticArray {
    type Item = Value;
    type IntoIter = IntoValues;

    fn into_iter(self) -> IntoValues {
        let range = 0..self.len();
        match self.0 {
            Storage::Values(items) => match Arc::try_unwrap(items) {
                Ok(values) => IntoValues::Owned(values.into_iter()),
                Err(shared) => IntoValues::Shared(Self(Storage::Values(shared)), range),
            },
            Storage::Tokens(_) => IntoValues::Shared(self, range),
        }
    }
}
