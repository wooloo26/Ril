use serde::{Deserialize, Serialize};

use crate::RootId;

/// A typed projection step inside a statically tracked [`Place`] or [`ProofPlace`].
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub enum PathStep {
    Field(String),
    Tuple(usize),
    Index(i128),
    Key(String),
    Inner,
    TupleCall,
}

impl PathStep {
    pub fn append_display(&self, out: &mut String) {
        use std::fmt::Write;
        match self {
            Self::Field(name) => {
                out.push('.');
                out.push_str(name);
            }
            Self::Tuple(idx) => {
                let _ = write!(out, ".{idx}");
            }
            Self::Index(idx) => {
                let _ = write!(out, "[{idx}]");
            }
            Self::Key(key) => {
                let _ = write!(out, "[{key:?}]");
            }
            Self::Inner => out.push_str("::_"),
            Self::TupleCall => {}
        }
    }
}

/// A statically tracked variable or nested field/tuple/inner path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Place<R> {
    pub root: R,
    pub path: Vec<PathStep>,
}

impl<R: RootId> Place<R> {
    pub fn local(root: R) -> Self {
        Self {
            root,
            path: Vec::new(),
        }
    }

    pub fn extends(&self, prefix: &Place<R>) -> bool {
        self.root == prefix.root && self.path.starts_with(&prefix.path)
    }

    pub fn format_with(&self, root_name: &str) -> String {
        let mut out = root_name.to_owned();
        for step in &self.path {
            step.append_display(&mut out);
        }
        out
    }
}

/// Positional parameter path used in lowered Type-Function predicates and `.rili` interfaces.
/// `param_idx == 0` is the piped subject (`x |> Pred(...)` or return value `-> R |> Pred(...)`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ProofPlace {
    pub param_idx: usize,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub path: Vec<PathStep>,
    /// True when referring to call-entry state via `pre(place)` in a postcondition.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_entry: bool,
}
