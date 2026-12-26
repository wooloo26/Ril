//! Foreign function boundary metadata and runtime validation schemas lowered into MIR.
//!
//! Target backends (`lang-cgen-js`, `lang-cgen-c`) consume `ForeignFn` and `FfiSchema` directly
//! to synthesize validating boundary guards, transactional `mut` rollback, `*.decl.d.ts` / `*.decl.h`
//! contract headers, and TypeScript `.d.ts` declarations.

use serde::{Deserialize, Serialize};

use super::FunctionId;

/// Index into `Program::foreign_fns`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct ForeignFnId(pub usize);

/// Access mode governing a foreign parameter, field, or collection element at the FFI boundary.
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum FfiMode {
    #[default]
    Plain,
    Ref,
    Mut,
    Shared,
}

/// Literal value inside a literal union schema (`"light" | "dark"`, `1 | 2`, `true`).
#[derive(Clone, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub enum FfiLiteral {
    Bool(bool),
    Int(i64),
    Str(String),
}

/// Record field schema preserving exact Ril slot (`var`) and interior access mode heterogeneity.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct FfiField {
    pub name: String,
    /// Alphabetical slot index in Ril's runtime `GcRecordHeader.fields[]`.
    #[serde(default)]
    pub ril_slot: usize,
    pub slot_var: bool,
    pub mode: FfiMode,
    pub schema: FfiSchema,
}

/// Sum variant schema for tagged union validation across the FFI boundary.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct FfiVariant {
    pub tag: String,
    pub tag_id: u32,
    pub payloads: Vec<FfiSchema>,
}

/// Concrete runtime validation and marshaling schema derived from a Ril type.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum FfiSchema {
    Unit,
    Bool,
    /// Arbitrary-precision `int`, optionally statically bounded by a safe range (`min..=max`).
    /// When `safe_js_number` is true, JS outbound emits a `number` instead of `BigInt`.
    Int {
        min: Option<i128>,
        max: Option<i128>,
        safe_js_number: bool,
    },
    /// IEEE-754 `f32` with optional `Finite` / `NonNaN` / interval constraints.
    F32 {
        finite: bool,
        non_nan: bool,
        min: Option<f64>,
        max: Option<f64>,
    },
    /// IEEE-754 `f64` with optional `Finite` / `NonNaN` / interval constraints.
    F64 {
        finite: bool,
        non_nan: bool,
        min: Option<f64>,
        max: Option<f64>,
    },
    Str,
    Bytes,
    /// Linear manual zero-GC buffer (`Sys::Buffer<T>`), passed to C as a typed pointer + length view.
    Buffer {
        elem: Box<FfiSchema>,
    },
    /// Sealed `Ffi::Handle` (or nominal/`linear` wrapper around `Ffi::Handle`).
    Handle {
        name: String,
    },
    /// 8-byte register-passed must-consume linear `Ffi::OwnedHandle<Tag>` for `decl c`.
    OwnedHandle {
        tag: String,
    },
    Option {
        inner: Box<FfiSchema>,
        /// Flatten to `T | null` only when `inner` is neither `Option` nor `Unit`.
        flatten_null: bool,
    },
    Result {
        ok: Box<FfiSchema>,
        err: Box<FfiSchema>,
        is_ffi_error: bool,
        is_ffi_fault: bool,
    },
    Array {
        elem: Box<FfiSchema>,
        elem_mode: FfiMode,
        fixed_len: Option<usize>,
    },
    Tuple(Vec<FfiSchema>),
    Map {
        key: Box<FfiSchema>,
        val: Box<FfiSchema>,
        val_mode: FfiMode,
    },
    Record {
        shape_id: u32,
        name: Option<String>,
        fields: Vec<FfiField>,
        acyclic: bool,
        sealed: bool,
        #[serde(default)]
        min_align: Option<u64>,
        #[serde(default)]
        packed: bool,
    },
    Sum {
        name: String,
        variants: Vec<FfiVariant>,
        acyclic: bool,
    },
    LiteralUnion(Vec<FfiLiteral>),
    Callable {
        params: Vec<(FfiMode, FfiSchema)>,
        result: Box<FfiSchema>,
        is_async: bool,
        shared: bool,
        #[serde(default)]
        zero_capture: bool,
    },
    /// Opaque `sub`/`pkg`-sealed non-handle Ril type passed across FFI without field exposure.
    Opaque {
        name: String,
    },
    Any,
}

/// Parameter descriptor of a `decl` foreign function.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ForeignParam {
    pub name: String,
    pub mode: FfiMode,
    pub schema: FfiSchema,
}

/// Complete lowered descriptor of a `use <target> ["mod"] as Name { fn ... }` external function.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ForeignFn {
    pub id: ForeignFnId,
    pub ril_name: String,
    #[serde(default)]
    pub decl_namespace: String,
    pub symbol: String,
    pub module_override: Option<String>,
    pub source_file: String,
    pub decl_target: String,
    pub params: Vec<ForeignParam>,
    pub result: FfiSchema,
    pub is_async: bool,
    pub returns_ffi_error: bool,
    pub returns_ffi_fault: bool,
    pub retains_shared: bool,
}

/// Public Ril library function exported for host/TS consumption (`.js` export + `.d.ts` + inbound guard).
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ExportedFn {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub symbol: Option<String>,
    pub function: FunctionId,
    pub params: Vec<ForeignParam>,
    pub result: FfiSchema,
    pub is_async: bool,
}
