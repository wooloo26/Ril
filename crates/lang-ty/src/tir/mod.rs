//! Canonical desugared Typed Intermediate Representation (`TIR`).
//!
//! `TirProgram` is built lazily once per `TypedProgram` (via `TypedProgram::tir()`) and
//! provides a single, `lang-syntax`-free arena representation consumed by `lang-mir` (and
//! downstream analysis passes):
//! - Global dense IDs (`TirExprId`, `TirStmtId`, `TirPatId`) eliminate per-file cursor switching.
//! - Syntactic sugar (`Pipeline`, `Wrap(Record)`, `Cast`, mode-only unary ops,
//!   `Pattern::Typed`, `navigation_chain`, literal unescaping, and text-slice fragments) is
//!   desugared once.
//! - Proof and layout metadata (`narrowing_depth`, `proved_small_shift`, `boxed_vars`,
//!   `record_defaults`, `named_captures`, `top_level_fns`) are attached directly to nodes.

mod lower;

use std::{
    collections::{BTreeSet, HashMap},
    sync::Arc,
};

use lang_hir::DefinitionId;
use lang_source::span::Span;

use crate::{Ty, TypedProgram, Value};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TirExprId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TirStmtId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct TirPatId(pub u32);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TirResourceKind {
    Str,
    Bytes,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TirUnaryOp {
    Propagate,
    Not,
    Neg,
    BitNot,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TirBinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Coalesce,
}

impl TirBinaryOp {
    pub const fn token(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::And => "&&",
            Self::Or => "||",
            Self::Coalesce => "??",
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TirAssignOp {
    Assign,
    Compound(TirBinaryOp),
}

#[derive(Clone, Debug)]
pub enum TirMember {
    Name(String),
    Index(String),
    Computed(TirExprId),
}

#[derive(Clone, Debug)]
pub enum TirAccessorStep {
    Member(TirMember),
    Raw { flattens_option: bool },
}

#[derive(Clone, Debug)]
pub enum TirNavStep {
    Member {
        safe: bool,
        member: TirMember,
        span: Span,
        ty: Option<Ty>,
    },
    Raw {
        safe: bool,
        span: Span,
        ty: Option<Ty>,
    },
    Index {
        safe: bool,
        index: TirExprId,
        span: Span,
        ty: Option<Ty>,
    },
    Slice {
        safe: bool,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct TirParam {
    pub name: Option<String>,
    pub def: Option<DefinitionId>,
    pub pattern: Option<TirPatId>,
    pub default: Option<TirExprId>,
    pub is_meta: bool,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct TirArg {
    pub name: Option<String>,
    pub mode: lang_syntax::syntax::Mode,
    pub value: TirExprId,
}

#[derive(Clone, Debug)]
pub struct TirRecordField {
    pub name: String,
    pub value: TirExprId,
}

#[derive(Clone, Debug)]
pub struct TirRecordDefault {
    pub name: String,
    pub def: Option<DefinitionId>,
    pub default: Option<TirExprId>,
}

#[derive(Clone, Debug)]
pub struct TirHandler {
    pub is_ctl: bool,
    pub op_span: Span,
    pub op_def: Option<DefinitionId>,
    pub value: TirExprId,
    pub tail_resume_k: Option<DefinitionId>,
}

#[derive(Clone, Debug)]
pub enum TirCondItem {
    Expr(TirExprId),
    Let {
        mode: lang_syntax::syntax::Mode,
        pattern: TirPatId,
        value: TirExprId,
    },
}

#[derive(Clone, Debug)]
pub enum TirMatchArm {
    Case {
        pattern: TirPatId,
        guard: Option<Vec<TirCondItem>>,
        guard_span: Option<Span>,
        body: TirExprId,
    },
    MetaRecur {
        span: Span,
        arms: Vec<TirMatchArm>,
    },
    MetaIf {
        span: Span,
        cond_span: Span,
        yes: Vec<TirMatchArm>,
        no: Vec<TirMatchArm>,
    },
}

#[derive(Clone, Debug)]
pub enum TirGuardArm {
    Wildcard(TirExprId),
    Cond {
        cond: Vec<TirCondItem>,
        cond_span: Span,
        body: TirExprId,
    },
}

#[derive(Clone, Debug)]
pub struct TirRecurInit {
    pub iter_source: Option<TirInSource>,
    pub pattern: TirPatId,
    pub value: TirExprId,
}

#[derive(Clone, Debug)]
pub struct TirRecurArg {
    pub name: Option<String>,
    pub value: TirExprId,
}

#[derive(Clone, Debug)]
pub enum TirStringPart {
    Text(String),
    Interpolation(TirExprId),
}

#[derive(Clone, Debug)]
pub struct TirExprNode {
    pub kind: TirExpr,
    pub ty: Option<Ty>,
    pub span: Span,
    pub narrowing_depth: u8,
}

#[derive(Clone, Debug)]
pub enum TirExpr {
    Unit,
    Lit(Value),
    Path {
        def: Option<DefinitionId>,
        path_span: Span,
    },
    Block {
        stmts: Vec<TirStmtId>,
        helper_spans: Vec<Span>,
    },
    Closure {
        params: Vec<TirParam>,
        body: TirExprId,
    },
    Accessor(Vec<(bool, TirAccessorStep)>),
    Derive {
        base: TirExprId,
        draft_def: Option<DefinitionId>,
        body: TirExprId,
    },
    Unary {
        op: TirUnaryOp,
        value: TirExprId,
    },
    Transparent(TirExprId),
    Binary {
        op: TirBinaryOp,
        left: TirExprId,
        right: TirExprId,
        proved_small_shift: bool,
    },
    Assign {
        target: TirExprId,
        op: TirAssignOp,
        value: TirExprId,
        proved_small_shift: bool,
    },
    InRange {
        value: TirExprId,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    },
    InExpr {
        value: TirExprId,
        target: TirExprId,
    },
    Call {
        callee: TirExprId,
        args: Vec<TirArg>,
    },
    Wrap {
        args: Vec<TirExprId>,
    },
    If {
        is_meta: bool,
        cond: Vec<TirCondItem>,
        cond_span: Span,
        yes: TirExprId,
        no: Option<TirExprId>,
    },
    For {
        source: TirInSource,
        pattern: TirPatId,
        state: Option<Box<TirRecurInit>>,
        body: TirExprId,
        exit: Option<TirExprId>,
    },
    RecurLoop {
        inits: Vec<TirRecurInit>,
        body: TirExprId,
        exit: Option<TirExprId>,
    },
    MetaRecur {
        body: TirExprId,
    },
    RecurJump {
        args: Vec<TirRecurArg>,
    },
    Match {
        is_meta: bool,
        mode: lang_syntax::syntax::Mode,
        value: TirExprId,
        arms: Vec<TirMatchArm>,
    },
    GuardMatch {
        is_meta: bool,
        arms: Vec<TirGuardArm>,
    },
    Return(Option<TirExprId>),
    Break(Option<TirExprId>),
    Continue(Option<TirExprId>),
    TailJump {
        target: Option<DefinitionId>,
        target_span: Span,
        args: Vec<TirArg>,
    },
    Record {
        defaults_def: Option<DefinitionId>,
        fields: Vec<TirRecordField>,
        spread: Option<TirExprId>,
    },
    MappedRecord {
        defaults_def: Option<DefinitionId>,
        value: TirExprId,
    },
    MappedTuple {
        value: TirExprId,
    },
    Tuple(Vec<TirExprId>),
    Array(Vec<TirExprId>),
    ArrayComp {
        source: TirInSource,
        pattern: TirPatId,
        body: TirExprId,
        elem_is_f64: bool,
    },
    MapComp {
        source: TirInSource,
        pattern: TirPatId,
        key: TirExprId,
        value: TirExprId,
    },
    Map(Vec<(TirExprId, TirExprId)>),
    Range {
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    },
    Member {
        base: TirExprId,
        member: TirMember,
    },
    DynamicMember {
        args: Option<Vec<TirExprId>>,
    },
    Quote(Option<Ty>),
    Index {
        base: TirExprId,
        index: TirExprId,
    },
    Slice {
        base: TirExprId,
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    },
    Navigate {
        base: TirExprId,
        steps: Vec<TirNavStep>,
    },
    Interpolated(Vec<TirStringPart>),
    Unsupported,
}

#[derive(Clone, Debug)]
pub enum TirInSource {
    Range {
        start: TirExprId,
        end: TirExprId,
        inclusive: bool,
    },
    Array(TirExprId),
    FloatArray(TirExprId),
    Bytes(TirExprId),
    Map(TirExprId),
    Set(TirExprId),
}

#[derive(Clone, Debug)]
pub struct TirStmtNode {
    pub kind: TirStmt,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TirStmt {
    Expr(TirExprId),
    Binding {
        pattern: TirPatId,
        value: TirExprId,
        fallback: Option<TirExprId>,
        is_meta: bool,
    },
    Defer {
        expr: TirExprId,
        disarm_target: Option<DefinitionId>,
    },
    With(Vec<TirHandler>),
    WithCall {
        callee: DefinitionId,
        callee_span: Span,
        call_span: Span,
        args: Vec<TirArg>,
        try_span: Option<Span>,
        binding: Option<TirPatId>,
    },
    Noop,
}

#[derive(Clone, Debug)]
pub struct TirPatNode {
    pub kind: TirPat,
    pub ty: Option<Ty>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TirPat {
    Wildcard,
    Unit,
    Binding {
        def: Option<DefinitionId>,
        name: String,
    },
    Lit(Value),
    Wrap {
        before: Vec<TirPatId>,
        rest: Option<TirPatId>,
        after: Vec<TirPatId>,
    },
    Constructor {
        tag: String,
        is_unit_ctor: bool,
        is_unit_variant: bool,
        is_subset: bool,
        packed_tuple: bool,
        payload: Vec<TirPatId>,
    },
    DynamicConstructor {
        payload: Option<TirPatId>,
    },
    Tuple(Vec<TirPatId>),
    Slice {
        text: bool,
        before: Vec<TirPatId>,
        rest: Option<TirPatId>,
        after: Vec<TirPatId>,
        text_before: Option<String>,
        text_after: Option<String>,
    },
    Record {
        fields: Vec<(String, Option<DefinitionId>, Option<TirPatId>)>,
        rest_binding: Option<(Option<DefinitionId>, Span)>,
    },
    Or(Vec<TirPatId>),
    Subset {
        binding: TirPatId,
    },
    Range {
        start: Option<TirExprId>,
        end: Option<TirExprId>,
        inclusive: bool,
    },
    RangeBind {
        lo: Option<DefinitionId>,
        lo_name: String,
        hi: Option<DefinitionId>,
        hi_name: String,
        inclusive: bool,
    },
    Rest(Option<DefinitionId>),
}

#[derive(Clone, Debug)]
pub struct TirFn {
    pub name: String,
    pub span: Span,
    pub name_span: Span,
    pub params: Vec<TirParam>,
    pub body: Option<TirExprId>,
    pub captures: Vec<DefinitionId>,
    pub is_top_level: bool,
    pub is_with: bool,
}

#[derive(Clone, Debug)]
pub enum TirConst {
    Expr(TirExprId),
    Resource {
        kind: TirResourceKind,
        bytes: Arc<[u8]>,
    },
}

#[derive(Debug, Default)]
pub struct TirProgram {
    pub exprs: Vec<TirExprNode>,
    pub stmts: Vec<TirStmtNode>,
    pub pats: Vec<TirPatNode>,
    pub fns: HashMap<DefinitionId, TirFn>,
    pub consts: HashMap<DefinitionId, TirConst>,
    pub meta_consts: HashMap<DefinitionId, Value>,
    pub record_defaults: HashMap<DefinitionId, Vec<TirRecordDefault>>,
    pub boxed_vars: BTreeSet<DefinitionId>,
}

impl TirProgram {
    pub fn build(typed: &TypedProgram) -> Self {
        lower::build_tir(typed)
    }

    #[inline]
    pub fn expr(&self, id: TirExprId) -> &TirExprNode {
        self.exprs
            .get(id.0 as usize)
            .unwrap_or_else(|| lang_source::ice!("invalid TIR expr {:?}", id))
    }

    #[inline]
    pub fn stmt(&self, id: TirStmtId) -> &TirStmtNode {
        self.stmts
            .get(id.0 as usize)
            .unwrap_or_else(|| lang_source::ice!("invalid TIR stmt {:?}", id))
    }

    #[inline]
    pub fn pat(&self, id: TirPatId) -> &TirPatNode {
        self.pats
            .get(id.0 as usize)
            .unwrap_or_else(|| lang_source::ice!("invalid TIR pat {:?}", id))
    }

    #[inline]
    pub fn function(&self, id: DefinitionId) -> Option<&TirFn> {
        self.fns.get(&id)
    }

    #[inline]
    pub fn constant(&self, id: DefinitionId) -> Option<&TirConst> {
        self.consts.get(&id)
    }

    #[inline]
    pub fn record_defaults(&self, id: DefinitionId) -> Option<&[TirRecordDefault]> {
        self.record_defaults.get(&id).map(Vec::as_slice)
    }

    /// Splits a positional pattern slice into `(before, rest, after)` for tuple/ctor/wrap matching.
    pub fn slice_parts<'a>(
        &self,
        items: &'a [TirPatId],
    ) -> (&'a [TirPatId], Option<TirPatId>, &'a [TirPatId]) {
        if let Some(pos) = items
            .iter()
            .position(|&id| matches!(self.pat(id).kind, TirPat::Rest(_)))
        {
            (
                items.get(..pos).unwrap_or_default(),
                items.get(pos).copied(),
                items.get(pos + 1..).unwrap_or_default(),
            )
        } else {
            (items, None, &[])
        }
    }
}
