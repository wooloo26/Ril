mod captures;
mod check;
mod coverage;
pub(crate) mod dbm;
mod effects;
mod env;
mod eval;
mod expr;
mod forms;
mod inspect;
mod narrowing;
mod pattern;
pub(crate) mod proofs;
pub(crate) mod reception;
mod sct;
mod staging;
mod subst;
mod value;

use std::{
    collections::{BTreeMap, BTreeSet, HashMap, HashSet},
    fmt,
    sync::Arc,
};

use lang_hir::{DefinitionId, Program, ScopeId};
use lang_source::{diag::Diagnostic, span::Span};
use lang_syntax::syntax::{Mode, Visibility};

pub use pattern::text_slice_fragment;
pub use staging::MappedIterationOverlay;
pub use value::{LiteralError, Value, arithmetic, literal, render, render_preview, render_shape};

pub fn check(hir: Program, budget: Option<u64>) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check(hir, budget)
}

#[cfg(test)]
pub(crate) fn check_full_stdlib(
    hir: Program,
    budget: Option<u64>,
) -> Result<TypedProgram, Vec<Diagnostic>> {
    check::check_full_stdlib(hir, budget)
}

/// Partial typecheck for IDE/LSP use: returns the best-effort `TypedProgram`
/// alongside any type diagnostics.
pub fn check_partial(hir: Program, budget: Option<u64>) -> (TypedProgram, Vec<Diagnostic>) {
    check::check_partial(hir, budget)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoundExpr {
    Const(i128),
    Place(dbm::Place, i128),
    Len(dbm::Place, i128),
    EntryVal(dbm::Place, i128),
    EntryLen(dbm::Place, i128),
    Expr(lang_source::span::FileId, lang_syntax::syntax::ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueUnionMember {
    Literal(Value),
    IntRange {
        lo: Option<BoundExpr>,
        hi: Option<BoundExpr>,
        inclusive: bool,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProofAstArg {
    Expr(lang_syntax::syntax::ExprId),
    TypeFnRef(DefinitionId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoolSingletonPred {
    Has {
        container: dbm::Place,
        key: lang_syntax::syntax::ExprId,
    },
    Named {
        tf_id: DefinitionId,
        value_args: Vec<Option<ProofAstArg>>,
    },
    Expr(lang_syntax::syntax::ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FloatBound {
    Const(u64),
    Place(dbm::Place),
    Expr(lang_source::span::FileId, lang_syntax::syntax::ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TypeRefinement {
    IntRange {
        lo: Option<BoundExpr>,
        hi: Option<BoundExpr>,
        inclusive: bool,
    },
    FloatRange {
        lo: Option<FloatBound>,
        hi: Option<FloatBound>,
        inclusive: bool,
    },
    ArrayLen {
        lo: Option<BoundExpr>,
        hi: Option<BoundExpr>,
        inclusive: bool,
    },
    ValueUnion(Vec<ValueUnionMember>),
    SingletonExpr(BoundExpr),
    BoolSingleton {
        file: lang_source::span::FileId,
        pred: BoolSingletonPred,
    },
    NamedGuard {
        tf_id: DefinitionId,
        file: lang_source::span::FileId,
        value_args: Vec<Option<ProofAstArg>>,
        span: Span,
    },
    ExprGuard {
        file: lang_source::span::FileId,
        expr: lang_syntax::syntax::ExprId,
        span: Span,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ty {
    Unit,
    Bool,
    Int,
    F64,
    Str,
    Bytes,
    Never,
    Infer(u32),
    Unknown,
    Param(DefinitionId),
    Projection(Box<Ty>, DefinitionId),
    Adt(Arc<Adt>),
    Tuple(Vec<Member>),
    Record(BTreeMap<String, Member>, bool),
    Array(Box<Member>),
    Map(Box<Ty>, Box<Member>),
    Callable(Arc<Callable>),
    TypeFn { params: Vec<Ty>, result: Box<Ty> },
    TypeValue(Option<Box<Ty>>),
    Domain(Vec<Ty>),
    Draft(Box<Ty>),
    Literal(Value),
    Refined(Box<Ty>, Vec<TypeRefinement>),
}

impl Ty {
    pub fn literal_base(value: &Value) -> Self {
        match value {
            Value::Bool(_) => Self::Bool,
            Value::Int(_) => Self::Int,
            Value::Str(_) => Self::Str,
            Value::Bytes(_) => Self::Bytes,
            Value::F64(_) => Self::F64,
            Value::Unit => Self::Unit,
            _ => Self::Unknown,
        }
    }

    pub fn base_ty(&self) -> &Self {
        match self {
            Self::Refined(base, _) => base.base_ty(),
            _ => self,
        }
    }

    pub fn refinements(&self) -> &[TypeRefinement] {
        match self {
            Self::Refined(_, refs) => refs.as_slice(),
            _ => &[],
        }
    }

    pub fn with_refinement(base: Self, pred: TypeRefinement) -> Self {
        match base {
            Self::Refined(inner, mut refs) => {
                refs.push(pred);
                Self::Refined(inner, refs)
            }
            other => Self::Refined(Box::new(other), vec![pred]),
        }
    }

    pub fn with_refinements(base: Self, extra: Vec<TypeRefinement>) -> Self {
        if extra.is_empty() {
            return base;
        }
        match base {
            Self::Refined(inner, mut refs) => {
                refs.extend(extra);
                Self::Refined(inner, refs)
            }
            other => Self::Refined(Box::new(other), extra),
        }
    }

    /// Recursively strips all first-class refinements, ranges, sized lengths, and value singletons,
    /// producing the runtime/ABI-erased base type used for MIR, codegen, and `.rili` `Export.shape`.
    pub fn erased_base(&self) -> Self {
        match self {
            Self::Literal(v) => Self::literal_base(v),
            Self::Refined(base, _) => base.erased_base(),
            Self::Array(m) => Self::Array(Box::new(Member {
                ty: m.ty.erased_base(),
                mode: m.mode,
            })),
            Self::Map(k, v) => Self::Map(
                Box::new(k.erased_base()),
                Box::new(Member {
                    ty: v.ty.erased_base(),
                    mode: v.mode,
                }),
            ),
            Self::Tuple(items) => Self::Tuple(
                items
                    .iter()
                    .map(|m| Member {
                        ty: m.ty.erased_base(),
                        mode: m.mode,
                    })
                    .collect(),
            ),
            Self::Record(fields, open) => Self::Record(
                fields
                    .iter()
                    .map(|(k, m)| {
                        (
                            k.clone(),
                            Member {
                                ty: m.ty.erased_base(),
                                mode: m.mode,
                            },
                        )
                    })
                    .collect(),
                *open,
            ),
            Self::Adt(adt) => Self::Adt(Arc::new(Adt {
                arguments: adt
                    .arguments
                    .iter()
                    .map(|arg| match arg {
                        GenericValue::Type(t) => GenericValue::Type(t.erased_base()),
                        other => other.clone(),
                    })
                    .collect(),
                ..(**adt).clone()
            })),
            Self::Callable(sig) => {
                let mut erased = (**sig).clone();
                for p in &mut erased.parameters {
                    p.ty = p.ty.erased_base();
                }
                erased.result = erased.result.erased_base();
                Self::Callable(Arc::new(erased))
            }
            Self::Draft(inner) => Self::Draft(Box::new(inner.erased_base())),
            Self::TypeFn { params, result } => Self::TypeFn {
                params: params.iter().map(Self::erased_base).collect(),
                result: Box::new(result.erased_base()),
            },
            Self::TypeValue(inner) => {
                Self::TypeValue(inner.as_ref().map(|t| Box::new(t.erased_base())))
            }
            Self::Domain(items) => Self::Domain(items.iter().map(Self::erased_base).collect()),
            Self::Projection(inner, id) => Self::Projection(Box::new(inner.erased_base()), *id),
            other => other.clone(),
        }
    }

    pub fn erased_base_display(&self, hir: &Program) -> String {
        self.erased_base().qualified_display(hir).to_string()
    }

    pub(crate) fn make_domain(hir: &Program, members: Vec<Ty>) -> Self {
        let mut flat = Vec::new();
        fn push_flat(out: &mut Vec<Ty>, ty: Ty) {
            match ty {
                Ty::Domain(inner) => {
                    for m in inner {
                        push_flat(out, m);
                    }
                }
                Ty::Never => {}
                other => out.push(other),
            }
        }
        for m in members {
            push_flat(&mut flat, m);
        }
        let mut keyed: Vec<(String, Ty)> = flat
            .into_iter()
            .map(|ty| (ty.qualified_display(hir).to_string(), ty))
            .collect();
        keyed.sort_by(|a, b| a.0.cmp(&b.0));
        let mut unique: Vec<Ty> = Vec::with_capacity(keyed.len());
        for (_, ty) in keyed {
            if !unique.contains(&ty) {
                unique.push(ty);
            }
        }
        match unique.len() {
            0 => Self::Never,
            1 => unique.pop().unwrap_or(Self::Never),
            _ => Self::Domain(unique),
        }
    }
    pub(super) fn has_via_members(&self) -> bool {
        let has_via = |item: &Member| item.mode.mode == Mode::Via || item.ty.has_via_members();
        match self {
            Self::Refined(base, _) => base.has_via_members(),
            Self::Array(member) | Self::Map(_, member) => has_via(member),
            Self::Tuple(members) => members.iter().any(has_via),
            Self::Record(fields, _) => fields.values().any(has_via),
            _ => false,
        }
    }

    pub(super) fn contains_live_member_schema(&self) -> bool {
        let is_live = |item: &Member| {
            item.mode.variable
                || item.mode.mode != Mode::Plain
                || item.ty.contains_live_member_schema()
        };
        match self {
            Self::Refined(base, _) => base.contains_live_member_schema(),
            Self::Array(member) | Self::Map(_, member) => is_live(member),
            Self::Tuple(members) => members.iter().any(is_live),
            Self::Record(fields, _) => fields.values().any(is_live),
            Self::Draft(_) => true,
            _ => false,
        }
    }

    pub(super) fn contains_shared_member_schema(&self) -> bool {
        let is_s = |item: &Member| {
            matches!(item.mode.mode, Mode::Shared | Mode::Via)
                || item.ty.contains_shared_member_schema()
        };
        match self {
            Self::Refined(base, _) => base.contains_shared_member_schema(),
            Self::Array(member) | Self::Map(_, member) => is_s(member),
            Self::Tuple(members) => members.iter().any(is_s),
            Self::Record(fields, _) => fields.values().any(is_s),
            _ => false,
        }
    }

    pub fn contains_type_value(&self) -> bool {
        match self {
            Self::TypeValue(_) => true,
            Self::Refined(base, _) => base.contains_type_value(),
            Self::Array(item) => item.ty.contains_type_value(),
            Self::Map(key, item) => key.contains_type_value() || item.ty.contains_type_value(),
            Self::Tuple(items) => items.iter().any(|m| m.ty.contains_type_value()),
            Self::Record(items, _) => items.values().any(|m| m.ty.contains_type_value()),
            Self::Projection(inner, _) | Self::Draft(inner) => inner.contains_type_value(),
            Self::Adt(adt) => adt
                .arguments
                .iter()
                .any(|arg| matches!(arg, GenericValue::Type(ty) if ty.contains_type_value())),
            Self::Callable(sig) => {
                sig.result.contains_type_value()
                    || sig.parameters.iter().any(|p| p.ty.contains_type_value())
            }
            Self::TypeFn { params, result } => {
                result.contains_type_value() || params.iter().any(Self::contains_type_value)
            }
            _ => false,
        }
    }

    pub fn contains_type_fn(&self) -> bool {
        match self {
            Self::TypeFn { .. } => true,
            Self::Refined(base, _) => base.contains_type_fn(),
            Self::Array(item) => item.ty.contains_type_fn(),
            Self::Map(key, item) => key.contains_type_fn() || item.ty.contains_type_fn(),
            Self::Tuple(items) => items.iter().any(|m| m.ty.contains_type_fn()),
            Self::Record(items, _) => items.values().any(|m| m.ty.contains_type_fn()),
            Self::Projection(inner, _) | Self::Draft(inner) => inner.contains_type_fn(),
            Self::TypeValue(Some(inner)) => inner.contains_type_fn(),
            Self::Domain(items) => items.iter().any(Self::contains_type_fn),
            Self::Adt(adt) => adt
                .arguments
                .iter()
                .any(|arg| matches!(arg, GenericValue::Type(ty) if ty.contains_type_fn())),
            Self::Callable(sig) => {
                sig.result.contains_type_fn()
                    || sig.parameters.iter().any(|p| p.ty.contains_type_fn())
            }
            _ => false,
        }
    }

    pub fn is_primitive_value(&self) -> bool {
        match self {
            Self::Refined(base, _) => base.is_primitive_value(),
            Self::Literal(_) => true,
            Self::Unit
            | Self::Bool
            | Self::Int
            | Self::F64
            | Self::Str
            | Self::Bytes
            | Self::Never => true,
            _ => false,
        }
    }

    pub fn as_option(&self, hir: &Program) -> Option<&Ty> {
        if let Self::Refined(base, _) = self {
            return base.as_option(hir);
        }
        if let Self::Adt(adt) = self
            && hir.std_type(adt.definition) == Some(lang_hir::StdType::Option)
            && let [GenericValue::Type(inner)] = adt.arguments.as_slice()
        {
            Some(inner)
        } else {
            None
        }
    }

    pub fn is_option(&self, hir: &Program) -> bool {
        self.as_option(hir).is_some()
    }

    pub fn as_result(&self, hir: &Program) -> Option<(&Ty, &Ty)> {
        if let Self::Refined(base, _) = self {
            return base.as_result(hir);
        }
        if let Self::Adt(adt) = self
            && hir.std_type(adt.definition) == Some(lang_hir::StdType::Result)
            && let [GenericValue::Type(ok), GenericValue::Type(err)] = adt.arguments.as_slice()
        {
            Some((ok, err))
        } else {
            None
        }
    }

    pub fn is_result(&self, hir: &Program) -> bool {
        self.as_result(hir).is_some()
    }

    pub fn as_set(&self, hir: &Program) -> Option<&Ty> {
        if let Self::Refined(base, _) = self {
            return base.as_set(hir);
        }
        if let Self::Adt(adt) = self
            && hir.std_type(adt.definition) == Some(lang_hir::StdType::Set)
            && let [GenericValue::Type(elem)] = adt.arguments.as_slice()
        {
            Some(elem)
        } else {
            None
        }
    }

    pub fn is_set(&self, hir: &Program) -> bool {
        self.as_set(hir).is_some()
    }

    fn has_unresolved_static_type(&self) -> bool {
        let mut unresolved = false;
        check::transform(self, &mut |ty| {
            if matches!(ty, Self::Param(_) | Self::Projection(..) | Self::Infer(_)) {
                unresolved = true;
            }
            None
        });
        unresolved
    }

    pub fn specialize(&self, arguments: &BTreeMap<DefinitionId, Ty>) -> Self {
        if arguments.is_empty() {
            return self.clone();
        }
        check::transform(self, &mut |ty| match ty {
            Self::Param(id) => arguments.get(id).cloned(),
            _ => None,
        })
    }

    pub fn contains_writable_member_schema(&self) -> bool {
        let mut found = false;
        check::transform(self, &mut |ty| {
            match ty {
                Ty::Array(m) | Ty::Map(_, m) => {
                    if m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared) {
                        found = true;
                    }
                }
                Ty::Tuple(ms) => {
                    if ms
                        .iter()
                        .any(|m| m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared))
                    {
                        found = true;
                    }
                }
                Ty::Record(fields, _)
                    if fields.values().any(|m| {
                        m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared)
                    }) =>
                {
                    found = true;
                }
                _ => {}
            }
            None
        });
        found
    }

    pub fn display<'a>(&'a self, hir: &'a Program) -> Display<'a> {
        Display {
            ty: self,
            hir,
            qualified: false,
        }
    }

    pub fn qualified_display<'a>(&'a self, hir: &'a Program) -> Display<'a> {
        Display {
            ty: self,
            hir,
            qualified: true,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Adt {
    pub definition: DefinitionId,
    pub kind: AdtKind,
    pub pkg_opaque: bool,
    pub is_linear: bool,
    pub defining_scope: ScopeId,
    pub visibility: Visibility,
    pub arguments: Vec<GenericValue>,
}

impl Adt {
    pub fn is_opaque(&self) -> bool {
        matches!(self.kind, AdtKind::Opaque | AdtKind::OpaqueSum)
    }

    pub fn is_transparent_in(&self, hir: &Program, scope: ScopeId) -> bool {
        if !self.is_opaque() {
            return true;
        }
        self.defining_scope == scope
            || (self.pkg_opaque && hir.same_package(self.defining_scope, scope))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdtKind {
    Nominal,
    Opaque,
    Sum,
    OpaqueSum,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EffectRow {
    pub concrete: Vec<String>,
    pub vars: Vec<DefinitionId>,
    pub infers: Vec<usize>,
    pub open: bool,
    pub direct_open: bool,
}

impl EffectRow {
    pub fn infer(id: usize) -> Self {
        Self {
            infers: vec![id],
            ..Self::default()
        }
    }

    pub fn is_empty(&self) -> bool {
        self.concrete.is_empty()
            && self.vars.is_empty()
            && self.infers.is_empty()
            && !self.open
            && !self.direct_open
    }

    pub fn merge(&mut self, other: &Self) {
        for eff in &other.concrete {
            if !self.concrete.contains(eff) {
                self.concrete.push(eff.clone());
            }
        }
        for &v in &other.vars {
            if !self.vars.contains(&v) {
                self.vars.push(v);
            }
        }
        for &i in &other.infers {
            if !self.infers.contains(&i) {
                self.infers.push(i);
            }
        }
        self.open |= other.open;
        self.direct_open |= other.direct_open;
        self.concrete.sort();
        self.vars.sort();
        self.infers.sort();
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum GenericValue {
    Type(Ty),
    Data(Value),
    Effects(EffectRow),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Member {
    pub mode: MemberMode,
    pub ty: Ty,
}

impl Member {
    pub const fn plain(ty: Ty) -> Self {
        Self {
            mode: MemberMode::PLAIN,
            ty,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct MemberMode {
    pub variable: bool,
    pub mode: Mode,
}

impl MemberMode {
    pub const PLAIN: Self = Self {
        variable: false,
        mode: Mode::Plain,
    };
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Parameter {
    pub label: Option<String>,
    pub mode: Mode,
    pub ty: Ty,
    pub optional: bool,
    pub is_meta: bool,
}

pub(crate) fn nested_type_argument(outer: &Adt, inner: &Adt) -> bool {
    // A finite type argument may use the same constructor. Following
    // that argument is distinct from expanding a recursive definition.
    outer.arguments.iter().any(|argument| {
        let GenericValue::Type(ty) = argument else {
            return false;
        };
        let mut nested = false;
        check::transform(ty, &mut |part| {
            nested |= matches!(part, Ty::Adt(application) if application.as_ref() == inner);
            None
        });
        nested
    })
}

impl Parameter {
    pub(crate) fn callable_mode_with(&self, is_value: bool) -> Mode {
        if self.mode == Mode::Via && is_value {
            Mode::Plain
        } else {
            self.mode
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Callable {
    pub is_ctl: bool,
    pub parameters: Vec<Parameter>,
    pub result: Ty,
    pub result_mode: Mode,
    pub effects: Vec<String>,
    pub effect_vars: Vec<DefinitionId>,
    pub effect_infers: Vec<usize>,
    pub open_effects: bool,
    pub direct_open_effects: bool,
    pub state: Vec<String>,
    pub open_state: bool,
    pub preconditions: Vec<proofs::ExportProof>,
    pub postconditions: Vec<proofs::ExportProof>,
}

impl Callable {
    pub(super) fn has_via_inputs(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.mode == Mode::Via || param.ty.has_via_members())
    }

    pub fn has_open_effect_param(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.ty.contains_any_open_effect_callable())
    }

    pub fn has_unrestricted_open_effect_param(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.ty.contains_open_effect_callable())
    }

    pub fn has_direct_open_effect_param(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.ty.contains_direct_open_effect_callable())
    }

    pub fn has_open_effect_or_state_param(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.ty.contains_open_effect_or_state_callable())
    }
}

impl Ty {
    pub fn contains_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.open_effects)
    }

    pub fn contains_direct_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.direct_open_effects)
    }

    pub fn contains_any_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.open_effects || c.direct_open_effects)
    }

    pub fn contains_open_effect_or_state_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.open_effects || c.direct_open_effects || c.open_state)
    }

    fn any_nested_callable(&self, pred: &impl Fn(&Callable) -> bool) -> bool {
        match self {
            Ty::Callable(c) => {
                pred(c)
                    || c.parameters.iter().any(|p| p.ty.any_nested_callable(pred))
                    || c.result.any_nested_callable(pred)
            }
            Ty::Tuple(items) => items.iter().any(|m| m.ty.any_nested_callable(pred)),
            Ty::Record(fields, _) => fields.values().any(|m| m.ty.any_nested_callable(pred)),
            Ty::Array(m) => m.ty.any_nested_callable(pred),
            Ty::Map(k, v) => k.any_nested_callable(pred) || v.ty.any_nested_callable(pred),
            Ty::Refined(base, _) => base.any_nested_callable(pred),
            Ty::Draft(inner) => inner.any_nested_callable(pred),
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                GenericValue::Type(t) => t.any_nested_callable(pred),
                _ => false,
            }),
            _ => false,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NarrowDropCause {
    OverlappingWrite,
    OpenStateCall,
    AliasingMut,
}

impl NarrowDropCause {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::OverlappingWrite => "overlapping_write",
            Self::OpenStateCall => "open_state_call",
            Self::AliasingMut => "aliasing_mut",
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NarrowDrop {
    pub span: Span,
    pub path: String,
    pub cause: NarrowDropCause,
}

/// Compile-time staging plans, static evaluation caches, and meta-branch decisions.
#[derive(Default)]
pub struct StagingTables {
    pub static_values: HashMap<Span, Value>,
    pub(in crate::ty) meta_calls: HashMap<Span, staging::MetaCall>,
    pub(in crate::ty) static_folds: HashMap<Span, staging::StaticFold>,
    pub(in crate::ty) static_conditions: HashMap<Span, staging::StaticCondition>,
    pub(in crate::ty) static_matches: HashMap<Span, staging::StaticMatch>,
    pub(in crate::ty) static_mapped: HashMap<Span, staging::StaticMapped>,
    pub concrete_mapped: HashMap<Span, Vec<Value>>,
    pub(in crate::ty) static_dynamic_members: HashMap<Span, staging::StaticDynamicMember>,
    pub concrete_dynamic_tags: HashMap<Span, String>,
    pub concrete_dynamic_targets: HashMap<Span, DefinitionId>,
    pub(in crate::ty) static_generic_wraps: HashMap<Span, staging::StaticGenericWrap>,
    pub(in crate::ty) static_sum_dispatches: HashMap<Span, staging::StaticSumDispatch>,
    pub concrete_sum_dispatches: HashMap<Span, Vec<(String, usize)>>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
    pub unreachable_match_arms: Vec<Span>,
    pub(in crate::ty) static_generic_arguments: HashMap<Span, HashMap<DefinitionId, GenericValue>>,
    pub(in crate::ty) static_budget: u64,
    pub meta_parameters: HashSet<DefinitionId>,
}

/// Static proof, narrowing, termination, and exported proof facts.
#[derive(Default)]
pub struct ProofTables {
    pub narrowings: HashMap<Span, usize>,
    pub narrow_drops: Vec<NarrowDrop>,
    pub proved_ops: HashSet<Span>,
    pub proved_small_shifts: HashSet<Span>,
    pub proved_checked_ops: HashSet<Span>,
    pub proved_conditions: HashMap<Span, bool>,
    pub proved_terminating_loops: HashSet<Span>,
    pub zero_jump_loops: HashSet<Span>,
    pub recur_varying_outer: HashMap<Span, HashSet<Span>>,
    pub drained_containers: HashMap<Span, Vec<Span>>,
    pub proved_terminating_fns: HashSet<DefinitionId>,
    pub(crate) exported_param_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub(crate) exported_return_proofs: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
    pub(crate) exported_type_invariants: BTreeMap<DefinitionId, Vec<proofs::ExportProof>>,
}

/// Resolved effect instances, operations, and polymorphic effect applications.
#[derive(Default)]
pub(crate) struct EffectTables {
    pub(crate) effect_instances: BTreeMap<String, effects::Instance>,
    pub(crate) operation_effects: HashMap<Span, String>,
    pub(crate) operation_instances: HashMap<Span, effects::Instance>,
    pub(crate) effect_applications: HashMap<Span, Vec<String>>,
    pub(crate) effect_var_applications: HashMap<Span, Vec<DefinitionId>>,
}

/// Nominal/sum/record ADT layout tables.
#[derive(Default)]
pub struct AdtTables {
    pub(super) nominal_layouts: HashMap<DefinitionId, Ty>,
    pub(super) sum_variant_payloads: HashMap<DefinitionId, BTreeMap<String, Vec<Ty>>>,
    pub sum_must_consume: HashSet<DefinitionId>,
    pub(super) record_adts: HashSet<DefinitionId>,
}

/// Cross-package `.rili` imported metadata attached after type checking.
#[derive(Default)]
pub struct ImportedTables {
    pub functions: BTreeMap<DefinitionId, crate::iface::Export>,
    pub behaviors: BTreeMap<DefinitionId, crate::behavior::BehaviorSummary>,
    pub must_consume: HashSet<DefinitionId>,
    pub must_consume_params: HashMap<DefinitionId, Vec<usize>>,
}

pub struct TypedProgram {
    pub hir: Program,
    pub types: HashMap<Span, Ty>,
    pub type_arguments: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub bindings: HashMap<DefinitionId, Ty>,
    pub callables: BTreeMap<DefinitionId, Arc<Callable>>,
    pub navigation_values: HashMap<Span, Ty>,
    pub(crate) propagation_inputs: HashMap<Span, Ty>,
    pub subset_tags: HashMap<Span, Vec<String>>,
    pub subset_types: HashMap<Span, Ty>,
    pub tuple_payloads: HashMap<Span, usize>,
    pub(crate) receptions: HashMap<Span, Vec<reception::Adjustment>>,
    pub boxed_var_captures: BTreeSet<DefinitionId>,
    inspection_scopes: HashMap<Span, ScopeId>,
    pub staging: StagingTables,
    pub proofs: ProofTables,
    pub(crate) effects: EffectTables,
    pub adts: AdtTables,
    pub imported: ImportedTables,
}

impl TypedProgram {
    pub(super) fn empty(hir: Program) -> Self {
        Self {
            hir,
            types: HashMap::new(),
            type_arguments: HashMap::new(),
            bindings: HashMap::new(),
            callables: BTreeMap::new(),
            navigation_values: HashMap::new(),
            propagation_inputs: HashMap::new(),
            subset_tags: HashMap::new(),
            subset_types: HashMap::new(),
            tuple_payloads: HashMap::new(),
            receptions: HashMap::new(),
            boxed_var_captures: BTreeSet::new(),
            inspection_scopes: HashMap::new(),
            staging: StagingTables::default(),
            proofs: ProofTables::default(),
            effects: EffectTables::default(),
            adts: AdtTables::default(),
            imported: ImportedTables::default(),
        }
    }
    pub fn has_type_invariants(&self, def_id: DefinitionId) -> bool {
        let def = self.hir.definition(def_id);
        let Some(stmt) = def.stmt else {
            return false;
        };
        let ast = &self.hir.file(def.name.span.file).ast;
        let has_guards = matches!(
            &ast.stmt(stmt).value.kind,
            lang_syntax::syntax::StmtKind::Type(decl) if !decl.guards.is_empty()
        );
        has_guards
            || self
                .adts
                .nominal_layouts
                .get(&def_id)
                .is_some_and(|rep| matches!(rep, Ty::Refined(..) | Ty::Literal(_)))
    }

    pub fn inspection_scope(&self, span: Span) -> Option<ScopeId> {
        self.inspection_scopes.get(&span).copied()
    }

    pub fn is_nominal_record(&self, id: DefinitionId) -> bool {
        self.adts.record_adts.contains(&id)
    }

    pub fn unwrap_wrapper(&self, ty: &Ty) -> Ty {
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &cur {
            if !matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return Ty::Unit;
            }
            let Some(rep) = self.nominal_layout(adt) else {
                break;
            };
            cur = rep;
        }
        cur
    }

    pub fn is_value(&self, ty: &Ty) -> bool {
        self.unwrap_wrapper(ty).is_primitive_value()
    }

    pub fn is_shared_object(&self, ty: &Ty) -> Option<bool> {
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        loop {
            match &cur {
                Ty::Refined(base, _) => {
                    cur = (**base).clone();
                }
                Ty::Literal(_)
                | Ty::Unit
                | Ty::Bool
                | Ty::Int
                | Ty::F64
                | Ty::Str
                | Ty::Bytes
                | Ty::Never
                | Ty::Callable(_)
                | Ty::TypeFn { .. }
                | Ty::Draft(_)
                | Ty::TypeValue(_) => return Some(false),
                Ty::Param(_) | Ty::Infer(_) | Ty::Projection(..) | Ty::Unknown | Ty::Domain(_) => {
                    return None;
                }
                Ty::Record(..) | Ty::Array(_) | Ty::Map(..) => return Some(true),
                Ty::Tuple(items) => return Some(!items.is_empty()),
                Ty::Adt(adt) => match adt.kind {
                    AdtKind::Sum | AdtKind::OpaqueSum => return Some(true),
                    AdtKind::Nominal | AdtKind::Opaque => {
                        if self.hir.unit_constructor(adt.definition) {
                            return Some(false);
                        }
                        if active
                            .iter()
                            .rev()
                            .find(|outer| outer.definition == adt.definition)
                            .is_some_and(|outer| !nested_type_argument(outer, adt))
                        {
                            return None;
                        }
                        active.push(Arc::clone(adt));
                        let rep = self.nominal_layout(adt)?;
                        cur = rep;
                    }
                },
            }
        }
    }

    pub fn is_ctl_ty(&self, ty: &Ty) -> bool {
        matches!(self.unwrap_wrapper(ty), Ty::Callable(c) if c.is_ctl)
    }

    pub fn is_linear_root(&self, ty: &Ty) -> bool {
        if self.is_ctl_ty(ty) {
            return true;
        }
        let mut cur = ty.clone();
        let mut active: Vec<Arc<Adt>> = Vec::new();
        while let Ty::Adt(adt) = &cur {
            if adt.is_linear || self.imported.must_consume.contains(&adt.definition) {
                return true;
            }
            if !matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                break;
            }
            if active
                .iter()
                .rev()
                .find(|outer| outer.definition == adt.definition)
                .is_some_and(|outer| !nested_type_argument(outer, adt))
            {
                break;
            }
            active.push(Arc::clone(adt));
            if self.hir.unit_constructor(adt.definition) {
                return false;
            }
            let Some(rep) = self.nominal_layout(adt) else {
                break;
            };
            cur = rep;
        }
        false
    }

    pub fn collect_type_params(&self, ty: &Ty, out: &mut std::collections::BTreeSet<DefinitionId>) {
        self.collect_type_params_inner(ty, out, &mut HashSet::new());
    }

    fn collect_type_params_inner(
        &self,
        ty: &Ty,
        out: &mut std::collections::BTreeSet<DefinitionId>,
        seen: &mut HashSet<DefinitionId>,
    ) {
        match ty {
            Ty::Param(id) => {
                out.insert(*id);
            }
            Ty::Array(item) => self.collect_type_params_inner(&item.ty, out, seen),
            Ty::Map(k, v) => {
                self.collect_type_params_inner(k, out, seen);
                self.collect_type_params_inner(&v.ty, out, seen);
            }
            Ty::Tuple(items) => {
                for item in items {
                    self.collect_type_params_inner(&item.ty, out, seen);
                }
            }
            Ty::Record(fields, _) => {
                for field in fields.values() {
                    self.collect_type_params_inner(&field.ty, out, seen);
                }
            }
            Ty::Draft(inner) => self.collect_type_params_inner(inner, out, seen),
            Ty::Callable(c) => {
                for p in &c.parameters {
                    self.collect_type_params_inner(&p.ty, out, seen);
                }
                self.collect_type_params_inner(&c.result, out, seen);
            }
            Ty::Adt(adt) => {
                for arg in &adt.arguments {
                    if let GenericValue::Type(inner) = arg {
                        self.collect_type_params_inner(inner, out, seen);
                    }
                }
                if seen.insert(adt.definition) {
                    if let Some(rep) = self.nominal_layout(adt) {
                        self.collect_type_params_inner(&rep, out, seen);
                    }
                    seen.remove(&adt.definition);
                }
            }
            _ => {}
        }
    }

    pub fn is_must_consume(&self, ty: &Ty) -> bool {
        self.is_must_consume_inner(ty, &mut Vec::new())
    }

    pub(crate) fn type_param_in_must_consume_position(
        &self,
        ty: &Ty,
        target: DefinitionId,
    ) -> bool {
        fn walk(
            program: &TypedProgram,
            ty: &Ty,
            target: DefinitionId,
            active: &mut Vec<Arc<Adt>>,
        ) -> bool {
            match ty {
                Ty::Param(id) => *id == target,
                Ty::Callable(_) => false,
                Ty::Array(item) => walk(program, &item.ty, target, active),
                Ty::Map(k, v) => {
                    walk(program, k, target, active) || walk(program, &v.ty, target, active)
                }
                Ty::Tuple(items) => items.iter().any(|m| walk(program, &m.ty, target, active)),
                Ty::Record(fields, _) => fields
                    .values()
                    .any(|m| walk(program, &m.ty, target, active)),
                Ty::Adt(adt) => {
                    if active
                        .iter()
                        .rev()
                        .find(|outer| outer.definition == adt.definition)
                        .is_some_and(|outer| !nested_type_argument(outer, adt))
                    {
                        return false;
                    }
                    active.push(Arc::clone(adt));
                    let res = if let Some(indices) =
                        program.imported.must_consume_params.get(&adt.definition)
                    {
                        indices.iter().any(|&i| {
                            matches!(
                                adt.arguments.get(i),
                                Some(GenericValue::Type(inner)) if walk(program, inner, target, active)
                            )
                        })
                    } else if matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                        program
                            .nominal_layout(adt)
                            .is_some_and(|rep| walk(program, &rep, target, active))
                    } else if let Some(payloads) = program.sum_variant_payloads_instantiated(adt) {
                        payloads
                            .iter()
                            .any(|payload| walk(program, payload, target, active))
                    } else {
                        false
                    };
                    active.pop();
                    res
                }
                _ => false,
            }
        }
        walk(self, ty, target, &mut Vec::new())
    }

    fn is_must_consume_inner(&self, ty: &Ty, active: &mut Vec<Arc<Adt>>) -> bool {
        match ty {
            Ty::Callable(c) => c.is_ctl,
            Ty::Adt(adt) => {
                if adt.is_linear
                    || self.imported.must_consume.contains(&adt.definition)
                    || self.adts.sum_must_consume.contains(&adt.definition)
                {
                    return true;
                }
                if active
                    .iter()
                    .rev()
                    .find(|outer| outer.definition == adt.definition)
                    .is_some_and(|outer| !nested_type_argument(outer, adt))
                {
                    return false;
                }
                active.push(Arc::clone(adt));
                let result = if let Some(indices) =
                    self.imported.must_consume_params.get(&adt.definition)
                {
                    indices.iter().any(|&i| {
                            matches!(
                                adt.arguments.get(i),
                                Some(GenericValue::Type(inner)) if self.is_must_consume_inner(inner, active)
                            )
                        })
                } else if matches!(adt.kind, AdtKind::Nominal | AdtKind::Opaque) {
                    self.nominal_layout(adt)
                        .is_some_and(|rep| self.is_must_consume_inner(&rep, active))
                } else if let Some(payloads) = self.sum_variant_payloads_instantiated(adt) {
                    payloads
                        .iter()
                        .any(|payload| self.is_must_consume_inner(payload, active))
                } else {
                    false
                };
                active.pop();
                result
            }
            Ty::Refined(base, _) => self.is_must_consume_inner(base, active),
            Ty::Array(item) => self.is_must_consume_inner(&item.ty, active),
            Ty::Map(key, item) => {
                self.is_must_consume_inner(key, active)
                    || self.is_must_consume_inner(&item.ty, active)
            }
            Ty::Tuple(items) => items
                .iter()
                .any(|item| self.is_must_consume_inner(&item.ty, active)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|item| self.is_must_consume_inner(&item.ty, active)),
            _ => false,
        }
    }

    pub fn sum_variants_instantiated(&self, adt: &Adt) -> Option<BTreeMap<String, Vec<Ty>>> {
        let variants = self.adts.sum_variant_payloads.get(&adt.definition)?;
        let definition = self.hir.definition(adt.definition);
        let ast = &self.hir.file(definition.name.span.file).ast;
        let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let arguments = decl
            .generics
            .iter()
            .zip(&adt.arguments)
            .filter_map(|(param, value)| {
                let id = self.hir.resolve(param.name.span)?.definition()?;
                Some((id, value.clone()))
            })
            .collect();
        Some(
            variants
                .iter()
                .map(|(name, payloads)| {
                    (
                        name.clone(),
                        payloads
                            .iter()
                            .map(|ty| check::substitute(ty, &arguments))
                            .collect(),
                    )
                })
                .collect(),
        )
    }

    pub fn sum_variant_payloads_instantiated(&self, adt: &Adt) -> Option<Vec<Ty>> {
        Some(
            self.sum_variants_instantiated(adt)?
                .into_values()
                .flatten()
                .collect(),
        )
    }

    pub(crate) fn parameter_callable_mode(&self, param: &Parameter) -> Mode {
        let is_value = self.is_value(&param.ty)
            && !(self.is_linear_root(&param.ty) && !self.is_ctl_ty(&param.ty));
        param.callable_mode_with(is_value)
    }

    pub fn nominal_layout(&self, adt: &Adt) -> Option<Ty> {
        let layout = self.adts.nominal_layouts.get(&adt.definition)?;
        let definition = self.hir.definition(adt.definition);
        let ast = &self.hir.file(definition.name.span.file).ast;
        let lang_syntax::syntax::StmtKind::Type(decl) = &ast.stmt(definition.stmt?).value.kind
        else {
            return None;
        };
        let arguments = decl
            .generics
            .iter()
            .zip(&adt.arguments)
            .filter_map(|(parameter, argument)| {
                match (self.hir.resolve(parameter.name.span), argument) {
                    (Some(lang_hir::Resolution::Definition(id)), GenericValue::Type(ty)) => {
                        Some((id, ty.clone()))
                    }
                    _ => None,
                }
            })
            .collect();
        Some(layout.specialize(&arguments))
    }

    pub fn effect_definition(&self, label: &str) -> Option<DefinitionId> {
        self.effects
            .effect_instances
            .get(label)
            .map(|instance| instance.definition)
            .or_else(|| self.hir.effect_by_label(label))
    }

    pub fn effect_has_ctl(&self, label: &str) -> bool {
        self.effect_definition(label)
            .is_some_and(|id| self.hir.effect_has_ctl(id))
    }

    pub fn effect_covers(&self, covering: &str, actual: &str) -> bool {
        covering == actual
            || self.effects.effect_instances.get(covering).map_or_else(
                || self.hir.effect_covers(covering, actual),
                |instance| instance.includes.contains(actual),
            )
    }

    pub fn expand_pure_spread_effect(&self, label: &str) -> Vec<String> {
        let Some(def_id) = self.effect_definition(label) else {
            return vec![label.to_owned()];
        };
        if !effects::is_pure_spread_effect(&self.hir, def_id) {
            return vec![label.to_owned()];
        }
        let leaves: Vec<String> = if let Some(instance) = self.effects.effect_instances.get(label) {
            instance
                .includes
                .iter()
                .filter(|inc| {
                    self.effect_definition(inc)
                        .is_none_or(|id| !effects::is_pure_spread_effect(&self.hir, id))
                })
                .cloned()
                .collect()
        } else {
            self.hir
                .included_effects(def_id)
                .filter(|&id| id != def_id && !effects::is_pure_spread_effect(&self.hir, id))
                .map(|id| self.hir.effect_label(id))
                .collect()
        };
        if leaves.is_empty() {
            vec![label.to_owned()]
        } else {
            leaves
        }
    }

    pub fn operation_evidence(
        &self,
        operation: DefinitionId,
        occurrence: Span,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<String> {
        if let Some(instance) = self.effects.operation_instances.get(&occurrence) {
            let label = instance.native_label(&self.hir, types);
            Some(format!(
                "{label}::{}",
                self.hir.definition(operation).name.value
            ))
        } else {
            self.hir.operation_label(operation)
        }
    }
}

pub struct Display<'a> {
    ty: &'a Ty,
    hir: &'a Program,
    qualified: bool,
}

impl fmt::Display for Display<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let show = |t| Display {
            ty: t,
            hir: self.hir,
            qualified: self.qualified,
        };
        match self.ty {
            Ty::Unit => f.write_str("()"),
            Ty::Bool => f.write_str("bool"),
            Ty::Int => f.write_str("int"),
            Ty::F64 => f.write_str("f64"),
            Ty::Str => f.write_str("str"),
            Ty::Bytes => f.write_str("bytes"),
            Ty::Never => f.write_str("never"),
            Ty::Infer(_) | Ty::Unknown => f.write_str("_"),
            Ty::Param(id) => f.write_str(&self.hir.definition(*id).name.value),
            Ty::Projection(base, key) => write!(
                f,
                "{}.({})",
                show(base),
                self.hir.definition(*key).name.value
            ),
            Ty::Adt(adt) => {
                if let Some(inner) = self.ty.as_option(self.hir) {
                    return write!(f, "?{}", show(inner));
                }
                if let Some((ok, err)) = self.ty.as_result(self.hir) {
                    return write!(f, "!<{}, {}>", show(ok), show(err));
                }
                if self.qualified {
                    f.write_str(&self.hir.export_name(adt.definition))?;
                } else {
                    f.write_str(&self.hir.definition(adt.definition).name.value)?;
                }
                if !adt.arguments.is_empty() {
                    f.write_str("<")?;
                    for (index, arg) in adt.arguments.iter().enumerate() {
                        comma(f, index)?;
                        match arg {
                            GenericValue::Type(ty) => write!(f, "{}", show(ty))?,
                            GenericValue::Data(value) => f.write_str(&render_preview(value))?,
                            GenericValue::Effects(row) => {
                                let mut parts = Vec::new();
                                for eff in &row.concrete {
                                    parts.push(format!("@{eff}"));
                                }
                                for var in &row.vars {
                                    parts
                                        .push(format!("@{}", self.hir.definition(*var).name.value));
                                }
                                if row.open {
                                    parts.push("@".into());
                                } else if row.direct_open {
                                    parts.push("@fn".into());
                                }
                                if parts.is_empty() {
                                    f.write_str("@()")?;
                                } else {
                                    f.write_str(&parts.join(" "))?;
                                }
                            }
                        }
                    }
                    f.write_str(">")?;
                }
                Ok(())
            }
            Ty::Tuple(items) => {
                f.write_str("(")?;
                for (index, member) in items.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(f, member.mode)?;
                    write!(f, "{}", show(&member.ty))?;
                }
                f.write_str(")")
            }
            Ty::Record(items, open) => {
                f.write_str(".{ ")?;
                for (index, (name, member)) in items.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(f, member.mode)?;
                    write!(f, "{name}: {}", show(&member.ty))?;
                }
                if *open {
                    comma(f, items.len())?;
                    f.write_str("..")?;
                }
                f.write_str(" }")
            }
            Ty::Array(member) => {
                write!(f, "[{}]{}", mode_name(member.mode), show(&member.ty))
            }
            Ty::Map(key, member) => {
                write!(f, "[{}: ", show(key))?;
                member_mode(f, member.mode)?;
                write!(f, "{}]", show(&member.ty))
            }
            Ty::Callable(call) => {
                f.write_str(if call.is_ctl { "ctl(" } else { "fn(" })?;
                for (index, p) in call.parameters.iter().enumerate() {
                    comma(f, index)?;
                    member_mode(
                        f,
                        MemberMode {
                            mode: p.mode,
                            variable: false,
                        },
                    )?;
                    if let Some(label) = &p.label {
                        write!(f, "{label}: ")?;
                    }
                    write!(f, "{}", show(&p.ty))?;
                }
                f.write_str(")")?;
                for effect in &call.effects {
                    write!(f, " @{effect}")?;
                }
                for &var in &call.effect_vars {
                    write!(f, " @{}", self.hir.definition(var).name.value)?;
                }
                if call.direct_open_effects {
                    f.write_str(" @fn")?;
                }
                if call.open_effects {
                    f.write_str(" @")?;
                }
                if call.open_state {
                    f.write_str(" &")?;
                }
                for state in &call.state {
                    write!(f, " &{state}")?;
                }
                f.write_str(" -> ")?;
                member_mode(
                    f,
                    MemberMode {
                        mode: call.result_mode,
                        variable: false,
                    },
                )?;
                write!(f, "{}", show(&call.result))
            }
            Ty::TypeFn { params, result } => {
                f.write_str("type(")?;
                for (index, p) in params.iter().enumerate() {
                    comma(f, index)?;
                    write!(f, "{}", show(p))?;
                }
                write!(f, ") -> {}", show(result))
            }
            Ty::TypeValue(Some(ty)) => write!(f, "Type<{}>", show(ty)),
            Ty::TypeValue(None) => f.write_str("Type"),
            Ty::Domain(members) => {
                for (index, member) in members.iter().enumerate() {
                    if index != 0 {
                        f.write_str(" | ")?;
                    }
                    write!(f, "{}", show(member))?;
                }
                Ok(())
            }
            Ty::Draft(ty) => write!(f, "Derived<{}>", show(ty)),
            Ty::Literal(v) => write!(f, "{}", render_preview(v)),
            Ty::Refined(base, refs) => {
                let fmt_bound = |b: &BoundExpr| -> String {
                    match b {
                        BoundExpr::Const(c) => c.to_string(),
                        BoundExpr::Place(p, off) => {
                            let s = p.format_with(&self.hir.definition(p.root).name.value);
                            if *off > 0 {
                                format!("{s} + {off}")
                            } else if *off < 0 {
                                format!("{s} - {}", off.unsigned_abs())
                            } else {
                                s
                            }
                        }
                        BoundExpr::Len(p, off) => {
                            let name = &self.hir.definition(p.root).name.value;
                            if *off > 0 {
                                format!("Len<{name}> + {off}")
                            } else if *off < 0 {
                                format!("Len<{name}> - {}", off.unsigned_abs())
                            } else {
                                format!("Len<{name}>")
                            }
                        }
                        BoundExpr::EntryVal(p, _) => {
                            format!("Pre<{}>", self.hir.definition(p.root).name.value)
                        }
                        BoundExpr::EntryLen(p, _) => {
                            format!("Len<Pre<{}>>", self.hir.definition(p.root).name.value)
                        }
                        BoundExpr::Expr(..) => "...".to_owned(),
                    }
                };
                if let [TypeRefinement::IntRange { lo, hi, inclusive }] = refs.as_slice() {
                    if let Some(l) = lo {
                        write!(f, "{}", fmt_bound(l))?;
                    }
                    f.write_str(if *inclusive { "..=" } else { ".." })?;
                    if let Some(h) = hi {
                        write!(f, "{}", fmt_bound(h))?;
                    }
                    return Ok(());
                }
                if let [TypeRefinement::FloatRange { lo, hi, inclusive }] = refs.as_slice() {
                    let fmt_fb = |b: &FloatBound| -> String {
                        match b {
                            FloatBound::Const(bits) => render(&Value::F64(*bits)),
                            FloatBound::Place(p) => {
                                p.format_with(&self.hir.definition(p.root).name.value)
                            }
                            FloatBound::Expr(..) => "...".to_owned(),
                        }
                    };
                    if let Some(l) = lo {
                        write!(f, "{}", fmt_fb(l))?;
                    }
                    f.write_str(if *inclusive { "..=" } else { ".." })?;
                    if let Some(h) = hi {
                        write!(f, "{}", fmt_fb(h))?;
                    }
                    return Ok(());
                }
                if let [TypeRefinement::ValueUnion(members)] = refs.as_slice() {
                    for (idx, m) in members.iter().enumerate() {
                        if idx > 0 {
                            f.write_str(" | ")?;
                        }
                        match m {
                            ValueUnionMember::Literal(v) => write!(f, "{}", render_preview(v))?,
                            ValueUnionMember::IntRange { lo, hi, inclusive } => {
                                if let Some(l) = lo {
                                    write!(f, "{}", fmt_bound(l))?;
                                }
                                f.write_str(if *inclusive { "..=" } else { ".." })?;
                                if let Some(h) = hi {
                                    write!(f, "{}", fmt_bound(h))?;
                                }
                            }
                        }
                    }
                    return Ok(());
                }
                if let [TypeRefinement::ArrayLen { lo, hi, inclusive }] = refs.as_slice()
                    && let Ty::Array(member) = base.as_ref()
                {
                    f.write_str("[")?;
                    let mode_s = mode_name(member.mode);
                    if !mode_s.is_empty() {
                        write!(f, "{mode_s}; ")?;
                    }
                    if lo == hi
                        && *inclusive
                        && let Some(exact) = lo
                    {
                        write!(f, "{}", fmt_bound(exact))?;
                    } else {
                        if let Some(l) = lo {
                            write!(f, "{}", fmt_bound(l))?;
                        }
                        f.write_str(if *inclusive { "..=" } else { ".." })?;
                        if let Some(h) = hi {
                            write!(f, "{}", fmt_bound(h))?;
                        }
                    }
                    return write!(f, "]{}", show(&member.ty));
                }
                if let [TypeRefinement::SingletonExpr(b)] = refs.as_slice() {
                    return write!(f, "{}", fmt_bound(b));
                }
                write!(f, "{}", show(base))
            }
        }
    }
}

fn comma(f: &mut fmt::Formatter<'_>, index: usize) -> fmt::Result {
    if index != 0 {
        f.write_str(", ")?;
    }
    Ok(())
}

fn member_mode(f: &mut fmt::Formatter<'_>, mode: MemberMode) -> fmt::Result {
    let name = mode_name(mode);
    if !name.is_empty() {
        write!(f, "{name} ")?;
    }
    Ok(())
}

fn mode_name(mode: MemberMode) -> &'static str {
    match (mode.variable, mode.mode) {
        (false, Mode::Plain) => "",
        (false, Mode::Ref) => "ref",
        (false, Mode::Mut) => "mut",
        (false, Mode::Shared) => "^mut",
        (false, Mode::New) => "new",
        (false, Mode::Via) => "via",
        (false, Mode::Infer) => "infer",
        (true, Mode::Ref) => "var ref",
        (true, Mode::Mut) => "var mut",
        (true, Mode::Shared) => "var ^mut",
        (true, _) => "var",
    }
}
