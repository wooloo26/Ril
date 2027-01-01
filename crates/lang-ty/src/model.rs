use std::{collections::BTreeMap, sync::Arc};

use lang_hir::{DefinitionId, Program, ScopeId};
use lang_source::span::Span;
use lang_syntax::syntax::{Mode, Visibility};

use crate::{Display, Value, check, proofs, solver};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoundExpr {
    Const(i128),
    Place(solver::Place, i128),
    Len(solver::Place, i128),
    EntryVal(solver::Place, i128),
    EntryLen(solver::Place, i128),
    /// Self-relative Sigma dependent record sibling field value (`sib + offset`).
    SelfField(String, i128),
    /// Self-relative Sigma dependent record sibling field length (`Len<sib> + offset`).
    SelfFieldLen(String, i128),
    Expr(lang_source::span::FileId, lang_syntax::syntax::ExprId),
}

impl BoundExpr {
    pub fn mentions_self_field(&self) -> bool {
        matches!(self, Self::SelfField(..) | Self::SelfFieldLen(..))
    }

    pub fn collect_self_fields(&self, out: &mut std::collections::HashSet<String>) {
        match self {
            Self::SelfField(name, _) | Self::SelfFieldLen(name, _) => {
                out.insert(name.clone());
            }
            _ => {}
        }
    }

    pub fn instantiate_self_field(&self, base: &solver::Place) -> Self {
        match self {
            Self::SelfField(name, off) => {
                let mut p = base.clone();
                p.path.push(solver::PathStep::field(name));
                Self::Place(p, *off)
            }
            Self::SelfFieldLen(name, off) => {
                let mut p = base.clone();
                p.path.push(solver::PathStep::field(name));
                Self::Len(p, *off)
            }
            other => other.clone(),
        }
    }

    pub fn rewrite_prior_fields(
        &self,
        prior: &std::collections::HashMap<DefinitionId, String>,
        used: &mut std::collections::HashSet<DefinitionId>,
    ) -> Self {
        match self {
            Self::Place(p, off) if p.path.is_empty() => {
                if let Some(name) = prior.get(&p.root) {
                    used.insert(p.root);
                    Self::SelfField(name.clone(), *off)
                } else {
                    self.clone()
                }
            }
            Self::Len(p, off) if p.path.is_empty() => {
                if let Some(name) = prior.get(&p.root) {
                    used.insert(p.root);
                    Self::SelfFieldLen(name.clone(), *off)
                } else {
                    self.clone()
                }
            }
            other => other.clone(),
        }
    }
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
    Int(i128),
    Len(lang_syntax::syntax::ExprId),
    Expr(lang_syntax::syntax::ExprId),
    ConstDef(DefinitionId),
    TypeFnRef(DefinitionId),
    Type(lang_source::span::FileId, lang_syntax::syntax::TypeId),
    Range {
        lo: Option<lang_syntax::syntax::ExprId>,
        hi: Option<lang_syntax::syntax::ExprId>,
        inclusive: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BoolSingletonPred {
    Has {
        container: solver::Place,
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
    Place(solver::Place),
    Expr(lang_source::span::FileId, lang_syntax::syntax::ExprId),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RefinementAtom {
    /// Subject value itself (`path.is_empty()`) or an immutable field/tuple projection (`m.rows`).
    SelfVal(Vec<solver::PathStep>),
    /// Length of the subject (`Len<m>`) or an immutable field projection (`Len<m.data>`).
    SelfLen(Vec<solver::PathStep>),
    /// Captured outer bound expression (constant, param/local `Place`, `Len`, `SelfField`, etc.).
    Bound(BoundExpr),
    /// Constant key value (bool/int/str/bytes/tag).
    Const(solver::KeyConst),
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
    /// Self-contained, `.rili`-serializable predicate produced by `|> (\m -> ...)` and symbolic type functions.
    Pred(lang_solver::ProofPred<RefinementAtom>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ComputedTypeSource {
    Block(lang_syntax::syntax::ExprId),
    MappedTuple(lang_syntax::syntax::TypeId),
}

impl ComputedTypeSource {
    pub(crate) fn span(self, ast: &lang_syntax::syntax::Ast) -> Span {
        match self {
            Self::Block(expression) => ast.expr(expression).span,
            Self::MappedTuple(ty) => ast.ty(ty).span,
        }
    }
}

/// A type computation waiting for its lexical meta inputs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComputedType {
    pub(crate) file: lang_source::span::FileId,
    pub(crate) scope: ScopeId,
    pub(crate) source: ComputedTypeSource,
    pub(crate) inputs: BTreeMap<DefinitionId, DefinitionId>,
    pub(crate) application: Option<Span>,
    pub(crate) captured: BTreeMap<DefinitionId, GenericValue>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Ty {
    Unit,
    Bool,
    Int,
    F32,
    F64,
    Str,
    Bytes,
    Never,
    Infer(u32),
    Unknown,
    Param(DefinitionId),
    Projection(Box<Ty>, DefinitionId),
    Computed(Arc<ComputedType>),
    Adt(Arc<Adt>),
    Tuple(Vec<Member>),
    Record(BTreeMap<String, Member>, bool),
    Array(Box<Member>),
    Map(Box<Ty>, Box<Member>),
    Set(Box<Ty>),
    Callable(Arc<Callable>),
    TypeFn { params: Vec<Ty>, result: Box<Ty> },
    TypeValue(Option<Box<Ty>>),
    Fragment(lang_syntax::macro_syntax::FragmentKind, Vec<Ty>),
    SumSpec(BTreeMap<String, Vec<Member>>),
    Entity(Option<crate::value::QuotedEntity>),
    Domain(Vec<Ty>),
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
            Value::F32(_) => Self::F32,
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
            Self::Set(e) => Self::Set(Box::new(e.erased_base())),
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
                erased.proof_formals.clear();
                Self::Callable(Arc::new(erased))
            }
            Self::TypeFn { params, result } => Self::TypeFn {
                params: params.iter().map(Self::erased_base).collect(),
                result: Box::new(result.erased_base()),
            },
            Self::TypeValue(inner) => {
                Self::TypeValue(inner.as_ref().map(|t| Box::new(t.erased_base())))
            }
            Self::SumSpec(variants) => Self::SumSpec(
                variants
                    .iter()
                    .map(|(k, ms)| {
                        (
                            k.clone(),
                            ms.iter()
                                .map(|m| Member {
                                    ty: m.ty.erased_base(),
                                    mode: m.mode,
                                })
                                .collect(),
                        )
                    })
                    .collect(),
            ),
            Self::Domain(items) => Self::Domain(items.iter().map(Self::erased_base).collect()),
            Self::Projection(inner, id) => Self::Projection(Box::new(inner.erased_base()), *id),
            other => other.clone(),
        }
    }

    /// Recursively strips proof refinements that have no runtime layout effect (`NamedGuard`,
    /// `ExprGuard`, `Pred`, symbolic `ArrayLen`, etc.) while keeping constant `IntRange` widths
    /// (`U8..I64`, `U62`) and constant `ArrayLen` sizes (`[N]T`) needed by MIR layout/codegen.
    /// Prevents recursive generic functions over proof-refined views from infinitely duplicating
    /// monomorphization work items.
    pub fn erase_non_layout_refinements(&self) -> Self {
        match self {
            Self::Refined(base, refs) => {
                let inner = base.erase_non_layout_refinements();
                let kept: Vec<TypeRefinement> = refs
                    .iter()
                    .filter(|r| match r {
                        TypeRefinement::IntRange { lo, hi, .. } => {
                            lo.as_ref().is_none_or(|b| matches!(b, BoundExpr::Const(_)))
                                && hi.as_ref().is_none_or(|b| matches!(b, BoundExpr::Const(_)))
                        }
                        TypeRefinement::ArrayLen {
                            lo: Some(BoundExpr::Const(a)),
                            hi: Some(BoundExpr::Const(b)),
                            inclusive: true,
                        } if a == b => true,
                        _ => false,
                    })
                    .cloned()
                    .collect();
                Self::with_refinements(inner, kept)
            }
            Self::Array(m) => Self::Array(Box::new(Member {
                ty: m.ty.erase_non_layout_refinements(),
                mode: m.mode,
            })),
            Self::Map(k, v) => Self::Map(
                Box::new(k.erase_non_layout_refinements()),
                Box::new(Member {
                    ty: v.ty.erase_non_layout_refinements(),
                    mode: v.mode,
                }),
            ),
            Self::Set(e) => Self::Set(Box::new(e.erase_non_layout_refinements())),
            Self::Tuple(items) => Self::Tuple(
                items
                    .iter()
                    .map(|m| Member {
                        ty: m.ty.erase_non_layout_refinements(),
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
                                ty: m.ty.erase_non_layout_refinements(),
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
                        GenericValue::Type(t) => {
                            GenericValue::Type(t.erase_non_layout_refinements())
                        }
                        other => other.clone(),
                    })
                    .collect(),
                ..(**adt).clone()
            })),
            Self::Callable(sig) => {
                let mut cleaned = (**sig).clone();
                for p in &mut cleaned.parameters {
                    p.ty = p.ty.erase_non_layout_refinements();
                }
                cleaned.result = cleaned.result.erase_non_layout_refinements();
                Self::Callable(Arc::new(cleaned))
            }
            Self::TypeFn { params, result } => Self::TypeFn {
                params: params
                    .iter()
                    .map(Self::erase_non_layout_refinements)
                    .collect(),
                result: Box::new(result.erase_non_layout_refinements()),
            },
            Self::TypeValue(inner) => Self::TypeValue(
                inner
                    .as_ref()
                    .map(|t| Box::new(t.erase_non_layout_refinements())),
            ),
            Self::Domain(items) => Self::Domain(
                items
                    .iter()
                    .map(Self::erase_non_layout_refinements)
                    .collect(),
            ),
            Self::Projection(inner, id) => {
                Self::Projection(Box::new(inner.erase_non_layout_refinements()), *id)
            }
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
    pub fn has_via_members(&self) -> bool {
        let has_via = |item: &Member| item.mode.mode == Mode::Via || item.ty.has_via_members();
        match self {
            Self::Refined(base, _) => base.has_via_members(),
            Self::Array(member) | Self::Map(_, member) => has_via(member),
            Self::Tuple(members) => members.iter().any(has_via),
            Self::Record(fields, _) => fields.values().any(has_via),
            Self::Adt(adt) => adt
                .arguments
                .iter()
                .any(|arg| matches!(arg, GenericValue::Type(t) if t.has_via_members())),
            _ => false,
        }
    }

    pub(crate) fn contains_live_member_schema(&self) -> bool {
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
            _ => false,
        }
    }

    pub(crate) fn contains_shared_member_schema(&self) -> bool {
        let is_s = |item: &Member| {
            item.mode.mode == Mode::Shared || item.ty.contains_shared_member_schema()
        };
        match self {
            Self::Refined(base, _) => base.contains_shared_member_schema(),
            Self::Array(member) | Self::Map(_, member) => is_s(member),
            Self::Tuple(members) => members.iter().any(is_s),
            Self::Record(fields, _) => fields.values().any(is_s),
            _ => false,
        }
    }

    pub(crate) fn contains_fragment(&self) -> bool {
        crate::subst::any_ty(self, &mut |part| matches!(part, Self::Fragment(..)))
    }

    pub fn contains_type_value(&self) -> bool {
        match self {
            Self::TypeValue(_) | Self::Entity(_) => true,
            Self::Refined(base, _) => base.contains_type_value(),
            Self::Array(item) => item.ty.contains_type_value(),
            Self::Map(key, item) => key.contains_type_value() || item.ty.contains_type_value(),
            Self::Tuple(items) => items.iter().any(|m| m.ty.contains_type_value()),
            Self::Record(items, _) => items.values().any(|m| m.ty.contains_type_value()),
            Self::Projection(inner, _) => inner.contains_type_value(),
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
            Self::Projection(inner, _) => inner.contains_type_fn(),
            Self::TypeValue(Some(inner)) => inner.contains_type_fn(),
            Self::Domain(items) | Self::Fragment(_, items) => {
                items.iter().any(Self::contains_type_fn)
            }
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
            | Self::F32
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

    pub fn as_set(&self, _hir: &Program) -> Option<&Ty> {
        match self {
            Self::Refined(base, _) => base.as_set(_hir),
            Self::Set(elem) => Some(elem),
            _ => None,
        }
    }

    pub fn is_set(&self, hir: &Program) -> bool {
        self.as_set(hir).is_some()
    }

    /// Only unconditional integer intervals are both checked at a meta call
    /// and available as symbolic facts while checking the function body.
    pub(crate) fn static_integer_domain(&self) -> Option<Ty> {
        let Ty::Refined(base, refs) = self else {
            return None;
        };
        if !matches!(**base, Ty::Int) {
            return None;
        }
        let intervals: Vec<_> = refs
            .iter()
            .filter(|r| {
                matches!(
                    r,
                    TypeRefinement::IntRange {
                        lo: None | Some(BoundExpr::Const(_)),
                        hi: None | Some(BoundExpr::Const(_)),
                        ..
                    }
                )
            })
            .cloned()
            .collect();
        (!intervals.is_empty()).then(|| Ty::Refined(base.clone(), intervals))
    }

    pub(crate) fn has_computed_type(&self) -> bool {
        check::any_ty(self, &mut |ty| matches!(ty, Self::Computed(_)))
    }

    pub(crate) fn has_unresolved_static_type(&self) -> bool {
        check::any_ty(self, &mut |ty| {
            matches!(
                ty,
                Self::Param(_) | Self::Projection(..) | Self::Computed(_) | Self::Infer(_)
            )
        })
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
        check::any_ty(self, &mut |ty| match ty {
            Ty::Array(m) | Ty::Map(_, m) => {
                m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared)
            }
            Ty::Tuple(ms) => ms
                .iter()
                .any(|m| m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|m| m.mode.variable || matches!(m.mode.mode, Mode::Mut | Mode::Shared)),
            _ => false,
        })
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
    pub rep_vis: lang_syntax::syntax::RepVisibility,
    pub is_linear: bool,
    pub defining_scope: ScopeId,
    pub visibility: Visibility,
    pub arguments: Vec<GenericValue>,
}

impl Adt {
    pub fn is_sealed(&self) -> bool {
        self.rep_vis.is_sealed()
    }

    pub fn is_payload_accessible_in(&self, hir: &Program, scope: ScopeId) -> bool {
        match self.rep_vis {
            lang_syntax::syntax::RepVisibility::Transparent => true,
            lang_syntax::syntax::RepVisibility::Package => {
                hir.same_package(self.defining_scope, scope)
            }
            lang_syntax::syntax::RepVisibility::Sub => {
                hir.is_same_or_ancestor(self.defining_scope, scope)
            }
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AdtKind {
    Nominal,
    Sum,
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum WritableKind {
    No,
    Yes,
    Conditional {
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        any_writable: Vec<usize>,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        any_inherent: Vec<usize>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum InherentLiveKind {
    No,
    Yes,
    AnyOf(Vec<usize>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum CompositeKind {
    No,
    Yes,
    Param(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum FlatLayoutMeta {
    NotFlat,
    Fixed {
        size: u64,
        align: u64,
        immediate_scalar: bool,
        sret_bytes: Option<u64>,
    },
}

#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct ImportedTypeMeta {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub writable: Option<WritableKind>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub inherent_live: Option<InherentLiveKind>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub composite: Option<CompositeKind>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub has_sealed_fields: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub key_eligible: bool,
    /// Positions used in a key inside the sealed representation.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub key_parameters: Vec<usize>,
    /// Positions whose equality matters when the whole type is used as a key.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub key_components: Vec<usize>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub equatable: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub clonable: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub meta_exportable: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub has_live_members: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub pure_data: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub flat_layout: Option<FlatLayoutMeta>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub thread_local: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub owns_params: Vec<usize>,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub must_inspect: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub opaque: bool,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub no_borrow: bool,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub covariant_params: Vec<usize>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct EffectRow {
    pub concrete: Vec<String>,
    pub vars: Vec<DefinitionId>,
    pub infers: Vec<usize>,
    pub open: bool,
}

impl EffectRow {
    pub fn infer(id: usize) -> Self {
        Self {
            infers: vec![id],
            ..Self::default()
        }
    }

    pub fn is_empty(&self) -> bool {
        self.concrete.is_empty() && self.vars.is_empty() && self.infers.is_empty() && !self.open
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

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MemberMode {
    pub variable: bool,
    pub mode: Mode,
}

impl MemberMode {
    pub const PLAIN: Self = Self {
        variable: false,
        mode: Mode::Plain,
    };

    pub const fn is_readonly_up(self) -> bool {
        !self.variable && matches!(self.mode, Mode::Plain | Mode::Ref)
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct StateBinding {
    pub mode: MemberMode,
    pub name: String,
}

impl std::fmt::Display for StateBinding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mode = crate::mode_name(self.mode);
        if mode.is_empty() {
            f.write_str(&self.name)
        } else if self.name.is_empty() {
            f.write_str(mode)
        } else {
            write!(f, "{mode} {}", self.name)
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum StateClause {
    Up,
    UpRef,
    UpMut,
    UpBindings(Vec<StateBinding>),
    NoUp,
    Detach,
    DetachBindings(Vec<StateBinding>),
    Env,
}

impl StateClause {
    pub const fn is_up(&self) -> bool {
        matches!(
            self,
            Self::Up | Self::UpRef | Self::UpMut | Self::UpBindings(_)
        )
    }

    pub fn has_writable_up(&self) -> bool {
        matches!(self, Self::Up | Self::UpMut)
            || matches!(self, Self::UpBindings(bs) if bs.iter().any(|b| !b.mode.is_readonly_up()))
    }

    pub fn has_shared_up(&self) -> bool {
        matches!(self, Self::Up)
            || matches!(
                self,
                Self::UpBindings(bs) if bs.iter().any(|b| b.mode.mode == Mode::Shared)
            )
    }

    pub fn capture_level(&self) -> Option<u8> {
        match self {
            Self::NoUp => Some(0),
            Self::UpRef => Some(2),
            Self::UpMut => Some(3),
            Self::Up => Some(4),
            Self::UpBindings(bs) => {
                if bs.iter().any(|b| b.mode.mode == Mode::Shared) {
                    Some(4)
                } else if bs
                    .iter()
                    .any(|b| b.mode.variable || b.mode.mode == Mode::Mut)
                {
                    Some(3)
                } else if bs.iter().any(|b| b.mode.mode == Mode::Ref) {
                    Some(2)
                } else {
                    Some(1)
                }
            }
            Self::Detach | Self::DetachBindings(_) | Self::Env => None,
        }
    }

    pub fn fits(&self, expected: &[Self]) -> bool {
        if expected.contains(self) {
            return true;
        }
        match self {
            Self::Up => expected.contains(&Self::Up),
            Self::UpMut => expected.iter().any(|e| matches!(e, Self::Up | Self::UpMut)),
            Self::UpRef => expected
                .iter()
                .any(|e| matches!(e, Self::Up | Self::UpMut | Self::UpRef)),
            Self::UpBindings(bs) => {
                let level = self.capture_level().unwrap_or(1);
                let exp_level = expected
                    .iter()
                    .filter_map(Self::capture_level)
                    .max()
                    .unwrap_or(1);
                let _ = bs;
                level <= exp_level
            }
            Self::NoUp => true,
            Self::Detach => !expected.contains(&Self::NoUp),
            Self::DetachBindings(_) => true,
            Self::Env => expected.contains(&Self::Env),
        }
    }
}

impl std::fmt::Display for StateClause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Up => f.write_str("up"),
            Self::UpRef => f.write_str("up(ref)"),
            Self::UpMut => f.write_str("up(mut)"),
            Self::UpBindings(bs) => {
                f.write_str("up(")?;
                for (i, b) in bs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{b}")?;
                }
                f.write_str(")")
            }
            Self::NoUp => f.write_str("no(up)"),
            Self::Detach => f.write_str("detach"),
            Self::DetachBindings(bs) => {
                f.write_str("detach(")?;
                for (i, b) in bs.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{b}")?;
                }
                f.write_str(")")
            }
            Self::Env => f.write_str("env"),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Parameter {
    pub label: Option<String>,
    pub mode: Mode,
    pub ty: Ty,
    pub optional: bool,
    pub is_meta: bool,
}

pub fn nested_type_argument(outer: &Adt, inner: &Adt) -> bool {
    // A finite type argument may use the same constructor. Following
    // that argument is distinct from expanding a recursive definition.
    outer.arguments.iter().any(|argument| {
        let GenericValue::Type(ty) = argument else {
            return false;
        };
        check::any_ty(
            ty,
            &mut |part| matches!(part, Ty::Adt(application) if application.as_ref() == inner),
        )
    })
}

/// Returns `true` when expanding `adt` would revisit an identical `(DefinitionId, arguments)`
/// already on `active`, or exceed the polymorphic-recursion depth cap for distinct instantiations
/// of the same definition (e.g. `Nest<(T, T)>`), while still permitting finite cross-index
/// recursion in GADTs (`Expr<bool>` -> `Expr<int>`) and shrinking nested type arguments.
pub fn is_active_adt_cycle(active: &[Arc<Adt>], adt: &Adt) -> bool {
    let mut same_def_count = 0usize;
    for outer in active.iter().rev() {
        if outer.definition == adt.definition {
            if outer.arguments == adt.arguments {
                return true;
            }
            if !nested_type_argument(outer, adt) {
                same_def_count += 1;
                if same_def_count >= 8 {
                    return true;
                }
            }
        }
    }
    false
}

impl Parameter {
    pub fn is_open_state_callback(&self) -> bool {
        matches!(
            self.ty.erased_base(),
            Ty::Callable(cb) if cb.open_state || cb.is_up_mut() || cb.is_up_ref()
        )
    }

    pub fn is_via_like(&self) -> bool {
        self.mode == Mode::Via || (self.mode == Mode::Plain && self.is_open_state_callback())
    }

    pub(crate) fn callable_mode_with(&self, is_value: bool) -> Mode {
        if self.is_via_like() && !is_value {
            Mode::Via
        } else if matches!(self.mode, Mode::Via | Mode::Ref) && is_value {
            Mode::Plain
        } else {
            self.mode
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Callable {
    pub is_linear: bool,
    pub is_with: bool,
    pub parameters: Vec<Parameter>,
    pub result: Ty,
    pub result_mode: Mode,
    pub return_contained: Vec<StateBinding>,
    pub effects: Vec<String>,
    pub effect_vars: Vec<DefinitionId>,
    pub effect_infers: Vec<usize>,
    pub open_effects: bool,
    pub with_effects: Vec<String>,
    pub with_effect_vars: Vec<DefinitionId>,
    pub forbid_behaviors: Vec<lang_syntax::syntax::ForbiddenBehavior>,
    pub forbid_effects: Vec<String>,
    pub forbid_all_effects: bool,
    pub explicit_behaviors: Vec<lang_syntax::syntax::ForbiddenBehavior>,
    pub state: Vec<StateClause>,
    pub open_state: bool,
    pub preconditions: Vec<proofs::ExportProof>,
    pub postconditions: Vec<proofs::ExportProof>,
    /// Source bindings referenced by preconditions and dependent results. These are
    /// local to checking the body, never part of the erased call ABI.
    pub(crate) proof_formals: Vec<Option<DefinitionId>>,
}

impl Callable {
    /// Match names to declarations, consuming the next unused parameter
    /// for each positional argument. Loops need this before type checking
    /// the first iteration has populated the call-site tables.
    pub(crate) fn argument_index(&self, name: Option<&str>, used: &[bool]) -> Option<usize> {
        match name {
            Some(name) => self
                .parameters
                .iter()
                .position(|p| p.label.as_deref() == Some(name)),
            None => used.iter().position(|supplied| !supplied),
        }
    }

    pub(crate) fn has_via_inputs(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.is_via_like() || param.ty.has_via_members())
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

    pub fn has_live_up(&self) -> bool {
        self.state.iter().any(StateClause::is_up)
    }

    pub fn has_env(&self) -> bool {
        self.state.contains(&StateClause::Env)
    }

    /// Returns `true` if this callable's non-payload postconditions statically assert
    /// that boolean formal parameter `formal_idx` holds (`where -> cond`).
    pub fn asserts_param_true(&self, formal_idx: usize) -> bool {
        if self.postconditions.is_empty() {
            return false;
        }
        let target_param = formal_idx + 1;
        let pool: Vec<lang_solver::ProofPred<lang_solver::ProofAtom>> = self
            .postconditions
            .iter()
            .filter(|p| !p.is_payload)
            .filter_map(|p| p.pred.clone())
            .collect();
        if pool.is_empty() {
            return false;
        }
        let goal = lang_solver::ProofPred::Bool {
            atom: lang_solver::ProofAtom::Val(lang_solver::ProofPlace {
                param_idx: target_param,
                path: Vec::new(),
                is_entry: false,
            }),
            negated: false,
        };
        if lang_solver::preds_entail(&pool, &goal) {
            return true;
        }
        let entry_goal = lang_solver::ProofPred::Bool {
            atom: lang_solver::ProofAtom::Val(lang_solver::ProofPlace {
                param_idx: target_param,
                path: Vec::new(),
                is_entry: true,
            }),
            negated: false,
        };
        lang_solver::preds_entail(&pool, &entry_goal)
    }

    pub fn has_writable_up(&self) -> bool {
        self.state.iter().any(StateClause::has_writable_up)
    }

    pub fn is_no_up(&self) -> bool {
        self.state.contains(&StateClause::NoUp)
    }

    pub fn is_up_ref(&self) -> bool {
        self.state.contains(&StateClause::UpRef)
    }

    pub fn is_up_mut(&self) -> bool {
        self.state.contains(&StateClause::UpMut)
    }

    pub fn is_detach(&self) -> bool {
        self.state.contains(&StateClause::Detach)
    }

    pub fn has_shared_param(&self) -> bool {
        self.parameters.iter().any(|p| p.mode == Mode::Shared)
    }

    pub fn capture_level(&self) -> u8 {
        if self.open_state {
            return 5;
        }
        if self.is_no_up() {
            return 0;
        }
        self.state
            .iter()
            .filter_map(StateClause::capture_level)
            .max()
            .unwrap_or(1)
    }

    pub fn has_live_state(&self) -> bool {
        self.open_state || self.state.iter().any(StateClause::is_up)
    }

    pub fn detach_binding_names(&self) -> impl Iterator<Item = &str> {
        self.state
            .iter()
            .flat_map(|s| match s {
                StateClause::DetachBindings(bs) => bs.as_slice(),
                _ => &[],
            })
            .map(|b| b.name.as_str())
    }

    pub fn effect_heads(&self) -> impl Iterator<Item = &str> {
        self.effects.iter().map(|eff| {
            let base = eff.split('<').next().unwrap_or(eff.as_str());
            base.rsplit("::").next().unwrap_or(base)
        })
    }

    pub fn has_open_effect_or_state_param(&self) -> bool {
        self.parameters
            .iter()
            .any(|param| param.ty.contains_open_effect_or_state_callable())
    }

    pub fn is_direct_open(&self) -> bool {
        self.open_effects && self.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
    }

    pub fn is_unrestricted_open(&self) -> bool {
        self.open_effects && !self.forbids_behavior(lang_syntax::syntax::ForbiddenBehavior::Ctl)
    }

    pub fn forbids_behavior(&self, b: lang_syntax::syntax::ForbiddenBehavior) -> bool {
        use lang_syntax::syntax::ForbiddenBehavior;
        self.forbid_all_effects
            || self.forbid_behaviors.contains(&b)
            || (b == ForbiddenBehavior::Gc
                && self.forbid_behaviors.contains(&ForbiddenBehavior::Alloc))
    }

    pub fn has_any_forbid(&self) -> bool {
        self.forbid_all_effects
            || !self.forbid_behaviors.is_empty()
            || !self.forbid_effects.is_empty()
    }

    pub fn effective_forbid_behaviors(&self) -> Vec<lang_syntax::syntax::ForbiddenBehavior> {
        use lang_syntax::syntax::ForbiddenBehavior;
        if self.forbid_all_effects {
            vec![
                ForbiddenBehavior::Gc,
                ForbiddenBehavior::Alloc,
                ForbiddenBehavior::Ctl,
                ForbiddenBehavior::Block,
                ForbiddenBehavior::Panic,
                ForbiddenBehavior::Abort,
                ForbiddenBehavior::Diverge,
            ]
        } else {
            let mut out = self.forbid_behaviors.clone();
            if out.contains(&ForbiddenBehavior::Alloc) && !out.contains(&ForbiddenBehavior::Gc) {
                out.push(ForbiddenBehavior::Gc);
            }
            out
        }
    }
}

impl Ty {
    pub fn contains_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&Callable::is_unrestricted_open)
    }

    pub fn contains_direct_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&Callable::is_direct_open)
    }

    pub fn contains_any_open_effect_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.open_effects)
    }

    pub fn contains_open_effect_or_state_callable(&self) -> bool {
        self.any_nested_callable(&|c| c.open_effects || c.open_state)
    }

    pub fn any_nested_callable(&self, pred: &impl Fn(&Callable) -> bool) -> bool {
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
            Ty::Set(e) => e.any_nested_callable(pred),
            Ty::Refined(base, _) => base.any_nested_callable(pred),
            Ty::Adt(adt) => adt.arguments.iter().any(|arg| match arg {
                GenericValue::Type(t) => t.any_nested_callable(pred),
                _ => false,
            }),
            _ => false,
        }
    }

    pub fn mentions_self_fields(&self) -> bool {
        let mut set = std::collections::HashSet::new();
        self.collect_self_fields(&mut set);
        !set.is_empty()
    }

    pub fn collect_self_fields(&self, out: &mut std::collections::HashSet<String>) {
        match self {
            Ty::Refined(base, refs) => {
                base.collect_self_fields(out);
                for r in refs {
                    r.collect_self_fields(out);
                }
            }
            Ty::Array(m) => m.ty.collect_self_fields(out),
            Ty::Map(k, v) => {
                k.collect_self_fields(out);
                v.ty.collect_self_fields(out);
            }
            Ty::Set(e) => e.collect_self_fields(out),
            Ty::Tuple(items) => {
                for m in items {
                    m.ty.collect_self_fields(out);
                }
            }
            Ty::Record(fields, _) => {
                for m in fields.values() {
                    m.ty.collect_self_fields(out);
                }
            }
            Ty::Adt(adt) => {
                for arg in &adt.arguments {
                    if let GenericValue::Type(t) = arg {
                        t.collect_self_fields(out);
                    }
                }
            }
            _ => {}
        }
    }

    /// Returns the set of field names referenced by sibling fields of this `Ty::Record`.
    pub fn sigma_referenced_fields(&self) -> std::collections::HashSet<String> {
        let mut out = std::collections::HashSet::new();
        if let Ty::Record(fields, _) = self {
            for m in fields.values() {
                m.ty.collect_self_fields(&mut out);
            }
        }
        out
    }

    pub fn is_sigma_record(&self) -> bool {
        !self.sigma_referenced_fields().is_empty()
    }

    pub fn rewrite_prior_fields(
        &self,
        prior: &std::collections::HashMap<DefinitionId, String>,
        used: &mut std::collections::HashSet<DefinitionId>,
    ) -> Self {
        self.map_bound_exprs(&mut |b| b.rewrite_prior_fields(prior, used))
    }

    pub fn instantiate_self_fields(&self, base: &solver::Place) -> Self {
        self.map_bound_exprs(&mut |b| b.instantiate_self_field(base))
    }

    pub fn instantiate_self_fields_map(
        &self,
        val_map: &std::collections::HashMap<String, BoundExpr>,
        len_map: &std::collections::HashMap<String, BoundExpr>,
    ) -> Self {
        self.map_bound_exprs(&mut |b| match b {
            BoundExpr::SelfField(name, off) => match val_map.get(name) {
                Some(BoundExpr::Const(c)) => BoundExpr::Const(c.saturating_add(*off)),
                Some(BoundExpr::Place(p, o)) => BoundExpr::Place(p.clone(), o.saturating_add(*off)),
                Some(BoundExpr::Len(p, o)) => BoundExpr::Len(p.clone(), o.saturating_add(*off)),
                Some(other) if *off == 0 => other.clone(),
                _ => b.clone(),
            },
            BoundExpr::SelfFieldLen(name, off) => match len_map.get(name) {
                Some(BoundExpr::Const(c)) => BoundExpr::Const(c.saturating_add(*off)),
                Some(BoundExpr::Len(p, o)) => BoundExpr::Len(p.clone(), o.saturating_add(*off)),
                Some(BoundExpr::Place(p, o)) => BoundExpr::Place(p.clone(), o.saturating_add(*off)),
                Some(other) if *off == 0 => other.clone(),
                _ => b.clone(),
            },
            other => other.clone(),
        })
    }

    pub fn strip_self_fields(&self) -> Self {
        match self {
            Ty::Refined(base, refs) => {
                let inner = base.strip_self_fields();
                let kept: Vec<TypeRefinement> = refs
                    .iter()
                    .filter(|r| !r.mentions_self_fields())
                    .cloned()
                    .collect();
                if kept.is_empty() {
                    inner
                } else {
                    Ty::Refined(Box::new(inner), kept)
                }
            }
            Ty::Array(m) => Ty::Array(Box::new(Member {
                mode: m.mode,
                ty: m.ty.strip_self_fields(),
            })),
            Ty::Map(k, v) => Ty::Map(
                Box::new(k.strip_self_fields()),
                Box::new(Member {
                    mode: v.mode,
                    ty: v.ty.strip_self_fields(),
                }),
            ),
            Ty::Set(e) => Ty::Set(Box::new(e.strip_self_fields())),
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|m| Member {
                        mode: m.mode,
                        ty: m.ty.strip_self_fields(),
                    })
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn map_bound_exprs(&self, f: &mut impl FnMut(&BoundExpr) -> BoundExpr) -> Self {
        match self {
            Ty::Refined(base, refs) => Ty::Refined(
                Box::new(base.map_bound_exprs(f)),
                refs.iter().map(|r| r.map_bound_exprs(f)).collect(),
            ),
            Ty::Array(m) => Ty::Array(Box::new(Member {
                mode: m.mode,
                ty: m.ty.map_bound_exprs(f),
            })),
            Ty::Map(k, v) => Ty::Map(
                Box::new(k.map_bound_exprs(f)),
                Box::new(Member {
                    mode: v.mode,
                    ty: v.ty.map_bound_exprs(f),
                }),
            ),
            Ty::Set(e) => Ty::Set(Box::new(e.map_bound_exprs(f))),
            Ty::Tuple(items) => Ty::Tuple(
                items
                    .iter()
                    .map(|m| Member {
                        mode: m.mode,
                        ty: m.ty.map_bound_exprs(f),
                    })
                    .collect(),
            ),
            Ty::Record(fields, open) => Ty::Record(
                fields
                    .iter()
                    .map(|(k, m)| {
                        (
                            k.clone(),
                            Member {
                                mode: m.mode,
                                ty: m.ty.map_bound_exprs(f),
                            },
                        )
                    })
                    .collect(),
                *open,
            ),
            other => other.clone(),
        }
    }
}

impl TypeRefinement {
    pub fn collect_self_fields(&self, out: &mut std::collections::HashSet<String>) {
        match self {
            Self::IntRange { lo, hi, .. } | Self::ArrayLen { lo, hi, .. } => {
                if let Some(b) = lo {
                    b.collect_self_fields(out);
                }
                if let Some(b) = hi {
                    b.collect_self_fields(out);
                }
            }
            Self::SingletonExpr(b) => b.collect_self_fields(out),
            Self::ValueUnion(members) => {
                for m in members {
                    if let ValueUnionMember::IntRange { lo, hi, .. } = m {
                        if let Some(b) = lo {
                            b.collect_self_fields(out);
                        }
                        if let Some(b) = hi {
                            b.collect_self_fields(out);
                        }
                    }
                }
            }
            Self::Pred(pred) => {
                pred.any_atom(&mut |a| {
                    if let RefinementAtom::Bound(b) = a {
                        b.collect_self_fields(out);
                    }
                    false
                });
            }
            _ => {}
        }
    }

    pub fn mentions_self_fields(&self) -> bool {
        let mut set = std::collections::HashSet::new();
        self.collect_self_fields(&mut set);
        !set.is_empty()
    }

    pub fn map_bound_exprs(&self, f: &mut impl FnMut(&BoundExpr) -> BoundExpr) -> Self {
        match self {
            Self::IntRange { lo, hi, inclusive } => Self::IntRange {
                lo: lo.as_ref().map(&mut *f),
                hi: hi.as_ref().map(f),
                inclusive: *inclusive,
            },
            Self::ArrayLen { lo, hi, inclusive } => Self::ArrayLen {
                lo: lo.as_ref().map(&mut *f),
                hi: hi.as_ref().map(f),
                inclusive: *inclusive,
            },
            Self::SingletonExpr(b) => Self::SingletonExpr(f(b)),
            Self::ValueUnion(members) => Self::ValueUnion(
                members
                    .iter()
                    .map(|m| match m {
                        ValueUnionMember::IntRange { lo, hi, inclusive } => {
                            ValueUnionMember::IntRange {
                                lo: lo.as_ref().map(&mut *f),
                                hi: hi.as_ref().map(&mut *f),
                                inclusive: *inclusive,
                            }
                        }
                        other => other.clone(),
                    })
                    .collect(),
            ),
            Self::Pred(pred) => {
                let mapped = pred
                    .map_atoms(&mut |a| {
                        Some(match a {
                            RefinementAtom::Bound(b) => RefinementAtom::Bound(f(b)),
                            other => other.clone(),
                        })
                    })
                    .unwrap_or_else(|| pred.clone());
                Self::Pred(mapped)
            }
            other => other.clone(),
        }
    }
}
