use std::collections::HashSet;

use lang_source::{span::Span, symbol::Symbol};

#[derive(Clone, Debug)]
pub struct Spanned<T> {
    pub value: T,
    pub span: Span,
}

impl<T> Spanned<T> {
    pub const fn new(value: T, span: Span) -> Self {
        Self { value, span }
    }
}

pub type Name = Spanned<String>;

impl Name {
    /// Intern this identifier into the global 4-byte `Symbol` table.
    pub fn symbol(&self) -> Symbol {
        lang_source::symbol::intern(&self.value)
    }
}

macro_rules! arenas {
    ($(($id:ident, $node:ty, $field:ident, $push:ident, $get:ident)),* $(,)?) => {
        $(
            #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
            pub struct $id(usize);
        )*
        #[derive(Clone, Copy, Debug)]
        pub(crate) struct AstLen {
            $( $field: usize, )*
            macro_insertions: usize,
            arm_contracts: usize,
        }

        #[derive(Clone, Debug, Default)]
        pub struct Ast {
            $( $field: Vec<Spanned<$node>>, )*
            grouped: HashSet<ExprId>,
            // Keyed by the authored module token. Unlike arena ids, those
            // positions are stable across parser checkpoints.
            pub(crate) fragment_modules: std::collections::BTreeMap<usize,bool>,
            macro_insertions: Vec<crate::macro_syntax::MacroInsertion>,
            arm_contracts: Vec<ArmContract>,
            pub items: Vec<StmtId>,
        }

        impl Ast {
            $(
                pub(crate) fn $push(&mut self, span: Span, value: $node) -> $id {
                    let id = $id(self.$field.len());
                    self.$field.push(Spanned::new(value, span));
                    id
                }

                pub fn $get(&self, id: $id) -> &Spanned<$node> {
                    self.$field.get(id.0).unwrap_or_else(|| lang_source::ice!("invalid syntax node {:?}", id))
                }
            )*

            pub(crate) fn snapshot_len(&self) -> AstLen {
                AstLen {
                    $( $field: self.$field.len(), )*
                    macro_insertions: self.macro_insertions.len(),
                    arm_contracts: self.arm_contracts.len(),
                }
            }

            pub(crate) fn truncate(&mut self, len: AstLen) {
                $( self.$field.truncate(len.$field); )*
                self.macro_insertions.truncate(len.macro_insertions);
                self.arm_contracts.truncate(len.arm_contracts);
                self.grouped.retain(|id| id.0 < len.exprs);
            }
        }
    };
}

arenas! {
    (ExprId, Expr, exprs, add_expr, expr),
    (TypeId, Type, types, add_ty, ty),
    (PatternId, Pattern, patterns, add_pattern, pattern),
    (StmtId, Stmt, statements, add_stmt, stmt),
}

impl Ast {
    pub fn fragment_module(&self, start: usize) -> Option<bool> {
        self.fragment_modules.get(&start).copied()
    }

    pub fn quoted_type(&self, ty: TypeId) -> Option<TypeId> {
        let Type::Named(path) = &self.ty(ty).value else {
            return None;
        };
        let [segment] = &path.segments[..] else {
            return None;
        };
        let [GenericArg::Type(inner)] = &segment.arguments[..] else {
            return None;
        };
        (segment.name.value == "quote").then_some(*inner)
    }

    pub fn fragment_position(&self, ty: TypeId) -> Option<crate::macro_syntax::MacroPosition> {
        let Type::Named(path) = &self.ty(ty).value else {
            return None;
        };
        let [module, kind] = path.segments.as_slice() else {
            return None;
        };
        if !self
            .fragment_module(module.name.span.start)
            .unwrap_or(module.name.value == "Macro")
        {
            return None;
        }
        crate::macro_syntax::MacroPosition::from_type_name(&kind.name.value)
    }

    pub fn arm_contracts(&self, value: ExprId) -> impl Iterator<Item = &ArmContract> {
        self.arm_contracts
            .iter()
            .filter(move |contract| contract.value == value)
    }

    pub(crate) fn add_arm_contract(&mut self, contract: ArmContract) {
        self.arm_contracts.push(contract);
    }

    pub fn macro_insertions(&self) -> &[crate::macro_syntax::MacroInsertion] {
        &self.macro_insertions
    }

    pub(crate) fn add_macro_insertion(&mut self, insertion: crate::macro_syntax::MacroInsertion) {
        self.macro_insertions.push(insertion);
    }

    pub(crate) fn add_group(&mut self, span: Span, inner: ExprId) -> ExprId {
        if let Some(node) = self.exprs.get_mut(inner.0) {
            node.span = span;
        }
        self.grouped.insert(inner);
        inner
    }

    pub fn is_grouped(&self, id: ExprId) -> bool {
        self.grouped.contains(&id)
    }

    pub fn navigation_chain(&self, root: ExprId) -> Option<(ExprId, Vec<ExprId>)> {
        let mut steps = Vec::new();
        let mut current = root;
        let mut safe = false;
        loop {
            if current != root && self.grouped.contains(&current) {
                break;
            }
            match self.expr(current).value {
                Expr::Member {
                    base, safe: step, ..
                }
                | Expr::Raw { base, safe: step }
                | Expr::Index {
                    base, safe: step, ..
                } => {
                    safe |= step;
                    steps.push(current);
                    current = base;
                }
                _ => break,
            }
        }
        steps.reverse();
        safe.then_some((current, steps))
    }

    pub fn statements(&self) -> impl Iterator<Item = &Spanned<Stmt>> {
        self.statements.iter()
    }

    pub fn expressions(&self) -> impl Iterator<Item = &Spanned<Expr>> {
        self.exprs.iter()
    }

    pub fn patterns(&self) -> impl Iterator<Item = &Spanned<Pattern>> {
        self.patterns.iter()
    }

    pub fn types_iter(&self) -> impl Iterator<Item = &Spanned<Type>> {
        self.types.iter()
    }

    pub fn refined_named_guards(&self, ty: TypeId) -> Vec<&Path> {
        fn collect<'a>(ast: &'a Ast, ty: TypeId, out: &mut Vec<&'a Path>) {
            if let Type::Refined(base, preds) = &ast.ty(ty).value {
                if let Some(b) = base {
                    collect(ast, *b, out);
                }
                for pred in preds {
                    if let RefinementPred::Named(path) = pred {
                        out.push(path);
                    }
                }
            }
        }
        let mut out = Vec::new();
        collect(self, ty, &mut out);
        out
    }

    pub fn refined_named_guards_opt(&self, ty: Option<TypeId>) -> Vec<&Path> {
        ty.map_or_else(Vec::new, |id| self.refined_named_guards(id))
    }

    pub fn generic_param_named_guards(&self, param: &GenericParam) -> Vec<&Path> {
        let mut out = Vec::new();
        for &b in &param.bound {
            out.extend(self.refined_named_guards(b));
        }
        out
    }

    pub fn slice_parts<'a>(
        &self,
        items: &'a [PatternId],
    ) -> (&'a [PatternId], Option<PatternId>, &'a [PatternId]) {
        let Some(index) = items
            .iter()
            .position(|&id| matches!(self.pattern(id).value, Pattern::Rest(_)))
        else {
            return (items, None, &[]);
        };
        let (before, remainder) = items.split_at(index);
        let Some((&rest, after)) = remainder.split_first() else {
            lang_source::ice!("missing slice rest pattern");
        };
        (before, Some(rest), after)
    }
}

#[derive(Clone, Debug)]
pub struct Path {
    pub segments: Vec<Segment>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Segment {
    pub name: Name,
    pub arguments: Vec<GenericArg>,
}

#[derive(Clone, Debug)]
pub enum GenericArg {
    Type(TypeId),
    Value(ExprId),
    Mode(Storage),
    Effect(Vec<Path>, Span),
}

impl GenericArg {
    pub const fn as_type_id(&self) -> Option<TypeId> {
        match self {
            Self::Type(ty) => Some(*ty),
            Self::Value(_) | Self::Mode(_) | Self::Effect(..) => None,
        }
    }

    pub const fn as_value_expr(&self) -> Option<ExprId> {
        match self {
            Self::Value(expr) => Some(*expr),
            Self::Type(_) | Self::Mode(_) | Self::Effect(..) => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GenericParam {
    pub name: Name,
    pub is_effect: bool,
    pub bound: Vec<TypeId>,
    pub default: Option<GenericArg>,
}

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Visibility {
    #[default]
    Private,
    Package,
    Public,
}

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RepVisibility {
    #[default]
    Transparent,
    Package,
    Sub,
}

impl RepVisibility {
    pub const fn is_sealed(self) -> bool {
        !matches!(self, Self::Transparent)
    }

    pub const fn as_str(self) -> Option<&'static str> {
        match self {
            Self::Transparent => None,
            Self::Package => Some("pkg"),
            Self::Sub => Some("sub"),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum Mode {
    #[default]
    Plain,
    Ref,
    Mut,
    Shared,
    New,
    Via,
}

impl Mode {
    pub const fn as_str(self) -> Option<&'static str> {
        match self {
            Self::Plain => None,
            Self::Ref => Some("ref"),
            Self::Mut => Some("mut"),
            Self::Shared => Some("^mut"),
            Self::New => Some("new"),
            Self::Via => Some("via"),
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Storage {
    pub variable: bool,
    pub mode: Mode,
    pub slot_path: Option<Path>,
    pub mode_path: Option<Path>,
    pub slot_expr: Option<ExprId>,
    pub access_expr: Option<ExprId>,
    pub bind_slot: bool,
    pub bind_mode: bool,
    pub keyword_span: Option<Span>,
    pub mode_span: Option<Span>,
}

impl Storage {
    pub fn is_plain(&self) -> bool {
        !self.variable
            && self.mode == Mode::Plain
            && self.slot_path.is_none()
            && self.mode_path.is_none()
            && self.slot_expr.is_none()
            && self.access_expr.is_none()
            && !self.bind_slot
            && !self.bind_mode
    }
}

#[derive(Clone, Debug)]
pub struct Argument {
    pub name: Option<Name>,
    pub mode: Mode,
    pub mode_span: Option<Span>,
    pub pipe_span: Option<Span>,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub struct Parameter {
    pub name: Option<Name>,
    pub pattern: Option<PatternId>,
    pub is_meta: bool,
    pub mode: Mode,
    pub mode_span: Option<Span>,
    pub ty: Option<TypeId>,
    pub default: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub enum ForbiddenBehavior {
    Gc,
    Alloc,
    Ctl,
    Block,
    Panic,
    Abort,
    Diverge,
}

impl ForbiddenBehavior {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "gc" => Some(Self::Gc),
            "alloc" => Some(Self::Alloc),
            "ctl" => Some(Self::Ctl),
            "block" => Some(Self::Block),
            "panic" => Some(Self::Panic),
            "abort" => Some(Self::Abort),
            "diverge" => Some(Self::Diverge),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Gc => "gc",
            Self::Alloc => "alloc",
            Self::Ctl => "ctl",
            Self::Block => "block",
            Self::Panic => "panic",
            Self::Abort => "abort",
            Self::Diverge => "diverge",
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Obligations {
    pub effects: Vec<Path>,
    pub effect_spans: Vec<Span>,
    pub open_effects: bool,
    pub forbids: Vec<Path>,
    pub with_effects: Vec<Path>,
    pub with_effect_spans: Vec<Span>,
    pub state: Vec<StateClause>,
    pub open_state: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StateKind {
    Environment,
    NoUp,
    Detach,
    Env,
}

#[derive(Clone, Debug)]
pub struct StateClause {
    pub kind: StateKind,
    pub bindings: Vec<(Storage, Path)>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum RefinementPred {
    Named(Path),
    Expr(ExprId),
    Lambda {
        param: Name,
        body: ExprId,
        span: Span,
    },
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        span: Span,
    },
    In {
        target: InTarget,
        span: Span,
    },
}

impl RefinementPred {
    pub fn as_path(&self) -> Option<&Path> {
        match self {
            Self::Named(path) => Some(path),
            Self::Expr(_) | Self::Lambda { .. } | Self::Range { .. } | Self::In { .. } => None,
        }
    }

    pub fn span(&self, ast: &Ast) -> Span {
        match self {
            Self::Named(path) => path.span,
            Self::Expr(expr) => ast.expr(*expr).span,
            Self::Lambda { span, .. } | Self::Range { span, .. } | Self::In { span, .. } => *span,
        }
    }
}

#[derive(Clone, Debug)]
pub enum ArrayLen {
    Expr(ExprId),
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    PatternBinding(Name),
    PatternWildcard,
}

#[derive(Clone, Debug)]
pub enum WhereProofKind {
    Entry(RefinementPred),
    Exit(RefinementPred),
    Recur(Vec<ExprId>),
}

#[derive(Clone, Debug)]
pub struct WhereProof {
    pub kind: WhereProofKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct Signature {
    pub is_ctl: bool,
    pub is_linear: bool,
    pub ctl_span: Option<Span>,
    pub params: Vec<Parameter>,
    pub params_close_span: Span,
    pub obligations: Obligations,
    pub arrow_span: Span,
    pub result_mode: Mode,
    pub result_mode_span: Option<Span>,
    pub result_sources: Vec<Name>,
    pub result_contained: Vec<(Storage, Path)>,
    pub result: Option<TypeId>,
    pub where_proofs: Vec<WhereProof>,
}

#[derive(Clone, Debug, Default)]
pub struct LoopSpec {
    pub invariants: Vec<WhereProof>,
    pub helpers: Vec<StmtId>,
}

#[derive(Clone, Debug)]
pub struct Function {
    pub name: Name,
    pub is_meta: bool,
    pub is_with: bool,
    pub write_mode: Mode,
    pub generics: Vec<GenericParam>,
    pub signature: Signature,
    pub helpers: Vec<StmtId>,
    pub body: Option<ExprId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypeKind {
    Alias,
    Nominal,
}

#[derive(Clone, Debug)]
pub struct TypeDecl {
    pub name: Name,
    pub kind: TypeKind,
    pub rep_vis: RepVisibility,
    pub rep_vis_span: Option<Span>,
    pub is_linear: bool,
    pub generics: Vec<GenericParam>,
    pub definition: TypeDefinition,
    /// Span covering the representation body (`(...)` for nominal data types, `{ ... }` for sum types).
    pub body_span: Option<Span>,
}

impl TypeDecl {
    pub fn type_params(&self) -> &[GenericParam] {
        match &self.definition {
            TypeDefinition::Function(params, _, _) | TypeDefinition::BuiltinFunction(params, _) => {
                params
            }
            _ => &self.generics,
        }
    }

    pub fn is_nominal_type_fn(&self) -> bool {
        matches!(
            self.definition,
            TypeDefinition::Function(_, TypeFnReturn::Nominal, _)
                | TypeDefinition::BuiltinFunction(_, TypeFnReturn::Nominal)
        )
    }

    pub fn is_sum_type_fn(&self) -> bool {
        matches!(
            self.definition,
            TypeDefinition::Function(_, TypeFnReturn::Sum, _)
                | TypeDefinition::BuiltinFunction(_, TypeFnReturn::Sum)
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TypeFnReturn {
    Type(TypeId),
    Nominal,
    Sum,
}

#[derive(Clone, Debug)]
pub enum TypeDefinition {
    Data(TypeId),
    Function(Vec<GenericParam>, TypeFnReturn, ExprId),
    BuiltinFunction(Vec<GenericParam>, TypeFnReturn),
    Sum(Vec<Variant>),
    Unit,
    Sealed,
}

#[derive(Clone, Debug)]
pub enum SumLiteralItem {
    Static(Variant),
    Expansion(TemplateExpansion<SumLiteralItem>),
    Generated {
        tag: ExprId,
        payload: Option<Vec<(Storage, TypeId)>>,
    },
}

#[derive(Clone, Debug)]
pub enum Variant {
    Constructor {
        name: Name,
        payload: Option<Vec<(Storage, TypeId)>>,
        result: Option<TypeId>,
        attrs: Vec<ExprId>,
    },
    Spread(TypeId),
}

#[derive(Clone, Debug)]
pub struct Import {
    pub file: Option<Vec<Name>>,
    pub modules: Vec<Name>,
    pub target: ImportTarget,
}

#[derive(Clone, Debug)]
pub enum ImportTarget {
    Module(Option<Name>),
    Items(Vec<(Name, Option<Name>)>),
    Glob,
}

#[derive(Clone, Debug)]
pub struct Handler {
    pub is_ctl: bool,
    pub operation: Path,
    pub mode: Mode,
    pub mode_span: Option<Span>,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub visibility: Visibility,
    pub attrs: Vec<ExprId>,
    pub kind: StmtKind,
}

#[derive(Clone, Debug)]
pub struct Binding {
    pub storage: Storage,
    pub pattern: PatternId,
    pub ty: Option<TypeId>,
    pub value: Option<ExprId>,
    pub fallback: Option<ExprId>,
    pub is_meta: bool,
}

#[derive(Clone, Debug)]
pub enum StmtKind {
    Macro(Box<crate::macro_syntax::MacroDefinition>),
    Function(Box<Function>),
    Type(Box<TypeDecl>),
    Effect {
        name: Name,
        rep_vis: RepVisibility,
        is_ctl: bool,
        generics: Vec<GenericParam>,
        operations: Vec<StmtId>,
    },
    EffectAlias {
        name: Name,
        generics: Vec<GenericParam>,
        items: Vec<Path>,
    },
    Sub {
        name: Name,
        items: Vec<StmtId>,
    },
    ForeignUse {
        name: Name,
        target: Vec<Name>,
        target_span: Span,
        module_override: Option<(String, Span)>,
        items: Vec<StmtId>,
    },
    ModuleForbids(Vec<Path>),
    Import(Import),
    Binding(Box<Binding>),
    Defer {
        guarded: bool,
        target: Option<Name>,
        body: ExprId,
    },
    With(Vec<Handler>),
    WithCall {
        call: ExprId,
        binding: Option<PatternId>,
    },
    Expr(ExprId),
    Error,
}

#[derive(Clone, Debug)]
pub struct TypeField {
    pub name: Name,
    pub visibility: RepVisibility,
    pub storage: Storage,
    pub ty: TypeId,
    pub default: Option<ExprId>,
    pub attrs: Vec<ExprId>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum FieldTail {
    Open,
    Named(Name),
}

#[derive(Clone, Debug)]
pub enum Type {
    PatternBinding(Name),
    PatternWildcard,
    PatternLiteral(Literal),
    Named(Path),
    Unit,
    Tuple(Vec<(Storage, TypeId)>),
    TupleAny,
    Array(Storage, TypeId),
    Map(TypeId, Storage, TypeId),
    Result(TypeId, TypeId),
    Option(TypeId),
    Record {
        fields: Vec<TypeField>,
        tail: Option<FieldTail>,
    },
    Mapped {
        storage: Storage,
        pattern: PatternId,
        iterable: ExprId,
        key: ExprId,
        field: TypeId,
    },
    MappedTuple {
        storage: Storage,
        pattern: PatternId,
        iterable: ExprId,
        elem: TypeId,
    },
    Callable(Box<Signature>),
    TypeFn {
        any_params: bool,
        params: Vec<TypeId>,
        result: TypeId,
    },
    TypeValue(Option<TypeId>),
    SumLiteral(Vec<SumLiteralItem>),
    CallablePattern {
        any_params: bool,
        params: Vec<(Mode, TypeId)>,
        obligations: Obligations,
        result_mode: Option<Mode>,
        result: TypeId,
    },
    Project {
        base: TypeId,
        field: Member,
    },
    Raw(TypeId),
    NominalPattern {
        outer: Option<Name>,
        payload: TypeId,
    },
    SumPattern {
        outer: Option<Name>,
        variants: Vec<SumVariantPattern>,
        rest: bool,
    },
    TypeSet(Vec<TypeId>),
    Refined(Option<TypeId>, Vec<RefinementPred>),
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    SizedArray {
        storage: Storage,
        len: ArrayLen,
        elem: TypeId,
    },
    Literal(Literal),
    StaticExpr(ExprId),
    Macro(ExprId),
}

#[derive(Clone, Debug)]
pub struct SumVariantPattern {
    pub name: Name,
    pub payload: Option<Vec<TypeId>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiteralKind {
    Bool,
    Int,
    Char,
    F64,
    String,
    RawString,
    Bytes,
    RawBytes,
}

#[derive(Clone, Debug)]
pub struct Literal {
    pub kind: LiteralKind,
    pub text: String,
}

#[derive(Clone, Debug)]
pub enum Member {
    Name(Name),
    Index(Name),
    Computed(ExprId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Transfer {
    Return,
    Leave,
    Onward,
}

#[derive(Clone, Debug)]
pub enum StringPart {
    Text(String),
    Interpolation(ExprId),
}

/// The signature attached to one generated sequence. Empty sequences still
/// constrain the subject. Nested generators can constrain the same body.
#[derive(Clone, Debug)]
pub struct ArmContract {
    pub value: ExprId,
    pub subject: TypeId,
    pub result: TypeId,
    pub bodies: Vec<ExprId>,
}

#[derive(Clone, Debug)]
pub enum MatchArm {
    Case {
        pattern: PatternId,
        guard: Option<Condition>,
        body: ExprId,
    },
    Expansion(TemplateExpansion<MatchArm>),
}

/// A structurally balanced sequence whose data depends on specialization.
/// These nodes are introduced by the template evaluator only. Neither a
/// keyword nor punctuation in a user program can construct one.
#[derive(Clone, Debug)]
pub enum TemplateExpansion<Item> {
    Each {
        pattern: PatternId,
        source: ExprId,
        items: Vec<Item>,
        span: Span,
    },
    Select {
        condition: Condition,
        yes: Vec<Item>,
        no: Vec<Item>,
        span: Span,
    },
}

impl<Item> TemplateExpansion<Item> {
    pub fn map<Output>(
        &self,
        mut convert: impl FnMut(&[Item]) -> Vec<Output>,
    ) -> TemplateExpansion<Output> {
        match self {
            Self::Each {
                pattern,
                source,
                items,
                span,
            } => TemplateExpansion::Each {
                pattern: *pattern,
                source: *source,
                items: convert(items),
                span: *span,
            },
            Self::Select {
                condition,
                yes,
                no,
                span,
            } => TemplateExpansion::Select {
                condition: condition.clone(),
                yes: convert(yes),
                no: convert(no),
                span: *span,
            },
        }
    }

    pub fn children(&self) -> impl Iterator<Item = &Item> {
        let (first, second): (&[Item], &[Item]) = match self {
            Self::Each { items, .. } => (items, &[]),
            Self::Select { yes, no, .. } => (yes, no),
        };
        first.iter().chain(second)
    }
}

impl MatchArm {
    pub fn as_case(&self) -> Option<(PatternId, Option<&Condition>, ExprId)> {
        match self {
            Self::Case {
                pattern,
                guard,
                body,
            } => Some((*pattern, guard.as_ref(), *body)),
            _ => None,
        }
    }

    pub fn for_each_case(&self, f: &mut impl FnMut(PatternId, Option<&Condition>, ExprId)) {
        match self {
            Self::Case {
                pattern,
                guard,
                body,
            } => f(*pattern, guard.as_ref(), *body),
            Self::Expansion(crate::syntax::TemplateExpansion::Each { items: arms, .. }) => {
                for arm in arms {
                    arm.for_each_case(f);
                }
            }
            Self::Expansion(crate::syntax::TemplateExpansion::Select { yes, no, .. }) => {
                for arm in yes {
                    arm.for_each_case(f);
                }
                for arm in no {
                    arm.for_each_case(f);
                }
            }
        }
    }

    pub fn for_each_expr(&self, f: &mut impl FnMut(ExprId)) {
        match self {
            Self::Case { guard, body, .. } => {
                if let Some(cond) = guard {
                    for item in &cond.items {
                        match item {
                            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => f(*e),
                        }
                    }
                }
                f(*body);
            }
            Self::Expansion(crate::syntax::TemplateExpansion::Each {
                source,
                items: arms,
                ..
            }) => {
                f(*source);
                for arm in arms {
                    arm.for_each_expr(f);
                }
            }
            Self::Expansion(crate::syntax::TemplateExpansion::Select {
                condition,
                yes,
                no,
                ..
            }) => {
                for item in &condition.items {
                    match item {
                        ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => f(*e),
                    }
                }
                for arm in yes {
                    arm.for_each_expr(f);
                }
                for arm in no {
                    arm.for_each_expr(f);
                }
            }
        }
    }

    pub fn any_case(
        &self,
        f: &mut impl FnMut(PatternId, Option<&Condition>, ExprId) -> bool,
    ) -> bool {
        match self {
            Self::Case {
                pattern,
                guard,
                body,
            } => f(*pattern, guard.as_ref(), *body),
            Self::Expansion(crate::syntax::TemplateExpansion::Each { items: arms, .. }) => {
                arms.iter().any(|a| a.any_case(f))
            }
            Self::Expansion(crate::syntax::TemplateExpansion::Select { yes, no, .. }) => {
                yes.iter().any(|a| a.any_case(f)) || no.iter().any(|a| a.any_case(f))
            }
        }
    }

    pub fn any_expr(&self, f: &mut impl FnMut(ExprId) -> bool) -> bool {
        match self {
            Self::Case { guard, body, .. } => {
                guard.as_ref().is_some_and(|cond| {
                    cond.items.iter().any(|item| match item {
                        ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => f(*e),
                    })
                }) || f(*body)
            }
            Self::Expansion(crate::syntax::TemplateExpansion::Each {
                source,
                items: arms,
                ..
            }) => f(*source) || arms.iter().any(|a| a.any_expr(f)),
            Self::Expansion(crate::syntax::TemplateExpansion::Select {
                condition,
                yes,
                no,
                ..
            }) => {
                condition.items.iter().any(|item| match item {
                    ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => f(*e),
                }) || yes.iter().any(|a| a.any_expr(f))
                    || no.iter().any(|a| a.any_expr(f))
            }
        }
    }
}

#[derive(Clone, Debug)]
pub enum GuardArm {
    Wildcard(ExprId),
    Cond { condition: Condition, body: ExprId },
}

#[derive(Clone, Debug)]
pub struct LoopInit {
    pub value: ExprId,
    pub mode: Mode,
    pub mode_span: Option<Span>,
    pub pattern: PatternId,
}

#[derive(Clone, Debug)]
pub struct RecurArg {
    pub name: Option<Name>,
    pub mode: Mode,
    pub mode_span: Option<Span>,
    pub value: ExprId,
}

#[derive(Clone, Debug)]
pub enum ConditionItem {
    Expr(ExprId),
    Let {
        mode: Mode,
        pattern: PatternId,
        value: ExprId,
        span: Span,
    },
}

#[derive(Clone, Debug)]
pub struct Condition {
    pub items: Vec<ConditionItem>,
    pub span: Span,
}

impl Condition {
    pub fn as_single_expr(&self) -> Option<ExprId> {
        match self.items.as_slice() {
            [ConditionItem::Expr(expr)] => Some(*expr),
            _ => None,
        }
    }

    pub fn has_let(&self) -> bool {
        self.items
            .iter()
            .any(|item| matches!(item, ConditionItem::Let { .. }))
    }
}

#[derive(Clone, Debug)]
pub enum InTarget {
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
        span: Span,
    },
    Expr(ExprId),
}

#[derive(Clone, Debug)]
pub struct ValueField {
    pub name: Name,
    pub storage: Storage,
    /// The field initializer. A shorthand field is a path at the name span.
    pub expression: ExprId,
    pub shorthand: bool,
}

impl ValueField {
    pub fn explicit_value(&self) -> Option<ExprId> {
        (!self.shorthand).then_some(self.expression)
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Macro(Box<crate::macro_syntax::MacroExpression>),
    Path(Path),
    Unit,
    Literal(Literal),
    Interpolated(Vec<StringPart>),
    Block {
        statements: Vec<StmtId>,
        helpers: Vec<StmtId>,
    },
    Unary {
        op: Name,
        value: ExprId,
    },
    Binary {
        op: Name,
        left: ExprId,
        right: ExprId,
    },
    Cast {
        value: ExprId,
        target: TypeId,
    },
    Pipeline {
        value: ExprId,
        pipe_span: Span,
        mode: Mode,
        mode_span: Option<Span>,
        target: ExprId,
        propagate: Option<Span>,
    },
    In {
        value: ExprId,
        target: InTarget,
        pipe_span: Option<Span>,
    },
    Derive {
        base: ExprId,
        draft: Name,
        body: ExprId,
        shorthand: bool,
        pipe_span: Option<Span>,
    },
    Member {
        base: ExprId,
        member: Member,
        safe: bool,
    },
    Raw {
        base: ExprId,
        safe: bool,
    },
    Index {
        base: ExprId,
        index: ExprId,
        safe: bool,
    },
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    Call {
        callee: ExprId,
        args: Vec<Argument>,
    },
    Wrap {
        path: Path,
        args: Vec<Argument>,
    },
    DynamicMember {
        path: Path,
        member: ExprId,
        args: Option<Vec<Argument>>,
    },
    Record {
        name: Option<Path>,
        fields: Vec<ValueField>,
        spread: Option<ExprId>,
    },
    MappedRecord {
        name: Option<Path>,
        storage: Storage,
        pattern: PatternId,
        iterable: ExprId,
        key: ExprId,
        value: ExprId,
    },
    Array(Vec<ExprId>),
    ArrayComp {
        mode: Mode,
        mode_span: Option<Span>,
        pattern: PatternId,
        source: ExprId,
        body: ExprId,
    },
    MapComp {
        mode: Mode,
        mode_span: Option<Span>,
        pattern: PatternId,
        source: ExprId,
        key: ExprId,
        value: ExprId,
    },
    Tuple(Vec<ExprId>),
    MappedTuple {
        pattern: PatternId,
        iterable: ExprId,
        value: ExprId,
    },
    Map(Vec<(ExprId, ExprId)>),
    Quote(QuoteTarget),
    Meta(ExprId),
    If {
        is_meta: bool,
        condition: Condition,
        yes: ExprId,
        no: Option<ExprId>,
    },
    Per {
        is_meta: bool,
        source: ExprId,
        mode: Mode,
        mode_span: Option<Span>,
        pattern: PatternId,
        state: Option<Box<LoopInit>>,
        spec: LoopSpec,
        body: ExprId,
        exit: Option<ExprId>,
    },
    Loop {
        allow_diverge: bool,
        inits: Vec<LoopInit>,
        spec: LoopSpec,
        body: ExprId,
        exit: Option<ExprId>,
    },
    RecurJump {
        args: Vec<RecurArg>,
    },
    Match {
        is_meta: bool,
        mode: Mode,
        value: ExprId,
        arms: Vec<MatchArm>,
    },
    GuardMatch {
        is_meta: bool,
        arms: Vec<GuardArm>,
    },
    Closure {
        params: Vec<Parameter>,
        obligations: Obligations,
        body: ExprId,
    },
    Accessor(Vec<(bool, AccessorStep)>),
    Transfer {
        kind: Transfer,
        value: Option<ExprId>,
    },
    TailJump {
        target: Path,
        args: Vec<Argument>,
    },
    Hole,
}

#[derive(Clone, Debug)]
pub enum QuoteTarget {
    Type(TypeId),
    Effect(Path),
    DynamicMember {
        is_effect: bool,
        path: Path,
        member: ExprId,
    },
}

#[derive(Clone, Debug)]
pub enum AccessorStep {
    Member(Member),
    Raw,
}

#[derive(Clone, Debug)]
pub struct PatternField {
    pub name: Name,
    pub storage: Storage,
    pub pattern: Option<PatternId>,
}

#[derive(Clone, Debug, Default)]
pub enum RecordRest {
    #[default]
    None,
    Ignore,
    Bind(Name),
}

impl RecordRest {
    pub fn is_present(&self) -> bool {
        !matches!(self, Self::None)
    }

    pub fn binding(&self) -> Option<&Name> {
        match self {
            Self::Bind(name) => Some(name),
            Self::None | Self::Ignore => None,
        }
    }
}

#[derive(Clone, Debug)]
pub enum Pattern {
    Macro(ExprId),
    Wildcard,
    Unit,
    Binding(Storage, Name),
    Literal(Literal),
    Or(Vec<PatternId>),
    Tuple(Vec<PatternId>),
    Slice {
        text: bool,
        elements: Vec<PatternId>,
    },
    Rest(Option<Name>),
    Constructor(Path, Option<Vec<PatternId>>),
    DynamicConstructor {
        path: Path,
        tag: ExprId,
        payload: Option<PatternId>,
    },
    Wrap(Path, Vec<PatternId>),
    Record {
        fields: Vec<PatternField>,
        rest: RecordRest,
    },
    Range {
        start: Option<ExprId>,
        end: Option<ExprId>,
        inclusive: bool,
    },
    RangeBind {
        lo: Name,
        hi: Name,
        inclusive: bool,
    },
    Subset {
        ty: TypeId,
        binding: PatternId,
    },
    Typed {
        pattern: PatternId,
        ty: TypeId,
    },
    Type(TypeId),
    TypeBinding(Name),
}

#[derive(Clone, Copy, Debug)]
pub struct InputCheck {
    pub declared: TypeId,
    pub expression: ExprId,
    pub is_static: bool,
}

impl Ast {
    /// Attach a group of detached checks to the next real statement.
    /// Earlier strict inputs have run at that point. A probe itself never
    /// becomes a runtime statement or changes a block's result type.
    pub fn take_quote_probes(
        &mut self,
        is_probe: impl Fn(Span) -> bool,
    ) -> Result<std::collections::HashMap<StmtId, Vec<InputCheck>>, Span> {
        let mut checks = std::collections::HashMap::new();
        for expression in &mut self.exprs {
            let Expr::Block { statements, .. } = &mut expression.value else {
                continue;
            };
            let mut pending = Vec::new();
            statements.retain(|statement| {
                let Some(node) = self.statements.get(statement.0) else {
                    return true;
                };
                if is_probe(node.span)
                    && let StmtKind::Binding(binding) = &node.value.kind
                    && let (Some(ty), Some(value)) = (binding.ty, binding.value)
                {
                    pending.push(InputCheck {
                        declared: ty,
                        expression: value,
                        is_static: binding.is_meta,
                    });
                    return false;
                }
                if !pending.is_empty() {
                    checks.insert(*statement, std::mem::take(&mut pending));
                }
                true
            });
            // Every generated input list ends with a result binding or ().
            // Do not silently discard a detached check on malformed output.
            if !pending.is_empty() {
                return Err(expression.span);
            }
        }
        Ok(checks)
    }
}
