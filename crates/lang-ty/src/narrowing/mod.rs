mod constrain;
mod invalidate;
mod patterns;
mod queries;
mod relate;
mod widen;

pub(crate) use widen::WidenLoopInput;

use std::{
    collections::{HashMap, HashSet},
    ops::{Deref, DerefMut},
    sync::{Arc, OnceLock},
};

use lang_hir::DefinitionId;
use lang_source::{
    diag::Code,
    span::{FileId, Span},
};
use lang_syntax::syntax::{Condition, Expr, ExprId, Member, Pattern, PatternId};
use num_traits::ToPrimitive;

use super::{
    Ty, Value,
    check::{Checker, Env},
    proofs::CallReturnProof,
    solver::{Atom, Dbm, PathStep, Place},
};

/// Copy-on-Write `Arc<Dbm>` wrapper so `Env::clone()` is O(1), empty `Refinements` share a
/// process-wide singleton without allocating, `join` short-circuits identical pointers in O(1),
/// and invalidation methods skip `Arc::make_mut` whenever the DBM is empty or `unsat`.
#[derive(Clone, Debug)]
pub(super) struct CowDbm(Arc<Dbm>);

impl CowDbm {
    fn empty() -> Self {
        static EMPTY: OnceLock<Arc<Dbm>> = OnceLock::new();
        Self(Arc::clone(EMPTY.get_or_init(|| Arc::new(Dbm::new()))))
    }

    pub(super) fn join(a: &Self, b: &Self) -> Self {
        if Arc::ptr_eq(&a.0, &b.0) {
            return a.clone();
        }
        if a.0.unsat && !b.0.unsat {
            return b.clone();
        }
        if b.0.unsat && !a.0.unsat {
            return a.clone();
        }
        if (a.0.is_empty() && !b.0.unsat) || (b.0.is_empty() && !a.0.unsat) {
            return Self::empty();
        }
        Self::from(Dbm::join(&a.0, &b.0))
    }

    pub(super) fn project_out<F>(&mut self, pred: F)
    where
        F: FnMut(&Atom) -> bool,
    {
        if self.0.unsat || self.0.is_empty() {
            return;
        }
        Arc::make_mut(&mut self.0).project_out(pred);
    }

    pub(super) fn forget_temps(&mut self) {
        if self.0.unsat || self.0.is_empty() {
            return;
        }
        Arc::make_mut(&mut self.0).forget_temps();
    }

    pub(super) fn scope<T>(&mut self, f: impl FnOnce(&mut Dbm) -> T) -> T {
        Arc::make_mut(&mut self.0).scope(f)
    }

    pub(super) fn forget_matching<F>(&mut self, pred: F)
    where
        F: FnMut(&Atom) -> bool,
    {
        if self.0.unsat || self.0.is_empty() {
            return;
        }
        Arc::make_mut(&mut self.0).forget_matching(pred);
    }
}

impl Default for CowDbm {
    fn default() -> Self {
        Self::empty()
    }
}

impl From<Dbm> for CowDbm {
    fn from(dbm: Dbm) -> Self {
        if dbm.is_empty() {
            Self::empty()
        } else {
            Self(Arc::new(dbm))
        }
    }
}

impl Deref for CowDbm {
    type Target = Dbm;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl DerefMut for CowDbm {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.0)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Fact {
    pub(super) depth: usize,
    pub(super) is_none: bool,
    pub(super) invalidated: Option<(Code, Span)>,
}

#[derive(Clone, Default)]
pub(super) struct RefinementTables {
    pub(super) options: HashMap<Place, Fact>,
    pub(super) call_proofs: HashMap<ExprId, Vec<CallReturnProof>>,
    /// Pre-`pop`/`pop_entry` length snapshot keyed by the call expression span, consumed on
    /// immediate `Some`/`None` pattern branching.
    pub(super) pop_pre_lens: HashMap<Span, (Place, Atom)>,
    /// Places of `sub`-sealed mutable-invariant ADTs currently unpacked after in-place field mutation.
    pub(super) unpacked: HashSet<Place>,
    /// Enclosing `via` parameters whose top-level `Atom::Len` was optimistically preserved across
    /// an open `@&` call or aliasing `^mut` write; any proof relying on them excludes `^mut` (`Input::Shared`).
    pub(super) protected_via_lens: HashSet<DefinitionId>,
}

impl RefinementTables {
    fn empty_arc() -> Arc<Self> {
        static EMPTY: OnceLock<Arc<RefinementTables>> = OnceLock::new();
        Arc::clone(EMPTY.get_or_init(|| Arc::new(RefinementTables::default())))
    }

    fn is_empty(&self) -> bool {
        self.options.is_empty()
            && self.call_proofs.is_empty()
            && self.pop_pre_lens.is_empty()
            && self.unpacked.is_empty()
            && self.protected_via_lens.is_empty()
    }
}

/// Flow-sensitive refinement state. Both `dbm` and auxiliary `tables` use Copy-on-Write `Arc`
/// sharing with empty singletons so `Env::new()` allocates nothing and `Env::clone()` is O(1)
/// while `Env::split_dbm()` borrows `&tables.call_proofs` disjointly from `&mut dbm`.
#[derive(Clone)]
pub(super) struct Refinements {
    pub(super) dbm: CowDbm,
    pub(super) tables: Arc<RefinementTables>,
}

impl Default for Refinements {
    fn default() -> Self {
        Self {
            dbm: CowDbm::default(),
            tables: RefinementTables::empty_arc(),
        }
    }
}

impl Refinements {
    pub(super) fn from_parts(dbm: CowDbm, tables: RefinementTables) -> Self {
        let tables = if tables.is_empty() {
            RefinementTables::empty_arc()
        } else {
            Arc::new(tables)
        };
        Self { dbm, tables }
    }
}

impl Deref for Refinements {
    type Target = RefinementTables;

    fn deref(&self) -> &Self::Target {
        &self.tables
    }
}

impl DerefMut for Refinements {
    fn deref_mut(&mut self) -> &mut Self::Target {
        Arc::make_mut(&mut self.tables)
    }
}

impl Checker<'_> {
    pub(crate) fn place_in(&self, file: FileId, expr: ExprId) -> Option<Place> {
        let ast = self.ast(file);
        let node = ast.expr(expr);
        match &node.value {
            Expr::Path(path) => {
                let root = self.resolve(path.span)?;
                if self.hir.definition(root).kind == lang_hir::DefinitionKind::Type {
                    return None;
                }
                Some(Place {
                    root,
                    path: Vec::new(),
                })
            }
            Expr::Member {
                base,
                member,
                safe: false,
            } => {
                let mut place = self.place_in(file, *base)?;
                let step = match member {
                    Member::Name(name) => PathStep::field(&name.value),
                    Member::Index(name) => PathStep::Tuple(name.value.parse::<usize>().ok()?),
                    Member::Computed(expr) => {
                        match self.staging.static_values.get(&ast.expr(*expr).span)? {
                            Value::Int(v) => PathStep::Tuple(usize::try_from(v.to_i128()?).ok()?),
                            Value::Str(v) => PathStep::field(v),
                            _ => return None,
                        }
                    }
                };
                place.path.push(step);
                Some(place)
            }
            Expr::Index {
                base,
                index,
                safe: false,
            } => {
                let mut place = self.place_in(file, *base)?;
                let Expr::Literal(value) = &ast.expr(*index).value else {
                    return None;
                };
                let step = match super::literal(value).ok()? {
                    Value::Int(v) => PathStep::Index(v.to_i128()?),
                    Value::Str(v) => PathStep::key(&v),
                    _ => return None,
                };
                place.path.push(step);
                Some(place)
            }
            Expr::Raw { base, safe: false } => {
                let mut place = self.resolve_place_in(file, *base)?;
                place.path.push(PathStep::Inner);
                Some(place)
            }
            _ => None,
        }
    }

    pub(super) fn place(&self, env: &Env, expr: ExprId) -> Option<Place> {
        self.place_in(env.ctx.file, expr)
    }

    pub(crate) fn resolve_place_in(&self, file: FileId, expr: ExprId) -> Option<Place> {
        match &self.ast(file).expr(expr).value {
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.resolve_place_in(file, *value)
            }
            _ => self.place_in(file, expr),
        }
    }

    pub(super) fn resolve_place(&self, env: &Env, expr: ExprId) -> Option<Place> {
        self.resolve_place_in(env.ctx.file, expr)
    }

    pub(crate) fn resolve_local_in(&self, file: FileId, expr: ExprId) -> Option<DefinitionId> {
        match &self.ast(file).expr(expr).value {
            Expr::Path(path) => self.resolve(path.span),
            Expr::Unary { op, value } if matches!(op.value.as_str(), "ref" | "^mut") => {
                self.resolve_local_in(file, *value)
            }
            _ => None,
        }
    }

    pub(super) fn apply_refinement(&mut self, env: &Env, expr: ExprId, mut ty: Ty) -> Ty {
        let span = self.ast(env.ctx.file).expr(expr).span;
        self.proof_scratch.narrow_errors.remove(&span);
        self.proofs.narrowings.remove(&span);
        if env.flags.unrefined == Some(span) {
            return ty;
        }
        if let Some(place) = self.place(env, expr)
            && let Some(fact) = env.flow.refinements.options.get(&place)
        {
            if let Some((code, cause_span)) = fact.invalidated {
                self.proof_scratch
                    .narrow_errors
                    .insert(span, (code, cause_span));
            } else if fact.depth > 0 {
                for _ in 0..fact.depth {
                    if let Some(inner) = ty.as_option(self.hir) {
                        ty = inner.clone();
                    } else {
                        return ty;
                    }
                }
                self.proofs.narrowings.insert(span, fact.depth);
            }
        }
        ty
    }

    pub(super) fn is_known_none(&self, env: &Env, expr: ExprId) -> bool {
        self.place(env, expr).is_some_and(|place| {
            env.flow
                .refinements
                .options
                .get(&place)
                .is_some_and(|fact| fact.invalidated.is_none() && fact.is_none)
        })
    }

    pub(super) fn assumption_item(
        &mut self,
        env: &mut Env,
        item: &lang_syntax::syntax::ConditionItem,
        truth: bool,
    ) {
        match item {
            lang_syntax::syntax::ConditionItem::Expr(expr) => self.relate(env, *expr, truth),
            lang_syntax::syntax::ConditionItem::Let { pattern, value, .. } => {
                if truth {
                    self.seed_pattern_proofs(env, *pattern, *value);
                } else {
                    self.negate_pattern_proofs(env, *pattern, *value);
                }
                self.apply_pop_branch_proof(env, *pattern, *value, truth);
            }
        }
    }

    pub(super) fn is_irrefutable_pattern(
        &self,
        file: lang_source::span::FileId,
        pattern: PatternId,
    ) -> bool {
        let ast = self.ast(file);
        match &ast.pattern(pattern).value {
            Pattern::Wildcard | Pattern::Unit | Pattern::Binding(..) | Pattern::Rest(_) => true,
            Pattern::Tuple(items) => items.iter().all(|&p| self.is_irrefutable_pattern(file, p)),
            Pattern::Record { fields, .. } => fields.iter().all(|f| {
                f.pattern
                    .is_none_or(|p| self.is_irrefutable_pattern(file, p))
            }),
            Pattern::Typed { pattern: inner, .. } => self.is_irrefutable_pattern(file, *inner),
            _ => false,
        }
    }

    pub(super) fn apply_pop_branch_proof(
        &self,
        env: &mut Env,
        pattern: PatternId,
        value: ExprId,
        truth: bool,
    ) {
        let ast = self.ast(env.ctx.file);
        let value_span = ast.expr(value).span;
        let Pattern::Constructor(path, args) = &ast.pattern(pattern).value else {
            return;
        };
        let tag = path.segments.last().map(|s| s.name.value.as_str());
        let inner_irrefutable = args.as_ref().is_none_or(|items| {
            items
                .iter()
                .all(|&p| self.is_irrefutable_pattern(env.ctx.file, p))
        });
        if truth && tag == Some("Some") {
            if let Some((coll, pre)) = env.flow.refinements.pop_pre_lens.remove(&value_span) {
                env.flow
                    .refinements
                    .dbm
                    .add_eq(Atom::Len(coll), pre.clone(), -1);
                env.flow.refinements.dbm.add_le(Atom::Zero, pre.clone(), -1);
                env.flow.refinements.dbm.project_out(|a| *a == pre);
            }
        } else if (truth && tag == Some("None"))
            || (!truth && tag == Some("Some") && inner_irrefutable)
        {
            if let Some((coll, pre)) = env.flow.refinements.pop_pre_lens.remove(&value_span) {
                env.flow
                    .refinements
                    .dbm
                    .add_eq(Atom::Len(coll), Atom::Zero, 0);
                env.flow.refinements.dbm.add_eq(pre.clone(), Atom::Zero, 0);
                env.flow.refinements.dbm.project_out(|a| *a == pre);
            } else if let Some(coll_place) = self.pop_callee_collection_place(env, value) {
                env.flow
                    .refinements
                    .dbm
                    .add_eq(Atom::Len(coll_place), Atom::Zero, 0);
            }
        }
    }

    pub(super) fn assumption(&mut self, env: &mut Env, condition: &Condition, truth: bool) {
        if truth {
            for item in &condition.items {
                self.assumption_item(env, item, true);
            }
        } else if let [single] = condition.items.as_slice() {
            self.assumption_item(env, single, false);
        }
    }

    pub(super) fn project_out_chain_defs(
        &self,
        refinements: &mut Refinements,
        defs: &HashSet<DefinitionId>,
    ) {
        if defs.is_empty() {
            return;
        }
        refinements.options.retain(|p, _| !defs.contains(&p.root));
        refinements.dbm.project_out(|atom| match atom {
            Atom::Val(p) | Atom::Len(p) | Atom::EntryVal(p) | Atom::EntryLen(p) => {
                defs.contains(&p.root)
            }
            _ => false,
        });
    }

    pub(super) fn collect_pattern_def_ids(
        &self,
        file: lang_source::span::FileId,
        pattern: PatternId,
        out: &mut HashSet<DefinitionId>,
    ) {
        let ast = self.ast(file);
        match &ast.pattern(pattern).value {
            Pattern::Binding(_, name) => {
                if let Some(id) = self.resolve(name.span) {
                    out.insert(id);
                }
            }
            Pattern::Rest(Some(name)) => {
                if let Some(id) = self.resolve(name.span) {
                    out.insert(id);
                }
            }
            Pattern::RangeBind { lo, hi, .. } => {
                if let Some(id) = self.resolve(lo.span) {
                    out.insert(id);
                }
                if let Some(id) = self.resolve(hi.span) {
                    out.insert(id);
                }
            }
            Pattern::Tuple(items) | Pattern::Or(items) | Pattern::Wrap(_, items) => {
                for &item in items {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::Slice { elements, .. } => {
                for &item in elements {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::DynamicConstructor {
                payload: Some(p), ..
            } => {
                self.collect_pattern_def_ids(file, *p, out);
            }
            Pattern::Constructor(_, Some(items)) => {
                for &item in items {
                    self.collect_pattern_def_ids(file, item, out);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    if let Some(pat) = field.pattern {
                        self.collect_pattern_def_ids(file, pat, out);
                    } else if let Some(id) = self.resolve(field.name.span) {
                        out.insert(id);
                    }
                }
            }
            Pattern::Typed { pattern, .. }
            | Pattern::Subset {
                binding: pattern, ..
            } => {
                self.collect_pattern_def_ids(file, *pattern, out);
            }
            Pattern::Wildcard
            | Pattern::Unit
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Rest(None)
            | Pattern::Constructor(_, None)
            | Pattern::DynamicConstructor { payload: None, .. }
            | Pattern::Type(_)
            | Pattern::TypeBinding(_) => {}
        }
    }

    pub(super) fn pop_callee_collection_place(
        &self,
        env: &Env,
        expr: ExprId,
    ) -> Option<super::solver::Place> {
        let ast = self.ast(env.ctx.file);
        let (callee_id, target_expr) = match &ast.expr(expr).value {
            Expr::Call { callee, args } => {
                let first = args.first()?;
                (*callee, first.value)
            }
            Expr::Pipeline { value, target, .. } => {
                let callee = match &ast.expr(*target).value {
                    Expr::Call { callee, .. } => *callee,
                    _ => *target,
                };
                (callee, *value)
            }
            _ => return None,
        };
        let Expr::Path(callee_path) = &ast.expr(callee_id).value else {
            return None;
        };
        let def_id = self.resolve(callee_path.span)?;
        if self.callables.get(&def_id).is_some_and(|sig| {
            matches!(
                Self::analyze_postcondition_len_effect(sig, 0),
                Some(crate::proofs::PostLenEffect::PopWhenNonEmpty { .. })
            )
        }) {
            self.resolve_place(env, target_expr)
        } else {
            None
        }
    }

    pub(super) fn relate(&mut self, env: &mut Env, test: ExprId, truth: bool) {
        self.relate_option(env, test, truth);
        self.relate_proofs(env, test, truth);
        if env.ctx.phase != crate::check::Phase::Runtime {
            self.relate_type_guards(env, test, truth);
        }
    }

    pub(crate) fn relate_type_guards(&mut self, env: &mut Env, test: ExprId, truth: bool) {
        let expr_val = self.ast(env.ctx.file).expr(test).value.clone();
        match expr_val {
            Expr::Unary { op, value } if op.value == "!" => {
                self.relate_type_guards(env, value, !truth);
            }
            Expr::Binary { op, left, right }
                if (op.value == "&&" && truth) || (op.value == "||" && !truth) =>
            {
                self.relate_type_guards(env, left, truth);
                self.relate_type_guards(env, right, truth);
            }
            Expr::Call { callee, args } if truth && args.len() == 1 => {
                if let Expr::Path(callee_path) = &self.ast(env.ctx.file).expr(callee).value
                    && let Some(callee_id) = self.resolve(callee_path.span)
                    && matches!(
                        self.hir.intrinsic(callee_id),
                        Some(
                            lang_hir::Intrinsic::ReflectIsFlat
                                | lang_hir::Intrinsic::ReflectIsWritable
                                | lang_hir::Intrinsic::ReflectIsComposite
                                | lang_hir::Intrinsic::ReflectIsLinear
                                | lang_hir::Intrinsic::MetaIsPortable
                        )
                    )
                    && let Some(arg) = args.first()
                    && let Expr::Quote(lang_syntax::syntax::QuoteTarget::Type(ty_id)) =
                        self.ast(env.ctx.file).expr(arg.value).value
                    && let lang_syntax::syntax::Type::Named(tpath) =
                        &self.ast(env.ctx.file).ty(ty_id).value
                    && let Some(param_id) = self.resolve(tpath.span)
                    && self.hir.definition(param_id).kind == lang_hir::DefinitionKind::Generic
                {
                    let list = env
                        .generics_mut()
                        .assumed_guards
                        .entry(param_id)
                        .or_default();
                    if !list.contains(&callee_id) {
                        list.push(callee_id);
                    }
                }
            }
            Expr::Path(path) if truth => {
                if let Some(guard_id) = self.resolve(path.span)
                    && self.is_type_guard_readonly(guard_id)
                    && let Some(seg) = path.segments.last()
                    && let [arg] = seg.arguments.as_slice()
                    && let Some(ty_id) = arg.as_type_id()
                    && let lang_syntax::syntax::Type::Named(tpath) =
                        &self.ast(env.ctx.file).ty(ty_id).value
                    && let Some(param_id) = self.resolve(tpath.span)
                    && self.hir.definition(param_id).kind == lang_hir::DefinitionKind::Generic
                {
                    let list = env
                        .generics_mut()
                        .assumed_guards
                        .entry(param_id)
                        .or_default();
                    if !list.contains(&guard_id) {
                        list.push(guard_id);
                    }
                }
            }
            _ => {}
        }
    }

    fn relate_option(&mut self, env: &mut Env, test: ExprId, truth: bool) {
        let ast = self.ast(env.ctx.file);
        let node = ast.expr(test);
        match &node.value {
            Expr::Unary { op, value } if op.value == "!" => {
                self.relate_option(env, *value, !truth);
            }
            Expr::Binary { op, left, right }
                if op.value == "&&" && truth || op.value == "||" && !truth =>
            {
                self.relate_option(env, *left, truth);
                self.relate_option(env, *right, truth);
            }
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "==" | "!=") => {
                let compared = if self.is_none(env, *left) {
                    *right
                } else if self.is_none(env, *right) {
                    *left
                } else {
                    return;
                };
                let span = ast.expr(compared).span;
                if self
                    .types
                    .get(&span)
                    .is_some_and(|ty| ty.is_option(self.hir))
                    && let Some(place) = self.place(env, compared)
                {
                    let non_none =
                        matches!((op.value.as_str(), truth), ("==", false) | ("!=", true));
                    if non_none {
                        if env
                            .flow
                            .refinements
                            .options
                            .get(&place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                        {
                            env.flow.refinements.dbm.unsat = true;
                        }
                        let depth = env
                            .flow
                            .refinements
                            .options
                            .get(&place)
                            .filter(|f| f.invalidated.is_none())
                            .map_or(1, |f| f.depth + 1);
                        env.flow.refinements.options.insert(
                            place,
                            Fact {
                                depth,
                                is_none: false,
                                invalidated: None,
                            },
                        );
                    } else {
                        if env
                            .flow
                            .refinements
                            .options
                            .get(&place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                        {
                            env.flow.refinements.dbm.unsat = true;
                        }
                        let depth = env
                            .flow
                            .refinements
                            .options
                            .get(&place)
                            .filter(|f| f.invalidated.is_none())
                            .map_or(0, |f| f.depth);
                        env.flow.refinements.options.insert(
                            place,
                            Fact {
                                depth,
                                is_none: true,
                                invalidated: None,
                            },
                        );
                    }
                }
            }
            _ => {}
        }
    }
}
