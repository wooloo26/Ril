//! Necessary conditions for reaching a runtime expression, expressed in
//! terms of stable inputs. These are observations of the existing flow
//! analysis, never assumptions fed back into type checking.

use std::collections::{BTreeMap, HashMap};

use lang_hir::DefinitionId;
use lang_source::{span::Span, symbol::Symbol};
use lang_syntax::syntax::{Expr, ExprId, Mode, StmtKind};
use serde::{Deserialize, Serialize};

use crate::{
    Ty, Value,
    check::{Checker, Env, Phase},
    proofs::LinExpr,
    solver::{Atom, Dbm, PathStep, Place, ProofPred},
};

pub type Predicate = ProofPred<Atom>;
pub type Parameters = BTreeMap<DefinitionId, usize>;

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
pub struct Quantity<A = Atom> {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub lower: Option<i128>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub upper: Option<i128>,
    /// Exact equality to a stable input, optionally shifted by a constant.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub relative: Option<(A, i128)>,
}

impl<A> Default for Quantity<A> {
    fn default() -> Self {
        Self {
            lower: None,
            upper: None,
            relative: None,
        }
    }
}

impl<A> Quantity<A> {
    fn is_empty(&self) -> bool {
        self.lower.is_none() && self.upper.is_none() && self.relative.is_none()
    }

    pub fn map_atoms<B>(&self, f: &mut impl FnMut(&A) -> Option<B>) -> Quantity<B> {
        Quantity {
            lower: self.lower,
            upper: self.upper,
            relative: self.relative.as_ref().and_then(|(a, c)| Some((f(a)?, *c))),
        }
    }

    fn constant(value: i128) -> Self {
        Self {
            lower: Some(value),
            upper: Some(value),
            relative: None,
        }
    }

    pub fn exact(&self) -> Option<i128> {
        self.lower.filter(|_| self.lower == self.upper)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Serialize, Deserialize)]
#[serde(bound(deserialize = "A: Deserialize<'de>"))]
pub struct Argument<A = Atom> {
    #[serde(default, skip_serializing_if = "Quantity::is_empty")]
    pub value: Quantity<A>,
    #[serde(default, skip_serializing_if = "Quantity::is_empty")]
    pub length: Quantity<A>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub tag: Option<Symbol>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub truth: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub origin: Option<A>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub test: Option<ProofPred<A>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub fields: Vec<(PathStep, Argument<A>)>,
}

impl<A> Default for Argument<A> {
    fn default() -> Self {
        Self {
            value: Quantity::default(),
            length: Quantity::default(),
            tag: None,
            truth: None,
            origin: None,
            test: None,
            fields: Vec::new(),
        }
    }
}

impl<A: Clone + Eq> Argument<A> {
    pub fn map_atoms<B: Clone + Eq>(&self, f: &mut impl FnMut(&A) -> Option<B>) -> Argument<B> {
        Argument {
            value: self.value.map_atoms(f),
            length: self.length.map_atoms(f),
            origin: self.origin.as_ref().and_then(&mut *f),
            tag: self.tag,
            truth: self.truth,
            test: self.test.as_ref().and_then(|p| p.map_atoms(f)),
            fields: self
                .fields
                .iter()
                .map(|(key, value)| (*key, value.map_atoms(f)))
                .collect(),
        }
    }
    pub fn is_empty(&self) -> bool {
        self.value.is_empty()
            && self.length.is_empty()
            && self.tag.is_none()
            && self.truth.is_none()
            && self.origin.is_none()
            && self.test.is_none()
            && self.fields.is_empty()
    }
}

pub type Arguments<A = Atom> = BTreeMap<usize, Argument<A>>;

#[derive(Default)]
pub struct ExecutionFacts {
    /// Missing facts give no permission to discard an operation.
    pub sites: HashMap<Span, Vec<Predicate>>,
    /// Each argument is recorded at its evaluation point in declaration order.
    pub arguments: HashMap<Span, Arguments>,
    pub parameters: HashMap<Span, Parameters>,
    /// Calls in these closures already participate in the enclosing
    /// function's size-change termination proof.
    pub inline_sct_owners: HashMap<Span, DefinitionId>,
    /// The formal being invoked and the source of each callable argument.
    /// A missing or ambiguous source cannot justify an exclusion.
    pub invoked: HashMap<Span, Option<DefinitionId>>,
    pub callbacks: HashMap<(Span, usize), Option<Span>>,
}

fn boolean(dbm: &Dbm, atom: &Atom) -> Option<bool> {
    [true, false]
        .into_iter()
        .find(|&b| dbm.entails_bool_atom(atom, b))
}

impl Checker<'_> {
    fn stable_input(&self, env: &Env, place: &Place, length: bool) -> bool {
        let id = place.root;
        env.fn_ctx.param_defs.contains(&id)
            && !self.locals.shared_live.contains(&id)
            && !self.locals.exclusive_mut_locals.contains(&id)
            && (!length || !env.fn_ctx.via_param_defs.contains(&id))
            && (place.path.is_empty() || !self.locals.live.contains(&id))
    }

    /// Only retain consequences of the path condition on immutable inputs.
    /// Loop temporaries and variables which might have been reassigned must
    /// not be mistaken for their values at entry.
    pub(crate) fn record_execution(&mut self, env: &Env, span: Span) {
        if env.flags.shadow || env.ctx.phase != Phase::Runtime {
            return;
        }
        let dbm = &env.flow.refinements.dbm;
        let mut conditions = Vec::new();
        if dbm.unsat {
            conditions.push(Predicate::False);
        } else if !env.fn_ctx.param_defs.is_empty() && !dbm.is_empty() {
            let mut measures = Vec::new();
            for val in dbm.observed_atoms() {
                let (place, length) = match val {
                    Atom::Val(p) => (p, false),
                    Atom::Len(p) => (p, true),
                    _ => continue,
                };
                if !self.stable_input(env, place, length) {
                    continue;
                }
                if let Some(truth) = boolean(dbm, val) {
                    conditions.push(Predicate::Bool {
                        atom: val.clone(),
                        negated: !truth,
                    });
                }
                if let Some(tag) = dbm.known_tag(val) {
                    conditions.push(Predicate::IsTag {
                        target: val.clone(),
                        tag,
                        negated: false,
                    });
                } else {
                    for tag in dbm.excluded_tags(val) {
                        conditions.push(Predicate::IsTag {
                            target: val.clone(),
                            tag,
                            negated: true,
                        });
                    }
                }
                let bounds = if place.path.is_empty() && !length {
                    self.proofs.param_int_bounds.get(&place.root)
                } else {
                    None
                };
                let base_lo = if length { Some(0) } else { bounds.map(|b| b.0) };
                let base_hi = bounds.map(|b| b.1);
                let measure = val.clone();
                if let Some(lo) = dbm.lb(&measure)
                    && base_lo.is_none_or(|entry| lo > entry)
                    && let Some(bound) = lo.checked_neg()
                {
                    conditions.push(Predicate::diff_le(None, Some(measure.clone()), bound));
                }
                if let Some(hi) = dbm.ub(&measure)
                    && base_hi.is_none_or(|entry| hi < entry)
                {
                    conditions.push(Predicate::diff_le(Some(measure.clone()), None, hi));
                }
                measures.push(measure);
            }
            measures.sort();
            measures.dedup();
            for lhs in &measures {
                for rhs in &measures {
                    if lhs != rhs
                        && let Some(bound) = dbm.diff_ub(lhs, rhs)
                        && !matches!((dbm.ub(lhs), dbm.lb(rhs)), (Some(l),Some(r)) if l.checked_sub(r).is_some_and(|d| d <= bound))
                    {
                        conditions.push(Predicate::diff_le(
                            Some(lhs.clone()),
                            Some(rhs.clone()),
                            bound,
                        ));
                    }
                }
            }
            let visible = |a: &Atom| *a == Atom::Zero || measures.contains(a);
            for (lhs, rhs, offset) in dbm.disequalities() {
                if visible(lhs) && visible(rhs) {
                    conditions.push(Predicate::diff_ne(
                        (*lhs != Atom::Zero).then(|| lhs.clone()),
                        (*rhs != Atom::Zero).then(|| rhs.clone()),
                        offset,
                    ));
                }
            }
            conditions.sort();
            conditions.dedup();
        }
        // A site may be revisited in multiple contexts. Only facts common
        // to all visits are valid there.
        self.proofs
            .execution
            .sites
            .entry(span)
            .and_modify(|previous| previous.retain(|test| conditions.contains(test)))
            .or_insert(conditions);
    }

    fn quantity(&self, env: &Env, atom: Atom, offset: i128) -> Quantity {
        let dbm = &env.flow.refinements.dbm;
        let stable = match &atom {
            Atom::Val(p) => self.stable_input(env, p, false),
            Atom::Len(p) => self.stable_input(env, p, true),
            _ => false,
        };
        Quantity {
            lower: dbm.lb(&atom).and_then(|n| n.checked_add(offset)),
            upper: dbm.ub(&atom).and_then(|n| n.checked_add(offset)),
            relative: if stable {
                Some((atom, offset))
            } else {
                // A local immutable copy or a loop slot can retain exact
                // equality with a stable input up to an affine shift.
                dbm.observed_atoms()
                    .filter_map(|root| {
                        let visible = match root {
                            Atom::Val(p) => self.stable_input(env, p, false),
                            Atom::Len(p) => self.stable_input(env, p, true),
                            _ => false,
                        };
                        if !visible {
                            return None;
                        }
                        let delta = dbm.diff_ub(&atom, root)?;
                        if dbm.diff_ub(root, &atom)?.checked_neg()? != delta {
                            return None;
                        }
                        Some((root.clone(), offset.checked_add(delta)?))
                    })
                    .min()
            },
        }
    }

    /// Use only syntax or bounds obtained when this component was
    /// evaluated. Other fields may have changed its source since then.
    fn component(&self, file: lang_source::span::FileId, id: ExprId) -> Argument {
        let node = self.ast(file).expr(id);
        let mut arg = Argument::default();
        if let Expr::Literal(lit) = &node.value {
            match crate::literal(lit) {
                Ok(Value::Bool(b)) => arg.truth = Some(b),
                Ok(Value::Int(n)) => {
                    if let Some(n) = num_traits::ToPrimitive::to_i128(&n) {
                        arg.value = Quantity::constant(n);
                    }
                }
                _ => {}
            }
        }
        if let Some(&(lo, hi)) = self.proofs.expr_int_bounds.get(&node.span) {
            arg.value.lower = Some(lo);
            arg.value.upper = Some(hi);
        }
        if let Some(n) = self.literal_collection_len_in(file, id) {
            arg.length = Quantity::constant(n as i128);
        }
        arg.tag = self
            .expr_sum_tag(file, id)
            .map(|tag| lang_source::symbol::intern(&tag));
        let mut add = |key, value| {
            let component = self.component(file, value);
            if !component.is_empty() {
                arg.fields.push((key, component));
            }
        };
        match &node.value {
            Expr::Record { fields, .. } => {
                for field in fields {
                    if let Some(value) = field.explicit_value() {
                        add(PathStep::field(&field.name.value), value);
                    }
                }
            }
            Expr::Tuple(values) => {
                for (i, &value) in values.iter().enumerate() {
                    add(PathStep::Tuple(i), value);
                }
            }
            Expr::Wrap { args, .. } if let [arg] = args.as_slice() => {
                add(PathStep::Inner, arg.value);
            }
            _ => {}
        }
        arg
    }

    pub(crate) fn record_callback_call(
        &mut self,
        env: &Env,
        site: Span,
        callee: Option<DefinitionId>,
        args: &[Option<ExprId>],
    ) {
        if env.flags.shadow || env.ctx.phase != Phase::Runtime {
            return;
        }
        let target = callee.filter(|id| {
            env.fn_ctx.param_defs.contains(id)
                && matches!(
                    self.bindings.get(id).map(Ty::base_ty),
                    Some(Ty::Callable(_))
                )
        });
        let uses = &mut self.proofs.execution.invoked;
        uses.entry(site)
            .and_modify(|prev| {
                if *prev != target {
                    *prev = None;
                }
            })
            .or_insert(target);
        for (position, expr) in args.iter().enumerate() {
            let Some(expr) = expr else { continue };
            let span = self.ast(env.ctx.file).expr(*expr).span;
            if matches!(
                self.types.get(&span).map(Ty::base_ty),
                Some(Ty::Callable(_))
            ) {
                self.proofs
                    .execution
                    .callbacks
                    .entry((site, position))
                    .and_modify(|prev| {
                        if *prev != Some(span) {
                            *prev = None;
                        }
                    })
                    .or_insert(Some(span));
            }
        }
    }

    pub(crate) fn record_default_arguments(
        &mut self,
        env: &Env,
        site: Span,
        owner: DefinitionId,
        used: &[bool],
    ) {
        if env.flags.shadow || env.ctx.phase != Phase::Runtime {
            return;
        }
        let def = self.hir.definition(owner);
        if !matches!(
            def.kind,
            lang_hir::DefinitionKind::Function | lang_hir::DefinitionKind::Primitive(_)
        ) {
            return;
        }
        let file = def.name.span.file;
        let Some(stmt) = def.stmt else { return };
        let StmtKind::Function(f) = &self.ast(file).stmt(stmt).value.kind else {
            return;
        };
        for (index, (param, supplied)) in f.signature.params.iter().zip(used).enumerate() {
            if !supplied && let Some(default) = param.default {
                self.add_argument(site, index, self.component(file, default));
            }
        }
    }

    fn add_argument(&mut self, site: Span, index: usize, arg: Argument) {
        self.proofs
            .execution
            .arguments
            .entry(site)
            .or_default()
            .entry(index)
            .and_modify(|prev| {
                if *prev != arg {
                    *prev = Argument::default();
                }
            })
            .or_insert(arg);
    }

    pub(crate) fn record_argument(
        &mut self,
        env: &Env,
        site: Span,
        index: usize,
        expr: ExprId,
        mode: Mode,
    ) {
        if env.flags.shadow || env.ctx.phase != Phase::Runtime {
            return;
        }
        let file = env.ctx.file;
        let dbm = &env.flow.refinements.dbm;
        if dbm.unsat {
            return;
        }
        let node = self.ast(file).expr(expr);
        let mut arg = self.component(file, expr);
        let place = self.resolve_place_in(file, expr);
        // A reference into a live allocation observes later argument
        // evaluations. Rebinding a variable holding an immutable snapshot
        // leaves that snapshot intact.
        let live_reference = mode == Mode::Ref
            && place.as_ref().is_some_and(|p| {
                self.locals.live_mode_defs.contains(&p.root)
                    || self.locals.shared_live.contains(&p.root)
                    || (!p.path.is_empty() && self.locals.live.contains(&p.root))
            });
        if let Some(p) = &place {
            let atom = Atom::Val(p.clone());
            arg.truth = boolean(dbm, &atom);
            arg.tag = dbm.known_tag(&atom).or(arg.tag);
            if self.stable_input(env, p, false) {
                arg.origin = Some(atom);
            }
        }
        if let Expr::Binary { op, left, right } = &node.value
            && matches!(op.value.as_str(), "<" | ">" | "<=" | ">=" | "!=" | "==")
            && self.is_int_expr_in(file, *left)
            && self.is_int_expr_in(file, *right)
            && let Some(lhs) = self.lower_expr_to_lin(env.dbm_ctx(), dbm, *left)
            && let Some(rhs) = self.lower_expr_to_lin(env.dbm_ctx(), dbm, *right)
            && let Some(test) = LinExpr::compare(&op.value, lhs, rhs)
            && matches!(
                test,
                Predicate::DiffLe { .. }
                    | Predicate::DiffNe { .. }
                    | Predicate::True
                    | Predicate::False
            )
            && let Some(test) = test.map_atoms(&mut |a| match a {
                Atom::Val(p) if self.stable_input(env, p, false) => Some(a.clone()),
                Atom::Len(p) if self.stable_input(env, p, true) => Some(a.clone()),
                _ => None,
            })
        {
            if dbm.entails_direct(&test) {
                arg.truth = Some(true);
            } else if test.try_negate().is_some_and(|no| dbm.entails_direct(&no)) {
                arg.truth = Some(false);
            } else {
                arg.test = Some(test);
            }
        }
        let ty = self.types.get(&node.span);
        if ty.is_some_and(|t| self.ty_has_len(t)) {
            if let Some(len) = self.literal_collection_len_in(file, expr) {
                arg.length = Quantity::constant(len as i128);
            } else if let Some(p) = place {
                arg.length = self.quantity(env, Atom::Len(p), 0);
            }
        } else if ty.is_some_and(|t| matches!(t.base_ty(), Ty::Int | Ty::Literal(_))) {
            match self.lower_expr_to_lin(env.dbm_ctx(), dbm, expr) {
                Some(LinExpr::Const(n)) => arg.value = Quantity::constant(n),
                Some(LinExpr::Pos { atom, offset }) => arg.value = self.quantity(env, atom, offset),
                _ => {
                    if let Some(&(lo, hi)) = self.proofs.expr_int_bounds.get(&node.span) {
                        arg.value.lower = Some(lo);
                        arg.value.upper = Some(hi);
                    }
                }
            }
        }
        if live_reference || matches!(mode, Mode::Mut | Mode::Shared | Mode::Via) {
            // A live writable argument is observed by the callee after
            // evaluation of later arguments. Retain no stale snapshots.
            arg = Argument::default();
        }
        self.add_argument(site, index, arg);
    }
}
