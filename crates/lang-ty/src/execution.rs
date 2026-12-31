//! Necessary conditions for reaching a runtime expression, expressed in
//! terms of stable inputs. These are observations of the existing flow
//! analysis, never assumptions fed back into type checking.

use std::collections::{BTreeMap, HashMap};

use lang_hir::DefinitionId;
use lang_source::{span::Span, symbol::Symbol};
use lang_syntax::syntax::{Expr, ExprId, Mode};

use crate::{
    Ty, Value,
    check::{Checker, Env, Phase},
    proofs::LinExpr,
    solver::{Atom, Dbm, Place, ProofPred},
};

pub type Predicate = ProofPred<Atom>;
pub type Parameters = BTreeMap<DefinitionId, usize>;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Quantity {
    pub lower: Option<i128>,
    pub upper: Option<i128>,
    /// Exact equality to a stable input, optionally shifted by a constant.
    pub relative: Option<(Atom, i128)>,
}

impl Quantity {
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

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Argument {
    pub value: Quantity,
    pub length: Quantity,
    pub tag: Option<Symbol>,
    pub truth: Option<bool>,
    pub origin: Option<Place>,
}

#[derive(Default)]
pub struct ExecutionFacts {
    /// Missing facts give no permission to discard an operation.
    pub sites: HashMap<Span, Vec<Predicate>>,
    /// Each argument is recorded at its evaluation point in declaration order.
    pub arguments: HashMap<(Span, usize), Argument>,
    pub parameters: HashMap<Span, Parameters>,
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
            for &id in &env.fn_ctx.param_defs {
                let place = Place::local(id);
                if !self.stable_input(env, &place, false) {
                    continue;
                }
                let Some(ty) = self.bindings.get(&id) else {
                    continue;
                };
                let val = Atom::Val(place.clone());
                if let Some(truth) = boolean(dbm, &val) {
                    conditions.push(Predicate::Bool {
                        atom: val.clone(),
                        negated: !truth,
                    });
                }
                if let Some(tag) = dbm.known_tag(&val) {
                    conditions.push(Predicate::IsTag {
                        target: val.clone(),
                        tag,
                        negated: false,
                    });
                } else {
                    for tag in dbm.excluded_tags(&val) {
                        conditions.push(Predicate::IsTag {
                            target: val.clone(),
                            tag,
                            negated: true,
                        });
                    }
                }
                let (measure, base_lo, base_hi) = match ty.base_ty() {
                    Ty::Int => {
                        let bounds = self.proofs.param_int_bounds.get(&id);
                        (val, bounds.map(|b| b.0), bounds.map(|b| b.1))
                    }
                    _ if self.stable_input(env, &place, true) && self.ty_has_len(ty) => {
                        (Atom::Len(place), Some(0), None)
                    }
                    _ => continue,
                };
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
            relative: stable.then_some((atom, offset)),
        }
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
        let mut arg = Argument::default();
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
            arg.tag = dbm.known_tag(&atom);
            if self.stable_input(env, p, false) {
                arg.origin = Some(p.clone());
            }
        }
        if let Expr::Literal(literal) = &node.value
            && let Ok(Value::Bool(value)) = crate::literal(literal)
        {
            arg.truth = Some(value);
        }
        if arg.tag.is_none() {
            arg.tag = self
                .expr_sum_tag(file, expr)
                .map(|tag| lang_source::symbol::intern(&tag));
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
        self.proofs
            .execution
            .arguments
            .entry((site, index))
            .and_modify(|prev| {
                if *prev != arg {
                    *prev = Argument::default();
                }
            })
            .or_insert(arg);
    }
}
