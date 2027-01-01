use std::collections::{HashMap, HashSet};

use lang_hir::{DefinitionId, Intrinsic};
use lang_syntax::syntax::{Condition, Expr, ExprId, Pattern, PatternId, StmtId, StmtKind};

use crate::{
    Ty, Value,
    check::{Checker, Env},
    env::DbmCtx,
    narrowing::relate::RangeBounds,
    proofs::LinExpr,
    solver::{Atom, Dbm, KeyConst, PathStep, Place, ProofPred},
};

impl Checker<'_> {
    // -------------------------------------------------------------------------
    // Bindings, Patterns, `match` Arms & Runtime Guards
    // -------------------------------------------------------------------------

    pub(crate) fn seed_binding_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: Option<ExprId>,
        is_var: bool,
    ) {
        let Some(expr) = value else { return };
        let ast = self.ast(env.ctx.file);
        let mut boolean = None;
        if !is_var
            && !env.flags.shadow
            && let Pattern::Binding(_, name) = &ast.pattern(pattern).value
            && let Some(id) = self.resolve(name.span)
        {
            if matches!(self.bindings.get(&id).map(Ty::base_ty), Some(Ty::Bool)) {
                boolean = Some(id);
            } else if matches!(
                ast.expr(expr).value,
                Expr::Array(_) | Expr::Tuple(_) | Expr::Record { .. }
            ) {
                self.proof_scratch.structural_literals.insert(id, expr);
            } else if matches!(
                self.bindings.get(&id).map(Ty::base_ty),
                Some(Ty::Callable(_))
            ) && self.detachable_initializer(env, expr)
            {
                self.proof_scratch.detachable_bindings.insert(id);
            }
        }
        self.seed_pattern_proofs(env, pattern, expr);
        if let Some(binding) = boolean {
            self.seed_boolean_snapshot(env, binding, expr);
        }
    }

    /// A boolean snapshot describes the values observed by its initializer.
    /// Store implications over stable atoms, never an expression to re-evaluate.
    fn seed_boolean_snapshot(&self, env: &mut Env, binding: DefinitionId, expression: ExprId) {
        let span = self.ast(env.ctx.file).expr(expression).span;
        if self
            .hir
            .references_within(span)
            .any(|(_, id)| self.locals.live.contains(&id))
        {
            return;
        }
        let Some(predicate) =
            self.expr_to_disj_pred(env.dbm_ctx(), &env.flow.refinements.dbm, expression, true)
        else {
            return;
        };
        if predicate.any_atom(&mut |atom| match atom {
            Atom::Val(place) | Atom::Len(place) => self.locals.live.contains(&place.root),
            Atom::Zero | Atom::KeyConst(_) => false,
            _ => true,
        }) {
            return;
        }
        let flag = ProofPred::Bool {
            atom: Atom::Val(Place::local(binding)),
            negated: false,
        };
        let dbm = &mut env.flow.refinements.dbm;
        dbm.assume(&ProofPred::or(vec![flag.negate(), predicate.clone()]));
        dbm.assume(&ProofPred::or(vec![flag, predicate.negate()]));
    }

    // A variant payload can be destructured without ever naming its
    // record. Instantiate field dependencies using the actual bindings,
    // independent of pattern order, aliases or skipped fields.
    fn seed_record_payload(&mut self, env: &mut Env, pattern: PatternId) {
        let ast = self.ast(env.ctx.file);
        let node = ast.pattern(pattern);
        let Some(ty) = self.types.get(&node.span) else {
            return;
        };
        if !matches!(ty.base_ty(), Ty::Record(..)) || !ty.is_sigma_record() {
            return;
        }
        if let Pattern::Binding(_, name) = &node.value
            && let Some(id) = self.resolve(name.span)
        {
            self.seed_type_invariants(env, &Place::local(id), &ty.clone());
            return;
        }
        let Pattern::Record { fields, .. } = &node.value else {
            return;
        };
        let mut values = HashMap::new();
        let mut lengths = HashMap::new();
        for field in fields {
            let binding = match field.pattern.map(|id| &ast.pattern(id).value) {
                Some(Pattern::Binding(_, name)) => name,
                None => &field.name,
                _ => continue,
            };
            if let Some(id) = self.resolve(binding.span) {
                let place = Place::local(id);
                values.insert(
                    field.name.value.clone(),
                    crate::BoundExpr::Place(place.clone(), 0),
                );
                lengths.insert(field.name.value.clone(), crate::BoundExpr::Len(place, 0));
            }
        }
        let instantiated = ty.instantiate_self_fields_map(&values, &lengths);
        if let Ty::Record(members, _) = instantiated.base_ty() {
            for (name, member) in members {
                if let Some(crate::BoundExpr::Place(place, _)) = values.get(name) {
                    self.seed_ty_refinements(env, place, &member.ty);
                }
            }
        }
    }

    pub(crate) fn seed_pattern_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value_expr: ExprId,
    ) {
        let ast = self.ast(env.ctx.file);
        match &ast.pattern(pattern).value {
            Pattern::Binding(_, name) => {
                let Some(id) = self.resolve(name.span) else {
                    return;
                };
                let target = Place::local(id);
                self.invalidate_place_proofs(env, &target);
                self.seed_place_from_expr(env, &target, value_expr);
                let expr_span = self.ast(env.ctx.file).expr(value_expr).span;
                if let Some(&(lo, hi)) = self.proofs.expr_int_bounds.get(&expr_span) {
                    let atom = Atom::Val(target);
                    if let Some(neg_lo) = lo.checked_neg() {
                        env.flow
                            .refinements
                            .dbm
                            .add_le(Atom::Zero, atom.clone(), neg_lo);
                    }
                    env.flow.refinements.dbm.add_le(atom, Atom::Zero, hi);
                }
            }
            Pattern::Slice { elements, .. } => {
                let fixed = elements
                    .iter()
                    .filter(|item| !matches!(ast.pattern(**item).value, Pattern::Rest(_)))
                    .count();
                let has_rest = elements
                    .iter()
                    .any(|&item| matches!(ast.pattern(item).value, Pattern::Rest(_)));
                let src_len = if let Some(coll) = self.resolve_place(env, value_expr) {
                    let a = Atom::Len(coll);
                    env.flow.refinements.dbm.ensure_atom(a.clone());
                    a
                } else {
                    let (dctx, dbm) = env.split_dbm();
                    let t = dbm.fresh_temp();
                    self.constrain_len_expr(dctx, dbm, &t, value_expr);
                    t
                };
                if has_rest {
                    env.flow
                        .refinements
                        .dbm
                        .add_le(Atom::Zero, src_len.clone(), -(fixed as i128));
                } else {
                    env.flow
                        .refinements
                        .dbm
                        .add_eq(src_len.clone(), Atom::Zero, fixed as i128);
                }
                for &elem in elements {
                    if let Pattern::Rest(Some(rest_name)) = &ast.pattern(elem).value
                        && let Some(rest_id) = self.resolve(rest_name.span)
                    {
                        let rest_len = Atom::Len(Place::local(rest_id));
                        // Exact: `len(rest) == len(src) - fixed`!
                        env.flow.refinements.dbm.add_eq(
                            rest_len,
                            src_len.clone(),
                            -(fixed as i128),
                        );
                    }
                }
                env.flow.refinements.dbm.forget_temps();
            }
            Pattern::Literal(lit) => {
                if let Ok(val) = crate::literal(lit) {
                    let (dctx, dbm) = env.split_dbm();
                    self.assume_expr_literal_in_dbm(dctx, dbm, value_expr, &val, true);
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let (dctx, dbm) = env.split_dbm();
                self.relate_range_in_dbm(
                    dctx,
                    dbm,
                    value_expr,
                    RangeBounds {
                        start: *start,
                        end: *end,
                        inclusive: *inclusive,
                    },
                    true,
                );
            }
            Pattern::Constructor(path, items_opt) => {
                if let Some(items) = items_opt {
                    for &item in items {
                        self.seed_record_payload(env, item);
                    }
                }
                if items_opt.is_none() && self.subset_tags.contains_key(&ast.pattern(pattern).span)
                {
                    return;
                }
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                if let Some(tag) = tag_name
                    && let Some(place) = self.resolve_place(env, value_expr)
                {
                    env.flow
                        .refinements
                        .dbm
                        .add_is_tag(Atom::Val(place), tag.to_owned());
                }
                if tag_name == Some("None") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let (dctx, dbm) = env.split_dbm();
                        if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .flow
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                    {
                        env.flow.refinements.dbm.unsat = true;
                    }
                } else if tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let (dctx, dbm) = env.split_dbm();
                        if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        }
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .flow
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                    {
                        env.flow.refinements.dbm.unsat = true;
                    }
                }
                if let Some(items) = items_opt
                    && matches!(tag_name, Some("Some" | "Ok"))
                    && let [inner_pat] = items.as_slice()
                    && let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let target = Place::local(id);
                    self.apply_call_proof_to_place(env, &target, value_expr, true);
                    // Safe slice unwrap `Some(sub) = xs?[a..b]`: seed exact slice length!
                    if tag_name == Some("Some")
                        && let Expr::Index {
                            base,
                            index,
                            safe: true,
                        } = &ast.expr(value_expr).value
                        && let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = ast.expr(*index).value
                    {
                        let (dctx, dbm) = env.split_dbm();
                        self.constrain_slice_len(
                            dctx,
                            dbm,
                            &Atom::Len(target.clone()),
                            *base,
                            RangeBounds {
                                start,
                                end,
                                inclusive,
                            },
                            true,
                        );
                        dbm.forget_temps();
                    }
                    if let Expr::Call { callee, args } = &ast.expr(value_expr).value
                        && let Expr::Path(cp) = &ast.expr(*callee).value
                        && cp
                            .segments
                            .last()
                            .is_some_and(|s| matches!(s.name.value.as_str(), "Some" | "Ok"))
                        && let [arg] = args.as_slice()
                    {
                        self.seed_place_from_expr(env, &target, arg.value);
                    }
                }
            }
            Pattern::DynamicConstructor { payload, .. } => {
                if let Some(item) = payload {
                    self.seed_record_payload(env, *item);
                }
                if let Some(tag) = self
                    .staging
                    .concrete_dynamic_tags
                    .get(&ast.pattern(pattern).span)
                    && let Some(place) = self.resolve_place(env, value_expr)
                {
                    env.flow
                        .refinements
                        .dbm
                        .add_is_tag(Atom::Val(place), tag.clone());
                }
            }
            Pattern::Wrap(path, items) => {
                for &item in items {
                    self.seed_record_payload(env, item);
                }
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                if let Some(tag) = tag_name
                    && self.resolve(path.span).is_some_and(|id| {
                        matches!(
                            self.hir.definition(id).kind,
                            lang_hir::DefinitionKind::Variant(_)
                        )
                    })
                    && let Some(place) = self.resolve_place(env, value_expr)
                {
                    env.flow
                        .refinements
                        .dbm
                        .add_is_tag(Atom::Val(place), tag.to_owned());
                }
                if tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let (dctx, dbm) = env.split_dbm();
                        if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                            dbm.add_contains(Atom::Val(c_place), k_atom);
                        }
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .flow
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                    {
                        env.flow.refinements.dbm.unsat = true;
                    }
                }
                if matches!(tag_name, Some("Some" | "Ok"))
                    && let [inner_pat] = items.as_slice()
                    && let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let target = Place::local(id);
                    self.apply_call_proof_to_place(env, &target, value_expr, true);
                    if tag_name == Some("Some")
                        && let Expr::Index {
                            base,
                            index,
                            safe: true,
                        } = &ast.expr(value_expr).value
                        && let Expr::Range {
                            start,
                            end,
                            inclusive,
                        } = ast.expr(*index).value
                    {
                        let (dctx, dbm) = env.split_dbm();
                        self.constrain_slice_len(
                            dctx,
                            dbm,
                            &Atom::Len(target.clone()),
                            *base,
                            RangeBounds {
                                start,
                                end,
                                inclusive,
                            },
                            true,
                        );
                        dbm.forget_temps();
                    }
                    // Also handle direct `Some(v)` / `Ok(v)` literal expressions.
                    if let Expr::Call { callee, args } = &ast.expr(value_expr).value
                        && let Expr::Path(cp) = &ast.expr(*callee).value
                        && cp
                            .segments
                            .last()
                            .is_some_and(|s| matches!(s.name.value.as_str(), "Some" | "Ok"))
                        && let [arg] = args.as_slice()
                    {
                        self.seed_place_from_expr(env, &target, arg.value);
                    }
                } else if let [inner_pat] = items.as_slice()
                    && let Some(mut p) = self.resolve_place(env, value_expr)
                {
                    p.path.push(PathStep::Inner);
                    if let Pattern::Binding(_, name) = &ast.pattern(*inner_pat).value
                        && let Some(id) = self.resolve(name.span)
                    {
                        let dst = Place::local(id);
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(p.clone()));
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Len(dst), Atom::Len(p));
                    }
                }
            }
            Pattern::Tuple(items) => {
                let items = items.clone();
                let (before, rest, after) = {
                    let ast = self.ast(env.ctx.file);
                    let (b, r, a) = ast.slice_parts(&items);
                    (b.to_vec(), r, a.to_vec())
                };
                if let Expr::Tuple(vals) = self.ast(env.ctx.file).expr(value_expr).value.clone() {
                    for (&pat_i, &val_i) in before.iter().zip(&vals) {
                        self.seed_pattern_proofs(env, pat_i, val_i);
                    }
                    if let Some(tail_start) = vals.len().checked_sub(after.len())
                        && tail_start >= before.len()
                        && let Some(tail_vals) = vals.get(tail_start..)
                    {
                        for (&pat_i, &val_i) in after.iter().zip(tail_vals) {
                            self.seed_pattern_proofs(env, pat_i, val_i);
                        }
                    }
                } else {
                    let skipped = rest
                        .and_then(|r| {
                            self.rest_pattern_skipped
                                .get(&self.ast(env.ctx.file).pattern(r).span)
                        })
                        .map_or(0, Vec::len);
                    let indexed_items: Vec<(usize, PatternId)> = before
                        .iter()
                        .copied()
                        .enumerate()
                        .chain(
                            after
                                .iter()
                                .copied()
                                .enumerate()
                                .map(|(j, p)| (before.len() + skipped + j, p)),
                        )
                        .collect();
                    if let Some(base) = self.resolve_place(env, value_expr) {
                        let ast = self.ast(env.ctx.file);
                        for (i, pat_i) in indexed_items {
                            if let Pattern::Binding(_, name) = &ast.pattern(pat_i).value
                                && let Some(id) = self.resolve(name.span)
                            {
                                let mut sub = base.clone();
                                sub.path.push(PathStep::Tuple(i));
                                let dst = Place::local(id);
                                env.flow
                                    .refinements
                                    .dbm
                                    .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(sub.clone()));
                                env.flow
                                    .refinements
                                    .dbm
                                    .copy_atom_eq(Atom::Len(dst), Atom::Len(sub));
                            }
                        }
                    } else {
                        let ast = self.ast(env.ctx.file);
                        let propagated_inner = match &ast.expr(value_expr).value {
                            Expr::Unary { op, value } if op.value == "^" => Some(*value),
                            _ => None,
                        };
                        let has_call_proofs =
                            env.flow.refinements.call_proofs.contains_key(&value_expr)
                                || propagated_inner.is_some_and(|inner| {
                                    env.flow.refinements.call_proofs.contains_key(&inner)
                                });
                        if has_call_proofs
                            && let Some(anchor_id) = indexed_items.iter().find_map(|&(_, pat_i)| {
                                if let Pattern::Binding(_, name) =
                                    &self.ast(env.ctx.file).pattern(pat_i).value
                                {
                                    self.resolve(name.span)
                                } else {
                                    None
                                }
                            })
                        {
                            let synth = Place {
                                root: anchor_id,
                                path: vec![PathStep::TupleCall],
                            };
                            self.apply_call_proof_to_place(env, &synth, value_expr, false);
                            if let Some(inner) = propagated_inner {
                                self.apply_call_proof_to_place(env, &synth, inner, true);
                            }
                            for (i, pat_i) in indexed_items {
                                if let Pattern::Binding(_, name) =
                                    &self.ast(env.ctx.file).pattern(pat_i).value
                                    && let Some(id) = self.resolve(name.span)
                                {
                                    let mut sub = synth.clone();
                                    sub.path.push(PathStep::Tuple(i));
                                    let dst = Place::local(id);
                                    env.flow.refinements.dbm.copy_atom_eq(
                                        Atom::Val(dst.clone()),
                                        Atom::Val(sub.clone()),
                                    );
                                    env.flow
                                        .refinements
                                        .dbm
                                        .copy_atom_eq(Atom::Len(dst), Atom::Len(sub));
                                }
                            }
                            env.flow.refinements.dbm.project_out(|a| match a {
                                Atom::Val(p) | Atom::Len(p) => {
                                    p.root == anchor_id
                                        && matches!(p.path.first(), Some(PathStep::TupleCall))
                                }
                                _ => false,
                            });
                        }
                    }
                }
            }
            Pattern::Record { fields, rest } => {
                if let Some(base) = self.resolve_place(env, value_expr) {
                    let mut matched = HashSet::new();
                    for field in fields {
                        matched.insert(field.name.value.as_str());
                        let sub_pat = field.pattern;
                        let target_id = if let Some(sp) = sub_pat {
                            match &ast.pattern(sp).value {
                                Pattern::Binding(_, name) => self.resolve(name.span),
                                _ => None,
                            }
                        } else {
                            self.resolve(field.name.span)
                        };
                        if let Some(id) = target_id {
                            let mut sub = base.clone();
                            sub.path.push(PathStep::field(&field.name.value));
                            let dst = Place::local(id);
                            env.flow
                                .refinements
                                .dbm
                                .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(sub.clone()));
                            env.flow
                                .refinements
                                .dbm
                                .copy_atom_eq(Atom::Len(dst), Atom::Len(sub));
                        }
                    }
                    if let Some(rest_name) = rest.binding()
                        && let Some(rest_id) = self.resolve(rest_name.span)
                        && let Some(Ty::Record(rest_fields, _)) = self
                            .types
                            .get(&rest_name.span)
                            .map(|t| self.normalize(t).erased_base())
                    {
                        for fname in rest_fields.keys() {
                            if matched.contains(fname.as_str()) {
                                continue;
                            }
                            let mut src = base.clone();
                            src.path.push(PathStep::field(fname));
                            let mut dst = Place::local(rest_id);
                            dst.path.push(PathStep::field(fname));
                            env.flow
                                .refinements
                                .dbm
                                .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(src.clone()));
                            env.flow
                                .refinements
                                .dbm
                                .copy_atom_eq(Atom::Len(dst), Atom::Len(src));
                        }
                    }
                }
            }
            Pattern::Typed { pattern, ty } => {
                let inner_pat = *pattern;
                let ty_id = *ty;
                self.seed_pattern_proofs(env, inner_pat, value_expr);
                let mut local = env.clone();
                local.flags.shadow = true;
                let target_ty = self.type_expr(&mut local, ty_id);
                let target_norm = self.normalize(&target_ty);
                if let Pattern::Binding(_, name) = &self.ast(env.ctx.file).pattern(inner_pat).value
                    && let Some(id) = self.resolve(name.span)
                {
                    let place = Place::local(id);
                    self.seed_ty_refinements(env, &place, &target_norm);
                }
                if let Some(val_place) = self.resolve_place(env, value_expr) {
                    self.seed_ty_refinements(env, &val_place, &target_norm);
                }
            }
            Pattern::Or(alts) => {
                let alts = alts.clone();
                let mut acc: Option<super::CowDbm> = None;
                for alt in alts {
                    let mut branch = env.clone();
                    self.seed_pattern_proofs(&mut branch, alt, value_expr);
                    acc = Some(match acc {
                        None => branch.flow.refinements.dbm,
                        Some(cur) => super::CowDbm::join(&cur, &branch.flow.refinements.dbm),
                    });
                }
                if let Some(joined) = acc {
                    env.flow.refinements.dbm = joined;
                }
            }
            _ => {}
        }
    }

    /// Negate an unguarded pattern onto `env` for subsequent `match` arms (or `if let ... else`).
    pub(crate) fn negate_pattern_proofs(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value_expr: ExprId,
    ) {
        let ast = self.ast(env.ctx.file);
        match &ast.pattern(pattern).value {
            Pattern::Literal(lit) => {
                if let Ok(val) = crate::literal(lit) {
                    let (dctx, dbm) = env.split_dbm();
                    self.assume_expr_literal_in_dbm(dctx, dbm, value_expr, &val, false);
                }
            }
            Pattern::Constructor(path, items_opt) => {
                if items_opt.is_none() && self.subset_tags.contains_key(&ast.pattern(pattern).span)
                {
                    return;
                }
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                let inner_irrefutable = items_opt.as_ref().is_none_or(|items| {
                    items.iter().all(|&p| {
                        matches!(
                            ast.pattern(p).value,
                            Pattern::Wildcard | Pattern::Binding(_, _) | Pattern::Rest(_)
                        )
                    })
                });
                if inner_irrefutable {
                    if let Some(tag) = tag_name
                        && let Some(place) = self.resolve_place(env, value_expr)
                    {
                        env.flow
                            .refinements
                            .dbm
                            .add_not_tag(Atom::Val(place.clone()), tag.to_owned());
                        if let Some(other) = self.other_tag_of_two_variant_sum_from_path(path, tag)
                        {
                            env.flow.refinements.dbm.add_is_tag(Atom::Val(place), other);
                        }
                    }
                    if tag_name == Some("None") {
                        if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                            && let Some(c_place) = self.resolve_place(env, base)
                        {
                            let (dctx, dbm) = env.split_dbm();
                            if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                                dbm.add_contains(Atom::Val(c_place), k_atom);
                            }
                        } else if let Some(opt_place) = self.place(env, value_expr)
                            && env
                                .flow
                                .refinements
                                .options
                                .get(&opt_place)
                                .is_some_and(|f| f.invalidated.is_none() && f.is_none)
                        {
                            env.flow.refinements.dbm.unsat = true;
                        }
                    } else if tag_name == Some("Some") {
                        if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                            && let Some(c_place) = self.resolve_place(env, base)
                        {
                            let (dctx, dbm) = env.split_dbm();
                            if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                                dbm.add_not_contains(Atom::Val(c_place), k_atom);
                            }
                        } else if let Some(opt_place) = self.place(env, value_expr)
                            && env
                                .flow
                                .refinements
                                .options
                                .get(&opt_place)
                                .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                        {
                            env.flow.refinements.dbm.unsat = true;
                        }
                    }
                }
            }
            Pattern::DynamicConstructor { payload, .. } => {
                let inner_irrefutable = payload.is_none_or(|p| {
                    matches!(
                        ast.pattern(p).value,
                        Pattern::Wildcard | Pattern::Binding(_, _) | Pattern::Unit
                    )
                });
                if inner_irrefutable
                    && let Some(tag) = self
                        .staging
                        .concrete_dynamic_tags
                        .get(&ast.pattern(pattern).span)
                    && let Some(place) = self.resolve_place(env, value_expr)
                {
                    env.flow
                        .refinements
                        .dbm
                        .add_not_tag(Atom::Val(place), tag.clone());
                }
            }
            Pattern::Wrap(path, items) => {
                let tag_name = path.segments.last().map(|s| s.name.value.as_str());
                let inner_irrefutable = items.iter().all(|&p| {
                    matches!(
                        ast.pattern(p).value,
                        Pattern::Wildcard | Pattern::Binding(_, _) | Pattern::Rest(_)
                    )
                });
                if inner_irrefutable
                    && let Some(tag) = tag_name
                    && self.resolve(path.span).is_some_and(|id| {
                        matches!(
                            self.hir.definition(id).kind,
                            lang_hir::DefinitionKind::Variant(_)
                        )
                    })
                    && let Some(place) = self.resolve_place(env, value_expr)
                {
                    env.flow
                        .refinements
                        .dbm
                        .add_not_tag(Atom::Val(place.clone()), tag.to_owned());
                    if let Some(other) = self.other_tag_of_two_variant_sum_from_path(path, tag) {
                        env.flow.refinements.dbm.add_is_tag(Atom::Val(place), other);
                    }
                }
                if inner_irrefutable && tag_name == Some("Some") {
                    if let Some((base, index)) = self.is_map_safe_index(env, value_expr)
                        && let Some(c_place) = self.resolve_place(env, base)
                    {
                        let (dctx, dbm) = env.split_dbm();
                        if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, index) {
                            dbm.add_not_contains(Atom::Val(c_place), k_atom);
                        }
                    } else if let Some(opt_place) = self.place(env, value_expr)
                        && env
                            .flow
                            .refinements
                            .options
                            .get(&opt_place)
                            .is_some_and(|f| f.invalidated.is_none() && f.depth > 0)
                    {
                        env.flow.refinements.dbm.unsat = true;
                    }
                }
            }
            Pattern::Range {
                start,
                end,
                inclusive,
            } => {
                let (dctx, dbm) = env.split_dbm();
                self.relate_range_in_dbm(
                    dctx,
                    dbm,
                    value_expr,
                    RangeBounds {
                        start: *start,
                        end: *end,
                        inclusive: *inclusive,
                    },
                    false,
                );
            }
            Pattern::Slice { elements, .. } => {
                let fixed = elements
                    .iter()
                    .filter(|item| !matches!(ast.pattern(**item).value, Pattern::Rest(_)))
                    .count();
                let has_rest = elements
                    .iter()
                    .any(|&item| matches!(ast.pattern(item).value, Pattern::Rest(_)));
                let all_elem_irrefutable = elements.iter().all(|&item| {
                    matches!(
                        ast.pattern(item).value,
                        Pattern::Wildcard | Pattern::Binding(_, _) | Pattern::Rest(_)
                    )
                });
                if all_elem_irrefutable && let Some(coll) = self.resolve_place(env, value_expr) {
                    if !has_rest && fixed == 0 {
                        // Negating empty slice `[]` => `len(xs) != 0` => unit-propagates to `len(xs) >= 1`!
                        env.flow
                            .refinements
                            .dbm
                            .add_ne(Atom::Len(coll), Atom::Zero, 0);
                    } else if has_rest && fixed >= 1 {
                        // Negating `[a, ..rest]` => `len(xs) <= fixed - 1`!
                        env.flow.refinements.dbm.add_le(
                            Atom::Len(coll),
                            Atom::Zero,
                            (fixed - 1) as i128,
                        );
                    }
                }
            }
            Pattern::Typed { pattern: inner, ty } => {
                let inner_irrefutable = matches!(
                    ast.pattern(*inner).value,
                    Pattern::Wildcard | Pattern::Binding(_, _)
                );
                if inner_irrefutable {
                    let ty_id = *ty;
                    let mut local = env.clone();
                    local.flags.shadow = true;
                    let resolved = self.type_expr(&mut local, ty_id);
                    let norm = self.normalize(&resolved);
                    self.negate_ty_refinement_proofs(env, value_expr, &norm);
                }
            }
            Pattern::Or(alts) => {
                let alts = alts.clone();
                for alt in alts {
                    self.negate_pattern_proofs(env, alt, value_expr);
                }
            }
            _ => {}
        }
    }

    pub(super) fn negate_ty_refinement_proofs(
        &mut self,
        env: &mut Env,
        value_expr: ExprId,
        norm: &Ty,
    ) {
        match norm {
            Ty::Literal(val @ (Value::Int(_) | Value::Bool(_))) => {
                let (dctx, dbm) = env.split_dbm();
                self.assume_expr_literal_in_dbm(dctx, dbm, value_expr, val, false);
            }
            Ty::Refined(base, refs) => {
                if refs.is_empty() {
                    self.negate_ty_refinement_proofs(env, value_expr, base);
                    return;
                }
                // Only negate single-refinement types directly (negating A && B is !A || !B).
                if refs.len() == 1
                    && matches!(
                        base.as_ref(),
                        Ty::Int | Ty::F64 | Ty::Bool | Ty::Str | Ty::Bytes | Ty::Array(_)
                    )
                    && let Some(r) = refs.first()
                {
                    match r {
                        crate::TypeRefinement::IntRange { lo, hi, inclusive } => {
                            let (dctx, dbm) = env.split_dbm();
                            let val_atom = self.expr_to_atom(dctx, dbm, value_expr);
                            let subj = LinExpr::Pos {
                                atom: val_atom,
                                offset: 0,
                            };
                            let mut disj = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                                && let Some(p) = LinExpr::compare("<", subj.clone(), lo_lin)
                            {
                                disj.push(p);
                            }
                            if let Some(hi_b) = hi
                                && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                                && let Some(p) = LinExpr::compare(
                                    if *inclusive { ">" } else { ">=" },
                                    subj,
                                    hi_lin,
                                )
                            {
                                disj.push(p);
                            }
                            if !disj.is_empty() {
                                dbm.assume(&crate::solver::ProofPred::or(disj));
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::FloatRange { lo, hi, inclusive } => {
                            let (dctx, dbm) = env.split_dbm();
                            let val_atom = self.expr_to_atom(dctx, dbm, value_expr);
                            let mut disj = Vec::new();
                            if let Some(lo_b) = lo
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, lo_b)
                            {
                                disj.push(crate::solver::ProofPred::FloatBound {
                                    atom: val_atom.clone(),
                                    constraint: crate::solver::FloatConstraint::Ge,
                                    rhs: Some(rhs),
                                    negated: true,
                                });
                            }
                            if let Some(hi_b) = hi
                                && let Some(rhs) = self.float_bound_to_atom(dctx, dbm, hi_b)
                            {
                                disj.push(crate::solver::ProofPred::FloatBound {
                                    atom: val_atom,
                                    constraint: if *inclusive {
                                        crate::solver::FloatConstraint::Le
                                    } else {
                                        crate::solver::FloatConstraint::Lt
                                    },
                                    rhs: Some(rhs),
                                    negated: true,
                                });
                            }
                            if !disj.is_empty() {
                                dbm.assume(&crate::solver::ProofPred::or(disj));
                            }
                            dbm.forget_temps();
                        }
                        crate::TypeRefinement::ArrayLen { lo, hi, inclusive } => {
                            if let Some(p) = self.resolve_place(env, value_expr) {
                                let (dctx, dbm) = env.split_dbm();
                                let subj = LinExpr::Pos {
                                    atom: Atom::Len(p),
                                    offset: 0,
                                };
                                let mut disj = Vec::new();
                                if let Some(lo_b) = lo
                                    && let Some(lo_lin) = self.bound_expr_to_lin(dctx, dbm, lo_b)
                                    && let Some(pred) = LinExpr::compare("<", subj.clone(), lo_lin)
                                {
                                    disj.push(pred);
                                }
                                if let Some(hi_b) = hi
                                    && let Some(hi_lin) = self.bound_expr_to_lin(dctx, dbm, hi_b)
                                    && let Some(pred) = LinExpr::compare(
                                        if *inclusive { ">" } else { ">=" },
                                        subj,
                                        hi_lin,
                                    )
                                {
                                    disj.push(pred);
                                }
                                if !disj.is_empty() {
                                    dbm.assume(&crate::solver::ProofPred::or(disj));
                                }
                                dbm.forget_temps();
                            }
                        }
                        crate::TypeRefinement::NamedGuard {
                            tf_id,
                            file,
                            value_args,
                            ..
                        } => {
                            let mut arg_vals = Vec::with_capacity(1 + value_args.len());
                            arg_vals.push(crate::proofs::ProofArgVal::Expr(value_expr));
                            let mut ok = true;
                            for opt in value_args {
                                if let Some(v) = self.guard_arg_for_env(env, *file, *opt) {
                                    arg_vals.push(v);
                                } else {
                                    ok = false;
                                    break;
                                }
                            }
                            if ok {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                if let Ok(Some(pred)) = self.lower_and_instantiate_proof(
                                    env,
                                    &mut scratch,
                                    *tf_id,
                                    &arg_vals,
                                ) {
                                    let neg = pred.negate();
                                    scratch.assume(&neg);
                                    scratch.forget_temps();
                                    env.flow.refinements.dbm = scratch;
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    pub(crate) fn seed_place_from_expr(&self, env: &mut Env, target: &Place, expr: ExprId) {
        self.seed_place_from_expr_inner(env, target, expr, true);
    }

    pub(crate) fn seed_place_from_expr_inner(
        &self,
        env: &mut Env,
        target: &Place,
        expr: ExprId,
        seed_int: bool,
    ) {
        // 1. Direct call postcondition proofs (`-> new []Cell |> Len(1)`, `-> new Shelf |> HasRows`, etc.).
        self.apply_call_proof_to_place(env, target, expr, false);

        // 2. If `expr` is `^` propagation on a fallible call (`let x = ^f()`), seed payload proof!
        let ast = self.ast(env.ctx.file);
        if let Expr::Unary { op, value } = &ast.expr(expr).value
            && op.value == "^"
        {
            self.apply_call_proof_to_place(env, target, *value, true);
        }

        // 3. Composite structural seeding (tuples, records, wrap::(...), arrays, str, bytes).
        self.seed_composite_from_expr(env, target, expr);

        // 4. Scalar `int` value seeding (only for fresh bindings, not post-assign where `assign_via_temp` already ran).
        if self.is_int_expr(env, expr) {
            if !seed_int {
                return;
            }
            let val_atom = Atom::Val(target.clone());
            let (dctx, dbm) = env.split_dbm();
            let t = dbm.fresh_temp();
            self.constrain_expr(dctx, dbm, &t, expr);
            if let Some((f1, f2)) = dbm.find_prod_eq(&t) {
                dbm.add_prod_eq(val_atom.clone(), f1, f2);
            }
            dbm.substitute_clauses_atom(&t, &val_atom);
            dbm.add_eq(val_atom, t.clone(), 0);
            dbm.project_out(|a| *a == t);
        } else {
            // 5. Isolated `f64` interval/classification & sum-tag seeding.
            let val_atom = Atom::Val(target.clone());
            let (dctx, dbm) = env.split_dbm();
            let is_f64 = self
                .types
                .get(&self.ast(dctx.file).expr(expr).span)
                .is_some_and(|t| self.is_float_scalar_in(dctx.generics, t));
            if let Some(src_place) = self.resolve_place_in(dctx.file, expr) {
                dbm.copy_float_facts(&val_atom, &Atom::Val(src_place.clone()));
                dbm.copy_tag_facts(&val_atom, &Atom::Val(src_place));
            } else if let Some(tag) = self.expr_sum_tag(dctx.file, expr) {
                dbm.add_is_tag(val_atom, tag);
            } else if is_f64 {
                let facts = self.eval_f64_facts(dctx, dbm, expr);
                dbm.add_float_facts(val_atom, facts);
                dbm.forget_temps();
            } else if let Some(Atom::KeyConst(KeyConst::F32(bits))) =
                self.key_expr_to_atom(dctx, dbm, expr)
            {
                dbm.add_float_facts(
                    val_atom,
                    lang_solver::FloatFacts::from_const_f32(f32::from_bits(bits)),
                );
            } else if let Some(Atom::KeyConst(KeyConst::F64(bits))) =
                self.key_expr_to_atom(dctx, dbm, expr)
            {
                dbm.add_float_facts(
                    val_atom,
                    lang_solver::FloatFacts::from_const(f64::from_bits(bits)),
                );
            }
        }
    }

    pub(super) fn seed_composite_from_expr(&self, env: &mut Env, prefix: &Place, expr: ExprId) {
        let ast = self.ast(env.ctx.file);
        // Seed length if `expr` has known collection/str/bytes length.
        let expr_span = ast.expr(expr).span;
        let maybe_len_target = match self.types.get(&expr_span) {
            Some(ty) => {
                matches!(
                    ty,
                    Ty::Array(_)
                        | Ty::Str
                        | Ty::Bytes
                        | Ty::Map(..)
                        | Ty::Set(_)
                        | Ty::Unknown
                        | Ty::Infer(_)
                ) || ty.as_set(self.hir).is_some()
            }
            None => matches!(
                &ast.expr(expr).value,
                Expr::Array(_) | Expr::Literal(_) | Expr::Index { .. } | Expr::Call { .. }
            ),
        };
        if maybe_len_target {
            let (dctx, dbm) = env.split_dbm();
            let direct_len = matches!(&ast.expr(expr).value, Expr::Index { safe: false, .. })
                || matches!(&ast.expr(expr).value, Expr::Binary { op, .. } if op.value == "+");
            if direct_len {
                // Constrain `Atom::Len(prefix)` directly so 3-variable `diff_eq` / `lin_le` survives temp projection!
                let target_len = Atom::Len(prefix.clone());
                self.constrain_len_expr(dctx, dbm, &target_len, expr);
                dbm.forget_temps();
            } else {
                let t = dbm.fresh_temp();
                self.constrain_len_expr(dctx, dbm, &t, expr);
                // Only attach `Len(prefix)` if we learned something beyond `>= 0`.
                if dbm.lb(&t).is_some_and(|l| l > 0)
                    || dbm.ub(&t).is_some()
                    || self.resolve_place_in(dctx.file, expr).is_some()
                    || matches!(&ast.expr(expr).value, Expr::Array(_) | Expr::Literal(_))
                    || dctx.call_proofs.contains_key(&expr)
                {
                    dbm.add_eq(Atom::Len(prefix.clone()), t.clone(), 0);
                }
                dbm.project_out(|a| *a == t);
            }
        }
        // Copy membership facts across aliasing/cloning (`let m2 = m`, `let m2 = clone(m)`).
        if let Some(src_place) = self.resolve_place(env, expr) {
            env.flow
                .refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        } else if let Expr::Raw { base, safe: false } = &ast.expr(expr).value
            && let Some(src_place) = self.resolve_place(env, *base)
        {
            env.flow
                .refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        } else if let Expr::Call { callee, args } = &ast.expr(expr).value
            && let Expr::Path(path) = &ast.expr(*callee).value
            && let Some(id) = self.resolve(path.span)
            && self.hir.intrinsic(id) == Some(Intrinsic::Clone)
            && let [arg] = args.as_slice()
            && let Some(src_place) = self.resolve_place(env, arg.value)
        {
            env.flow
                .refinements
                .dbm
                .copy_container_membership(&Atom::Val(prefix.clone()), &Atom::Val(src_place));
        }
        // Map literal membership & length seeding (`let m = ["a": 1, "b": 2]`).
        if let Expr::Map(entries) = &ast.expr(expr).value {
            let (dctx, dbm) = env.split_dbm();
            let len_atom = Atom::Len(prefix.clone());
            if entries.is_empty() {
                dbm.add_eq(len_atom.clone(), Atom::Zero, 0);
            } else {
                dbm.add_le(Atom::Zero, len_atom.clone(), -1);
                dbm.add_le(len_atom.clone(), Atom::Zero, entries.len() as i128);
            }
            let allow_seed = !self.container_key_contains_f64_in(dctx, expr);
            let mut distinct_consts = HashSet::new();
            let mut all_distinct_consts = true;
            for &(k_expr, _) in entries {
                if let Some(k_atom) = self.key_expr_to_atom(dctx, dbm, k_expr) {
                    if let Atom::KeyConst(ref kc) = k_atom {
                        if !distinct_consts.insert(kc.clone()) {
                            all_distinct_consts = false;
                        }
                    } else {
                        all_distinct_consts = false;
                    }
                    if allow_seed {
                        dbm.add_contains(Atom::Val(prefix.clone()), k_atom);
                    }
                } else {
                    all_distinct_consts = false;
                }
            }
            if all_distinct_consts && !entries.is_empty() {
                dbm.add_eq(len_atom, Atom::Zero, distinct_consts.len() as i128);
            }
        }
        match &ast.expr(expr).value {
            Expr::Tuple(items) => {
                for (i, &item) in items.iter().enumerate() {
                    let mut sub = prefix.clone();
                    sub.path.push(PathStep::Tuple(i));
                    self.seed_place_from_expr(env, &sub, item);
                }
            }
            Expr::Record { fields, spread, .. } => {
                let mut explicit = HashSet::new();
                for f in fields {
                    explicit.insert(f.name.value.as_str());
                    let mut sub = prefix.clone();
                    sub.path.push(PathStep::field(&f.name.value));
                    if let Some(v) = f.explicit_value() {
                        self.seed_place_from_expr(env, &sub, v);
                    } else if let Some(src) = self.resolve(f.name.span) {
                        let src_place = Place::local(src);
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Val(sub.clone()), Atom::Val(src_place.clone()));
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Len(sub), Atom::Len(src_place));
                    }
                }
                if let Some(spread_id) = spread
                    && let Some(spread_base) = self.resolve_place(env, *spread_id)
                    && let Some(Ty::Record(rec_fields, _)) = self
                        .types
                        .get(&ast.expr(*spread_id).span)
                        .map(|t| self.normalize(t).erased_base())
                {
                    for fname in rec_fields.keys() {
                        if explicit.contains(fname.as_str()) {
                            continue;
                        }
                        let mut src = spread_base.clone();
                        src.path.push(PathStep::field(fname));
                        let mut dst = prefix.clone();
                        dst.path.push(PathStep::field(fname));
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Val(dst.clone()), Atom::Val(src.clone()));
                        env.flow
                            .refinements
                            .dbm
                            .copy_atom_eq(Atom::Len(dst), Atom::Len(src));
                    }
                }
            }
            Expr::Wrap { args, .. } => {
                if let [only] = args.as_slice() {
                    let mut sub = prefix.clone();
                    sub.path.push(PathStep::Inner);
                    self.seed_place_from_expr(env, &sub, only.value);
                }
            }
            _ => {}
        }
    }

    pub(crate) fn loop_fallback_dbm(&mut self, env: &Env, base: &Dbm, body: ExprId) -> Dbm {
        self.loop_fallback_dbm_detailed(env, base, body).0
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn loop_fallback_dbm_detailed(
        &mut self,
        env: &Env,
        base: &Dbm,
        body: ExprId,
    ) -> (
        Dbm,
        HashSet<DefinitionId>,
        std::collections::HashMap<DefinitionId, crate::env::LoopInvalidationReason>,
        std::collections::HashMap<DefinitionId, crate::env::LoopInvalidationReason>,
    ) {
        use crate::env::LoopInvalidationReason;
        let mut muts = super::invalidate::LoopMutations::default();
        self.collect_loop_mutations_detailed_in(env.ctx.file, body, &mut muts);
        let has_open = muts.open_mut != super::invalidate::OpenMutation::None;
        let empty_excluded = HashSet::new();
        let mut varying_outer = HashSet::new();
        varying_outer.extend(muts.mutated_places.iter().map(|p| p.root));
        varying_outer.extend(muts.indexed_places.iter().map(|p| p.root));
        varying_outer.extend(muts.resized_places.iter().map(|p| p.root));
        let mut invalidated_lens: std::collections::HashMap<DefinitionId, LoopInvalidationReason> =
            std::collections::HashMap::new();
        let mut invalidated_vals: std::collections::HashMap<DefinitionId, LoopInvalidationReason> =
            std::collections::HashMap::new();
        for rp in &muts.resized_places {
            invalidated_lens.insert(rp.root, LoopInvalidationReason::Mutated);
        }
        for mp in &muts.mutated_places {
            invalidated_vals.insert(mp.root, LoopInvalidationReason::Mutated);
        }
        match muts.open_mut {
            super::invalidate::OpenMutation::None => {}
            super::invalidate::OpenMutation::EffectOnly => {
                for &id in &self.locals.live {
                    if !self.is_effect_preserved_root(
                        id,
                        &env.fn_ctx.current_mut_params,
                        &env.fn_ctx.current_ref_params,
                        true,
                        &empty_excluded,
                    ) {
                        varying_outer.insert(id);
                    }
                }
            }
            super::invalidate::OpenMutation::AnyLive => {
                for &id in &self.locals.live {
                    if !self.locals.confined_locals.contains(&id) {
                        varying_outer.insert(id);
                    }
                }
            }
        }
        let mut nonneg_var_adds = Vec::new();
        for mp in &muts.mutated_places {
            if mp.path.is_empty()
                && self.locals.confined_locals.contains(&mp.root)
                && base.is_nonneg(&Atom::Val(Place::local(mp.root)))
                && self.var_only_nonneg_literal_adds(env, body, mp.root)
            {
                nonneg_var_adds.push(mp.root);
            }
        }
        let mut out = base.clone();
        let mut preserved_by_root: std::collections::HashMap<DefinitionId, HashSet<String>> =
            std::collections::HashMap::new();
        let mutated_roots: HashSet<DefinitionId> = muts
            .mutated_places
            .iter()
            .filter(|p| p.path.is_empty())
            .map(|p| p.root)
            .collect();
        for rp in &muts.resized_places {
            if rp.path.is_empty()
                && !mutated_roots.contains(&rp.root)
                && let Some(ty) = self.bindings.get(&rp.root).cloned()
            {
                let fields = self.immutable_value_record_fields(env, &ty);
                if !fields.is_empty() {
                    preserved_by_root.insert(rp.root, fields);
                }
            }
        }
        if has_open {
            let live_ids: Vec<DefinitionId> = self.locals.live.iter().copied().collect();
            for id in live_ids {
                if !mutated_roots.contains(&id)
                    && !preserved_by_root.contains_key(&id)
                    && let Some(ty) = self.bindings.get(&id).cloned()
                {
                    let fields = self.immutable_value_record_fields(env, &ty);
                    if !fields.is_empty() {
                        preserved_by_root.insert(id, fields);
                    }
                }
            }
        }
        let is_preserved_field = |p: &Place| -> bool {
            matches!(
                p.path.as_slice(),
                [PathStep::Field(name)] | [PathStep::Inner, PathStep::Field(name)]
                    if preserved_by_root
                        .get(&p.root)
                        .is_some_and(|fs| fs.contains(name.as_str()))
            )
        };
        if !muts.mutated_places.is_empty()
            || !muts.indexed_places.is_empty()
            || !muts.resized_places.is_empty()
        {
            out.forget_matching(|a| match a {
                Atom::Val(p) => {
                    let drop = !is_preserved_field(p) && muts.atom_invalidated(a);
                    if drop && p.path.is_empty() {
                        invalidated_vals.insert(p.root, LoopInvalidationReason::Mutated);
                    }
                    drop
                }
                Atom::Len(p) => {
                    let drop = !is_preserved_field(p) && muts.atom_invalidated(a);
                    if drop {
                        invalidated_lens.insert(p.root, LoopInvalidationReason::Mutated);
                    }
                    drop
                }
                _ => false,
            });
        }
        for ip in &muts.indexed_places {
            out.on_array_store_foralls(ip, None, None);
            out.bump_arr_version(ip);
        }
        match muts.open_mut {
            super::invalidate::OpenMutation::None => {}
            super::invalidate::OpenMutation::EffectOnly => {
                out.forget_matching(|a| match a {
                    Atom::Val(p) => {
                        if !self.locals.live.contains(&p.root) || is_preserved_field(p) {
                            return false;
                        }
                        let drop = !(self.is_effect_preserved_root(
                            p.root,
                            &env.fn_ctx.current_mut_params,
                            &env.fn_ctx.current_ref_params,
                            true,
                            &empty_excluded,
                        ) && self.place_subtree_is_exclusive(p));
                        if drop {
                            invalidated_vals
                                .entry(p.root)
                                .or_insert(LoopInvalidationReason::OpenCall);
                        }
                        drop
                    }
                    Atom::Len(p) => {
                        if p.path.is_empty() && env.fn_ctx.via_param_defs.contains(&p.root) {
                            return false;
                        }
                        if !self.locals.live.contains(&p.root) || is_preserved_field(p) {
                            return false;
                        }
                        let drop = !(self.is_effect_preserved_root(
                            p.root,
                            &env.fn_ctx.current_mut_params,
                            &env.fn_ctx.current_ref_params,
                            true,
                            &empty_excluded,
                        ) && self.place_spine_is_exclusive(p));
                        if drop {
                            invalidated_lens
                                .entry(p.root)
                                .or_insert(LoopInvalidationReason::OpenCall);
                        }
                        drop
                    }
                    _ => false,
                });
            }
            super::invalidate::OpenMutation::AnyLive => {
                out.forget_matching(|a| match a {
                    Atom::Val(p) => {
                        let drop = self.locals.live.contains(&p.root)
                            && !is_preserved_field(p)
                            && !(p.path.is_empty()
                                && self.locals.confined_locals.contains(&p.root));
                        if drop {
                            invalidated_vals
                                .entry(p.root)
                                .or_insert(LoopInvalidationReason::OpenCall);
                        }
                        drop
                    }
                    Atom::Len(p) => {
                        if p.path.is_empty() && env.fn_ctx.via_param_defs.contains(&p.root) {
                            return false;
                        }
                        let drop = self.locals.live.contains(&p.root)
                            && !is_preserved_field(p)
                            && !(p.path.is_empty()
                                && self.locals.confined_locals.contains(&p.root));
                        if drop {
                            invalidated_lens
                                .entry(p.root)
                                .or_insert(LoopInvalidationReason::OpenCall);
                        }
                        drop
                    }
                    _ => false,
                });
            }
        }
        for var in nonneg_var_adds {
            out.add_le(Atom::Zero, Atom::Val(Place::local(var)), 0);
        }
        (out, varying_outer, invalidated_lens, invalidated_vals)
    }

    pub(super) fn var_only_nonneg_literal_adds(
        &self,
        env: &Env,
        expr: ExprId,
        target: DefinitionId,
    ) -> bool {
        let ast = self.ast(env.ctx.file);
        match &ast.expr(expr).value {
            Expr::Binary { op, left, right } => {
                let is_assign = matches!(
                    op.value.as_str(),
                    "=" | "+=" | "-=" | "*=" | "/=" | "%=" | "<<=" | ">>=" | "&=" | "|=" | "^="
                );
                if is_assign && self.place(env, *left).is_some_and(|p| p.root == target) {
                    if op.value != "+=" || self.is_indexed_subplace(env, *left) {
                        return false;
                    }
                    if self.nonneg_int_literal(env.ctx.file, *right).is_none() {
                        return false;
                    }
                }
                self.var_only_nonneg_literal_adds(env, *left, target)
                    && self.var_only_nonneg_literal_adds(env, *right, target)
            }
            Expr::Unary { value, .. }
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. }
            | Expr::Transfer {
                value: Some(value), ..
            } => self.var_only_nonneg_literal_adds(env, *value, target),
            Expr::TailJump { args, .. } => args
                .iter()
                .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target)),
            Expr::Index { base, index, .. } => {
                self.var_only_nonneg_literal_adds(env, *base, target)
                    && self.var_only_nonneg_literal_adds(env, *index, target)
            }
            Expr::Range { start, end, .. } => {
                start.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
                    && end.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::In {
                value,
                target: in_target,
                ..
            } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && match in_target {
                        lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                            start.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
                                && end.is_none_or(|e| {
                                    self.var_only_nonneg_literal_adds(env, e, target)
                                })
                        }
                        lang_syntax::syntax::InTarget::Expr(e) => {
                            self.var_only_nonneg_literal_adds(env, *e, target)
                        }
                    }
            }
            Expr::Tuple(xs) | Expr::Array(xs) => xs
                .iter()
                .all(|&e| self.var_only_nonneg_literal_adds(env, e, target)),
            Expr::Record { fields, spread, .. } => {
                fields.iter().all(|f| {
                    f.explicit_value()
                        .is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
                }) && spread.is_none_or(|s| self.var_only_nonneg_literal_adds(env, s, target))
            }
            Expr::Map(entries) => entries.iter().all(|(k, v)| {
                self.var_only_nonneg_literal_adds(env, *k, target)
                    && self.var_only_nonneg_literal_adds(env, *v, target)
            }),
            Expr::Call { callee, args } => {
                self.var_only_nonneg_literal_adds(env, *callee, target)
                    && args
                        .iter()
                        .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target))
            }
            Expr::Wrap { args, .. } => args
                .iter()
                .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target)),
            Expr::Pipeline {
                value, target: rhs, ..
            } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && self.var_only_nonneg_literal_adds(env, *rhs, target)
            }
            Expr::Block {
                statements,
                helpers,
            } => {
                statements
                    .iter()
                    .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
                    && helpers
                        .iter()
                        .all(|&s| self.stmt_only_nonneg_literal_adds(env, s, target))
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.cond_only_nonneg_literal_adds(env, condition, target)
                    && self.var_only_nonneg_literal_adds(env, *yes, target)
                    && no.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::Match { value, arms, .. } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
                    && arms.iter().all(|arm| {
                        !arm.any_expr(&mut |e| !self.var_only_nonneg_literal_adds(env, e, target))
                    })
            }
            Expr::GuardMatch { arms, .. } => arms.iter().all(|arm| match arm {
                lang_syntax::syntax::GuardArm::Wildcard(b) => {
                    self.var_only_nonneg_literal_adds(env, *b, target)
                }
                lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                    self.cond_only_nonneg_literal_adds(env, condition, target)
                        && self.var_only_nonneg_literal_adds(env, *body, target)
                }
            }),
            Expr::Per {
                source,
                state,
                body,
                exit,
                ..
            } => {
                self.var_only_nonneg_literal_adds(env, *source, target)
                    && state
                        .as_deref()
                        .is_none_or(|st| self.var_only_nonneg_literal_adds(env, st.value, target))
                    && self.var_only_nonneg_literal_adds(env, *body, target)
                    && exit.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::Loop {
                inits, body, exit, ..
            } => {
                inits
                    .iter()
                    .all(|init| self.var_only_nonneg_literal_adds(env, init.value, target))
                    && self.var_only_nonneg_literal_adds(env, *body, target)
                    && exit.is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            Expr::RecurJump { args } => args
                .iter()
                .all(|a| self.var_only_nonneg_literal_adds(env, a.value, target)),
            Expr::Closure { body, .. } => self.var_only_nonneg_literal_adds(env, *body, target),
            Expr::Interpolated(parts) => parts.iter().all(|part| match part {
                lang_syntax::syntax::StringPart::Interpolation(e) => {
                    self.var_only_nonneg_literal_adds(env, *e, target)
                }
                lang_syntax::syntax::StringPart::Text(_) => true,
            }),
            Expr::Meta(v) => self.var_only_nonneg_literal_adds(env, *v, target),
            _ => true,
        }
    }

    pub(super) fn cond_only_nonneg_literal_adds(
        &self,
        env: &Env,
        cond: &Condition,
        target: DefinitionId,
    ) -> bool {
        cond.items.iter().all(|item| match item {
            lang_syntax::syntax::ConditionItem::Expr(e)
            | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                self.var_only_nonneg_literal_adds(env, *e, target)
            }
        })
    }

    pub(super) fn stmt_only_nonneg_literal_adds(
        &self,
        env: &Env,
        stmt_id: StmtId,
        target: DefinitionId,
    ) -> bool {
        match &self.ast(env.ctx.file).stmt(stmt_id).value.kind {
            StmtKind::Binding(binding) => {
                binding
                    .value
                    .is_none_or(|v| self.var_only_nonneg_literal_adds(env, v, target))
                    && binding
                        .fallback
                        .is_none_or(|e| self.var_only_nonneg_literal_adds(env, e, target))
            }
            StmtKind::Expr(value) | StmtKind::Defer { body: value, .. } => {
                self.var_only_nonneg_literal_adds(env, *value, target)
            }
            StmtKind::WithCall { call, .. } => {
                self.var_only_nonneg_literal_adds(env, *call, target)
            }
            StmtKind::Function(fun) => fun
                .body
                .is_none_or(|b| self.var_only_nonneg_literal_adds(env, b, target)),
            _ => true,
        }
    }

    pub(crate) fn nonneg_int_literal(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Option<i128> {
        let Expr::Literal(lit) = &self.ast(file).expr(expr).value else {
            return None;
        };
        if !matches!(
            lit.kind,
            lang_syntax::syntax::LiteralKind::Int | lang_syntax::syntax::LiteralKind::Char
        ) {
            return None;
        }
        let Ok(crate::value::Value::Int(n)) = crate::value::literal(lit) else {
            return None;
        };
        let v = i128::try_from(&n).ok()?;
        (v >= 0).then_some(v)
    }

    pub(super) fn step_assign_in_dbm(
        &self,
        dctx: DbmCtx<'_>,
        dbm: &mut Dbm,
        op: &str,
        left: ExprId,
        right: ExprId,
    ) {
        if op == "="
            && let Some((base, index)) = self.is_map_indexed_write_in(dctx.file, left)
        {
            if let Some(map_place) = self.resolve_place_in(dctx.file, base) {
                let container = Atom::Val(map_place.clone());
                let key_atom = self.key_expr_to_atom(dctx, dbm, index);
                let already_in = key_atom
                    .as_ref()
                    .is_some_and(|k| dbm.entails_contains(&container, k));
                let already_out = key_atom
                    .as_ref()
                    .is_some_and(|k| dbm.entails_not_contains(&container, k));
                let seed_key = !self.container_key_contains_f64_in(dctx, base);
                let val_atom = if seed_key {
                    self.resolve_place_in(dctx.file, right)
                        .map(Atom::Val)
                        .or_else(|| {
                            self.const_int_in_dbm(dctx, dbm, right).map(|c| {
                                if c == 0 {
                                    Atom::Zero
                                } else {
                                    Atom::KeyConst(KeyConst::Int(c))
                                }
                            })
                        })
                } else {
                    None
                };
                // Forget sub-places `m.*` (value at old key may change).
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == map_place.root
                            && p.path.len() > map_place.path.len()
                            && p.path.starts_with(&map_place.path)
                    }
                    _ => false,
                });
                if seed_key && let (Some(k_atom), Some(v_atom)) = (key_atom.clone(), val_atom) {
                    dbm.add_store(&map_place, k_atom, v_atom);
                } else {
                    dbm.bump_arr_version(&map_place);
                }
                let len_atom = Atom::Len(map_place);
                if !already_in {
                    dbm.assign_via_temp(len_atom.clone(), |d, t| {
                        d.add_le(Atom::Zero, t.clone(), -1);
                        if already_out {
                            d.add_eq(t.clone(), len_atom, 1);
                        } else {
                            d.add_le(len_atom.clone(), t.clone(), 0);
                            d.add_le(t.clone(), len_atom, 1);
                        }
                    });
                }
                dbm.invalidate_container_insert(&container, key_atom.as_ref(), seed_key);
            } else {
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => self.locals.live.contains(&p.root),
                    _ => false,
                });
            }
            return;
        }
        let is_elem = self.is_indexed_subplace_in(dctx.file, left);
        if let Some(place) = self.place_in(dctx.file, left) {
            let target = Atom::Val(place.clone());
            match op {
                "=" => {
                    dbm.assign_via_temp(target.clone(), |d, t| {
                        self.constrain_expr(dctx, d, t, right);
                    });
                    // Invalidate sub-places `place.*` and `Len(place.*)` (preserving parent `xs` if `place` is `xs.0`!).
                    dbm.forget_matching(|a| match a {
                        Atom::Val(p) => p.extends(&place) && p != &place,
                        Atom::Len(p) => p.extends(&place),
                        _ => false,
                    });
                    if let Expr::Index {
                        base,
                        index,
                        safe: false,
                    } = &self.ast(dctx.file).expr(left).value
                        && let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                    {
                        let idx_atom = self.key_expr_to_atom(dctx, dbm, *index);
                        dbm.on_array_store_foralls(&base_place, idx_atom.as_ref(), Some(&target));
                        if !self.container_key_contains_f64_in(dctx, *base)
                            && let Some(idx_atom) = idx_atom
                        {
                            dbm.add_store(&base_place, idx_atom, target);
                        }
                    } else if is_elem
                        && let Some(root) = self.indexed_root_place_in(dctx.file, left)
                    {
                        dbm.on_array_store_foralls(&root, None, None);
                    }
                }
                "/=" | ">>=" if self.is_int_expr_in(dctx.file, left) => {
                    let rhs = self
                        .resolve_place_in(dctx.file, right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, right));
                    dbm.assign_via_temp(target.clone(), |d, t| {
                        if op == "/=" {
                            Self::constrain_division(d, t, target.clone(), rhs);
                        } else {
                            Self::constrain_right_shift(d, t, target.clone(), rhs);
                        }
                    });
                }
                "+=" | "-=" => {
                    let sign_add = op == "+=";
                    let r_atom = self
                        .resolve_place_in(dctx.file, right)
                        .map(Atom::Val)
                        .unwrap_or_else(|| self.expr_to_atom(dctx, dbm, right));
                    dbm.assign_via_temp(target.clone(), |d, t| {
                        if let Some(c) = d.exact(&r_atom) {
                            if let Some(delta) = if sign_add { Some(c) } else { c.checked_neg() } {
                                d.add_eq(t.clone(), target.clone(), delta);
                            }
                        } else if sign_add {
                            if let Some(lb) = d.lb(&r_atom)
                                && let Some(neg) = lb.checked_neg()
                            {
                                d.add_le(target.clone(), t.clone(), neg);
                            }
                            if let Some(ub) = d.ub(&r_atom) {
                                d.add_le(t.clone(), target.clone(), ub);
                            }
                            for (rhs_atom, k) in d.sum_upper_bounds(&target, &r_atom) {
                                d.add_le(t.clone(), rhs_atom, k);
                            }
                        } else {
                            if let Some(lb) = d.lb(&r_atom)
                                && let Some(neg) = lb.checked_neg()
                            {
                                d.add_le(t.clone(), target.clone(), neg);
                            }
                            if let Some(ub) = d.ub(&r_atom) {
                                d.add_le(target.clone(), t.clone(), ub);
                            }
                        }
                    });
                }
                _ => {
                    dbm.forget(&target);
                }
            }
            if op != "="
                && is_elem
                && let Some(root) = self.indexed_root_place_in(dctx.file, left)
            {
                dbm.on_array_store_foralls(&root, None, None);
            }
        } else if is_elem {
            // Dynamic indexed write `xs[i] = v`: preserves `Len(xs)`, forgets any sub-places `xs.*`,
            // and records McCarthy `Store(xs, i, v)` when assigning directly to an element.
            let direct_store = if op == "="
                && let Expr::Index {
                    base,
                    index,
                    safe: false,
                } = &self.ast(dctx.file).expr(left).value
                && let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                && !self.container_key_contains_f64_in(dctx, *base)
            {
                let idx_atom = self
                    .resolve_place_in(dctx.file, *index)
                    .map(Atom::Val)
                    .or_else(|| self.key_expr_to_atom(dctx, dbm, *index));
                let val_atom = self
                    .resolve_place_in(dctx.file, right)
                    .map(Atom::Val)
                    .or_else(|| {
                        self.const_int_in_dbm(dctx, dbm, right).map(|c| {
                            if c == 0 {
                                Atom::Zero
                            } else {
                                Atom::KeyConst(KeyConst::Int(c))
                            }
                        })
                    });
                match (idx_atom, val_atom) {
                    (Some(i), Some(v)) => Some((base_place, i, v)),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(root) = self.indexed_root_place_in(dctx.file, left) {
                dbm.forget_matching(|a| match a {
                    Atom::Val(p) | Atom::Len(p) => {
                        p.root == root.root
                            && p.path.len() > root.path.len()
                            && p.path.starts_with(&root.path)
                    }
                    _ => false,
                });
                if let Some((base_place, i, v)) = direct_store {
                    let idx_for_forall = if matches!(i, Atom::KeyConst(_)) {
                        match &self.ast(dctx.file).expr(left).value {
                            Expr::Index { index, .. } => self.expr_to_atom(dctx, dbm, *index),
                            _ => i.clone(),
                        }
                    } else {
                        i.clone()
                    };
                    let val_for_forall = if matches!(v, Atom::KeyConst(_)) {
                        self.expr_to_atom(dctx, dbm, right)
                    } else {
                        v.clone()
                    };
                    dbm.on_array_store_foralls(
                        &base_place,
                        Some(&idx_for_forall),
                        Some(&val_for_forall),
                    );
                    dbm.add_store(&base_place, i, v);
                } else {
                    if op == "="
                        && let Expr::Index {
                            base,
                            index,
                            safe: false,
                        } = &self.ast(dctx.file).expr(left).value
                        && let Some(base_place) = self.resolve_place_in(dctx.file, *base)
                    {
                        let idx_atom = self.expr_to_atom(dctx, dbm, *index);
                        let val_atom = self.expr_to_atom(dctx, dbm, right);
                        dbm.on_array_store_foralls(&base_place, Some(&idx_atom), Some(&val_atom));
                    } else {
                        dbm.on_array_store_foralls(&root, None, None);
                    }
                    dbm.bump_arr_version(&root);
                }
            }
        } else {
            dbm.forget_matching(|a| match a {
                Atom::Val(p) | Atom::Len(p) => self.locals.live.contains(&p.root),
                _ => false,
            });
        }
    }

    pub(crate) fn expr_sum_tag(
        &self,
        file: lang_source::span::FileId,
        expr: ExprId,
    ) -> Option<String> {
        let ast = self.ast(file);
        match &ast.expr(expr).value {
            Expr::Path(path) => {
                let id = self.resolve(path.span)?;
                let def = self.hir.definition(id);
                matches!(def.kind, lang_hir::DefinitionKind::Variant(_))
                    .then(|| def.name.value.clone())
            }
            Expr::Call { callee, .. } => {
                let Expr::Path(path) = &ast.expr(*callee).value else {
                    return None;
                };
                let id = self.resolve(path.span)?;
                let def = self.hir.definition(id);
                matches!(def.kind, lang_hir::DefinitionKind::Variant(_))
                    .then(|| def.name.value.clone())
            }
            _ => None,
        }
    }

    pub(crate) fn other_tag_of_two_variant_sum(
        &self,
        sum_id: DefinitionId,
        excluded_tag: &str,
    ) -> Option<String> {
        let sum_def = self.hir.definition(sum_id);
        let stmt = sum_def.stmt?;
        let StmtKind::Type(decl) = &self.ast(sum_def.name.span.file).stmt(stmt).value.kind else {
            return None;
        };
        let lang_syntax::syntax::TypeDefinition::Sum(variants) = &decl.definition else {
            return None;
        };
        if variants.len() != 2 {
            return None;
        }
        let mut names = Vec::with_capacity(2);
        for v in variants {
            match v {
                lang_syntax::syntax::Variant::Constructor { name, .. } => {
                    names.push(name.value.as_str());
                }
                lang_syntax::syntax::Variant::Spread(_) => return None,
            }
        }
        if names.first() == Some(&excluded_tag) {
            names.get(1).map(|s| (*s).to_owned())
        } else if names.get(1) == Some(&excluded_tag) {
            names.first().map(|s| (*s).to_owned())
        } else {
            None
        }
    }

    pub(crate) fn other_tag_of_two_variant_sum_from_path(
        &self,
        path: &lang_syntax::syntax::Path,
        excluded_tag: &str,
    ) -> Option<String> {
        let id = self.resolve(path.span)?;
        let lang_hir::DefinitionKind::Variant(sum_id) = self.hir.definition(id).kind else {
            return None;
        };
        self.other_tag_of_two_variant_sum(sum_id, excluded_tag)
    }
}
