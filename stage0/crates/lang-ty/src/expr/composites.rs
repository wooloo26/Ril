use std::collections::{BTreeMap, HashSet};

use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{self, Expr, ExprId, Mode, StmtKind, TypeDefinition, ValueField};

use crate::{
    AdtKind, Member, MemberMode, Ty, Value,
    check::{Checker, Env, Phase},
    staging::{MappedKind, StaticMapped},
};

#[derive(Clone, Copy)]
pub(crate) struct MappedRecordSpec {
    pub(crate) pattern: syntax::PatternId,
    pub(crate) iterable: ExprId,
    pub(crate) key: ExprId,
    pub(crate) value: ExprId,
}

#[derive(Clone, Copy)]
pub(crate) struct MappedSpec {
    pub(crate) pattern: syntax::PatternId,
    pub(crate) iterable: ExprId,
    pub(crate) value: ExprId,
}

pub(super) type SpreadInfo = (ExprId, Span, Option<(BTreeMap<String, Member>, bool)>);

pub(super) struct RecordSchema<'a> {
    pub(super) required: BTreeMap<String, Member>,
    pub(super) open: bool,
    pub(super) named_schema: bool,
    pub(super) nominal_adt: Option<&'a Ty>,
}

impl Checker<'_> {
    pub(super) fn navigation(&mut self, env: &mut Env, base: ExprId, steps: &[ExprId]) -> Ty {
        let mut ty = self.expr(env, base, None);
        let mut last_was_safe_index_on_non_option = false;
        let mut had_option_unwrap = false;
        let mut idx = 0;
        while let Some(&step) = steps.get(idx) {
            let node = self.ast(env.ctx.file).expr(step);
            ty = self.normalize(&ty);
            last_was_safe_index_on_non_option = false;
            if let Expr::Raw { safe, .. } = &node.value
                && let Some(&next_step) = steps.get(idx + 1)
                && let next_node = self.ast(env.ctx.file).expr(next_step)
                && let Expr::Member {
                    member,
                    safe: false,
                    ..
                } = &next_node.value
            {
                let raw_span = node.span;
                let member_span = next_node.span;
                let member = member.clone();
                if *safe {
                    had_option_unwrap = true;
                    ty = if let Some(inner) = ty.as_option(self.hir) {
                        inner.clone()
                    } else if matches!(ty, Ty::Unknown | Ty::Never) {
                        Ty::Unknown
                    } else {
                        self.error(Code::E0714, raw_span, "safe unwrap '._' requires an option");
                        Ty::Unknown
                    };
                }
                let (rep_ty, field_ty) =
                    self.project_raw_nominal(env, &ty, &member, raw_span, member_span, false);
                self.types.insert(raw_span, rep_ty.clone());
                self.navigation_values.insert(raw_span, rep_ty);
                ty = field_ty;
                self.types.insert(member_span, ty.clone());
                self.navigation_values.insert(member_span, ty.clone());
                idx += 2;
                continue;
            }
            ty = match &node.value {
                Expr::Member {
                    base: step_base,
                    member,
                    safe,
                } => {
                    let base_end = self.ast(env.ctx.file).expr(*step_base).span.end;
                    let member = member.clone();
                    if *safe {
                        had_option_unwrap = true;
                        ty = if let Some(inner) = ty.as_option(self.hir) {
                            inner.clone()
                        } else if matches!(ty, Ty::Unknown | Ty::Never) {
                            Ty::Unknown
                        } else {
                            self.error(
                                Code::E0714,
                                node.span,
                                "safe member access requires an option",
                            );
                            Ty::Unknown
                        };
                    }
                    self.project_with_base_end(env, &member, &ty, node.span, Some(base_end), false)
                }
                Expr::Raw {
                    base: step_base,
                    safe,
                } => {
                    if *safe {
                        had_option_unwrap = true;
                        ty = if let Some(inner) = ty.as_option(self.hir) {
                            inner.clone()
                        } else if matches!(ty, Ty::Unknown | Ty::Never) {
                            Ty::Unknown
                        } else {
                            self.error(
                                Code::E0714,
                                node.span,
                                "safe unwrap '._' requires an option",
                            );
                            Ty::Unknown
                        };
                    } else if !had_option_unwrap
                        && let Some(wrapped) = self.active_draft_ty(env, *step_base)
                        && let Ty::Adt(adt) = self.normalize(&wrapped)
                        && self.has_type_invariants(adt.definition)
                    {
                        self.error(
                            Code::E0536,
                            node.span,
                            "cannot project into a draft of a type with a static invariant; replace the whole value instead",
                        );
                    }
                    self.unwrap_raw_ty(env, &ty, node.span)
                }
                Expr::Index {
                    base: step_base,
                    index,
                    safe,
                } => {
                    if *safe {
                        if let Some(inner) = ty.as_option(self.hir) {
                            ty = inner.clone();
                            had_option_unwrap = true;
                        } else {
                            last_was_safe_index_on_non_option = true;
                        }
                    }
                    let base_arg = (!had_option_unwrap).then_some(*step_base);
                    let res = self.index(env, base_arg, ty, *index, *safe, node.span);
                    if *safe {
                        had_option_unwrap = true;
                    }
                    res
                }
                _ => lang_source::ice!("unexpected navigation step"),
            };
            self.types.insert(node.span, ty.clone());
            self.navigation_values.insert(node.span, ty.clone());
            idx += 1;
        }
        let ty = self.normalize(&ty);
        if ty == Ty::Unknown {
            ty
        } else if last_was_safe_index_on_non_option || !ty.is_option(self.hir) {
            self.make_option(ty)
        } else {
            ty
        }
    }

    pub(super) fn index(
        &mut self,
        env: &mut Env,
        base_expr: Option<ExprId>,
        base: Ty,
        index: ExprId,
        safe: bool,
        span: Span,
    ) -> Ty {
        let mut base = self.normalize(&base);
        while let Ty::Refined(inner, _) = base {
            base = self.normalize(&inner);
        }
        let is_record = match &base {
            Ty::Record(..) => true,
            Ty::Adt(adt) if adt.kind == AdtKind::Nominal => {
                matches!(
                    self.representation(env, adt)
                        .map(|r| self.normalize(&r).erased_base()),
                    Some(Ty::Record(..))
                )
            }
            _ => false,
        };
        if is_record {
            let _ = self.expr(env, index, None);
            self.error(
                Code::E0337,
                span,
                "record projection requires a static coordinate",
            );
            return Ty::Unknown;
        }
        let u8_ty = || {
            Ty::Refined(
                Box::new(Ty::Int),
                vec![crate::TypeRefinement::IntRange {
                    lo: Some(crate::BoundExpr::Const(0)),
                    hi: Some(crate::BoundExpr::Const(255)),
                    inclusive: true,
                }],
            )
        };
        let resolve_index_member = |member: &Ty| -> Option<(Ty, Ty, bool)> {
            let mut m = self.normalize(member);
            while let Ty::Refined(inner, _) = m {
                m = self.normalize(&inner);
            }
            match m {
                Ty::Array(item) => Some((Ty::Int, item.ty, true)),
                Ty::Map(k, v) => Some((*k, v.ty, false)),
                Ty::Bytes => Some((Ty::Int, u8_ty(), true)),
                Ty::Adt(adt) if self.hir.is_sys_buffer(adt.definition) => {
                    let elem = adt
                        .arguments
                        .first()
                        .and_then(|arg| match arg {
                            crate::GenericValue::Type(t) => Some(t.clone()),
                            _ => None,
                        })
                        .unwrap_or(Ty::Unknown);
                    Some((Ty::Int, elem, true))
                }
                _ => None,
            }
        };
        let (key, value, needs_bounds_proof) = match &base {
            Ty::Str => (Ty::Int, Ty::Unknown, false),
            Ty::Unknown => (Ty::Unknown, Ty::Unknown, false),
            Ty::Param(id) => {
                if let Some(domain) = env.generics.domains.get(id)
                    && !domain.is_empty()
                {
                    let mut agreed: Option<(Ty, Ty, bool)> = None;
                    let mut ok = true;
                    for m in domain {
                        let Some(info) = resolve_index_member(m) else {
                            ok = false;
                            break;
                        };
                        match &agreed {
                            None => agreed = Some(info),
                            Some(prev)
                                if prev.0 == info.0 && prev.1 == info.1 && prev.2 == info.2 => {}
                            Some(_) => {
                                ok = false;
                                break;
                            }
                        }
                    }
                    if ok && let Some(info) = agreed {
                        info
                    } else {
                        self.error(
                            Code::E0352,
                            span,
                            "index target must be an array, map, bytes, Sys::Buffer, or bounded byte sequence",
                        );
                        (Ty::Unknown, Ty::Unknown, false)
                    }
                } else {
                    self.error(
                        Code::E0352,
                        span,
                        "index target must be an array, map, bytes, Sys::Buffer, or bounded byte sequence",
                    );
                    (Ty::Unknown, Ty::Unknown, false)
                }
            }
            other => {
                if let Some(info) = resolve_index_member(other) {
                    info
                } else {
                    self.error(
                        Code::E0352,
                        span,
                        "index target must be an array, map, bytes, Sys::Buffer, or bounded byte sequence",
                    );
                    (Ty::Unknown, Ty::Unknown, false)
                }
            }
        };
        if let Expr::Range { start, end, .. } = &self.ast(env.ctx.file).expr(index).value {
            for &value in start.iter().chain(end) {
                self.expect(env, value, &Ty::Int);
            }
            if matches!(base, Ty::Array(_) | Ty::Str | Ty::Bytes) {
                if !env.flags.observing_input && !env.flags.shadow {
                    if !safe {
                        if self.is_proved_slice(env, base_expr, index) {
                            self.proofs.proved_ops.insert(span);
                        } else {
                            let mut diag = lang_source::diag::Diagnostic::error(
                                Code::E0362,
                                span,
                                "slice bounds are not statically proved in range",
                            )
                            .with_help(
                                "add a parameter refinement or `where` precondition (e.g. `|> 0..=Len<xs>`), or use checked slicing `?[lo..hi]`",
                            );
                            if let Some(be) = base_expr
                                && let Some(place) = self.resolve_place(env, be)
                            {
                                let mut scratch = env.flow.refinements.dbm.clone();
                                let len_a = crate::solver::Atom::Len(place);
                                let mut goals = Vec::new();
                                if let Some(s) = start {
                                    let sa = self.expr_to_atom(env.dbm_ctx(), &mut scratch, *s);
                                    goals.push(crate::solver::ProofPred::diff_le(
                                        None,
                                        Some(sa.clone()),
                                        0,
                                    ));
                                    goals.push(crate::solver::ProofPred::diff_le(
                                        Some(sa),
                                        Some(len_a.clone()),
                                        0,
                                    ));
                                }
                                if let Some(e) = end {
                                    let ea = self.expr_to_atom(env.dbm_ctx(), &mut scratch, *e);
                                    goals.push(crate::solver::ProofPred::diff_le(
                                        None,
                                        Some(ea.clone()),
                                        0,
                                    ));
                                    goals.push(crate::solver::ProofPred::diff_le(
                                        Some(ea),
                                        Some(len_a),
                                        0,
                                    ));
                                }
                                if !goals.is_empty() {
                                    let goal = crate::solver::ProofPred::and(goals);
                                    self.attach_proof_failure_notes(
                                        Some(&env.frame),
                                        &mut diag,
                                        &scratch,
                                        &goal,
                                    );
                                }
                            }
                            self.diagnostics.push(diag);
                        }
                    } else if self.is_proved_slice(env, base_expr, index) {
                        self.proofs.proved_checked_ops.insert(span);
                    }
                }
                return base;
            }
            self.error(
                Code::E0352,
                span,
                "slice target must be an array, str, or bytes",
            );
            return Ty::Unknown;
        }
        let index_ty = self.expr(env, index, Some(&key));
        if matches!(base, Ty::Str) {
            self.error(
                Code::E0352,
                span,
                "str does not support single-element bracket indexing; use String::scalar_at",
            );
            Ty::Unknown
        } else {
            self.require(
                env,
                self.ast(env.ctx.file).expr(index).span,
                &index_ty,
                &key,
            );
            if !env.flags.observing_input
                && !env.flags.shadow
                && env.flags.map_store != Some(span)
                && matches!(base, Ty::Map(..))
            {
                if !safe {
                    if self.is_proved_map_index(env, base_expr, index) {
                        self.proofs.proved_ops.insert(span);
                    } else {
                        let mut diag = lang_source::diag::Diagnostic::error(
                            Code::E0362,
                            span,
                            "map key is not statically proved present",
                        )
                        .with_help(
                            "require `|> in(m)`, check with `if in(k, m)` / `if m?[k] != None`, or use checked indexing `m?[k]`",
                        );
                        if let Some(be) = base_expr
                            && let Some(place) = self.resolve_place(env, be)
                        {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let ka = self.expr_to_atom(env.dbm_ctx(), &mut scratch, index);
                            let goal = crate::solver::ProofPred::Contains {
                                container: crate::solver::Atom::Val(place),
                                key: ka,
                                negated: false,
                            };
                            self.attach_proof_failure_notes(
                                Some(&env.frame),
                                &mut diag,
                                &scratch,
                                &goal,
                            );
                        }
                        self.diagnostics.push(diag);
                    }
                } else if self.is_proved_map_index(env, base_expr, index) {
                    self.proofs.proved_checked_ops.insert(span);
                }
            }
            if !env.flags.observing_input
                && !env.flags.shadow
                && needs_bounds_proof
                && index_ty.erased_base() == Ty::Int
            {
                if !safe {
                    if self.is_proved_index(env, base_expr, index) {
                        self.proofs.proved_ops.insert(span);
                    } else {
                        let mut diag = lang_source::diag::Diagnostic::error(
                            Code::E0362,
                            span,
                            "index is not statically proved in bounds",
                        )
                        .with_help(
                            "add a parameter refinement or `where` precondition (e.g. `|> InBounds<xs>`, `|> NonEmpty`), or use checked indexing `xs?[i]`",
                        );
                        if let Some(be) = base_expr
                            && let Some(place) = self.resolve_place(env, be)
                        {
                            let mut scratch = env.flow.refinements.dbm.clone();
                            let ia = self.expr_to_atom(env.dbm_ctx(), &mut scratch, index);
                            let len_a = crate::solver::Atom::Len(place);
                            let goal = crate::solver::ProofPred::and(vec![
                                crate::solver::ProofPred::diff_le(None, Some(ia.clone()), 0),
                                crate::solver::ProofPred::diff_le(Some(ia), Some(len_a), -1),
                            ]);
                            self.attach_proof_failure_notes(
                                Some(&env.frame),
                                &mut diag,
                                &scratch,
                                &goal,
                            );
                        }
                        self.diagnostics.push(diag);
                    }
                } else if self.is_proved_index(env, base_expr, index) {
                    self.proofs.proved_checked_ops.insert(span);
                }
            }
            value
        }
    }

    pub(super) fn record(
        &mut self,
        env: &mut Env,
        name: Option<&syntax::Path>,
        fields: &[ValueField],
        spread: Option<ExprId>,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let data = if let Some(path) = name {
            Some(self.constructor_type(env, path, expected))
        } else {
            // Anonymous record literal `.{ ... }` only adopts structural `Ty::Record` expectations
            // (unwrapping `Ty::Refined` only, never silently constructing a nominal/opaque ADT).
            expected.and_then(|ty| {
                let mut cur = self.normalize(ty);
                while let Ty::Refined(base, _) = cur {
                    cur = self.normalize(&base);
                }
                matches!(cur, Ty::Record(..)).then_some(cur)
            })
        };
        if let Some(Ty::Adt(adt)) = &data {
            if !self.is_fully_accessible_in(adt, env.ctx.scope) {
                self.error(Code::E0308, span, "type construction is sealed");
                return Ty::Unknown;
            }
            self.error(
                Code::E0338,
                span,
                "nominal record construction uses '::(...)', e.g. 'Type::(.{ ... })'",
            );
            return Ty::Unknown;
        }
        let spread_info = spread.map(|spread_id| self.eval_record_spread(env, spread_id));
        if let Some(Ty::Record(required, open)) = data {
            self.record_literal_against_schema(
                env,
                fields,
                spread_info,
                RecordSchema {
                    required,
                    open,
                    named_schema: name.is_some(),
                    nominal_adt: None,
                },
                span,
            )
        } else if name.is_some() && !matches!(data, Some(Ty::Unknown)) {
            self.error(
                Code::E0301,
                span,
                "named record construction requires a record representation",
            );
            Ty::Unknown
        } else {
            let mut out = BTreeMap::new();
            let mut out_open = false;
            if let Some((_, _, Some((spread_fields, spread_open)))) = spread_info {
                out = spread_fields;
                out_open = spread_open;
            }
            for field in fields {
                let mode = self.member_mode(env, &field.storage);
                let ty = self.expr(env, field.expression, None);
                out.insert(field.name.value.clone(), Member { mode, ty });
            }
            Ty::Record(out, out_open)
        }
    }

    pub(super) fn eval_record_spread(&mut self, env: &mut Env, spread_id: ExprId) -> SpreadInfo {
        let spread_span = self.ast(env.ctx.file).expr(spread_id).span;
        let raw_ty = self.expr(env, spread_id, None);
        let mut inner = self.normalize(&raw_ty);
        while let Ty::Refined(base, _) = inner {
            inner = self.normalize(&base);
        }
        if let Ty::Adt(adt) = &inner
            && adt.kind == crate::AdtKind::Nominal
        {
            if !self.is_fully_accessible_in(adt, env.effective_scope()) {
                self.error(Code::E0308, spread_span, "type representation is sealed");
                return (spread_id, spread_span, None);
            }
            if let Some(rep) = self.representation(env, adt) {
                inner = self.normalize(&rep);
                while let Ty::Refined(base, _) = inner {
                    inner = self.normalize(&base);
                }
            }
        }
        match inner {
            Ty::Record(spread_fields, spread_open) => {
                (spread_id, spread_span, Some((spread_fields, spread_open)))
            }
            Ty::Unknown => (spread_id, spread_span, None),
            _ => {
                self.error(Code::E0301, spread_span, "record spread requires a record");
                (spread_id, spread_span, None)
            }
        }
    }

    pub(super) fn record_literal_against_schema(
        &mut self,
        env: &mut Env,
        fields: &[ValueField],
        spread_info: Option<SpreadInfo>,
        schema: RecordSchema<'_>,
        span: Span,
    ) -> Ty {
        let RecordSchema {
            mut required,
            open,
            named_schema,
            nominal_adt,
        } = schema;
        // Keep the concrete effects of a callback supplied in an anonymous,
        // read-only field. Widening it to @.. here loses the evidence needed
        // when the callee invokes that field under a handler.
        let infer_field = |field: &Member| {
            !named_schema
                && (open
                    || field.ty.has_via_members()
                    || (field.mode.is_readonly_up()
                        && matches!(field.ty.base_ty(), Ty::Callable(c) if c.open_effects)))
        };
        let mut provided: HashSet<String> = HashSet::new();
        let mut val_bounds: std::collections::HashMap<String, crate::BoundExpr> =
            std::collections::HashMap::new();
        let mut len_bounds: std::collections::HashMap<String, crate::BoundExpr> =
            std::collections::HashMap::new();
        let mut deferred_sigma: Vec<(Option<ExprId>, Span, Ty, Ty)> = Vec::new();
        for field in fields {
            let found = required.get_mut(&field.name.value);
            if found.is_none() {
                if !open {
                    self.error(Code::E0336, field.name.span, "unexpected record field");
                }
                let mode = self.member_mode(env, &field.storage);
                let ty = self.expr(env, field.expression, None);
                if open {
                    required.insert(field.name.value.clone(), Member { mode, ty });
                }
                provided.insert(field.name.value.clone());
                continue;
            }
            let ty = self.value_expr(env, field.expression, found.as_ref().map(|m| &m.ty));
            if let Some(val_expr) = field.explicit_value() {
                if let Some(p) = self.resolve_place(env, val_expr) {
                    val_bounds.insert(
                        field.name.value.clone(),
                        crate::BoundExpr::Place(p.clone(), 0),
                    );
                    len_bounds.insert(field.name.value.clone(), crate::BoundExpr::Len(p, 0));
                } else {
                    if let Some(c) =
                        self.const_int_in_dbm(env.dbm_ctx(), &env.flow.refinements.dbm, val_expr)
                    {
                        val_bounds.insert(field.name.value.clone(), crate::BoundExpr::Const(c));
                    } else {
                        val_bounds.insert(
                            field.name.value.clone(),
                            crate::BoundExpr::Expr(env.ctx.file, val_expr),
                        );
                    }
                    if let Some(n) = self.literal_collection_len(env, val_expr) {
                        len_bounds
                            .insert(field.name.value.clone(), crate::BoundExpr::Const(n as i128));
                    }
                }
            } else if let Some(def_id) = self.resolve(field.name.span) {
                let p = crate::solver::Place::local(def_id);
                val_bounds.insert(
                    field.name.value.clone(),
                    crate::BoundExpr::Place(p.clone(), 0),
                );
                len_bounds.insert(field.name.value.clone(), crate::BoundExpr::Len(p, 0));
            }
            if let Some(found) = found {
                let fits = self.require(env, field.name.span, &ty, &found.ty);
                if fits
                    && !env.flags.shadow
                    && Self::ty_contains_refinement(&self.normalize(&found.ty))
                {
                    if found.ty.mentions_self_fields() {
                        deferred_sigma.push((
                            field.explicit_value(),
                            field.name.span,
                            ty.clone(),
                            found.ty.clone(),
                        ));
                    } else if let Some(val_expr) = field.explicit_value() {
                        let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                        self.verify_ty_refinements(
                            env,
                            val_expr,
                            &found.ty,
                            val_span,
                            "field value does not satisfy refined type",
                        );
                    } else if let Some(def_id) = self.resolve(field.name.span) {
                        let dbm = env.flow.refinements.dbm.clone();
                        self.verify_ty_refinements_on_atom(
                            env,
                            &dbm,
                            crate::solver::Atom::Val(crate::solver::Place::local(def_id)),
                            Some(&ty),
                            &found.ty,
                            crate::proofs::ProofReport {
                                report_span: field.name.span,
                                guard_span: field.name.span,
                                msg_prefix: "field value does not satisfy refined type",
                                failure_code: Code::E0364,
                            },
                        );
                    }
                }
                if fits && infer_field(found) && ty != Ty::Never {
                    found.ty = ty;
                }
                let explicit = self.member_mode(env, &field.storage);
                self.check_record_field_mode(field.name.span, explicit, found);
            }
            provided.insert(field.name.value.clone());
        }
        let spread_had_error = matches!(spread_info, Some((_, _, None)));
        if let Some((spread_id, spread_span, Some((spread_fields, _)))) = spread_info {
            let spread_place = self.resolve_place(env, spread_id);
            for (fname, smem) in spread_fields {
                if provided.contains(&fname) {
                    continue;
                }
                let found = required.get_mut(&fname);
                if found.is_none() {
                    if !open {
                        self.error(
                            Code::E0336,
                            spread_span,
                            format!("unexpected record field {fname} from spread"),
                        );
                    } else {
                        required.insert(fname.clone(), smem);
                    }
                    provided.insert(fname);
                    continue;
                }
                if let Some(found) = found {
                    let fits = self.require(env, spread_span, &smem.ty, &found.ty);
                    if fits
                        && !env.flags.shadow
                        && Self::ty_contains_refinement(&self.normalize(&found.ty))
                    {
                        let mut dbm = env.flow.refinements.dbm.clone();
                        let field_atom = if let Some(ref base_place) = spread_place {
                            let mut sub = base_place.clone();
                            sub.path.push(crate::solver::PathStep::field(&fname));
                            crate::solver::Atom::Val(sub)
                        } else {
                            let tmp = crate::solver::Atom::Temp(spread_span.start as u32);
                            self.constrain_atom_from_ty(env.dbm_ctx(), &mut dbm, &tmp, &smem.ty);
                            tmp
                        };
                        self.verify_ty_refinements_on_atom(
                            env,
                            &dbm,
                            field_atom,
                            Some(&smem.ty),
                            &found.ty,
                            crate::proofs::ProofReport {
                                report_span: spread_span,
                                guard_span: spread_span,
                                msg_prefix: "spread field value does not satisfy refined type",
                                failure_code: Code::E0364,
                            },
                        );
                    }
                    if fits && infer_field(found) && smem.ty != Ty::Never {
                        found.ty = smem.ty.clone();
                    }
                    if found.mode.mode == Mode::Via {
                        if smem.mode.variable != found.mode.variable {
                            self.error(
                                Code::E0357,
                                spread_span,
                                "incompatible field slot replaceability",
                            );
                        }
                        found.mode = smem.mode;
                    } else if smem.mode != found.mode {
                        self.error(Code::E0357, spread_span, "incompatible field mode");
                    }
                }
                provided.insert(fname);
            }
        }
        let defaults = self.record_defaults(&nominal_adt.cloned());
        if !spread_had_error {
            for field in required.keys() {
                if !provided.contains(field.as_str()) && !defaults.contains(field) && !open {
                    self.error(Code::E0307, span, format!("missing record field {field}"));
                }
            }
        }
        for (val_expr_opt, field_span, ty, raw_found_ty) in deferred_sigma {
            let inst_ty = raw_found_ty.instantiate_self_fields_map(&val_bounds, &len_bounds);
            if let Some(val_expr) = val_expr_opt {
                let val_span = self.ast(env.ctx.file).expr(val_expr).span;
                self.verify_ty_refinements(
                    env,
                    val_expr,
                    &inst_ty,
                    val_span,
                    "dependent record field does not satisfy refined type",
                );
            } else if let Some(def_id) = self.resolve(field_span) {
                let dbm = env.flow.refinements.dbm.clone();
                self.verify_ty_refinements_on_atom(
                    env,
                    &dbm,
                    crate::solver::Atom::Val(crate::solver::Place::local(def_id)),
                    Some(&ty),
                    &inst_ty,
                    crate::proofs::ProofReport {
                        report_span: field_span,
                        guard_span: field_span,
                        msg_prefix: "dependent record field does not satisfy refined type",
                        failure_code: Code::E0364,
                    },
                );
            }
        }
        if open {
            required.retain(|field, _| provided.contains(field) || defaults.contains(field));
        }
        Ty::Record(required, false)
    }

    pub(crate) fn check_sigma_frozen_field_mutation(
        &mut self,
        env: &mut Env,
        expr: ExprId,
        report_span: Span,
    ) {
        let ast = self.ast(env.ctx.file);
        let mut cur = expr;
        loop {
            match &ast.expr(cur).value {
                Expr::Index { base, .. } | Expr::Raw { base, safe: false } => cur = *base,
                Expr::Member {
                    base,
                    member: syntax::Member::Name(fname),
                    safe: false,
                } => {
                    let base_span = ast.expr(*base).span;
                    if let Some(base_ty) = self.types.get(&base_span).cloned() {
                        let mut norm = self.normalize(&base_ty);
                        while let Ty::Refined(inner, _) = norm {
                            norm = self.normalize(&inner);
                        }
                        if norm.sigma_referenced_fields().contains(&fname.value) {
                            self.error(
                                Code::E0406,
                                report_span,
                                "cannot mutate record field referenced by a dependent sibling field",
                            );
                            return;
                        }
                    }
                    cur = *base;
                }
                Expr::Member { base, .. } => cur = *base,
                _ => break,
            }
        }
    }

    pub(crate) fn record_defaults(&self, ty: &Option<Ty>) -> HashSet<String> {
        let Some(Ty::Adt(adt)) = ty else {
            return HashSet::new();
        };
        let def = self.hir.definition(adt.definition);
        let Some(stmt) = def.stmt else {
            return HashSet::new();
        };
        let ast = self.ast(def.name.span.file);
        let StmtKind::Type(decl) = &ast.stmt(stmt).value.kind else {
            return HashSet::new();
        };
        let TypeDefinition::Data(ty) = decl.definition else {
            return HashSet::new();
        };
        let peeled = lang_hir::Program::peel_refined_ty(ast, ty);
        if let syntax::Type::Record { fields, .. } = &ast.ty(peeled).value {
            fields
                .iter()
                .filter(|field| field.default.is_some())
                .map(|field| field.name.value.clone())
                .collect()
        } else {
            HashSet::new()
        }
    }

    fn check_record_field_mode(&mut self, span: Span, explicit: MemberMode, found: &mut Member) {
        if found.mode.mode == Mode::Via {
            if explicit.variable != found.mode.variable {
                self.error(Code::E0357, span, "incompatible field slot replaceability");
            }
            found.mode = explicit;
        } else if explicit != found.mode {
            let expected = match (found.mode.variable, found.mode.mode) {
                (true, Mode::Plain) => Some("var"),
                (true, Mode::Mut) => Some("var mut"),
                (true, Mode::Ref) => Some("var ref"),
                (true, Mode::Shared) => Some("var ^mut"),
                (false, Mode::Mut) => Some("mut"),
                (false, Mode::Ref) => Some("ref"),
                (false, Mode::Shared) => Some("^mut"),
                _ => None,
            };
            let msg = if let Some(req) = expected {
                if explicit == MemberMode::PLAIN
                    || (found.mode.variable && !explicit.variable)
                    || (found.mode.mode != Mode::Plain && explicit.mode != found.mode.mode)
                {
                    format!("record literal requires explicit '{req}' field modifier")
                } else {
                    "incompatible field mode".to_owned()
                }
            } else {
                "incompatible field mode".to_owned()
            };
            let mut diag = lang_source::diag::Diagnostic::error(Code::E0357, span, msg);
            if explicit == MemberMode::PLAIN
                && let Some(req) = expected
            {
                let insert_span = Span::new(span.file, span.start, span.start);
                diag = diag
                    .with_help(format!("prefix this field with `{req}`"))
                    .with_fix(lang_source::fix::Fix {
                        id: format!("E0357:field_mode:{}:{}", span.file.0, span.start),
                        title: format!("Insert `{req}` field modifier"),
                        safety: lang_source::fix::FixSafety::Safe,
                        kind: lang_source::fix::FixKind::CallSiteMode,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![lang_source::fix::TextEdit::new(
                            insert_span,
                            format!("{req} "),
                        )],
                        delta: None,
                    });
            }
            self.error_diag(diag);
        }
    }

    pub(super) fn inferred_element(&mut self, env: &Env, element: Option<ExprId>) -> Member {
        Member {
            mode: self.literal_element_mode(env, element),
            ty: self.fresh(),
        }
    }

    pub(super) fn literal_element(
        &self,
        env: &Env,
        element: Option<ExprId>,
        expected: &Member,
    ) -> Member {
        let mut member = expected.clone();
        if member.mode.mode == Mode::Via {
            member.mode = self.literal_element_mode(env, element);
        }
        member
    }

    pub(super) fn receive_literal_element(
        &mut self,
        env: &mut Env,
        element: ExprId,
        member: &mut Member,
    ) {
        let actual = self.expect(env, element, &member.ty);
        if !env.flags.shadow
            && matches!(self.normalize(&member.ty), Ty::Refined(..) | Ty::Literal(_))
        {
            let elem_span = self.ast(env.ctx.file).expr(element).span;
            self.verify_ty_refinements(
                env,
                element,
                &member.ty,
                elem_span,
                "element does not satisfy refined type",
            );
        }
        if member.ty.has_via_members() && actual != Ty::Never {
            member.ty = actual;
        }
    }

    pub(crate) fn infer_iterable_element_ty(&mut self, env: &Env, iterable: ExprId) -> Ty {
        let mut meta_env = env.clone();
        meta_env.ctx.phase = Phase::MetaValue;
        meta_env.flags.shadow = true;
        if let Expr::Range { start, end, .. } = self.ast(env.ctx.file).expr(iterable).value.clone()
        {
            for e in start.into_iter().chain(end) {
                self.expect(&mut meta_env, e, &Ty::Int);
            }
            return Ty::Int;
        }
        let iter_ty = self.expr(&mut meta_env, iterable, None);
        let norm = self.normalize(&iter_ty).erased_base();
        match norm {
            Ty::Array(member) => member.ty,
            Ty::Str => Ty::Str,
            Ty::Map(k, v) => Ty::Tuple(vec![Member::plain(*k), (*v).clone()]),
            _ => Ty::Unknown,
        }
    }

    pub(super) fn mapped_record_expr(
        &mut self,
        env: &mut Env,
        name: Option<&syntax::Path>,
        storage: &syntax::Storage,
        spec: MappedRecordSpec,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        let MappedRecordSpec {
            pattern,
            iterable,
            key: key_expr,
            value,
        } = spec;
        let data = if let Some(path) = name {
            Some(self.constructor_type(env, path, expected))
        } else {
            expected.filter(|ty| matches!(ty, Ty::Record(..))).cloned()
        };
        if let Some(Ty::Adt(adt)) = &data {
            if !self.is_fully_accessible_in(adt, env.ctx.scope) {
                self.error(Code::E0308, span, "type construction is sealed");
                return Ty::Unknown;
            }
            self.error(
                Code::E0338,
                span,
                "nominal record construction uses '::(...)', e.g. 'Type::(.{ ... })'",
            );
            return Ty::Unknown;
        }
        if !env.flags.shadow {
            self.staging.static_mapped.insert(
                span,
                StaticMapped {
                    caller: crate::env::StagingEnv::from_env(env),
                    iterable,
                    pattern,
                    body: value,
                    kind: MappedKind::Record { key: key_expr },
                },
            );
        }
        let elem_ty = self.infer_iterable_element_ty(env, iterable);
        let key_span = self.ast(env.ctx.file).expr(key_expr).span;
        let items = match self.eval_static_iterable_raw(env, iterable, span) {
            Ok(items) => items,
            Err(crate::eval::Signal::Dependent(_)) => {
                let mut local = env.clone();
                local.flags.checking_mapped_dependent = true;
                self.pattern(&mut local, pattern, &elem_ty);
                for def_id in self.pattern_binding_defs(env.ctx.file, pattern) {
                    self.staging.meta_parameters.insert(def_id);
                }
                let mut key_env = local.clone();
                key_env.ctx.phase = Phase::MetaValue;
                let _ = self.expect(&mut key_env, key_expr, &Ty::Str);
                let _ = self.expr(&mut local, value, None);
                env.merge_effects_from(&local);
                return data.or_else(|| expected.cloned()).unwrap_or(Ty::Unknown);
            }
            Err(failure) => {
                self.diagnostics.push(failure.diagnostic(span));
                return Ty::Unknown;
            }
        };
        if !env.flags.shadow {
            self.staging.concrete_mapped.insert(span, items.clone());
        }
        let (mut required, open, has_schema) = match data {
            Some(Ty::Record(req, open)) => (req, open, true),
            Some(Ty::Unknown) | None => (BTreeMap::new(), false, false),
            Some(_) => {
                self.error(
                    Code::E0301,
                    span,
                    "named record construction requires a record representation",
                );
                return Ty::Unknown;
            }
        };
        let mut fields = BTreeMap::new();
        let mut seen = HashSet::new();
        let mut concrete_entries = Vec::with_capacity(items.len());
        for item in items {
            let mut local = env.clone();
            self.pattern(&mut local, pattern, &elem_ty);
            self.map_static_bindings(&mut local, pattern, &item);
            let mut key_env = local.clone();
            key_env.ctx.phase = Phase::MetaValue;
            let key_val = match self.evaluate_static(&key_env, key_expr) {
                Ok(v) => v,
                Err(failure) => {
                    self.diagnostics.push(failure.diagnostic(key_span));
                    continue;
                }
            };
            let Value::Str(key) = key_val else {
                self.error(
                    Code::E0341,
                    key_span,
                    "mapped record key must evaluate to 'str'",
                );
                continue;
            };
            if lang_syntax::lexer::word_kind(&key) != Some(lang_syntax::lexer::Word::Value) {
                self.error(
                    Code::E0815,
                    key_span,
                    "mapped record key is not a valid field label",
                );
                continue;
            }
            if !seen.insert(key.clone()) {
                self.error(Code::E0210, key_span, "duplicate mapped record field");
                continue;
            }
            concrete_entries.push((key.clone(), item));
            let field_expected = if has_schema {
                if let Some(m) = required.get(&key) {
                    Some(m.ty.clone())
                } else {
                    if !open {
                        self.error(Code::E0336, span, format!("unexpected record field {key}"));
                    }
                    None
                }
            } else {
                None
            };
            let ty = self.value_expr(&mut local, value, field_expected.as_ref());
            env.merge_effects_from(&local);
            if has_schema {
                if let Some(found) = required.get_mut(&key) {
                    let fits = self.require(env, span, &ty, &found.ty);
                    if fits && name.is_none() && found.ty.has_via_members() && ty != Ty::Never {
                        found.ty = ty.clone();
                    }
                    let explicit = self.member_mode(&local, storage);
                    self.check_record_field_mode(key_span, explicit, found);
                }
            } else {
                let mode = self.member_mode(&local, storage);
                fields.insert(key, Member { mode, ty });
            }
        }
        if !env.flags.shadow {
            self.staging
                .concrete_mapped_records
                .insert(span, concrete_entries);
        }
        if has_schema {
            for field in required.keys() {
                if !seen.contains(field) && !open {
                    self.error(Code::E0307, span, format!("missing record field {field}"));
                }
            }
            Ty::Record(required, open)
        } else {
            Ty::Record(fields, false)
        }
    }

    pub(super) fn mapped_tuple_expr(
        &mut self,
        env: &mut Env,
        pattern: syntax::PatternId,
        iterable: ExprId,
        value: ExprId,
        expected: Option<&Ty>,
        span: Span,
    ) -> Ty {
        if !env.flags.shadow {
            self.staging.static_mapped.insert(
                span,
                StaticMapped {
                    caller: crate::env::StagingEnv::from_env(env),
                    iterable,
                    pattern,
                    body: value,
                    kind: MappedKind::Tuple,
                },
            );
        }
        let expected_base = expected.map(|t| {
            let mut cur = self.normalize(t);
            while let Ty::Refined(base, _) = cur {
                cur = self.normalize(&base);
            }
            cur
        });
        let elem_ty = self.infer_iterable_element_ty(env, iterable);
        let items = match self.eval_static_iterable_raw(env, iterable, span) {
            Ok(items) => items,
            Err(crate::eval::Signal::Dependent(_)) => {
                let mut local = env.clone();
                local.flags.checking_mapped_dependent = true;
                self.pattern(&mut local, pattern, &elem_ty);
                for def_id in self.pattern_binding_defs(env.ctx.file, pattern) {
                    self.staging.meta_parameters.insert(def_id);
                }
                let _ = self.expr(&mut local, value, None);
                env.merge_effects_from(&local);
                return expected.cloned().unwrap_or(Ty::Unknown);
            }
            Err(failure) => {
                self.diagnostics.push(failure.diagnostic(span));
                return Ty::Unknown;
            }
        };
        if items.len() == 1 {
            self.error(
                Code::E0312,
                span,
                "single-element tuple is not allowed; mapped tuple produced 1 element",
            );
            return Ty::Unknown;
        }
        if !env.flags.shadow {
            self.staging.concrete_mapped.insert(span, items.clone());
        }
        if items.is_empty() {
            return Ty::Unit;
        }
        let mut members = Vec::with_capacity(items.len());
        for (position, item) in items.into_iter().enumerate() {
            let mut local = env.clone();
            self.pattern(&mut local, pattern, &elem_ty);
            self.map_static_bindings(&mut local, pattern, &item);
            let member = match &expected_base {
                Some(Ty::Tuple(known)) => known.get(position),
                _ => None,
            };
            let ty = self.value_expr(&mut local, value, member.map(|m| &m.ty));
            env.merge_effects_from(&local);
            let mode = member.map_or(MemberMode::PLAIN, |m| {
                self.literal_element(env, Some(value), m).mode
            });
            members.push(Member { mode, ty });
        }
        Ty::Tuple(members)
    }

    pub(crate) fn pattern_binding_defs(
        &self,
        file: lang_source::span::FileId,
        pat_id: syntax::PatternId,
    ) -> Vec<lang_hir::DefinitionId> {
        let mut out = Vec::new();
        fn walk(
            checker: &Checker<'_>,
            file: lang_source::span::FileId,
            pat_id: syntax::PatternId,
            out: &mut Vec<lang_hir::DefinitionId>,
        ) {
            match &checker.ast(file).pattern(pat_id).value {
                syntax::Pattern::Binding(_, name) => {
                    if let Some(id) = checker.resolve(name.span) {
                        out.push(id);
                    }
                }
                syntax::Pattern::Typed { pattern, .. }
                | syntax::Pattern::Subset {
                    binding: pattern, ..
                } => walk(checker, file, *pattern, out),
                syntax::Pattern::Tuple(items) | syntax::Pattern::Or(items) => {
                    for &p in items {
                        walk(checker, file, p, out);
                    }
                }
                syntax::Pattern::Record { fields, .. } => {
                    for f in fields {
                        if let Some(p) = f.pattern {
                            walk(checker, file, p, out);
                        } else if let Some(id) = checker.resolve(f.name.span) {
                            out.push(id);
                        }
                    }
                }
                syntax::Pattern::DynamicConstructor {
                    payload: Some(p), ..
                } => {
                    walk(checker, file, *p, out);
                }
                syntax::Pattern::Constructor(_, Some(args)) | syntax::Pattern::Wrap(_, args) => {
                    for &p in args {
                        walk(checker, file, p, out);
                    }
                }
                _ => {}
            }
        }
        walk(self, file, pat_id, &mut out);
        out
    }

    pub(super) fn literal_element_mode(&self, env: &Env, element: Option<ExprId>) -> MemberMode {
        let mode = match element.map(|id| &self.ast(env.ctx.file).expr(id).value) {
            Some(Expr::Unary { op, .. }) if op.value == "ref" => Mode::Ref,
            Some(Expr::Unary { op, .. }) if op.value == "^mut" => Mode::Shared,
            _ => Mode::Plain,
        };
        MemberMode {
            variable: false,
            mode,
        }
    }
}
