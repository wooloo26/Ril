use std::collections::{BTreeMap, BTreeSet};

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{Mode, Pattern, PatternId};

use super::{Access, Analyzer, Context, Coordinate, Datum, Ledger, Ty};
use crate::flow::{Choices, Occurrence, Region, ResultOccurrence};
use lang_ty::TypedProgram;

type Inspections = BTreeSet<ResultOccurrence>;

impl Analyzer<'_> {
    pub(super) fn hir_scope(&self, ctx: &Context) -> lang_hir::ScopeId {
        ctx.hir_scope.unwrap_or_else(|| {
            self.definition(ctx.owner)
                .map(|id| self.program.hir.definition(id).scope)
                .unwrap_or_else(|| self.program.hir.module_scope(ctx.file))
        })
    }
}

pub(super) fn receive_results(
    program: &TypedProgram,
    scope: lang_hir::ScopeId,
    ledger: &mut Ledger,
    ty: &Ty,
    mut value: Datum,
    span: Span,
) -> Datum {
    if carries_result(program, scope, ty) {
        value.forget_results();
        let choices = ledger.choices.clone();
        value = BoundaryResults {
            program,
            scope,
            span,
            next_part: 0,
            objects: BTreeMap::new(),
            active: Vec::new(),
        }
        .receive(ledger, ty, value, &choices);
    }
    value
}

pub(super) fn carries_result(program: &TypedProgram, scope: lang_hir::ScopeId, ty: &Ty) -> bool {
    fn visit(
        program: &TypedProgram,
        scope: lang_hir::ScopeId,
        ty: &Ty,
        active: &mut BTreeSet<DefinitionId>,
    ) -> bool {
        if program.is_must_inspect(ty) {
            return true;
        }
        match ty {
            Ty::Refined(base, _) => visit(program, scope, base, active),
            Ty::Array(member) => visit(program, scope, &member.ty, active),
            Ty::Map(key, member) => {
                visit(program, scope, key, active) || visit(program, scope, &member.ty, active)
            }
            Ty::Set(elem) => visit(program, scope, elem, active),
            Ty::Tuple(members) => members
                .iter()
                .any(|member| visit(program, scope, &member.ty, active)),
            Ty::Record(fields, _) => fields
                .values()
                .any(|member| visit(program, scope, &member.ty, active)),
            Ty::Adt(adt)
                if adt.arguments.is_empty()
                    && program.adts.non_generic_known.contains(&adt.definition)
                    && !program
                        .adts
                        .non_generic_may_carry_result
                        .contains(&adt.definition) =>
            {
                false
            }
            Ty::Adt(adt) if active.insert(adt.definition) => {
                let visible = adt.is_payload_accessible_in(&program.hir, scope);
                let result = visible
                    && if let Some(layout) = program.nominal_layout_ref(adt) {
                        match layout.erased_base() {
                            Ty::Record(fields, _) => fields.iter().any(|(name, member)| {
                                program.is_field_accessible_in(adt, name, scope)
                                    && visit(program, scope, &member.ty, active)
                            }),
                            _ => visit(program, scope, &layout, active),
                        }
                    } else if let Some(variants) = program.sum_variants_ref(adt) {
                        variants
                            .values()
                            .flatten()
                            .any(|payload| visit(program, scope, payload, active))
                    } else {
                        false
                    };
                if !adt.arguments.is_empty() {
                    active.remove(&adt.definition);
                }
                result
            }
            _ => false,
        }
    }
    visit(program, scope, ty, &mut BTreeSet::new())
}

struct BoundaryResults<'a> {
    program: &'a TypedProgram,
    scope: lang_hir::ScopeId,
    span: Span,
    next_part: usize,
    objects: BTreeMap<(Region, Choices), usize>,
    active: Vec<(DefinitionId, BTreeSet<Region>)>,
}

impl BoundaryResults<'_> {
    fn part(&mut self) -> usize {
        let part = self.next_part;
        self.next_part += 1;
        part
    }

    fn receive(
        &mut self,
        ledger: &mut Ledger,
        ty: &Ty,
        mut value: Datum,
        choices: &Choices,
    ) -> Datum {
        if self.program.is_must_inspect(ty) {
            let next = self.part();
            let part = value.result_object().map_or(next, |object| {
                *self
                    .objects
                    .entry((object.clone(), choices.clone()))
                    .or_insert(next)
            });
            ledger.record_result_part(&mut value, self.span, part, choices, false);
            if let Ty::Adt(adt) = ty.erased_base()
                && let Some(variants) = self.program.sum_variants_ref(&adt)
                && variants
                    .values()
                    .flatten()
                    .any(|p| carries_result(self.program, self.scope, p))
            {
                return self.sum(
                    ledger,
                    value,
                    variants
                        .iter()
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect::<Vec<_>>(),
                    choices,
                );
            }
            return value;
        }
        match ty {
            Ty::Refined(base, _) => {
                return self.receive(ledger, base, value, choices);
            }
            Ty::Tuple(items) => {
                for (index, member) in items.iter().enumerate() {
                    self.member(
                        ledger,
                        &mut value,
                        Coordinate::Index(index.to_string()),
                        &member.ty,
                        member.mode.mode,
                        choices,
                    );
                }
            }
            Ty::Record(fields, _) => {
                for (field, member) in fields {
                    self.member(
                        ledger,
                        &mut value,
                        Coordinate::Field(field.clone()),
                        &member.ty,
                        member.mode.mode,
                        choices,
                    );
                }
            }
            Ty::Array(member) => {
                let Some(length) = value.array_len else {
                    if carries_result(self.program, self.scope, &member.ty) {
                        let part = self.part();
                        ledger.record_result_part(&mut value, self.span, part, choices, true);
                    }
                    return value;
                };
                for index in 0..length {
                    self.member(
                        ledger,
                        &mut value,
                        Coordinate::Index(index.to_string()),
                        &member.ty,
                        member.mode.mode,
                        choices,
                    );
                }
            }
            ty if matches!(ty, Ty::Map(..) | Ty::Set(_))
                && carries_result(self.program, self.scope, ty) =>
            {
                let part = self.part();
                ledger.record_result_part(&mut value, self.span, part, choices, true);
            }
            Ty::Adt(adt) => {
                if !adt.is_payload_accessible_in(&self.program.hir, self.scope) {
                    return value;
                }
                let roots = value.roots.iter().map(|root| root.region.clone()).collect();
                // Follow materialized recursive edges without unfolding an
                // unknown tail or walking the same object through a cycle.
                if self.active.iter().any(|(definition, prior)| {
                    *definition == adt.definition && (value.members.is_empty() || prior == &roots)
                }) {
                    return value;
                }
                if let Some(layout) = self.program.nominal_layout(adt) {
                    let filtered_layout = match layout.erased_base() {
                        Ty::Record(fields, open) => {
                            let accessible = fields
                                .into_iter()
                                .filter(|(name, _)| {
                                    self.program.is_field_accessible_in(adt, name, self.scope)
                                })
                                .collect();
                            Ty::Record(accessible, open)
                        }
                        _ => layout,
                    };
                    self.active.push((adt.definition, roots));
                    value = self.receive(ledger, &filtered_layout, value, choices);
                    self.active.pop();
                } else if let Some(variants) = self.program.sum_variants_instantiated(adt)
                    && variants
                        .values()
                        .flatten()
                        .any(|payload| carries_result(self.program, self.scope, payload))
                {
                    self.active.push((adt.definition, roots));
                    value = self.sum(ledger, value, variants, choices);
                    self.active.pop();
                }
            }
            _ => {}
        }
        value
    }

    fn sum(
        &mut self,
        ledger: &mut Ledger,
        value: Datum,
        variants: impl IntoIterator<Item = (String, Vec<Ty>)>,
        choices: &Choices,
    ) -> Datum {
        let key = Occurrence::discriminant(self.span, self.part());
        variants
            .into_iter()
            .enumerate()
            .map(|(arm, (tag, payloads))| {
                let mut selected = value.clone();
                selected.choose_variant(&tag, key, arm);
                if !payloads.is_empty() {
                    let mut choices = choices.clone();
                    choices.insert(key, arm);
                    let transparent_via = payloads.len() == 1
                        && !selected.roots.is_empty()
                        && selected
                            .roots
                            .iter()
                            .all(|r| r.inherits_mode || !r.reception.is_empty());
                    for (index, ty) in payloads.iter().enumerate() {
                        let coord = Coordinate::Index(index.to_string());
                        if transparent_via && self.program.is_writable(ty) != Some(false) {
                            let member = selected.members.remove(&coord).unwrap_or_else(|| {
                                selected.transparent_payload_projection(coord.clone())
                            });
                            let member = if carries_result(self.program, self.scope, ty) {
                                self.receive(ledger, ty, member, &choices)
                            } else {
                                member
                            };
                            selected.members.insert(coord, member);
                        } else {
                            self.member(ledger, &mut selected, coord, ty, Mode::Plain, &choices);
                        }
                    }
                }
                selected
            })
            .reduce(Datum::joined)
            .unwrap_or(value)
    }

    fn member(
        &mut self,
        ledger: &mut Ledger,
        value: &mut Datum,
        coordinate: Coordinate,
        ty: &Ty,
        mode: Mode,
        choices: &Choices,
    ) {
        if carries_result(self.program, self.scope, ty) {
            let member = value
                .members
                .remove(&coordinate)
                .unwrap_or_else(|| ledger.project_schema(value, coordinate.clone(), mode));
            let member = self.receive(ledger, ty, member, choices);
            value.members.insert(coordinate, member);
        }
    }
}

pub(super) struct PatternTests {
    pub matched: Option<Inspections>,
    pub missed: Option<Inspections>,
}

impl PatternTests {
    fn test(outcome: Option<bool>, inspected: Inspections) -> Self {
        Self {
            matched: (outcome != Some(false)).then(|| inspected.clone()),
            missed: (outcome != Some(true)).then_some(inspected),
        }
    }

    pub(super) fn inspect(&self, ledger: &mut Ledger, matched: bool) -> bool {
        let selected = if matched { &self.matched } else { &self.missed };
        if let Some(inspected) = selected {
            ledger.mark_inspected(inspected.iter().cloned());
            true
        } else {
            false
        }
    }

    // A failing prefix prevents subsequent tests from executing. Intersect
    // their inspections when several paths reach the same outcome.
    fn and(self, other: impl FnOnce() -> Self) -> Self {
        let Some(prefix) = self.matched else {
            return self;
        };
        let next = other().after(&prefix);
        Self {
            matched: next.matched,
            missed: alternatives(self.missed, next.missed),
        }
    }

    fn or(self, other: impl FnOnce() -> Self) -> Self {
        let Some(prefix) = self.missed else {
            return self;
        };
        let next = other().after(&prefix);
        Self {
            matched: alternatives(self.matched, next.matched),
            missed: next.missed,
        }
    }

    pub(super) fn after(mut self, prior: &Inspections) -> Self {
        for inspected in self.matched.iter_mut().chain(&mut self.missed) {
            inspected.extend(prior.iter().cloned());
        }
        self
    }
}

pub(super) fn alternatives(
    left: Option<Inspections>,
    right: Option<Inspections>,
) -> Option<Inspections> {
    match (left, right) {
        (Some(left), Some(right)) => Some(left.intersection(&right).cloned().collect()),
        (left, right) => left.or(right),
    }
}

impl Analyzer<'_> {
    pub(super) fn propagated(
        &mut self,
        ctx: &mut Context,
        ledger: &mut Ledger,
        value: Datum,
        site: Span,
    ) -> Datum {
        let Some(ty) = self.program.propagation_inputs.get(&site) else {
            return Datum::default();
        };
        let success = if ty.is_result(&self.program.hir) {
            "Ok"
        } else {
            "Some"
        };
        let member = Coordinate::Index("0".into());
        if !ctx.reachable {
            return ledger.project(&value, member, Access::Immutable);
        }
        let mut paths = ledger.variant_paths(&value);
        if paths.is_empty() {
            paths.push((ledger.clone(), value));
        }
        let input_is_linear = self.program.is_must_consume(ty);
        let payload_ty = ty
            .as_result(&self.program.hir)
            .map(|(ok, _)| ok)
            .or_else(|| ty.as_option(&self.program.hir));
        let payload_is_linear = payload_ty.is_some_and(|inner| self.program.is_must_consume(inner));
        let payload_is_collection = payload_ty
            .is_some_and(|inner| matches!(inner, Ty::Array(_) | Ty::Map(..) | Ty::Set(_)));
        let mut continuing = Vec::new();
        let mut output = None;
        for (mut path, mut value) in paths {
            path.inspect_root(&value);
            if input_is_linear {
                self.consume_linear(ctx, &mut path, &mut value);
            }
            let tag = value.known_variant();
            if tag != Some(success) {
                // An error is a real exit even when no cleanup has been
                // registered. Keep the continuing path untouched and check
                // both prefix and pipeline propagation here.
                if !ctx.probing_defer {
                    let mut exiting = path.clone();
                    let mut exit_ctx = ctx.clone();
                    self.run_defers(&mut exit_ctx, &mut exiting, 0);
                    self.check_linear(&exiting, &BTreeSet::new());
                }
                if tag.is_some() {
                    path.inspect(&value);
                    self.check_results(&path, &Inspections::new());
                    self.storage_exit(ctx, &path);
                    let snap = path.snapshot(&value);
                    if snap.origins().any(|origin| origin.draft.is_some()) {
                        self.error(Code::E0607, site, "draft cannot escape via '^' propagation");
                    }
                    if ctx.runtime && !ctx.probing_defer {
                        ctx.return_values.push(snap);
                    }
                    continue;
                }
                // An unknown Result can stop here. A payload known to occur
                // only in Err leaves with the returned error.
                if ty
                    .as_result(&self.program.hir)
                    .is_some_and(|(_, err)| !self.program.is_value(err))
                    && path
                        .snapshot(&value)
                        .origins()
                        .any(|origin| origin.draft.is_some())
                {
                    self.error(Code::E0607, site, "draft cannot escape via '^' propagation");
                }
                let transfer = if let Some((ok, _)) = ty.as_result(&self.program.hir)
                    && self.program.is_value(ok)
                {
                    path.snapshot(&value).results()
                } else {
                    Inspections::new()
                };
                self.check_results(&path, &transfer);
                self.storage_exit(ctx, &path);
            }
            let mut payload = path.project(&value, member.clone(), Access::Immutable);
            if payload_is_linear && payload.all_linear().is_empty() {
                path.record_linear(&mut payload, site, payload_is_collection);
            }
            output = Some(match output {
                Some(prior) => payload.joined(prior),
                None => payload,
            });
            continuing.push(path);
        }
        if !ledger.continue_at_pattern(continuing) {
            ledger.no_continuation = true;
        }
        output.unwrap_or_default()
    }

    pub(super) fn pattern_paths(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        id: PatternId,
        value: &Datum,
        matched: bool,
    ) -> Vec<(Ledger, Datum)> {
        let mut paths = ledger.variant_paths(value);
        if paths.is_empty() {
            paths.push((ledger.clone(), value.clone()));
        }
        paths.retain_mut(|(inside, selected)| {
            self.pattern_tests(ctx, inside, id, selected)
                .inspect(inside, matched)
        });
        paths
    }

    pub(super) fn pattern_tests(
        &self,
        ctx: &Context,
        ledger: &Ledger,
        id: PatternId,
        value: &Datum,
    ) -> PatternTests {
        let ast = self.ast(ctx.file);
        let node = ast.pattern(id);
        let certain = || PatternTests::test(Some(true), Inspections::new());
        let uncertain = || PatternTests::test(None, Inspections::new());
        let child = |id, coordinate, mode| {
            let projected = ledger.project_schema(value, coordinate, mode);
            self.pattern_tests(ctx, ledger, id, &projected)
        };
        match &node.value {
            Pattern::Binding(..) | Pattern::Wildcard | Pattern::Rest(_) | Pattern::Unit => {
                certain()
            }
            Pattern::DynamicConstructor { payload, .. } => {
                let input = self.ty(node.span);
                let tag = self
                    .match_instances
                    .iter()
                    .rev()
                    .find_map(|case| case.dynamic_tags.get(&node.span))
                    .or_else(|| self.program.staging.concrete_dynamic_tags.get(&node.span))
                    .and_then(|name| {
                        value
                            .known_variant()
                            .map(|variant| variant == name.as_str())
                    });
                let tests = if self.program.is_must_inspect(input) {
                    PatternTests::test(tag, ledger.tested_results(value))
                } else {
                    PatternTests::test(tag, Inspections::new())
                };
                match payload {
                    Some(p) => tests.and(|| {
                        let p_ty = self.ty(ast.pattern(*p).span);
                        if matches!(p_ty.erased_base(), Ty::Unit | Ty::Tuple(_)) {
                            self.pattern_tests(ctx, ledger, *p, value)
                        } else {
                            child(*p, Coordinate::Index("0".to_owned()), Mode::Plain)
                        }
                    }),
                    None => tests,
                }
            }
            Pattern::Wrap(_, payload) => {
                let (before, rest, after) = ast.slice_parts(payload);
                let skipped = rest
                    .and_then(|r| self.program.rest_pattern_skipped.get(&ast.pattern(r).span))
                    .map_or(0, Vec::len);
                let total_arity = before.len() + skipped + after.len();
                match total_arity {
                    0 => certain(),
                    1 => before
                        .first()
                        .or_else(|| after.first())
                        .map_or_else(certain, |&inner| {
                            self.pattern_tests(ctx, ledger, inner, value)
                        }),
                    _ => before
                        .iter()
                        .copied()
                        .enumerate()
                        .chain(
                            after
                                .iter()
                                .copied()
                                .enumerate()
                                .map(|(j, id)| (before.len() + skipped + j, id)),
                        )
                        .fold(certain(), |tests, (index, id)| {
                            tests.and(|| {
                                let coordinate = Coordinate::Index(index.to_string());
                                let (mode, _) = self.schema_mode(self.ty(node.span), &coordinate);
                                child(id, coordinate, mode)
                            })
                        }),
                }
            }
            Pattern::Constructor(path, payload) => {
                if payload.is_none() && self.program.subset_tags.contains_key(&node.span) {
                    return uncertain();
                }
                let name = self
                    .definition(path.span)
                    .map(|id| self.program.hir.definition(id).name.value.as_str())
                    .unwrap_or_else(|| {
                        path.segments
                            .last()
                            .map_or("", |seg| seg.name.value.as_str())
                    });
                let input = self.ty(node.span);
                let tag = value.known_variant().map(|variant| variant == name);
                let tests = if self.program.is_must_inspect(input) {
                    PatternTests::test(tag, ledger.tested_results(value))
                } else {
                    PatternTests::test(tag, Inspections::new())
                };
                let Some(items) = payload.as_deref() else {
                    return tests;
                };
                let (before, rest, after) = ast.slice_parts(items);
                let skipped = rest
                    .and_then(|r| self.program.rest_pattern_skipped.get(&ast.pattern(r).span))
                    .map_or(0, Vec::len);
                let packed_tuple = self.program.packed_tuple_patterns.contains(&node.span);
                let source = if packed_tuple {
                    ledger.project_schema(
                        value,
                        Coordinate::Index("0".to_owned()),
                        Access::Immutable.as_mode(),
                    )
                } else {
                    value.clone()
                };
                before
                    .iter()
                    .copied()
                    .enumerate()
                    .chain(
                        after
                            .iter()
                            .copied()
                            .enumerate()
                            .map(|(j, id)| (before.len() + skipped + j, id)),
                    )
                    .fold(tests, |tests, (index, id)| {
                        tests.and(|| {
                            let projected = ledger.project_schema(
                                &source,
                                Coordinate::Index(index.to_string()),
                                Access::Immutable.as_mode(),
                            );
                            self.pattern_tests(ctx, ledger, id, &projected)
                        })
                    })
            }
            Pattern::Tuple(items) => {
                let (before, rest, after) = ast.slice_parts(items);
                let skipped = rest
                    .and_then(|r| self.program.rest_pattern_skipped.get(&ast.pattern(r).span))
                    .map_or(0, Vec::len);
                before
                    .iter()
                    .copied()
                    .enumerate()
                    .chain(
                        after
                            .iter()
                            .copied()
                            .enumerate()
                            .map(|(j, id)| (before.len() + skipped + j, id)),
                    )
                    .fold(certain(), |tests, (index, id)| {
                        tests.and(|| {
                            let coordinate = Coordinate::Index(index.to_string());
                            let (mode, _) = self.schema_mode(self.ty(node.span), &coordinate);
                            child(id, coordinate, mode)
                        })
                    })
            }
            Pattern::Record { fields, .. } => fields.iter().fold(certain(), |tests, field| {
                tests.and(|| {
                    field.pattern.map_or_else(certain, |id| {
                        let coordinate = Coordinate::Field(field.name.value.clone());
                        let (mode, _) = self.schema_mode(self.ty(node.span), &coordinate);
                        child(id, coordinate, mode)
                    })
                })
            }),
            Pattern::Slice { elements, .. } => {
                let (before, _, after) = ast.slice_parts(elements);
                let (mode, _) = self.schema_mode(self.ty(node.span), &Coordinate::Dynamic);
                let tests = before
                    .iter()
                    .enumerate()
                    .fold(uncertain(), |tests, (index, &id)| {
                        tests.and(|| child(id, Coordinate::Index(index.to_string()), mode))
                    });
                after.iter().fold(tests, |tests, &id| {
                    tests.and(|| child(id, Coordinate::Dynamic, mode))
                })
            }
            Pattern::Or(items) => items.iter().fold(
                PatternTests::test(Some(false), Inspections::new()),
                |tests, &id| tests.or(|| self.pattern_tests(ctx, ledger, id, value)),
            ),
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => uncertain().and(|| self.pattern_tests(ctx, ledger, *binding, value)),
            _ => uncertain(),
        }
    }
}
