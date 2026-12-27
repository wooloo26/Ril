use lang_syntax::syntax::{Pattern, PatternId, Type};

use super::{
    AdtKind, Ty,
    check::{Checker, Env},
};

#[derive(Clone)]
pub(super) enum Shape {
    Any,
    Constructor(String, Vec<Shape>),
    Or(Vec<Shape>),
}

impl Checker<'_> {
    fn positional_shapes(&mut self, env: &Env, items: &[PatternId], slots: &[Ty]) -> Vec<Shape> {
        let ast = self.ast(env.ctx.file);
        let (before, rest, after_raw) = ast.slice_parts(items);
        if let Some(rest_id) = rest {
            let after: Vec<PatternId> = after_raw
                .iter()
                .copied()
                .filter(|&id| !matches!(ast.pattern(id).value, Pattern::Rest(_)))
                .collect();
            let skipped = self
                .rest_pattern_skipped
                .get(&ast.pattern(rest_id).span)
                .map_or_else(
                    || slots.len().saturating_sub(before.len() + after.len()),
                    Vec::len,
                );
            let mut out = Vec::with_capacity(before.len() + skipped + after.len());
            for (i, &item) in before.iter().enumerate() {
                out.push(self.pattern_shape(env, item, slots.get(i).unwrap_or(&Ty::Unknown)));
            }
            for _ in 0..skipped {
                out.push(Shape::Any);
            }
            let tail_start = before.len() + skipped;
            for (j, &item) in after.iter().enumerate() {
                out.push(self.pattern_shape(
                    env,
                    item,
                    slots.get(tail_start + j).unwrap_or(&Ty::Unknown),
                ));
            }
            out
        } else {
            items
                .iter()
                .enumerate()
                .map(|(i, &item)| {
                    self.pattern_shape(env, item, slots.get(i).unwrap_or(&Ty::Unknown))
                })
                .collect()
        }
    }

    pub(super) fn pattern_shape(&mut self, env: &Env, id: PatternId, input: &Ty) -> Shape {
        use Shape::{Any, Constructor, Or};
        match &self.ast(env.ctx.file).pattern(id).value {
            Pattern::Binding(..) | Pattern::Wildcard | Pattern::Rest(_) => Any,
            Pattern::Unit => Constructor("()".into(), Vec::new()),
            Pattern::Literal(literal) => {
                let name = super::literal(literal)
                    .map_or_else(|_| literal.text.clone(), |value| super::render(&value));
                Constructor(name, Vec::new())
            }
            Pattern::Tuple(items) => {
                let slots: Vec<Ty> = if let Ty::Tuple(elems) = input {
                    elems.iter().map(|item| item.ty.clone()).collect()
                } else {
                    Vec::new()
                };
                let parts = self.positional_shapes(env, items, &slots);
                Constructor("tuple".into(), parts)
            }
            Pattern::Constructor(path, parts) => {
                if parts.is_none()
                    && let Some(Ty::Adt(subset)) = self.bare_subset_type(env, path)
                {
                    if subset.kind == AdtKind::Sum
                        && !subset.is_payload_accessible_in(self.hir, env.ctx.scope)
                    {
                        return Or(Vec::new());
                    }
                    return Or(self
                        .sum_variants(&subset)
                        .into_iter()
                        .map(|(tag, payload)| Constructor(tag, vec![Any; payload.len()]))
                        .collect());
                }
                let name = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .unwrap_or_else(|| path.segments.last().map_or("", |s| s.name.value.as_str()));
                let pat_span = self.ast(env.ctx.file).pattern(id).span;
                let payload = self.constructor_payload(env, input, name);
                if self.packed_tuple_patterns.contains(&pat_span)
                    && let Some(part_ids) = parts.as_ref()
                {
                    let inner = payload.first().cloned().unwrap_or(Ty::Unknown);
                    let slots: Vec<Ty> = match inner.base_ty() {
                        Ty::Tuple(elems) => elems.iter().map(|m| m.ty.clone()).collect(),
                        _ => Vec::new(),
                    };
                    let child_shapes = self.positional_shapes(env, part_ids, &slots);
                    return Constructor(
                        name.into(),
                        vec![Constructor("tuple".into(), child_shapes)],
                    );
                }
                let typed = match parts.as_ref() {
                    Some(part_ids) => self.positional_shapes(env, part_ids, &payload),
                    None => Vec::new(),
                };
                Constructor(name.into(), typed)
            }
            Pattern::DynamicConstructor { payload, .. } => {
                let pat_span = self.ast(env.ctx.file).pattern(id).span;
                let Some(tag) = self.staging.concrete_dynamic_tags.get(&pat_span).cloned() else {
                    return Or(Vec::new());
                };
                let variant_payload = self.constructor_payload(env, input, &tag);
                let typed = match (payload, variant_payload.as_slice()) {
                    (None, _) | (Some(_), []) => Vec::new(),
                    (Some(pat_id), [one]) => vec![self.pattern_shape(env, *pat_id, one)],
                    (Some(pat_id), many) => {
                        let tup =
                            Ty::Tuple(many.iter().cloned().map(crate::Member::plain).collect());
                        match self.pattern_shape(env, *pat_id, &tup) {
                            Constructor(_, elems) if elems.len() == many.len() => elems,
                            Any => vec![Any; many.len()],
                            _ => vec![Or(Vec::new()); many.len()],
                        }
                    }
                };
                Constructor(tag, typed)
            }
            Pattern::Wrap(path, parts) => {
                let name = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .unwrap_or_else(|| path.segments.last().map_or("", |s| s.name.value.as_str()));
                let payload = self.constructor_payload(env, input, name);
                let typed = self.positional_shapes(env, parts, &payload);
                Constructor(name.into(), typed)
            }
            Pattern::Or(items) => Or(items
                .iter()
                .map(|&id| self.pattern_shape(env, id, input))
                .collect()),
            Pattern::Subset { ty, .. } => {
                if let Ty::Adt(subset) = self.type_expr(&mut env.clone(), *ty) {
                    if subset.kind == AdtKind::Sum
                        && !subset.is_payload_accessible_in(self.hir, env.ctx.scope)
                    {
                        return Or(Vec::new());
                    }
                    Or(self
                        .sum_variants(&subset)
                        .into_iter()
                        .map(|(tag, payload)| Constructor(tag, vec![Any; payload.len()]))
                        .collect())
                } else {
                    Or(Vec::new())
                }
            }
            Pattern::Typed { pattern, ty } => {
                let mut local = env.clone();
                let resolved = self.type_expr(&mut local, *ty);
                match self.normalize(&resolved) {
                    Ty::Literal(v) => Constructor(super::render(&v), Vec::new()),
                    Ty::Refined(_, refs) => {
                        if let [super::TypeRefinement::ValueUnion(members)] = refs.as_slice()
                            && members
                                .iter()
                                .all(|m| matches!(m, super::ValueUnionMember::Literal(_)))
                        {
                            Or(members
                                .iter()
                                .filter_map(|m| match m {
                                    super::ValueUnionMember::Literal(v) => {
                                        Some(Constructor(super::render(v), Vec::new()))
                                    }
                                    _ => None,
                                })
                                .collect())
                        } else {
                            Constructor(
                                format!("refined-pattern:{}", id_span(self, env, id)),
                                Vec::new(),
                            )
                        }
                    }
                    Ty::Adt(adt) if self.has_type_invariants(adt.definition) => Constructor(
                        format!("refined-pattern:{}", id_span(self, env, id)),
                        Vec::new(),
                    ),
                    _ => self.pattern_shape(env, *pattern, input),
                }
            }
            Pattern::Record { fields, .. } => {
                if let Ty::Record(known, _) = input {
                    let fields = known
                        .iter()
                        .map(|(key, ty)| {
                            fields
                                .iter()
                                .find(|f| f.name.value == *key)
                                .and_then(|f| f.pattern)
                                .map_or(Any, |id| self.pattern_shape(env, id, &ty.ty))
                        })
                        .collect();
                    Constructor("record".into(), fields)
                } else if fields.iter().all(|f| f.pattern.is_none()) {
                    Any
                } else {
                    Constructor(
                        format!("sealed-pattern:{}", id_span(self, env, id)),
                        Vec::new(),
                    )
                }
            }
            Pattern::Slice { elements, .. } if matches!(elements.as_slice(), [id] if matches!(self.ast(env.ctx.file).pattern(*id).value, Pattern::Rest(_))) => {
                Any
            }
            Pattern::Type(ty) => match &self.ast(env.ctx.file).ty(*ty).value {
                Type::PatternWildcard | Type::PatternBinding(_) => Any,
                _ if self.is_pattern_only_type(env, *ty) => {
                    let key = self.type_pattern_shape_key(env, *ty);
                    Constructor(format!("<{key}>"), Vec::new())
                }
                _ => {
                    let mut local = env.clone();
                    local.flags.allow_domain = true;
                    let typed = self.type_expr(&mut local, *ty);
                    match self.normalize(&typed) {
                        Ty::Domain(members) => Shape::Or(
                            members
                                .into_iter()
                                .map(|m| {
                                    Constructor(format!("<{}>", m.display(self.hir)), Vec::new())
                                })
                                .collect(),
                        ),
                        other => Constructor(format!("<{}>", other.display(self.hir)), Vec::new()),
                    }
                }
            },
            _ => Constructor(
                format!("partial-pattern:{}", id_span(self, env, id)),
                Vec::new(),
            ),
        }
    }

    pub(super) fn useful(&mut self, env: &Env, prior: &[Shape], arm: Shape, ty: &Ty) -> bool {
        let matrix = prior.iter().cloned().map(|p| vec![p]).collect::<Vec<_>>();
        self.useful_row(env, &matrix, &[arm], std::slice::from_ref(ty), 0)
    }

    fn useful_row(
        &mut self,
        env: &Env,
        matrix: &[Vec<Shape>],
        row: &[Shape],
        types: &[Ty],
        depth: usize,
    ) -> bool {
        let Some((head, rest)) = row.split_first() else {
            return matrix.is_empty();
        };
        if matrix.is_empty() {
            return true;
        }
        if matrix
            .iter()
            .any(|row| row.iter().all(|item| matches!(item, Shape::Any)))
        {
            return false;
        }
        if depth == 128 {
            // Unfolding recursive sum domains is bounded. Lacking a coverage proof
            // leaves the arm useful and forces an explicit default where necessary.
            return true;
        }
        let (ty, tail) = types.split_first().unwrap_or((&Ty::Unknown, &[]));
        match head {
            Shape::Or(choices) => choices.iter().any(|choice| {
                let row = std::iter::once(choice.clone())
                    .chain(rest.iter().cloned())
                    .collect::<Vec<_>>();
                self.useful_row(env, matrix, &row, types, depth + 1)
            }),
            Shape::Constructor(name, parts) => {
                let children = self.constructor_payload(env, ty, name);
                let arity = children.len().max(parts.len());
                let selected = specialize(matrix, Some(name), arity);
                let mut row = parts.clone();
                row.resize(arity, Shape::Any);
                row.extend_from_slice(rest);
                let tys = children
                    .into_iter()
                    .chain(tail.iter().cloned())
                    .collect::<Vec<_>>();
                self.useful_row(env, &selected, &row, &tys, depth + 1)
            }
            Shape::Any => {
                if let Some(domain) = self.constructors(env, ty) {
                    domain.into_iter().any(|(name, children)| {
                        let selected = specialize(matrix, Some(&name), children.len());
                        let row = std::iter::repeat_n(Shape::Any, children.len())
                            .chain(rest.iter().cloned())
                            .collect::<Vec<_>>();
                        let types = children
                            .into_iter()
                            .chain(tail.iter().cloned())
                            .collect::<Vec<_>>();
                        self.useful_row(env, &selected, &row, &types, depth + 1)
                    })
                } else {
                    let selected = specialize(matrix, None, 0);
                    self.useful_row(env, &selected, rest, tail, depth + 1)
                }
            }
        }
    }

    fn constructor_payload(&mut self, env: &Env, ty: &Ty, name: &str) -> Vec<Ty> {
        self.constructors(env, ty)
            .unwrap_or_default()
            .into_iter()
            .find_map(|(key, members)| (key == name).then_some(members))
            .unwrap_or_default()
    }

    fn constructors(&mut self, env: &Env, ty: &Ty) -> Option<Vec<(String, Vec<Ty>)>> {
        Some(match ty {
            Ty::Literal(v) => vec![(super::render(v), Vec::new())],
            Ty::Refined(base, refs) => {
                for r in refs {
                    match r {
                        super::TypeRefinement::ValueUnion(members) => {
                            let mut out = Vec::new();
                            let mut all_finite = true;
                            for m in members {
                                match m {
                                    super::ValueUnionMember::Literal(v) => {
                                        out.push((super::render(v), Vec::new()));
                                    }
                                    super::ValueUnionMember::IntRange {
                                        lo: Some(super::BoundExpr::Const(l)),
                                        hi: Some(super::BoundExpr::Const(h)),
                                        inclusive,
                                    } => {
                                        let end = if *inclusive { *h } else { h.saturating_sub(1) };
                                        if end >= *l && end.saturating_sub(*l) <= 64 {
                                            for n in *l..=end {
                                                out.push((n.to_string(), Vec::new()));
                                            }
                                        } else {
                                            all_finite = false;
                                            break;
                                        }
                                    }
                                    _ => {
                                        all_finite = false;
                                        break;
                                    }
                                }
                            }
                            if all_finite && !out.is_empty() {
                                return Some(out);
                            }
                        }
                        super::TypeRefinement::IntRange {
                            lo: Some(super::BoundExpr::Const(l)),
                            hi: Some(super::BoundExpr::Const(h)),
                            inclusive,
                        } => {
                            let end = if *inclusive { *h } else { h.saturating_sub(1) };
                            if end >= *l && end.saturating_sub(*l) <= 64 {
                                return Some(
                                    (*l..=end).map(|n| (n.to_string(), Vec::new())).collect(),
                                );
                            }
                        }
                        _ => {}
                    }
                }
                return self.constructors(env, base);
            }
            Ty::Never => Vec::new(),
            Ty::Bool => vec![("true".into(), vec![]), ("false".into(), vec![])],
            Ty::Unit => vec![("()".into(), vec![])],
            Ty::Tuple(items) => vec![(
                "tuple".into(),
                items.iter().map(|item| item.ty.clone()).collect(),
            )],
            Ty::Record(items, false) => vec![(
                "record".into(),
                items.values().map(|item| item.ty.clone()).collect(),
            )],
            Ty::Adt(adt) if adt.kind == AdtKind::Sum => {
                self.match_domain(env, ty)?;
                self.sum_variants(adt).into_iter().collect()
            }
            Ty::Adt(adt)
                if adt.kind == AdtKind::Nominal
                    && adt.is_payload_accessible_in(self.hir, env.ctx.scope) =>
            {
                let name = self.hir.definition(adt.definition).name.value.clone();
                if self.hir.unit_constructor(adt.definition) {
                    vec![(name, Vec::new())]
                } else {
                    match self
                        .representation(env, adt)
                        .map(|r| self.normalize(&r).erased_base())
                    {
                        Some(rep @ Ty::Record(_, false)) => vec![(name, vec![rep])],
                        Some(Ty::Tuple(items)) => {
                            vec![(name, items.into_iter().map(|m| m.ty).collect())]
                        }
                        Some(inner) => vec![(name, vec![inner])],
                        None => vec![(name, Vec::new())],
                    }
                }
            }
            Ty::TypeValue(Some(inner)) => {
                if let Ty::Param(id) = **inner {
                    let domain = env.generics.domains.get(&id)?;
                    if domain.iter().any(|ty| {
                        matches!(ty, Ty::Unknown | Ty::Record(_, true) | Ty::TypeValue(None))
                    }) {
                        return None;
                    }
                    domain
                        .iter()
                        .map(|ty| (format!("<{}>", ty.display(self.hir)), Vec::new()))
                        .collect()
                } else {
                    // A type function may define polymorphic patterns independently of
                    // the currently selected static instantiation.
                    return None;
                }
            }
            _ => return None,
        })
    }
}

fn id_span(compiler: &Checker<'_>, env: &Env, id: PatternId) -> usize {
    compiler.ast(env.ctx.file).pattern(id).span.start
}

fn specialize(rows: &[Vec<Shape>], name: Option<&str>, arity: usize) -> Vec<Vec<Shape>> {
    let mut result = Vec::new();
    for row in rows {
        if let Some((head, tail)) = row.split_first() {
            expand(head, tail, name, arity, &mut result);
        }
    }
    result
}

fn expand(
    head: &Shape,
    tail: &[Shape],
    name: Option<&str>,
    arity: usize,
    output: &mut Vec<Vec<Shape>>,
) {
    let mut selected = match head {
        Shape::Any => vec![Shape::Any; arity],
        Shape::Constructor(label, parts) if name == Some(label) => parts.clone(),
        Shape::Or(alternatives) => {
            for head in alternatives {
                expand(head, tail, name, arity, output);
            }
            return;
        }
        _ => return,
    };
    selected.resize(arity, Shape::Any);
    selected.extend_from_slice(tail);
    output.push(selected);
}
