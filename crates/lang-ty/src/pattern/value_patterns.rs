use std::collections::{BTreeMap, HashMap, HashSet};

use lang_hir::DefinitionId;
use lang_syntax::syntax::{Mode, Pattern, PatternId};

use crate::{
    AdtKind, GenericValue, Ty, Value,
    check::{Checker, Env},
    literal,
};

use super::text_slice_fragment;

#[derive(Clone, Default)]
pub(crate) struct MatchedValues {
    pub locals: HashMap<DefinitionId, Value>,
    pub paths: HashMap<DefinitionId, (Vec<Value>, Mode)>,
}

impl MatchedValues {
    pub(crate) fn bind(
        &mut self,
        id: DefinitionId,
        value: &Value,
        place: Option<&[Value]>,
        mode: Mode,
    ) {
        self.locals.insert(id, value.clone());
        if let Some(place) = place {
            self.paths.insert(id, (place.to_vec(), mode));
        }
    }
}

fn next_coordinate(place: Option<&[Value]>, key: impl FnOnce() -> Value) -> Option<Vec<Value>> {
    let mut path = place?.to_vec();
    path.push(key());
    Some(path)
}

impl Checker<'_> {
    pub(crate) fn map_static_bindings(&mut self, env: &mut Env, pattern: PatternId, value: &Value) {
        let mut bindings = HashMap::new();
        if self
            .value_pattern(env, pattern, value, &mut bindings)
            .unwrap_or(false)
        {
            for (def, value) in bindings {
                env.generics_mut()
                    .values
                    .insert(def, GenericValue::Data(value));
            }
        }
    }

    pub(crate) fn value_pattern(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: &Value,
        bindings: &mut HashMap<DefinitionId, Value>,
    ) -> crate::eval::Eval<bool> {
        let mut matched = MatchedValues {
            locals: std::mem::take(bindings),
            paths: HashMap::new(),
        };
        let result = self.value_pattern_at(env, pattern, value, &mut matched, None);
        *bindings = matched.locals;
        result
    }

    pub(crate) fn value_pattern_at(
        &mut self,
        env: &mut Env,
        pattern: PatternId,
        value: &Value,
        bindings: &mut MatchedValues,
        place: Option<&[Value]>,
    ) -> crate::eval::Eval<bool> {
        let ast = self.ast(env.ctx.file);
        let node = ast.pattern(pattern);
        match (&node.value, value) {
            (Pattern::Wildcard | Pattern::Rest(None), _) => Ok(true),
            (Pattern::Binding(storage, name), value) => {
                if let Some(id) = self.resolve(name.span) {
                    bindings.bind(id, value, place, storage.mode);
                }
                Ok(true)
            }
            (Pattern::Rest(Some(name)), value) => {
                if let Some(id) = self.resolve(name.span) {
                    bindings.bind(id, value, None, Mode::Plain);
                }
                Ok(true)
            }
            (Pattern::Unit, Value::Unit) => Ok(true),
            (Pattern::Literal(pattern), value) => {
                Ok(literal(pattern).is_ok_and(|pattern| crate::value::ieee_equal(&pattern, value)))
            }
            (Pattern::Tuple(items), Value::Tuple(values)) => {
                let (before, rest, after) = ast.slice_parts(items);
                let Some(end) = values.len().checked_sub(after.len()) else {
                    return Ok(false);
                };
                if end < before.len() || (rest.is_none() && end != before.len()) {
                    return Ok(false);
                }
                for (id, index) in before
                    .iter()
                    .copied()
                    .zip(0..before.len())
                    .chain(after.iter().copied().zip(end..values.len()))
                {
                    let Some(value) = values.get(index) else {
                        return Ok(false);
                    };
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (
                Pattern::Slice {
                    text: false,
                    elements,
                },
                Value::Array(values),
            ) => {
                let (before, rest, after) = ast.slice_parts(elements);
                let Some(end) = values.len().checked_sub(after.len()) else {
                    return Ok(false);
                };
                let Some(middle) = values.get(before.len()..end) else {
                    return Ok(false);
                };
                if rest.is_none() && !middle.is_empty() {
                    return Ok(false);
                }
                for (id, index) in before
                    .iter()
                    .copied()
                    .zip(0..before.len())
                    .chain(after.iter().copied().zip(end..values.len()))
                {
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    let Some(value) = values.get(index) else {
                        return Ok(false);
                    };
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                if let Some(id) = rest {
                    return self.value_pattern_at(
                        env,
                        id,
                        &Value::Array(middle.to_vec()),
                        bindings,
                        None,
                    );
                }
                Ok(true)
            }
            (
                Pattern::Slice {
                    text: true,
                    elements,
                },
                Value::Str(text),
            ) => {
                let (before, rest, after) = ast.slice_parts(elements);
                let Some(prefix) = text_slice_fragment(ast, before) else {
                    return Ok(false);
                };
                let Some(suffix) = text_slice_fragment(ast, after) else {
                    return Ok(false);
                };
                let Some(middle) = text
                    .strip_prefix(&prefix)
                    .and_then(|tail| tail.strip_suffix(&suffix))
                else {
                    return Ok(false);
                };
                match rest {
                    None => Ok(middle.is_empty()),
                    Some(id) => {
                        self.value_pattern_at(env, id, &Value::Str(middle.into()), bindings, None)
                    }
                }
            }
            (Pattern::DynamicConstructor { path, tag, payload }, Value::Tag(vtag, vitems)) => {
                let mut tag_env = env.clone();
                tag_env.ctx.phase = crate::check::Phase::MetaValue;
                let Ok(Value::Str(expected_tag)) = self.evaluate_static(&tag_env, *tag) else {
                    return Ok(false);
                };
                let expected_tag = self
                    .hir
                    .sum_selector(path.span, env.effective_scope(), &expected_tag)
                    .map_or(expected_tag, |(_, name)| name.to_owned());
                if &expected_tag != vtag {
                    return Ok(false);
                }
                match payload {
                    None => Ok(vitems.is_empty()),
                    Some(pat_id) => {
                        let canonical = match vitems.as_slice() {
                            [] => Value::Unit,
                            [one] => one.clone(),
                            many => Value::Tuple(many.to_vec()),
                        };
                        self.value_pattern_at(env, *pat_id, &canonical, bindings, None)
                    }
                }
            }
            (Pattern::Wrap(_, parts), value) => {
                if parts.is_empty() {
                    return Ok(matches!(value, Value::Unit));
                }
                let (before, rest, after) = ast.slice_parts(parts);
                if before.is_empty() && after.is_empty() && rest.is_some() {
                    return Ok(true);
                }
                let single_slot = match rest {
                    None => parts.len() == 1,
                    Some(r) => {
                        before.len() + after.len() == 1
                            && self
                                .rest_pattern_skipped
                                .get(&ast.pattern(r).span)
                                .is_some_and(Vec::is_empty)
                    }
                };
                if single_slot {
                    let Some(&inner) = before.first().or_else(|| after.first()) else {
                        return Ok(true);
                    };
                    return self.value_pattern_at(env, inner, value, bindings, place);
                }
                let Value::Tuple(values) = value else {
                    return Ok(false);
                };
                let Some(end) = values.len().checked_sub(after.len()) else {
                    return Ok(false);
                };
                if end < before.len() || (rest.is_none() && end != before.len()) {
                    return Ok(false);
                }
                for (id, index) in before
                    .iter()
                    .copied()
                    .zip(0..before.len())
                    .chain(after.iter().copied().zip(end..values.len()))
                {
                    let Some(value) = values.get(index) else {
                        return Ok(false);
                    };
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Pattern::Constructor(path, None), Value::Unit)
                if self
                    .resolve(path.span)
                    .is_some_and(|id| self.hir.unit_constructor(id)) =>
            {
                Ok(true)
            }
            (Pattern::Constructor(path, parts), Value::Tag(tag, values)) => {
                if parts.is_none() {
                    let subset_match = if let Some(tags) = self.subset_tags.get(&node.span) {
                        Some(tags.contains(tag))
                    } else if let Some(Ty::Adt(subset)) = self.bare_subset_type(env, path) {
                        if subset.kind == AdtKind::Sum
                            && !subset.is_payload_accessible_in(self.hir, env.ctx.scope)
                        {
                            Some(false)
                        } else {
                            Some(self.sum_variants(&subset).contains_key(tag))
                        }
                    } else {
                        None
                    };
                    if let Some(matched) = subset_match {
                        return Ok(matched);
                    }
                }
                let expected = self
                    .resolve(path.span)
                    .map(|id| self.hir.definition(id).name.value.as_str())
                    .or_else(|| {
                        path.segments
                            .last()
                            .map(|segment| segment.name.value.as_str())
                    });
                if expected != Some(tag.as_str()) {
                    return Ok(false);
                }
                if parts.as_ref().is_some_and(Vec::is_empty)
                    && matches!(values.as_slice(), [Value::Unit])
                {
                    return Ok(true);
                }
                if let Some(part_ids) = parts.as_ref()
                    && part_ids.len() >= 2
                    && let [Value::Tuple(elems)] = values.as_slice()
                {
                    let (before, rest, after) = ast.slice_parts(part_ids);
                    let fits = elems.len().checked_sub(after.len()).is_some_and(|end| {
                        end >= before.len() && (rest.is_some() || end == before.len())
                    });
                    if fits
                        && (self.packed_tuple_patterns.contains(&node.span)
                            || (rest.is_none() && elems.len() == part_ids.len()))
                    {
                        let end = elems.len() - after.len();
                        let tuple_place = next_coordinate(place, || Value::Int(0.into()));
                        for (id, index) in before
                            .iter()
                            .copied()
                            .zip(0..before.len())
                            .chain(after.iter().copied().zip(end..elems.len()))
                        {
                            let Some(value) = elems.get(index) else {
                                return Ok(false);
                            };
                            let child = next_coordinate(tuple_place.as_deref(), || {
                                Value::Int(index.into())
                            });
                            if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                                return Ok(false);
                            }
                        }
                        return Ok(true);
                    }
                }
                let Some(part_ids) = parts.as_ref() else {
                    return Ok(values.is_empty());
                };
                let (before, rest, after) = ast.slice_parts(part_ids);
                let Some(end) = values.len().checked_sub(after.len()) else {
                    return Ok(false);
                };
                if end < before.len() || (rest.is_none() && end != before.len()) {
                    return Ok(false);
                }
                for (id, index) in before
                    .iter()
                    .copied()
                    .zip(0..before.len())
                    .chain(after.iter().copied().zip(end..values.len()))
                {
                    let Some(value) = values.get(index) else {
                        return Ok(false);
                    };
                    let child = next_coordinate(place, || Value::Int(index.into()));
                    if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (Pattern::Typed { pattern, .. }, value) => {
                self.value_pattern_at(env, *pattern, value, bindings, place)
            }
            (Pattern::Subset { ty, binding }, Value::Tag(tag, _)) => {
                let matched = if let Some(tags) = self.subset_tags.get(&node.span) {
                    tags.contains(tag)
                } else if let Ty::Adt(subset) = self.type_expr(&mut env.clone(), *ty) {
                    subset.is_payload_accessible_in(self.hir, env.ctx.scope)
                        && self.sum_variants(&subset).contains_key(tag)
                } else {
                    false
                };
                if !matched {
                    return Ok(false);
                }
                self.value_pattern_at(env, *binding, value, bindings, place)
            }
            (Pattern::Or(items), value) => {
                for &id in items {
                    let mut local_bindings = bindings.clone();
                    let mut local_env = env.clone();
                    if self.value_pattern_at(
                        &mut local_env,
                        id,
                        value,
                        &mut local_bindings,
                        place,
                    )? {
                        *bindings = local_bindings;
                        *env = local_env;
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            (Pattern::Record { fields, rest }, Value::Record(record)) => {
                let mut matched = HashSet::new();
                for field in fields {
                    matched.insert(field.name.value.as_str());
                    let Some(value) = record.get(&field.name.value) else {
                        return Ok(false);
                    };
                    let child = next_coordinate(place, || Value::Str(field.name.value.clone()));
                    if let Some(id) = field.pattern {
                        if !self.value_pattern_at(env, id, value, bindings, child.as_deref())? {
                            return Ok(false);
                        }
                    } else if let Some(id) = self.resolve(field.name.span) {
                        bindings.bind(id, value, child.as_deref(), field.storage.mode);
                    }
                }
                if let Some(rest_name) = rest.binding()
                    && let Some(id) = self.resolve(rest_name.span)
                {
                    let remaining: BTreeMap<String, Value> = record
                        .iter()
                        .filter(|(k, _)| !matched.contains(k.as_str()))
                        .map(|(k, v)| (k.clone(), v.clone()))
                        .collect();
                    bindings.bind(id, &Value::Record(remaining), None, Mode::Plain);
                }
                Ok(true)
            }
            (
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                },
                Value::Int(value),
            ) => {
                if let Some(lo_expr) = start {
                    match self.evaluate_static(env, *lo_expr)? {
                        Value::Int(a) => {
                            if value < &a {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(hi_expr) = end {
                    match self.evaluate_static(env, *hi_expr)? {
                        Value::Int(b) => {
                            if !(value < &b || (*inclusive && value == &b)) {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
            (
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                },
                Value::F32(value_bits),
            ) => {
                let value = f32::from_bits(*value_bits);
                if value.is_nan() {
                    return Ok(false);
                }
                if let Some(lo_expr) = start {
                    match self.evaluate_static(env, *lo_expr)? {
                        Value::F32(a_bits) => {
                            if !matches!(
                                value.partial_cmp(&f32::from_bits(a_bits)),
                                Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                            ) {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(hi_expr) = end {
                    match self.evaluate_static(env, *hi_expr)? {
                        Value::F32(b_bits) => {
                            let b = f32::from_bits(b_bits);
                            let ok = if *inclusive { value <= b } else { value < b };
                            if !ok {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
            (
                Pattern::Range {
                    start,
                    end,
                    inclusive,
                },
                Value::F64(value_bits),
            ) => {
                let value = f64::from_bits(*value_bits);
                if value.is_nan() {
                    return Ok(false);
                }
                if let Some(lo_expr) = start {
                    match self.evaluate_static(env, *lo_expr)? {
                        Value::F64(a_bits) => {
                            if !matches!(
                                value.partial_cmp(&f64::from_bits(a_bits)),
                                Some(std::cmp::Ordering::Greater | std::cmp::Ordering::Equal)
                            ) {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                if let Some(hi_expr) = end {
                    match self.evaluate_static(env, *hi_expr)? {
                        Value::F64(b_bits) => {
                            let b = f64::from_bits(b_bits);
                            let ok = if *inclusive { value <= b } else { value < b };
                            if !ok {
                                return Ok(false);
                            }
                        }
                        _ => return Ok(false),
                    }
                }
                Ok(true)
            }
            (Pattern::Type(pattern), Value::Type(ty)) => {
                self.match_type_pattern_eval(env, *pattern, ty)
            }
            _ => Ok(false),
        }
    }
}
