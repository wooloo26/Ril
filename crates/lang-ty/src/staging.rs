use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use lang_hir::DefinitionId;
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{self, Condition, ExprId, MatchArm, PatternId};

use super::{
    GenericValue, Ty, TypedProgram, Value,
    check::{Checker, Env, Phase, StagingEnv},
    eval::Signal,
};

#[derive(Clone)]
pub(super) enum StaticInput {
    Ready(Value),
    Supplied(ExprId),
    Default(ExprId),
}

pub(super) struct Application<'a> {
    pub span: Span,
    pub supplied: &'a [bool],
    pub inputs: &'a BTreeMap<usize, StaticInput>,
}

/// One environment for checking a call's input proofs and computing its output.
/// This includes defaults, which have no corresponding expression in the caller.
pub(super) struct MetaSpecialization {
    pub env: Env,
    pub aliases: BTreeMap<DefinitionId, DefinitionId>,
}

#[derive(Clone, Copy)]
pub(super) enum StaticGate {
    Condition { span: Span, expected: bool },
    Match { span: Span, expected: usize },
}

pub(super) struct StaticCondition {
    caller: StagingEnv,
    expression: ExprId,
    is_meta: bool,
}

pub(super) struct StaticMatch {
    caller: StagingEnv,
    expression: ExprId,
    arms: Vec<(PatternId, Option<Condition>)>,
}

pub(super) struct StaticBinding {
    pub domain: Option<Ty>,
    pub name: Option<DefinitionId>,
    pub guards: Vec<lang_syntax::syntax::Path>,
    pub input: StaticInput,
}

pub(super) struct MetaCall {
    pub target: Span,
    pub caller: StagingEnv,
    pub callee: StagingEnv,
    pub bindings: Vec<StaticBinding>,
    pub needs_specialization: bool,
}

pub(super) struct StaticFold {
    pub caller: StagingEnv,
    pub expr: ExprId,
}

/// A type comparison under the same lexical bindings and branch gates as
/// its expression. Checked separately for each reachable specialization.
pub(super) struct StaticTypeCheck {
    pub caller: StagingEnv,
    pub refinements: crate::narrowing::Refinements,
    pub obligation: StaticObligation,
}

pub(super) enum StaticObligation {
    MatchCoverage(Box<MatchCoverage>),
    Assignable {
        actual: Ty,
        expected: Ty,
    },
    Refined {
        expr: ExprId,
        expected: Ty,
    },
    Predicate {
        id: DefinitionId,
        args: Vec<crate::proofs::ProofArgVal>,
        guard: Span,
    },
}

pub(super) struct MatchCoverage {
    pub value: ExprId,
    pub input: Ty,
    pub expected: Option<Ty>,
    pub mode: syntax::Mode,
    pub arms: Vec<MatchArm>,
    pub function: std::sync::Arc<crate::env::FnCtx>,
}

/// Each iteration has its own payload types and binding identities even
/// though the generated arms share the same underlying syntax.
pub struct SpecializedMatchArm {
    pub arm: MatchArm,
    pub types: HashMap<Span, Ty>,
    pub bindings: HashMap<DefinitionId, Ty>,
    pub dynamic_tags: HashMap<Span, String>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
}

type MatchInstances = HashMap<Span, Vec<Vec<SpecializedMatchArm>>>;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum MappedKind {
    Record { key: ExprId },
    Tuple,
    MetaRecur,
}

pub(super) struct StaticMapped {
    pub caller: StagingEnv,
    pub iterable: ExprId,
    pub pattern: PatternId,
    pub body: ExprId,
    pub kind: MappedKind,
}

pub(super) struct PendingSelection {
    pub expr: ExprId,
    pub arguments: Option<Vec<syntax::Argument>>,
}

pub(super) struct StaticDynamicMember {
    pub caller: StagingEnv,
    pub path: syntax::Path,
    pub tag: ExprId,
    pub pending: Option<PendingSelection>,
}

impl StaticDynamicMember {
    fn check_selection(
        &self,
        pending: &PendingSelection,
        checker: &mut Checker<'_>,
        caller: &mut Env,
        span: Span,
        expected: Option<&Ty>,
    ) -> Result<Ty, Diagnostic> {
        let actual = checker.dynamic_member(
            caller,
            &self.path,
            self.tag,
            pending.arguments.as_deref(),
            expected,
            pending.expr,
        );
        if let Some(expected) = expected {
            checker.require(caller, span, &actual, expected);
        }
        if let Some(err) = checker
            .diagnostics
            .drain(..)
            .find(|d| d.severity == lang_source::diag::Severity::Error)
        {
            return Err(err);
        }

        Ok(actual)
    }
}

pub(super) struct StaticGenericWrap {
    pub caller: StagingEnv,
    pub param_id: DefinitionId,
    pub span: Span,
}

pub(super) struct StaticMatchRecur {
    pub caller: StagingEnv,
    pub iterable: ExprId,
    pub pattern: PatternId,
    pub arms: Vec<MatchArm>,
    pub value: ExprId,
    pub match_mode: syntax::Mode,
    pub match_span: Span,
}

#[derive(Default)]
pub struct MappedIterationOverlay {
    pub type_arguments: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub value_arguments: HashMap<Span, BTreeMap<DefinitionId, Value>>,
    pub meta_if_decisions: HashMap<Span, bool>,
    pub meta_match_decisions: HashMap<Span, usize>,
    pub meta_match_bindings: HashMap<Span, BTreeMap<DefinitionId, Ty>>,
    pub dynamic_tags: HashMap<Span, String>,
    pub dynamic_targets: HashMap<Span, DefinitionId>,
    pub tuple_payloads: HashMap<Span, usize>,
    pub packed_tuple_payloads: HashSet<Span>,
    pub packed_tuple_patterns: HashSet<Span>,
    pub rest_pattern_skipped: HashMap<Span, Vec<Ty>>,
    pub bound_statics: BTreeMap<DefinitionId, Value>,
    pub static_values: HashMap<Span, Value>,
    pub body_ty: Option<Ty>,
}

impl MappedIterationOverlay {
    fn finish(
        mut checker: Checker<'_>,
        bound: HashMap<DefinitionId, Value>,
        body_ty: Option<Ty>,
    ) -> Self {
        // An expression in a mapped body can specialize both types and
        // values differently on every iteration, including function values.
        let mut type_arguments = HashMap::new();
        let mut value_arguments = HashMap::new();
        for (site, arguments) in checker.generic_arguments.take_local() {
            let mut types = BTreeMap::new();
            let mut values = BTreeMap::new();
            for (id, argument) in arguments {
                match argument {
                    GenericValue::Type(ty) => {
                        types.insert(id, checker.finalize(&ty));
                    }
                    GenericValue::Data(value) => {
                        values.insert(id, value);
                    }
                    GenericValue::Effects(_) => {}
                }
            }
            type_arguments.insert(site, types);
            value_arguments.insert(site, values);
        }
        let rest_pattern_skipped = checker
            .rest_pattern_skipped
            .take_local()
            .into_iter()
            .map(|(s, tys)| (s, tys.into_iter().map(|t| checker.finalize(&t)).collect()))
            .collect();
        Self {
            type_arguments,
            value_arguments,
            meta_if_decisions: checker.staging.meta_if_decisions,
            meta_match_decisions: checker.staging.meta_match_decisions,
            meta_match_bindings: checker.staging.meta_match_bindings,
            dynamic_tags: checker.staging.concrete_dynamic_tags,
            dynamic_targets: checker.staging.concrete_dynamic_targets,
            tuple_payloads: checker.tuple_payloads.into_local(),
            packed_tuple_payloads: checker.packed_tuple_payloads.into_local(),
            packed_tuple_patterns: checker.packed_tuple_patterns.into_local(),
            rest_pattern_skipped,
            bound_statics: bound.into_iter().collect(),
            static_values: checker.staging.static_values.into_local(),
            body_ty,
        }
    }
}

#[derive(Clone, Default, PartialEq, Eq)]
struct StaticContext {
    values: BTreeMap<DefinitionId, Value>,
    types: BTreeMap<DefinitionId, Ty>,
}

#[derive(Clone, Copy)]
enum Site<'a> {
    Bind(&'a MetaCall),
    Fold(&'a StaticFold),
    TypeCheck(&'a StaticTypeCheck),
    MetaCondition(&'a StaticCondition),
    MetaMatch(&'a StaticMatch),
    Mapped(&'a StaticMapped),
    DynamicMember(&'a StaticDynamicMember),
    GenericWrap(&'a StaticGenericWrap),
    MatchRecur(&'a StaticMatchRecur),
}

impl Site<'_> {
    fn caller(&self) -> &StagingEnv {
        match self {
            Self::Bind(plan) => &plan.caller,
            Self::Fold(plan) => &plan.caller,
            Self::TypeCheck(plan) => &plan.caller,
            Self::MetaCondition(plan) => &plan.caller,
            Self::MetaMatch(plan) => &plan.caller,
            Self::Mapped(plan) => &plan.caller,
            Self::DynamicMember(plan) => &plan.caller,
            Self::GenericWrap(plan) => &plan.caller,
            Self::MatchRecur(plan) => &plan.caller,
        }
    }
}

impl TypedProgram {
    /// Materialize a call's erased parameters in the caller's native specialization.
    pub fn static_arguments(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<BTreeMap<DefinitionId, Value>, Diagnostic> {
        let Some(plan) = self.staging.meta_calls.get(&span) else {
            return Ok(BTreeMap::new());
        };
        if plan.needs_specialization {
            return self
                .static_checker()
                .materialize_meta_call(span, plan, statics, types);
        }
        Ok(plan
            .bindings
            .iter()
            .filter_map(|binding| match (binding.name, &binding.input) {
                (Some(id), StaticInput::Ready(value)) => Some((id, value.clone())),
                _ => None,
            })
            .collect())
    }

    pub fn static_value(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<Option<Value>, Diagnostic> {
        if let Some(value) = self.staging.static_values.get(&span) {
            return Ok(Some(value.clone()));
        }
        if let Some(plan) = self.staging.static_folds.get(&span) {
            let caller = realize(&plan.caller, statics, types);
            let mut checker = self.static_checker();
            let result = checker.evaluate_static(&caller, plan.expr);
            if let Some(diagnostic) = checker.diagnostics.into_iter().next() {
                return Err(diagnostic);
            }
            return result.map(Some).map_err(|failure| failure.diagnostic(span));
        }
        Ok(self.static_condition(span, statics, types).map(Value::Bool))
    }

    pub fn static_condition(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<bool> {
        let condition = self.staging.static_conditions.get(&span)?;
        let caller = realize(&condition.caller, statics, types);
        match self
            .static_checker()
            .evaluate_static(&caller, condition.expression)
        {
            Ok(Value::Bool(value)) => Some(value),
            _ => None,
        }
    }

    /// Select an arm when the subject and the guards needed for selection are static,
    /// returning the arm index, type-pattern bindings (`<let X>`), and evaluated subject value.
    pub fn static_selected_arm_with_bindings(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<(usize, BTreeMap<DefinitionId, Ty>, Value)> {
        let plan = self.staging.static_matches.get(&span)?;
        let env = realize(&plan.caller, statics, types);
        let mut checker = self.static_checker();
        let value = checker.evaluate_static(&env, plan.expression).ok()?;
        for (index, (pattern, guard)) in plan.arms.iter().enumerate() {
            let mut local = env.clone();
            let mut bindings = Default::default();
            if !checker
                .value_pattern(&mut local, *pattern, &value, &mut bindings)
                .ok()?
            {
                continue;
            }
            if let Some(guard) = guard
                && !checker
                    .evaluate_condition_with_bindings(&mut local, guard, &mut bindings)
                    .ok()?
            {
                continue;
            }
            let bound_types = local
                .generics
                .values
                .iter()
                .filter_map(|(&id, gv)| match gv {
                    GenericValue::Type(ty) if !env.generics.values.contains_key(&id) => {
                        Some((id, ty.clone()))
                    }
                    _ => None,
                })
                .collect();
            return Some((index, bound_types, value));
        }
        None
    }

    pub fn eval_mapped_record_items(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<Vec<(String, Value)>, Diagnostic> {
        if let Some(plan) = self.staging.static_mapped.get(&span)
            && let MappedKind::Record { key: key_expr } = plan.kind
        {
            let caller = realize_override(&plan.caller, statics, types);
            let mut checker = self.static_checker();
            let items = checker
                .eval_static_iterable_raw(&caller, plan.iterable, span)
                .map_err(|failure| failure.diagnostic(span))?;
            let key_span = checker.ast(caller.ctx.file).expr(key_expr).span;
            let mut seen = HashSet::new();
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                let mut local = caller.clone();
                local.ctx.phase = Phase::MetaValue;
                checker.map_static_bindings(&mut local, plan.pattern, &item);
                let key_val = checker
                    .evaluate_static(&local, key_expr)
                    .map_err(|failure| failure.diagnostic(key_span))?;
                let Value::Str(key) = key_val else {
                    return Err(Diagnostic::error(
                        Code::E0341,
                        key_span,
                        "mapped record key must evaluate to 'str'",
                    ));
                };
                if lang_syntax::lexer::word_kind(&key) != Some(lang_syntax::lexer::Word::Value) {
                    return Err(Diagnostic::error(
                        Code::E0815,
                        key_span,
                        "mapped record key is not a valid field label",
                    ));
                }
                if !seen.insert(key.clone()) {
                    return Err(Diagnostic::error(
                        Code::E0210,
                        key_span,
                        "duplicate mapped record field",
                    ));
                }
                out.push((key, item));
            }
            return Ok(out);
        }
        if let Some(entries) = self.staging.concrete_mapped_records.get(&span) {
            return Ok(entries.clone());
        }
        Err(Diagnostic::error(
            Code::E0814,
            span,
            "unresolved mapped record expression",
        ))
    }

    pub fn eval_mapped_items(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<Vec<Value>, Diagnostic> {
        if let Some(plan) = self.staging.static_mapped.get(&span) {
            match plan.kind {
                MappedKind::Record { .. } => {
                    let entries = self.eval_mapped_record_items(span, statics, types)?;
                    return Ok(entries.into_iter().map(|(_, item)| item).collect());
                }
                MappedKind::Tuple => {
                    let caller = realize_override(&plan.caller, statics, types);
                    let mut checker = self.static_checker();
                    let items = checker
                        .eval_static_iterable_raw(&caller, plan.iterable, span)
                        .map_err(|failure| failure.diagnostic(span))?;
                    if items.len() == 1 {
                        return Err(Diagnostic::error(
                            Code::E0312,
                            span,
                            "single-element tuple is not allowed; mapped tuple produced 1 element",
                        ));
                    }
                    return Ok(items);
                }
                MappedKind::MetaRecur => {
                    let caller = realize_override(&plan.caller, statics, types);
                    let mut checker = self.static_checker();
                    return checker
                        .eval_static_iterable_raw(&caller, plan.iterable, span)
                        .map_err(|failure| failure.diagnostic(span));
                }
            }
        }
        if let Some(plan) = self.staging.static_match_recurs.get(&span) {
            let caller = realize_override(&plan.caller, statics, types);
            let mut checker = self.static_checker();
            return checker
                .eval_static_iterable_raw(&caller, plan.iterable, span)
                .map_err(|failure| failure.diagnostic(span));
        }
        if let Some(items) = self.staging.concrete_mapped.get(&span) {
            return Ok(items.clone());
        }
        Err(Diagnostic::error(
            Code::E0814,
            span,
            "unresolved mapped expression",
        ))
    }

    pub fn eval_dynamic_tag(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<String, Diagnostic> {
        if let Some(plan) = self.staging.static_dynamic_members.get(&span) {
            let mut caller = realize_override(&plan.caller, statics, types);
            caller.ctx.phase = Phase::MetaValue;
            let mut checker = self.static_checker();
            let val = checker
                .evaluate_static(&caller, plan.tag)
                .map_err(|failure| failure.diagnostic(span))?;
            return match val {
                Value::Str(tag) => Ok(tag),
                _ => Err(Diagnostic::error(
                    Code::E0301,
                    span,
                    "dynamic member selector must evaluate to str",
                )),
            };
        }
        if let Some(tag) = self.staging.concrete_dynamic_tags.get(&span) {
            return Ok(tag.clone());
        }
        Err(Diagnostic::error(
            Code::E0814,
            span,
            "unresolved dynamic member selector",
        ))
    }

    pub fn eval_dynamic_variant_info(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<(String, usize), Diagnostic> {
        let tag = self.eval_dynamic_tag(span, statics, types)?;
        let Some(plan) = self.staging.static_dynamic_members.get(&span) else {
            return Ok((tag, 0));
        };
        let mut caller = realize_override(&plan.caller, statics, types);
        let mut checker = self.static_checker();
        let variant = self
            .hir
            .sum_selector(plan.path.span, caller.effective_scope(), &tag);
        let tag = variant.map_or(tag, |(_, name)| name.to_owned());
        let expected = self
            .types
            .get(&span)
            .map(|ty| self.specialize_ty(ty, statics, types));
        let ty = if let Some(pending) = &plan.pending {
            plan.check_selection(pending, &mut checker, &mut caller, span, expected.as_ref())?
        } else if let Some(def_id) = checker.resolve(plan.path.span)
            && checker.hir.definition(def_id).kind == lang_hir::DefinitionKind::Generic
        {
            match caller.generics.values.get(&def_id) {
                Some(GenericValue::Type(t)) => checker.normalize(t),
                _ => Ty::Unknown,
            }
        } else {
            checker.selected_sum_type(
                &mut caller,
                &plan.path,
                variant.map(|(id, _)| id),
                expected.as_ref(),
            )
        };
        let Ty::Adt(adt) = checker.normalize(&ty) else {
            return Err(Diagnostic::error(
                Code::E0301,
                span,
                "dynamic variant requires a sum type",
            ));
        };
        if !checker.is_fully_accessible_in(&adt, caller.effective_scope()) {
            return Err(Diagnostic::error(
                Code::E0308,
                span,
                "sum variants are sealed",
            ));
        }
        let variants = checker.sum_variants(&adt);
        let Some(payload) = variants.get(&tag) else {
            return Err(Diagnostic::error(
                Code::E0336,
                span,
                format!("unknown sum variant {tag}"),
            ));
        };
        Ok((tag, payload.len()))
    }

    /// A definition checked before its meta arguments are known must
    /// satisfy its contract for every callable the selector can denote.
    pub fn pending_function_targets(&self, span: Span) -> Vec<DefinitionId> {
        use lang_hir::{DefinitionKind, Resolution};
        let Some(plan) = self.staging.static_dynamic_members.get(&span) else {
            return Vec::new();
        };
        let Some(pending) = &plan.pending else {
            return Vec::new();
        };
        let scope = match self.hir.resolve(plan.path.span) {
            Some(Resolution::Module(s) | Resolution::TypeAndModule(_, s)) => s,
            Some(Resolution::Definition(id))
                if let DefinitionKind::Namespace(s) = self.hir.definition(id).kind =>
            {
                s
            }
            _ => return Vec::new(),
        };
        let caller = plan.caller.ctx.effective_scope();
        let mut targets: Vec<_> = self
            .hir
            .qualified_entries(scope, caller)
            .into_iter()
            .filter_map(|(_, res, vis)| {
                let id = res.definition()?;
                if !matches!(
                    self.hir.definition(id).kind,
                    DefinitionKind::Function | DefinitionKind::Primitive(_)
                ) || !self.hir.is_visible(scope, caller, vis)
                {
                    return None;
                }
                if let Some(args) = &pending.arguments
                    && let Some(sig) = self.callables.get(&id)
                    && (args.len() > sig.parameters.len()
                        || args.len() < sig.parameters.iter().filter(|p| !p.optional).count())
                {
                    return None;
                }
                Some(id)
            })
            .collect();
        targets.sort_unstable();
        targets.dedup();
        targets
    }

    pub fn eval_dynamic_target(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<Option<DefinitionId>, Diagnostic> {
        let Some(plan) = self.staging.static_dynamic_members.get(&span) else {
            return Ok(self.staging.concrete_dynamic_targets.get(&span).copied());
        };
        let namespace_scope = match self.hir.resolve(plan.path.span) {
            Some(
                lang_hir::Resolution::Module(scope) | lang_hir::Resolution::TypeAndModule(_, scope),
            ) => Some(scope),
            Some(lang_hir::Resolution::Definition(def_id)) => {
                match self.hir.definition(def_id).kind {
                    lang_hir::DefinitionKind::Namespace(scope) => Some(scope),
                    _ => None,
                }
            }
            _ => None,
        };
        let Some(target_scope) = namespace_scope else {
            return Ok(None);
        };
        let member_name = self.eval_dynamic_tag(span, statics, types)?;
        let caller = realize_override(&plan.caller, statics, types);
        if self
            .hir
            .sum_selector(plan.path.span, caller.effective_scope(), &member_name)
            .is_some()
        {
            return Ok(None);
        }
        let found = self
            .hir
            .qualified_entries(target_scope, caller.effective_scope())
            .into_iter()
            .find_map(|(name, res, vis)| {
                if name == member_name {
                    res.definition().map(|id| (id, vis))
                } else {
                    None
                }
            });
        let Some((member_id, vis)) = found else {
            return Err(Diagnostic::error(
                Code::E0209,
                span,
                format!("unknown member '{member_name}'"),
            ));
        };
        if !self
            .hir
            .is_visible(target_scope, caller.effective_scope(), vis)
        {
            return Err(Diagnostic::error(
                Code::E0201,
                span,
                format!("member '{member_name}' is not visible in this scope"),
            ));
        }
        Ok(Some(member_id))
    }

    pub fn specialize_mapped_iteration(
        &self,
        span: Span,
        item: &Value,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> MappedIterationOverlay {
        let Some(plan) = self.staging.static_mapped.get(&span) else {
            return MappedIterationOverlay::default();
        };
        let mut env = realize_override(&plan.caller, statics, types);
        let mut checker = self.static_checker();
        let mut bound = HashMap::new();
        let _ = checker.value_pattern(&mut env, plan.pattern, item, &mut bound);
        for (&def_id, val) in &bound {
            env.generics_mut()
                .values
                .insert(def_id, GenericValue::Data(val.clone()));
            let val_ty = Ty::literal_base(val);
            if val_ty != Ty::Unknown {
                checker.bindings.insert(def_id, val_ty);
            }
        }
        // Clear per-span caches in the body before re-checking so this iteration's results win.
        let body_ty = match plan.kind {
            MappedKind::Record { .. } | MappedKind::Tuple => {
                let raw = checker.expr(&mut env, plan.body, None);
                checker.finalize(&raw)
            }
            MappedKind::MetaRecur => {
                let raw = checker.expect(&mut env, plan.body, &Ty::Unit);
                checker.finalize(&raw)
            }
        };
        MappedIterationOverlay::finish(checker, bound, Some(body_ty))
    }

    pub fn specialize_match_recur_item(
        &self,
        span: Span,
        item: &Value,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<MappedIterationOverlay, Diagnostic> {
        let Some(plan) = self.staging.static_match_recurs.get(&span) else {
            return Ok(MappedIterationOverlay::default());
        };
        let mut env = realize_override(&plan.caller, statics, types);
        let mut checker = self.static_checker();
        let mut bound = HashMap::new();
        let _ = checker.value_pattern(&mut env, plan.pattern, item, &mut bound);
        for (&def_id, val) in &bound {
            env.generics_mut()
                .values
                .insert(def_id, GenericValue::Data(val.clone()));
            let val_ty = Ty::literal_base(val);
            if val_ty != Ty::Unknown {
                checker.bindings.insert(def_id, val_ty);
            }
            checker.staging.meta_parameters.insert(def_id);
        }
        let val_span = checker.ast(env.ctx.file).expr(plan.value).span;
        let raw_ty = self
            .types
            .get(&val_span)
            .cloned()
            .map(|t| t.specialize(types))
            .unwrap_or(Ty::Unknown);
        let input_ty = checker.normalize(&raw_ty);
        checker.check_match_arms_for_staging(
            &mut env,
            &plan.arms,
            plan.match_mode,
            plan.value,
            &input_ty,
            plan.match_span,
        );
        if let Some(err) = std::mem::take(&mut checker.diagnostics)
            .into_iter()
            .find(|d| d.severity == lang_source::diag::Severity::Error)
        {
            return Err(err);
        }
        Ok(MappedIterationOverlay::finish(checker, bound, None))
    }

    /// Select an arm when the subject and the guards needed for selection are static.
    pub fn static_selected_arm(
        &self,
        span: Span,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Option<usize> {
        self.static_selected_arm_with_bindings(span, statics, types)
            .map(|(index, _, _)| index)
    }

    fn resolve_gates(
        &self,
        gates: &[StaticGate],
        context: &StaticContext,
    ) -> Option<StaticContext> {
        let mut resolved = context.clone();
        for &gate in gates {
            match gate {
                StaticGate::Condition { span, expected } => {
                    if self
                        .static_condition(span, &resolved.values, &resolved.types)
                        .is_some_and(|actual| actual != expected)
                    {
                        return None;
                    }
                }
                StaticGate::Match { span, expected } => {
                    if let Some((actual, bound_types, _)) = self.static_selected_arm_with_bindings(
                        span,
                        &resolved.values,
                        &resolved.types,
                    ) {
                        if actual != expected {
                            return None;
                        }
                        resolved.types.extend(bound_types);
                    }
                }
            }
        }
        Some(resolved)
    }

    fn callee_context(
        &self,
        callee_scope: lang_hir::ScopeId,
        caller: &StaticContext,
    ) -> StaticContext {
        let mut ancestors = Vec::new();
        let mut cur = Some(callee_scope);
        while let Some(scope) = cur {
            ancestors.push(scope);
            cur = self.hir.scope_parent(scope);
        }
        let values = caller
            .values
            .iter()
            .filter(|&(&id, _)| ancestors.contains(&self.hir.definition(id).scope))
            .map(|(&id, v)| (id, v.clone()))
            .collect();
        let types = caller
            .types
            .iter()
            .filter(|&(&id, _)| ancestors.contains(&self.hir.definition(id).scope))
            .map(|(&id, t)| (id, t.clone()))
            .collect();
        StaticContext { values, types }
    }

    fn validate_static_type_check(
        &self,
        plan: &StaticTypeCheck,
        span: Span,
        context: &StaticContext,
        matches: &mut MatchInstances,
    ) -> Result<(), Diagnostic> {
        use crate::solver::{Atom, Place};
        use num_traits::ToPrimitive;

        let mut caller = realize(&plan.caller, &context.values, &context.types);
        caller.flow.refinements = plan.refinements.clone();
        for (&id, input) in &context.values {
            if let Value::Int(n) = input
                && let Some(c) = n.to_i128()
            {
                caller
                    .flow
                    .refinements
                    .dbm
                    .add_eq(Atom::Val(Place::local(id)), Atom::Zero, c);
            }
        }
        let mut checker = self.static_checker();
        let specialize = |ty: &Ty| self.specialize_ty(ty, &context.values, &context.types);
        match &plan.obligation {
            StaticObligation::MatchCoverage(plan) => {
                caller.fn_ctx = plan.function.clone();
                let input = specialize(&plan.input);
                let expected = plan.expected.as_ref().map(specialize);
                let arms = checker.check_specialized_match(
                    &mut caller,
                    plan,
                    &input,
                    expected.as_ref(),
                    span,
                );
                matches.entry(span).or_default().push(arms);
            }
            StaticObligation::Assignable { actual, expected } => {
                let actual = specialize(actual);
                let expected = specialize(expected);
                if actual.has_computed_type() || expected.has_computed_type() {
                    checker.error(
                        Code::E0814,
                        span,
                        "static type argument requires concrete inputs",
                    );
                } else {
                    checker.require(&caller, span, &actual, &expected);
                }
            }
            StaticObligation::Refined { expr, expected } => {
                let expected =
                    checker.resolve_meta_bounds(specialize(expected), &caller.generics.values);
                if expected.has_computed_type() {
                    checker.error(
                        Code::E0814,
                        span,
                        "static type argument requires concrete inputs",
                    );
                } else {
                    checker.verify_ty_refinements(
                        &mut caller,
                        *expr,
                        &expected,
                        span,
                        "value does not satisfy specialized refinement",
                    );
                }
            }
            StaticObligation::Predicate { id, args, guard } => {
                let mut scratch = caller.flow.refinements.dbm.clone();
                checker.verify_proof_obligation_with_scratch_code(
                    &mut caller,
                    &mut scratch,
                    *id,
                    args,
                    crate::proofs::ProofReport {
                        report_span: span,
                        guard_span: *guard,
                        msg_prefix: "argument does not satisfy static proof",
                        failure_code: Code::E0364,
                    },
                );
            }
        }
        checker
            .diagnostics
            .into_iter()
            .find(|d| d.severity == lang_source::diag::Severity::Error)
            .map_or(Ok(()), Err)
    }

    pub(super) fn validate_specializations(&mut self) -> Result<(), Vec<Diagnostic>> {
        let mut instances = MatchInstances::new();
        let mut sites = BTreeMap::<_, Vec<_>>::new();
        let calls = self
            .staging
            .meta_calls
            .iter()
            .map(|(&span, plan)| (span, Site::Bind(plan)));
        let folds = self
            .staging
            .static_folds
            .iter()
            .map(|(&span, plan)| (span, Site::Fold(plan)));
        let type_checks = self
            .staging
            .static_type_checks
            .iter()
            .map(|(span, plan)| (*span, Site::TypeCheck(plan)));
        let conds = self
            .staging
            .static_conditions
            .iter()
            .filter(|(_, plan)| plan.is_meta)
            .map(|(&span, plan)| (span, Site::MetaCondition(plan)));
        let matches = self
            .staging
            .static_matches
            .iter()
            .map(|(&span, plan)| (span, Site::MetaMatch(plan)));
        let mapped = self
            .staging
            .static_mapped
            .iter()
            .map(|(&span, plan)| (span, Site::Mapped(plan)));
        let dyn_members = self
            .staging
            .static_dynamic_members
            .iter()
            .map(|(&span, plan)| (span, Site::DynamicMember(plan)));
        let generic_wraps = self
            .staging
            .static_generic_wraps
            .iter()
            .map(|(&span, plan)| (span, Site::GenericWrap(plan)));
        let match_recurs = self
            .staging
            .static_match_recurs
            .iter()
            .map(|(&span, plan)| (span, Site::MatchRecur(plan)));
        for (span, site) in calls
            .chain(folds)
            .chain(type_checks)
            .chain(conds)
            .chain(matches)
            .chain(mapped)
            .chain(dyn_members)
            .chain(generic_wraps)
            .chain(match_recurs)
        {
            sites
                .entry(site.caller().staging_owner)
                .or_default()
                .push((span, site));
        }
        for group in sites.values_mut() {
            group.sort_unstable_by_key(|(span, _)| *span);
        }
        let mut visited = BTreeMap::<_, Vec<StaticContext>>::new();
        let mut pending = VecDeque::from([(None, StaticContext::default(), 0)]);
        let mut diagnostics = Vec::new();
        while let Some((owner, context, depth)) = pending.pop_front() {
            for &(span, site) in sites.get(&owner).into_iter().flatten() {
                let Some(site_context) = self.resolve_gates(&site.caller().staging_gates, &context)
                else {
                    continue;
                };
                let result = match site {
                    Site::TypeCheck(plan) => {
                        self.validate_static_type_check(plan, span, &site_context, &mut instances)
                    }
                    Site::Fold(_) => {
                        match self.static_value(span, &site_context.values, &site_context.types) {
                            Ok(_) => Ok(()),
                            Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                            Err(diag) => Err(diag),
                        }
                    }
                    Site::MetaCondition(plan) => {
                        let caller =
                            realize(&plan.caller, &site_context.values, &site_context.types);
                        match self
                            .static_checker()
                            .evaluate_static(&caller, plan.expression)
                        {
                            Ok(_) | Err(Signal::Dependent(_)) => Ok(()),
                            Err(failure) => Err(failure.diagnostic(span)),
                        }
                    }
                    Site::MetaMatch(plan) => {
                        let caller =
                            realize(&plan.caller, &site_context.values, &site_context.types);
                        let mut checker = self.static_checker();
                        match checker.evaluate_static(&caller, plan.expression) {
                            Ok(val) => {
                                let mut outcome = Ok(());
                                for (pattern, guard) in &plan.arms {
                                    let mut local = caller.clone();
                                    let mut bindings = Default::default();
                                    match checker.value_pattern(
                                        &mut local,
                                        *pattern,
                                        &val,
                                        &mut bindings,
                                    ) {
                                        Ok(true) => {}
                                        Ok(false) => continue,
                                        Err(Signal::Dependent(_)) => break,
                                        Err(failure) => {
                                            outcome = Err(failure.diagnostic(span));
                                            break;
                                        }
                                    }
                                    if let Some(guard) = guard {
                                        match checker.evaluate_condition_with_bindings(
                                            &mut local,
                                            guard,
                                            &mut bindings,
                                        ) {
                                            Ok(true) => break,
                                            Ok(false) => continue,
                                            Err(Signal::Dependent(_)) => break,
                                            Err(failure) => {
                                                outcome = Err(failure.diagnostic(span));
                                                break;
                                            }
                                        }
                                    }
                                    break;
                                }
                                outcome
                            }
                            Err(Signal::Dependent(_)) => Ok(()),
                            Err(failure) => Err(failure.diagnostic(span)),
                        }
                    }
                    Site::Mapped(_) => {
                        match self.eval_mapped_items(
                            span,
                            &site_context.values,
                            &site_context.types,
                        ) {
                            Ok(_) => Ok(()),
                            Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                            Err(diag) => Err(diag),
                        }
                    }
                    Site::DynamicMember(plan) => {
                        match self.eval_dynamic_target(
                            span,
                            &site_context.values,
                            &site_context.types,
                        ) {
                            Ok(Some(_)) if let Some(pending) = &plan.pending => {
                                let mut caller = realize_override(
                                    &plan.caller,
                                    &site_context.values,
                                    &site_context.types,
                                );
                                let expected = self.types.get(&span).map(|ty| {
                                    self.specialize_ty(
                                        ty,
                                        &site_context.values,
                                        &site_context.types,
                                    )
                                });
                                plan.check_selection(
                                    pending,
                                    &mut self.static_checker(),
                                    &mut caller,
                                    span,
                                    expected.as_ref(),
                                )
                                .map(|_| ())
                            }
                            Ok(Some(_)) => Ok(()),
                            Ok(None) => match self.eval_dynamic_variant_info(
                                span,
                                &site_context.values,
                                &site_context.types,
                            ) {
                                Ok(_) => Ok(()),
                                Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                                Err(diag) => Err(diag),
                            },
                            Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                            Err(diag) => Err(diag),
                        }
                    }
                    Site::GenericWrap(plan) => {
                        if let Some(ty) = site_context.types.get(&plan.param_id) {
                            let caller = realize_override(
                                &plan.caller,
                                &site_context.values,
                                &site_context.types,
                            );
                            let checker = self.static_checker();
                            let norm = checker.normalize(ty);
                            if let Ty::Adt(adt) = norm {
                                if !checker.is_fully_accessible_in(&adt, caller.effective_scope()) {
                                    Err(Diagnostic::error(
                                        Code::E0308,
                                        plan.span,
                                        "type constructor is sealed",
                                    ))
                                } else if self.has_type_invariants(adt.definition) {
                                    Err(Diagnostic::error(
                                        Code::E0364,
                                        plan.span,
                                        "cannot generically wrap a nominal type with unverified static invariants",
                                    ))
                                } else {
                                    Ok(())
                                }
                            } else {
                                Ok(())
                            }
                        } else {
                            Ok(())
                        }
                    }
                    Site::MatchRecur(_) => {
                        match self.eval_mapped_items(
                            span,
                            &site_context.values,
                            &site_context.types,
                        ) {
                            Ok(items) => {
                                let mut outcome = Ok(());
                                for item in &items {
                                    if let Err(diag) = self.specialize_match_recur_item(
                                        span,
                                        item,
                                        &site_context.values,
                                        &site_context.types,
                                    ) && diag.code != Some(Code::E0814)
                                    {
                                        outcome = Err(diag);
                                        break;
                                    }
                                }
                                outcome
                            }
                            Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                            Err(diag) => Err(diag),
                        }
                    }
                    Site::Bind(plan) => {
                        match self.static_arguments(span, &site_context.values, &site_context.types)
                        {
                            Ok(values) => {
                                let next_owner = Some(plan.target);
                                if sites.contains_key(&next_owner) {
                                    let mut next =
                                        self.callee_context(plan.callee.ctx.scope, &site_context);
                                    next.values.extend(
                                        self.value_arguments(span)
                                            .map(|(id, value)| (id, value.clone())),
                                    );
                                    next.values.extend(values);
                                    if let Some(types) = self.type_arguments.get(&span) {
                                        next.types.extend(types.iter().map(|(&id, ty)| {
                                            (
                                                id,
                                                self.specialize_ty(
                                                    ty,
                                                    &site_context.values,
                                                    &site_context.types,
                                                )
                                                .erase_non_layout_refinements(),
                                            )
                                        }));
                                    }
                                    let has_unresolved = next.types.values().any(|ty| {
                                        ty.has_unresolved_static_type() || matches!(ty, Ty::Unknown)
                                    });
                                    if !has_unresolved {
                                        fn ty_nodes_exceed(
                                            ty: &Ty,
                                            limit: usize,
                                            count: &mut usize,
                                        ) -> bool {
                                            *count += 1;
                                            if *count > limit {
                                                return true;
                                            }
                                            match ty {
                                                Ty::Refined(b, _) | Ty::Set(b) => {
                                                    ty_nodes_exceed(b, limit, count)
                                                }
                                                Ty::Array(m) => {
                                                    ty_nodes_exceed(&m.ty, limit, count)
                                                }
                                                Ty::Map(k, v) => {
                                                    ty_nodes_exceed(k, limit, count)
                                                        || ty_nodes_exceed(&v.ty, limit, count)
                                                }
                                                Ty::Tuple(ms) => ms
                                                    .iter()
                                                    .any(|m| ty_nodes_exceed(&m.ty, limit, count)),
                                                Ty::Record(fs, _) => fs
                                                    .values()
                                                    .any(|m| ty_nodes_exceed(&m.ty, limit, count)),
                                                Ty::Adt(a) => {
                                                    a.arguments.iter().any(|arg| match arg {
                                                        GenericValue::Type(t) => {
                                                            ty_nodes_exceed(t, limit, count)
                                                        }
                                                        _ => false,
                                                    })
                                                }
                                                Ty::Callable(c) => {
                                                    c.parameters.iter().any(|p| {
                                                        ty_nodes_exceed(&p.ty, limit, count)
                                                    }) || ty_nodes_exceed(&c.result, limit, count)
                                                }
                                                Ty::TypeValue(Some(t)) => {
                                                    ty_nodes_exceed(t, limit, count)
                                                }
                                                _ => false,
                                            }
                                        }
                                        let instances = visited.entry(next_owner).or_default();
                                        if !instances.contains(&next) {
                                            let poly_type_too_large = depth > 0
                                                && next
                                                    .types
                                                    .values()
                                                    .any(|t| ty_nodes_exceed(t, 256, &mut 0));
                                            if poly_type_too_large {
                                                Err(Diagnostic::error(
                                                    Code::E0819,
                                                    span,
                                                    "monomorphization depth limit exceeded (possible infinite polymorphic recursion)",
                                                ))
                                            } else if depth >= self.staging.static_budget {
                                                Err(Diagnostic::error(
                                                    Code::E0811,
                                                    span,
                                                    "static specialization exceeded the evaluation budget",
                                                ))
                                            } else {
                                                instances.push(next.clone());
                                                pending.push_back((next_owner, next, depth + 1));
                                                Ok(())
                                            }
                                        } else {
                                            Ok(())
                                        }
                                    } else {
                                        Ok(())
                                    }
                                } else {
                                    Ok(())
                                }
                            }
                            Err(diag) if diag.code == Some(Code::E0814) => Ok(()),
                            Err(diag) => Err(diag),
                        }
                    }
                };
                if let Err(diagnostic) = result
                    && !diagnostics.iter().any(|existing: &Diagnostic| {
                        existing.code == diagnostic.code && existing.primary == diagnostic.primary
                    })
                {
                    diagnostics.push(diagnostic);
                }
            }
        }
        self.staging.specialized_match_arms = instances;
        if diagnostics.is_empty() {
            Ok(())
        } else {
            Err(diagnostics)
        }
    }

    fn static_checker(&self) -> Checker<'_> {
        Checker::for_static_evaluation(self)
    }
}

impl Checker<'_> {
    pub(crate) fn stage_type_check(&mut self, env: &Env, span: Span, obligation: StaticObligation) {
        if env.flags.shadow {
            return;
        }
        self.staging.static_type_checks.push((
            span,
            StaticTypeCheck {
                caller: StagingEnv::from_env(env),
                refinements: env.flow.refinements.clone(),
                obligation,
            },
        ));
    }

    pub(super) fn stage_condition(
        &mut self,
        caller: &Env,
        expression: ExprId,
        is_meta: bool,
    ) -> Option<Span> {
        if caller.flags.shadow || (!is_meta && caller.ctx.phase != Phase::Runtime) {
            return None;
        }
        let span = self.ast(caller.ctx.file).expr(expression).span;
        let mut staged = StagingEnv::from_env(caller);
        if is_meta {
            staged.ctx.phase = Phase::MetaValue;
        }
        self.staging.static_conditions.insert(
            span,
            StaticCondition {
                caller: staged,
                expression,
                is_meta,
            },
        );
        Some(span)
    }

    pub(super) fn stage_match(
        &mut self,
        env: &Env,
        span: Span,
        expression: ExprId,
        arms: &[MatchArm],
    ) -> bool {
        if env.flags.shadow || env.ctx.phase != Phase::Runtime {
            return false;
        }
        let mut staged = StagingEnv::from_env(env);
        staged.ctx.phase = Phase::MetaValue;
        self.staging.static_matches.insert(
            span,
            StaticMatch {
                caller: staged,
                expression,
                arms: arms
                    .iter()
                    .filter_map(|arm| {
                        arm.as_case()
                            .map(|(pattern, guard, _)| (pattern, guard.cloned()))
                    })
                    .collect(),
            },
        );
        true
    }

    pub(super) fn materialize_meta_call(
        &mut self,
        span: Span,
        plan: &MetaCall,
        statics: &BTreeMap<DefinitionId, Value>,
        types: &BTreeMap<DefinitionId, Ty>,
    ) -> Result<BTreeMap<DefinitionId, Value>, Diagnostic> {
        let mut caller = realize(&plan.caller, statics, types);
        caller.ctx.phase = Phase::MetaValue;
        let mut callee = realize(&plan.callee, statics, types);
        callee.ctx.phase = Phase::MetaValue;
        let mut supplied: Vec<_> = plan
            .bindings
            .iter()
            .enumerate()
            .filter_map(|(index, binding)| {
                if let StaticInput::Supplied(expression) = binding.input {
                    Some((index, expression))
                } else {
                    None
                }
            })
            .collect();
        supplied.sort_unstable_by_key(|&(_, expression)| {
            self.ast(caller.ctx.file).expr(expression).span
        });
        let mut arguments = BTreeMap::new();
        for (index, expression) in supplied {
            let value = self
                .evaluate_static(&caller, expression)
                .map_err(|failure| failure.diagnostic(span))?;
            arguments.insert(index, value);
        }
        let mut values = BTreeMap::new();
        let mut guards = Vec::new();
        for (index, binding) in plan.bindings.iter().enumerate() {
            let input = match &binding.input {
                StaticInput::Ready(value) => value.clone(),
                StaticInput::Supplied(_) => arguments
                    .remove(&index)
                    .unwrap_or_else(|| lang_source::ice!("evaluated static call input is missing")),
                StaticInput::Default(expr) => self
                    .evaluate_static(&callee, *expr)
                    .map_err(|failure| failure.diagnostic(span))?,
            };
            if let Some(id) = binding.name {
                callee
                    .generics_mut()
                    .values
                    .insert(id, GenericValue::Data(input.clone()));
                values.insert(id, input.clone());
            }
            if let Some(ty) = &binding.domain {
                self.check_static_int_domain(ty, &input, span);
            }
            if !binding.guards.is_empty() {
                guards.push((&binding.guards, input));
            }
        }
        for (checks, input) in guards {
            self.check_meta_input(&mut callee, checks, &input, span);
        }
        if let Some(diagnostic) = self.diagnostics.first() {
            return Err(diagnostic.clone());
        }
        Ok(values)
    }

    /// Compare arbitrary-precision inputs without narrowing them to the
    /// solver's finite coefficient type.
    pub(crate) fn check_static_int_domain(&mut self, ty: &Ty, value: &Value, span: Span) {
        use crate::{BoundExpr::Const, TypeRefinement::IntRange};
        let Value::Int(n) = value else { return };
        let Ty::Refined(_, refs) = ty else { return };
        for r in refs {
            let IntRange { lo, hi, inclusive } = r else {
                continue;
            };
            if matches!(lo, Some(Const(c)) if *n < (*c).into())
                || matches!(hi, Some(Const(c)) if *n > (*c).into() || (!inclusive && *n == (*c).into()))
            {
                self.error(
                    Code::E0364,
                    span,
                    format!(
                        "static argument does not satisfy '{}'",
                        ty.display(self.hir)
                    ),
                );
                break;
            }
        }
    }

    pub(super) fn check_meta_input(
        &mut self,
        env: &mut Env,
        guards: &[lang_syntax::syntax::Path],
        input: &Value,
        span: Span,
    ) {
        let skip = self.count_leading_type_pipe_guards(guards);
        let input_gv = GenericValue::Data(input.clone());
        for guard in guards.get(skip..).unwrap_or(&[]) {
            self.apply_static_check(env, guard, &input_gv, span);
        }
    }
}

/// Apply lexical caller arguments to the recorded type environment. The callee's
/// generic substitutions can refer to type parameters of the enclosing specialization.
fn realize(
    template: &StagingEnv,
    statics: &BTreeMap<DefinitionId, Value>,
    types: &BTreeMap<DefinitionId, Ty>,
) -> Env {
    let mut env = template.to_env();
    env.flags.require_concrete_types = true;
    env.generics_mut().values = types
        .iter()
        .map(|(&id, ty)| (id, GenericValue::Type(ty.clone())))
        .chain(
            statics
                .iter()
                .map(|(&id, value)| (id, GenericValue::Data(value.clone()))),
        )
        .chain(template.generics.values.iter().map(|(&id, argument)| {
            let argument = match argument {
                GenericValue::Type(ty) => GenericValue::Type(ty.specialize(types)),
                value => value.clone(),
            };
            (id, argument)
        }))
        .collect();
    env
}

/// Like `realize`, but explicit `types` and `statics` (e.g. mapped iteration bindings) override
/// any pre-existing template entries.
fn realize_override(
    template: &StagingEnv,
    statics: &BTreeMap<DefinitionId, Value>,
    types: &BTreeMap<DefinitionId, Ty>,
) -> Env {
    let mut env = template.to_env();
    env.flags.require_concrete_types = true;
    env.generics_mut().values = template
        .generics
        .values
        .iter()
        .map(|(&id, argument)| {
            let argument = match argument {
                GenericValue::Type(ty) => GenericValue::Type(ty.specialize(types)),
                value => value.clone(),
            };
            (id, argument)
        })
        .chain(
            types
                .iter()
                .map(|(&id, ty)| (id, GenericValue::Type(ty.clone()))),
        )
        .chain(
            statics
                .iter()
                .map(|(&id, value)| (id, GenericValue::Data(value.clone()))),
        )
        .collect();
    env
}

impl Signal {
    pub(super) fn diagnostic(self, root: Span) -> Diagnostic {
        match self {
            Signal::Error(code, span, message) => Diagnostic::error(code, span, message),
            Signal::CompileError {
                code,
                span,
                message,
            } => Diagnostic::error(code, span, message),
            Signal::Dependent(span) => Diagnostic::error(
                Code::E0814,
                span,
                "compile-time parameter has no concrete argument in this specialization",
            ),
            _ => Diagnostic::error(
                Code::E0814,
                root,
                "control transfer has no static evaluation target",
            ),
        }
    }
}
