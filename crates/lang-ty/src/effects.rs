use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{ForbiddenBehavior, GenericArg, Path, RepVisibility, StmtKind};

use super::{
    GenericValue, Ty, Value,
    check::{Checker, Env, path_name, substitute},
    render,
};

#[derive(Clone)]
pub struct Instance {
    pub definition: DefinitionId,
    pub(crate) arguments: Vec<GenericValue>,
    pub(crate) bindings: HashMap<DefinitionId, GenericValue>,
}

impl Instance {
    pub(crate) fn native_label(&self, hir: &Program, types: &BTreeMap<DefinitionId, Ty>) -> String {
        if types.is_empty() {
            return label(hir, self.definition, &self.arguments);
        }
        let bindings = types
            .iter()
            .map(|(&id, ty)| (id, GenericValue::Type(ty.clone())))
            .collect();
        let arguments = self
            .arguments
            .iter()
            .map(|arg| match arg {
                GenericValue::Type(ty) => GenericValue::Type(substitute(ty, &bindings)),
                GenericValue::Data(Value::Type(ty)) => {
                    GenericValue::Data(Value::Type(Box::new(substitute(ty, &bindings))))
                }
                value => value.clone(),
            })
            .collect::<Vec<_>>();
        label(hir, self.definition, &arguments)
    }
}

fn label(hir: &Program, definition: DefinitionId, arguments: &[GenericValue]) -> String {
    let identity = hir.effect_label(definition);
    if arguments.is_empty() {
        return identity;
    }
    let args = arguments
        .iter()
        .map(|argument| match argument {
            GenericValue::Type(ty) => ty.qualified_display(hir).to_string(),
            GenericValue::Data(Value::Type(ty)) => format!("<{}>", ty.qualified_display(hir)),
            GenericValue::Data(data) => render(data),
            GenericValue::Effects(row) => {
                let mut parts: Vec<String> = row.concrete.iter().map(|e| format!("@{e}")).collect();
                for &v in &row.vars {
                    parts.push(format!("@{}", hir.definition(v).name.value));
                }
                if row.open {
                    parts.push("@".into());
                }
                if parts.is_empty() {
                    "@()".into()
                } else {
                    parts.join(" ")
                }
            }
        })
        .collect::<Vec<_>>();
    format!("{identity}<{}>", args.join(", "))
}

impl Checker<'_> {
    pub(super) fn effect_definition(&self, label: &str) -> Option<DefinitionId> {
        self.effects
            .effect_instances
            .get(label)
            .map(|instance| instance.definition)
            .or_else(|| self.hir.effect_by_label(label))
    }

    pub(crate) fn check_effect_rep_accessible(
        &mut self,
        env: &Env,
        eff_def: DefinitionId,
        span: Span,
    ) -> bool {
        if self
            .hir
            .is_effect_rep_accessible(eff_def, env.effective_scope())
        {
            return true;
        }
        let name = &self.hir.definition(eff_def).name.value;
        let vis = match self.hir.effect_rep_vis(eff_def) {
            RepVisibility::Sub => "sub",
            RepVisibility::Package => "package",
            RepVisibility::Transparent => "scope",
        };
        self.error(
            Code::E0308,
            span,
            format!("effect '{name}' is sealed and cannot be handled or reflected outside its defining {vis}"),
        );
        false
    }

    /// Expands a `with Target = rec` or `Meta::eff_ops(Target)` path (`Effect` or `EffectAlias`)
    /// into deduplicated leaf concrete effect instances, checking `E0308` visibility on every leaf
    /// and rejecting non-user-effect atoms (`io`, implicit behaviors, effect row params).
    pub(crate) fn expand_effect_target_leaves(
        &mut self,
        env: &mut Env,
        path: &Path,
        use_span: Span,
        for_handler: bool,
    ) -> Vec<(DefinitionId, String, Instance)> {
        let mut out = Vec::new();
        let mut seen_labels = HashSet::new();
        let mut active_aliases = HashSet::new();
        self.expand_effect_target_leaves_inner(
            env,
            path,
            use_span,
            for_handler,
            &mut active_aliases,
            &mut seen_labels,
            &mut out,
        );
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_effect_target_leaves_inner(
        &mut self,
        env: &mut Env,
        path: &Path,
        use_span: Span,
        for_handler: bool,
        active_aliases: &mut HashSet<DefinitionId>,
        seen_labels: &mut HashSet<String>,
        out: &mut Vec<(DefinitionId, String, Instance)>,
    ) {
        if let [seg] = path.segments.as_slice()
            && seg.arguments.is_empty()
            && (seg.name.value == "io"
                || seg.name.value == "all"
                || ForbiddenBehavior::from_name(&seg.name.value).is_some())
        {
            let code = if for_handler {
                Code::E0620
            } else {
                Code::E0818
            };
            self.error(
                code,
                use_span,
                if for_handler {
                    format!(
                        "effect alias includes '{}' which cannot be handled by 'with'",
                        seg.name.value
                    )
                } else {
                    format!(
                        "Meta::eff_ops target includes non-user-effect '{}'",
                        seg.name.value
                    )
                },
            );
            return;
        }
        let Some(id) = self.resolve(path.span) else {
            return;
        };
        match self.hir.definition(id).kind {
            DefinitionKind::Effect(_) => {
                let _ = self.check_effect_rep_accessible(env, id, use_span);
                let eff_label = self.effect_label(env, path);
                if seen_labels.insert(eff_label.clone()) {
                    let inst = self
                        .effects
                        .effect_instances
                        .get(&eff_label)
                        .cloned()
                        .unwrap_or_else(|| Instance {
                            definition: id,
                            arguments: Vec::new(),
                            bindings: HashMap::new(),
                        });
                    out.push((id, eff_label, inst));
                }
            }
            DefinitionKind::EffectAlias => {
                if !active_aliases.insert(id) {
                    return;
                }
                let def = self.hir.definition(id);
                if let Some(stmt) = def.stmt
                    && let StmtKind::EffectAlias {
                        generics, items, ..
                    } = &self.ast(def.name.span.file).stmt(stmt).value.kind
                {
                    let generics = generics.clone();
                    let items = items.clone();
                    let args = path
                        .segments
                        .last()
                        .map_or(&[][..], |seg| seg.arguments.as_slice());
                    let (_, mut local) = self.type_arguments(env, id, &generics, args, use_span);
                    // Preserve caller visibility scope when checking sealed leaves.
                    local.ctx.caller_scope = Some(env.effective_scope());
                    for item in &items {
                        self.expand_effect_target_leaves_inner(
                            &mut local,
                            item,
                            use_span,
                            for_handler,
                            active_aliases,
                            seen_labels,
                            out,
                        );
                    }
                }
                active_aliases.remove(&id);
            }
            _ => {
                let code = if for_handler {
                    Code::E0620
                } else {
                    Code::E0818
                };
                self.error(
                    code,
                    use_span,
                    if for_handler {
                        "handler target must be a concrete user effect or alias of user effects"
                    } else {
                        "Meta::eff_ops target must be a declared user effect or alias of user effects"
                    },
                );
            }
        }
    }

    pub(super) fn effect_label(&mut self, env: &mut Env, path: &Path) -> String {
        if let Some(effect) = self.resolve(path.span)
            && matches!(self.hir.definition(effect).kind, DefinitionKind::Effect(_))
        {
            let args = path
                .segments
                .last()
                .map_or(&[][..], |part| part.arguments.as_slice());
            self.effect_arguments(env, effect, args, path.span)
        } else {
            path_name(path)
        }
    }

    pub(super) fn effect_covers(&self, covering: &str, actual: &str) -> bool {
        covering == actual
    }

    pub(super) fn operation_instance(
        &mut self,
        env: &mut Env,
        operation: DefinitionId,
        path: &Path,
    ) -> HashMap<DefinitionId, GenericValue> {
        let Some(owner) = self.hir.operation_effect(operation) else {
            return HashMap::new();
        };
        let qualified = path.segments.iter().rev().find_map(|part| {
            let effect = self.resolve(part.name.span)?;
            matches!(self.hir.definition(effect).kind, DefinitionKind::Effect(_))
                .then_some((effect, part.arguments.as_slice()))
        });
        let (qualified, args) = qualified.unwrap_or((owner, &[]));
        let selected = self.effect_arguments(env, qualified, args, path.span);
        let instance = self.effects.effect_instances.get(&selected).cloned();
        self.effects.operation_effects.insert(path.span, selected);
        let Some(instance) = instance else {
            return HashMap::new();
        };
        let bindings = instance.bindings.clone();
        self.effects.operation_instances.insert(path.span, instance);
        bindings
    }

    fn effect_arguments(
        &mut self,
        env: &mut Env,
        effect: DefinitionId,
        arguments: &[GenericArg],
        span: Span,
    ) -> String {
        let def = self.hir.definition(effect);
        let Some(stmt) = def.stmt else {
            return self.hir.effect_label(effect);
        };
        let StmtKind::Effect { generics, .. } = &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return self.hir.effect_label(effect);
        };
        let (arguments, local) = self.type_arguments(env, effect, generics, arguments, span);
        let arguments: Vec<_> = arguments
            .into_iter()
            .map(|argument| match argument {
                GenericValue::Type(ty) => GenericValue::Type(self.normalize(&ty)),
                argument => argument,
            })
            .collect();
        let label = label(self.hir, effect, &arguments);
        self.record_effect_instance(
            label.clone(),
            Instance {
                definition: effect,
                arguments,
                bindings: local.generics.values.clone(),
            },
        );
        label
    }

    fn record_effect_instance(&mut self, label: String, inst: Instance) {
        let variants = self
            .effects
            .effect_instance_variants
            .entry(label.clone())
            .or_default();
        if !variants
            .iter()
            .any(|v| v.definition == inst.definition && v.arguments == inst.arguments)
        {
            variants.push(inst.clone());
        }
        self.effects.effect_instances.insert(label, inst);
    }

    /// Resolves `Meta::ops(<@Eff>)` / `<Eff::["op"]>` effect targets (`Effect` or `EffectAlias`)
    /// to deduplicated leaf `Effect` definitions, enforcing `E0308` on sealed leaves and `E0301`
    /// on non-user-effect atoms (`io`/behaviors).
    pub(crate) fn eval_effect_leaves_by_id(
        &self,
        caller_scope: lang_hir::ScopeId,
        id: DefinitionId,
        span: Span,
    ) -> Result<Vec<DefinitionId>, crate::eval::Signal> {
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut active = HashSet::new();
        self.eval_effect_leaves_by_id_inner(
            caller_scope,
            id,
            span,
            &mut active,
            &mut seen,
            &mut out,
        )?;
        Ok(out)
    }

    fn eval_effect_leaves_by_id_inner(
        &self,
        caller_scope: lang_hir::ScopeId,
        id: DefinitionId,
        span: Span,
        active: &mut HashSet<DefinitionId>,
        seen: &mut HashSet<DefinitionId>,
        out: &mut Vec<DefinitionId>,
    ) -> Result<(), crate::eval::Signal> {
        match self.hir.definition(id).kind {
            DefinitionKind::Effect(_) => {
                if !self.hir.is_effect_rep_accessible(id, caller_scope) {
                    return Err(crate::eval::Signal::Error(
                        Code::E0308,
                        span,
                        "effect is sealed and cannot be reflected outside its defining visibility",
                    ));
                }
                if seen.insert(id) {
                    out.push(id);
                }
                Ok(())
            }
            DefinitionKind::EffectAlias => {
                if !active.insert(id) {
                    return Ok(());
                }
                let def = self.hir.definition(id);
                if let Some(stmt) = def.stmt
                    && let StmtKind::EffectAlias { items, .. } =
                        &self.ast(def.name.span.file).stmt(stmt).value.kind
                {
                    for item in items {
                        self.eval_effect_target_leaves_inner(
                            caller_scope,
                            item,
                            span,
                            active,
                            seen,
                            out,
                        )?;
                    }
                }
                active.remove(&id);
                Ok(())
            }
            _ => Err(crate::eval::Signal::Error(
                Code::E0818,
                span,
                "Meta::ops requires a declared effect or effect alias target",
            )),
        }
    }

    fn eval_effect_target_leaves_inner(
        &self,
        caller_scope: lang_hir::ScopeId,
        path: &Path,
        span: Span,
        active: &mut HashSet<DefinitionId>,
        seen: &mut HashSet<DefinitionId>,
        out: &mut Vec<DefinitionId>,
    ) -> Result<(), crate::eval::Signal> {
        if let [seg] = path.segments.as_slice()
            && seg.arguments.is_empty()
            && (seg.name.value == "io"
                || seg.name.value == "all"
                || ForbiddenBehavior::from_name(&seg.name.value).is_some())
        {
            return Err(crate::eval::Signal::Error(
                Code::E0818,
                span,
                "Meta::ops target includes a non-user effect or behavior",
            ));
        }
        let Some(id) = self.resolve(path.span) else {
            return Err(crate::eval::Signal::Error(
                Code::E0818,
                span,
                "Meta::ops requires a declared effect or effect alias target",
            ));
        };
        self.eval_effect_leaves_by_id_inner(caller_scope, id, span, active, seen, out)
    }

    pub(crate) fn expand_effect_paths(
        &mut self,
        env: &mut Env,
        paths: &[Path],
        allow_all: bool,
        allow_behaviors: bool,
    ) -> (
        super::EffectRow,
        Vec<(lang_syntax::syntax::ForbiddenBehavior, Span)>,
        Option<Span>,
    ) {
        self.expand_effect_paths_inner(env, paths, allow_all, allow_behaviors, false)
    }

    pub(crate) fn expand_effect_paths_recording(
        &mut self,
        env: &mut Env,
        paths: &[Path],
        allow_all: bool,
        allow_behaviors: bool,
    ) -> (
        super::EffectRow,
        Vec<(lang_syntax::syntax::ForbiddenBehavior, Span)>,
        Option<Span>,
    ) {
        self.expand_effect_paths_inner(env, paths, allow_all, allow_behaviors, true)
    }

    fn expand_effect_paths_inner(
        &mut self,
        env: &mut Env,
        paths: &[Path],
        allow_all: bool,
        allow_behaviors: bool,
        record_clauses: bool,
    ) -> (
        super::EffectRow,
        Vec<(lang_syntax::syntax::ForbiddenBehavior, Span)>,
        Option<Span>,
    ) {
        let mut row = super::EffectRow::default();
        let mut behaviors = Vec::new();
        let mut all_span = None;
        let mut active_aliases = BTreeSet::new();
        for path in paths {
            if record_clauses && !allow_all {
                let mut clause_row = super::EffectRow::default();
                self.expand_single_effect_path(
                    env,
                    path,
                    path.span,
                    allow_all,
                    allow_behaviors,
                    &mut active_aliases,
                    &mut clause_row,
                    &mut behaviors,
                    &mut all_span,
                );
                clause_row.concrete.sort();
                clause_row.concrete.dedup();
                clause_row.vars.sort();
                clause_row.vars.dedup();
                self.effects
                    .effect_clause_expansions
                    .entry(path.span)
                    .or_insert_with(|| (clause_row.concrete.clone(), clause_row.vars.clone()));
                row.merge(&clause_row);
            } else {
                self.expand_single_effect_path(
                    env,
                    path,
                    path.span,
                    allow_all,
                    allow_behaviors,
                    &mut active_aliases,
                    &mut row,
                    &mut behaviors,
                    &mut all_span,
                );
            }
        }
        row.concrete.sort();
        row.concrete.dedup();
        row.vars.sort();
        row.vars.dedup();
        (row, behaviors, all_span)
    }

    #[allow(clippy::too_many_arguments)]
    fn expand_single_effect_path(
        &mut self,
        env: &mut Env,
        path: &Path,
        use_span: Span,
        allow_all: bool,
        allow_behaviors: bool,
        active_aliases: &mut BTreeSet<DefinitionId>,
        row: &mut super::EffectRow,
        behaviors: &mut Vec<(lang_syntax::syntax::ForbiddenBehavior, Span)>,
        all_span: &mut Option<Span>,
    ) {
        if let [seg] = path.segments.as_slice()
            && seg.arguments.is_empty()
        {
            if seg.name.value == "all" {
                if allow_all {
                    if all_span.is_none() {
                        *all_span = Some(use_span);
                    }
                } else {
                    self.diagnostics.push(
                        lang_source::diag::Diagnostic::error(
                            Code::E0120,
                            use_span,
                            "'all' is only valid inside '@no(all)'",
                        )
                        .with_help(
                            "use `@no(all)` to forbid all effects or `@..` for open effects",
                        ),
                    );
                }
                return;
            }
            if let Some(behavior) =
                lang_syntax::syntax::ForbiddenBehavior::from_name(&seg.name.value)
            {
                if !allow_behaviors {
                    self.error(
                        Code::E0620,
                        use_span,
                        format!(
                            "implicit runtime behavior '{}' is only allowed on named function declarations or inside '@no(...)'",
                            behavior.as_str()
                        ),
                    );
                } else if !behaviors.iter().any(|(b, _)| *b == behavior) {
                    behaviors.push((behavior, use_span));
                }
                return;
            }
            if seg.name.value == "io" {
                if !row.concrete.iter().any(|e| e == "io") {
                    row.concrete.push("io".to_owned());
                }
                return;
            }
        }
        if let Some(id) = self.resolve(path.span) {
            if self.hir.definition(id).kind == DefinitionKind::EffectAlias {
                if !active_aliases.insert(id) {
                    return;
                }
                let def = self.hir.definition(id);
                if let Some(stmt) = def.stmt
                    && let StmtKind::EffectAlias {
                        generics, items, ..
                    } = &self.ast(def.name.span.file).stmt(stmt).value.kind
                {
                    let generics = generics.clone();
                    let items = items.clone();
                    let args = path
                        .segments
                        .last()
                        .map_or(&[][..], |seg| seg.arguments.as_slice());
                    let (_, mut local) = self.type_arguments(env, id, &generics, args, use_span);
                    for item in &items {
                        self.expand_single_effect_path(
                            &mut local,
                            item,
                            use_span,
                            allow_all,
                            allow_behaviors,
                            active_aliases,
                            row,
                            behaviors,
                            all_span,
                        );
                    }
                }
                active_aliases.remove(&id);
                return;
            }
            if self.hir.is_effect_param(id) {
                if let Some(GenericValue::Effects(bound)) = env.generics.values.get(&id).cloned() {
                    row.merge(&bound);
                } else if !row.vars.contains(&id) {
                    row.vars.push(id);
                }
                return;
            }
        }
        let label = self.effect_label(env, path);
        if !row.concrete.contains(&label) {
            row.concrete.push(label);
        }
    }

    pub(super) fn effect_row_from_paths(
        &mut self,
        env: &mut Env,
        paths: &[Path],
    ) -> super::EffectRow {
        let (row, _, _) = self.expand_effect_paths(env, paths, false, false);
        row
    }

    fn generic_arg_match_score(
        arg: &GenericValue,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> usize {
        let mut count = 0;
        match arg {
            GenericValue::Type(ty) => {
                crate::check::visit_ty(ty, &mut |t| {
                    if let Ty::Param(id) = t
                        && generics.contains_key(id)
                    {
                        count += 1;
                    }
                    true
                });
            }
            GenericValue::Data(Value::Type(ty)) => {
                crate::check::visit_ty(ty, &mut |t| {
                    if let Ty::Param(id) = t
                        && generics.contains_key(id)
                    {
                        count += 1;
                    }
                    true
                });
            }
            GenericValue::Effects(row) => {
                for v in &row.vars {
                    if generics.contains_key(v) {
                        count += 1;
                    }
                }
            }
            GenericValue::Data(_) => {}
        }
        count
    }

    pub(super) fn substitute_effect_label(
        &mut self,
        eff: &str,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> String {
        if generics.is_empty() {
            return eff.to_owned();
        }
        let inst = self
            .effects
            .effect_instance_variants
            .get(eff)
            .and_then(|variants| {
                variants
                    .iter()
                    .filter(|v| !v.arguments.is_empty())
                    .filter_map(|v| {
                        let score: usize = v
                            .arguments
                            .iter()
                            .map(|arg| Self::generic_arg_match_score(arg, generics))
                            .sum();
                        (score > 0).then_some((score, v))
                    })
                    .max_by_key(|(score, _)| *score)
                    .map(|(_, v)| v.clone())
            })
            .or_else(|| {
                let single = self.effects.effect_instances.get(eff)?;
                let score: usize = single
                    .arguments
                    .iter()
                    .map(|arg| Self::generic_arg_match_score(arg, generics))
                    .sum();
                (score > 0).then(|| single.clone())
            });
        let Some(inst) = inst else {
            return eff.to_owned();
        };
        let norm_generics: HashMap<DefinitionId, GenericValue> = generics
            .iter()
            .map(|(&id, v)| {
                let nv = match v {
                    GenericValue::Type(t) => GenericValue::Type(self.normalize(t)),
                    GenericValue::Effects(r) => GenericValue::Effects(self.normalize_effect_row(r)),
                    other => other.clone(),
                };
                (id, nv)
            })
            .collect();
        let new_args: Vec<GenericValue> = inst
            .arguments
            .iter()
            .map(|arg| match arg {
                GenericValue::Type(ty) => {
                    let sub = self.substitute_ty(ty, &norm_generics);
                    GenericValue::Type(self.normalize(&sub))
                }
                GenericValue::Effects(row) => {
                    let sub = crate::subst::substitute_effect_row(row, &norm_generics);
                    GenericValue::Effects(self.normalize_effect_row(&sub))
                }
                GenericValue::Data(Value::Type(ty)) => {
                    let sub = self.substitute_ty(ty, &norm_generics);
                    GenericValue::Data(Value::Type(Box::new(self.normalize(&sub))))
                }
                other => other.clone(),
            })
            .collect();
        let new_label = label(self.hir, inst.definition, &new_args);
        if new_label != eff {
            let new_bindings = inst
                .bindings
                .iter()
                .map(|(&k, v)| {
                    let nv = match v {
                        GenericValue::Type(ty) => {
                            let sub = self.substitute_ty(ty, &norm_generics);
                            GenericValue::Type(self.normalize(&sub))
                        }
                        GenericValue::Effects(row) => {
                            let sub = crate::subst::substitute_effect_row(row, &norm_generics);
                            GenericValue::Effects(self.normalize_effect_row(&sub))
                        }
                        other => other.clone(),
                    };
                    (k, nv)
                })
                .collect();
            self.record_effect_instance(
                new_label.clone(),
                Instance {
                    definition: inst.definition,
                    arguments: new_args,
                    bindings: new_bindings,
                },
            );
        }
        new_label
    }

    pub(super) fn substitute_ty(
        &mut self,
        ty: &Ty,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> Ty {
        let base = substitute(ty, generics);
        if generics.is_empty() {
            return base;
        }
        self.instantiate_callable_effects_in_ty(&base, generics)
    }

    fn instantiate_callable_effects_in_ty(
        &mut self,
        ty: &Ty,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> Ty {
        match ty {
            Ty::Callable(call) => {
                let mut changed = false;
                let effects: Vec<String> = call
                    .effects
                    .iter()
                    .map(|eff| {
                        let sub = self.substitute_effect_label(eff, generics);
                        if sub != *eff {
                            changed = true;
                        }
                        sub
                    })
                    .collect();
                let with_effects: Vec<String> = call
                    .with_effects
                    .iter()
                    .map(|eff| {
                        let sub = self.substitute_effect_label(eff, generics);
                        if sub != *eff {
                            changed = true;
                        }
                        sub
                    })
                    .collect();
                let parameters: Vec<crate::Parameter> = call
                    .parameters
                    .iter()
                    .map(|p| {
                        let new_ty = self.instantiate_callable_effects_in_ty(&p.ty, generics);
                        if new_ty != p.ty {
                            changed = true;
                        }
                        crate::Parameter {
                            ty: new_ty,
                            ..p.clone()
                        }
                    })
                    .collect();
                let result = self.instantiate_callable_effects_in_ty(&call.result, generics);
                if result != call.result {
                    changed = true;
                }
                if !changed {
                    ty.clone()
                } else {
                    Ty::Callable(std::sync::Arc::new(crate::Callable {
                        parameters,
                        result,
                        effects,
                        with_effects,
                        ..(**call).clone()
                    }))
                }
            }
            Ty::Refined(inner, r) => {
                let next = self.instantiate_callable_effects_in_ty(inner, generics);
                if next == **inner {
                    ty.clone()
                } else {
                    Ty::Refined(Box::new(next), r.clone())
                }
            }
            Ty::Tuple(items) => {
                let mut changed = false;
                let next: Vec<crate::Member> = items
                    .iter()
                    .map(|m| {
                        let nt = self.instantiate_callable_effects_in_ty(&m.ty, generics);
                        if nt != m.ty {
                            changed = true;
                        }
                        crate::Member {
                            ty: nt,
                            ..m.clone()
                        }
                    })
                    .collect();
                if changed { Ty::Tuple(next) } else { ty.clone() }
            }
            Ty::Adt(adt) => {
                let mut changed = false;
                let args: Vec<GenericValue> = adt
                    .arguments
                    .iter()
                    .map(|arg| match arg {
                        GenericValue::Type(t) => {
                            let nt = self.instantiate_callable_effects_in_ty(t, generics);
                            if nt != *t {
                                changed = true;
                            }
                            GenericValue::Type(nt)
                        }
                        other => other.clone(),
                    })
                    .collect();
                if changed {
                    Ty::Adt(std::sync::Arc::new(crate::Adt {
                        arguments: args,
                        ..(**adt).clone()
                    }))
                } else {
                    ty.clone()
                }
            }
            _ => ty.clone(),
        }
    }

    pub(super) fn call_effect_row(
        &mut self,
        id: DefinitionId,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> Option<super::EffectRow> {
        let def = self.hir.definition(id);
        let StmtKind::Function(function) = &self.ast(def.name.span.file).stmt(def.stmt?).value.kind
        else {
            return None;
        };
        let mut local = Env::new(def.name.span.file, def.scope);
        local.generics_mut().values.clone_from(generics);
        let (mut raw, _, _) = self.expand_effect_paths(
            &mut local,
            &function.signature.obligations.effects,
            false,
            true,
        );
        raw.open |= function.signature.obligations.open_effects;
        Some(self.normalize_effect_row(&raw))
    }

    pub(super) fn call_with_effect_row(
        &mut self,
        id: DefinitionId,
        generics: &HashMap<DefinitionId, GenericValue>,
    ) -> Option<super::EffectRow> {
        let def = self.hir.definition(id);
        let StmtKind::Function(function) = &self.ast(def.name.span.file).stmt(def.stmt?).value.kind
        else {
            return None;
        };
        if function.signature.obligations.with_effects.is_empty() {
            return Some(super::EffectRow::default());
        }
        let mut local = Env::new(def.name.span.file, def.scope);
        for (&gid, val) in generics {
            let norm_val = match val {
                GenericValue::Type(t) => GenericValue::Type(self.normalize(t)),
                GenericValue::Data(v) => GenericValue::Data(v.clone()),
                GenericValue::Effects(r) => GenericValue::Effects(self.normalize_effect_row(r)),
            };
            local.generics_mut().values.insert(gid, norm_val);
        }
        let (raw, _, _) = self.expand_effect_paths(
            &mut local,
            &function.signature.obligations.with_effects,
            false,
            false,
        );
        Some(self.normalize_effect_row(&raw))
    }
}
