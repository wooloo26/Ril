use std::collections::{BTreeMap, BTreeSet, HashMap};

use lang_hir::{DefinitionId, DefinitionKind, Program};
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::{GenericArg, Path, StmtKind, Type};

use super::{
    GenericValue, Ty, Value,
    check::{Checker, Env, path_name, substitute},
    render,
};

#[derive(Clone)]
pub struct Instance {
    pub definition: DefinitionId,
    pub includes: BTreeSet<String>,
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
                if row.direct_open {
                    parts.push("@fn".into());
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

pub(crate) fn is_pure_spread_effect(hir: &Program, def_id: DefinitionId) -> bool {
    let def = hir.definition(def_id);
    let Some(stmt) = def.stmt else {
        return false;
    };
    matches!(
        &hir.file(def.name.span.file).ast.stmt(stmt).value.kind,
        StmtKind::Effect {
            operations,
            spreads,
            ..
        } if operations.is_empty() && !spreads.is_empty()
    )
}

impl Checker<'_> {
    pub(super) fn effect_definition(&self, label: &str) -> Option<DefinitionId> {
        self.effects
            .effect_instances
            .get(label)
            .map(|instance| instance.definition)
            .or_else(|| self.hir.effect_by_label(label))
    }

    pub(super) fn expand_pure_spread_effect(&self, label: &str) -> Vec<String> {
        let Some(def_id) = self.effect_definition(label) else {
            return vec![label.to_owned()];
        };
        if !is_pure_spread_effect(self.hir, def_id) {
            return vec![label.to_owned()];
        }
        let leaves: Vec<String> = if let Some(instance) = self.effects.effect_instances.get(label) {
            instance
                .includes
                .iter()
                .filter(|inc| {
                    self.effect_definition(inc)
                        .is_none_or(|id| !is_pure_spread_effect(self.hir, id))
                })
                .cloned()
                .collect()
        } else {
            self.hir
                .included_effects(def_id)
                .filter(|&id| id != def_id && !is_pure_spread_effect(self.hir, id))
                .map(|id| self.hir.effect_label(id))
                .collect()
        };
        if leaves.is_empty() {
            vec![label.to_owned()]
        } else {
            leaves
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
            || self.effects.effect_instances.get(covering).map_or_else(
                || self.hir.effect_covers(covering, actual),
                |instance| instance.includes.contains(actual),
            )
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
        let mut instance = self.effects.effect_instances.get(&selected).cloned();
        let mut operation_effect = selected;
        if owner != qualified
            && let Some(outer) = &instance
        {
            let label = outer.includes.iter().find(|candidate| {
                self.effects
                    .effect_instances
                    .get(*candidate)
                    .is_some_and(|sub| sub.definition == owner)
            });
            if let Some(label) = label {
                operation_effect = label.clone();
                instance = self.effects.effect_instances.get(label).cloned();
            }
        }
        self.effects
            .operation_effects
            .insert(path.span, operation_effect);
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
        let StmtKind::Effect {
            generics, spreads, ..
        } = &self.ast(def.name.span.file).stmt(stmt).value.kind
        else {
            return self.hir.effect_label(effect);
        };
        let (arguments, mut local) = self.type_arguments(env, effect, generics, arguments, span);
        let arguments: Vec<_> = arguments
            .into_iter()
            .map(|argument| match argument {
                GenericValue::Type(ty) => GenericValue::Type(self.normalize(&ty)),
                argument => argument,
            })
            .collect();
        let label = label(self.hir, effect, &arguments);
        // Generic instances with the same printed parameter name can bind different
        // lexical parameters. Compute the bindings for every occurrence.
        let mut includes = BTreeSet::new();
        for &spread in spreads {
            let node = self.ast(local.ctx.file).ty(spread);
            if let Type::Named(path) = &node.value {
                let included = self.effect_label(&mut local, path);
                if let Some(instance) = self.effects.effect_instances.get(&included) {
                    includes.extend(instance.includes.iter().cloned());
                }
                includes.insert(included);
            }
        }
        let mut operations = BTreeMap::new();
        for instance in &includes {
            if let Some(definition) = self
                .effects
                .effect_instances
                .get(instance)
                .map(|sub| sub.definition)
            {
                for op in self.hir.effect_operations(definition) {
                    if self.hir.operation_effect(op) == Some(definition)
                        && let Some(previous) = operations.insert(op, instance)
                        && previous != instance
                    {
                        self.error(
                            Code::E0622,
                            span,
                            "spread exposes multiple instances of an effect operation",
                        );
                    }
                }
            }
        }
        self.effects.effect_instances.insert(
            label.clone(),
            Instance {
                definition: effect,
                arguments,
                includes,
                bindings: local.generics.values.clone(),
            },
        );
        label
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
        let mut row = super::EffectRow::default();
        let mut behaviors = Vec::new();
        let mut all_span = None;
        let mut active_aliases = BTreeSet::new();
        for path in paths {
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
                    self.error(
                        Code::E0120,
                        use_span,
                        "'all' is only valid inside '@no(all)'",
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
        raw.direct_open |= function.signature.obligations.direct_open_effects;
        Some(self.normalize_effect_row(&raw))
    }
}
