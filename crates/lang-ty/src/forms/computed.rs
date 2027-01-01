//! Computations whose type result depends on a surrounding meta parameter.
//! These nodes are local to a checked program. A published signature carries
//! its source block, so an importer always resolves its own lexical bindings.
use std::collections::{BTreeMap, HashMap};
use std::sync::Arc;

use lang_hir::DefinitionId;
use lang_source::{diag::Code, span::Span};
use lang_syntax::syntax::ExprId;

use crate::{
    GenericValue, Ty, Value,
    check::{Checker, Env, Phase, transform},
    eval::Signal,
    model::{ComputedType, ComputedTypeSource},
};

impl Checker<'_> {
    pub(super) fn pending_type(&self, env: &Env, source: ComputedTypeSource) -> Option<Ty> {
        let span = source.span(self.ast(env.ctx.file));
        let mut inputs = BTreeMap::new();
        let mut captured = BTreeMap::new();
        for (_, id) in self.hir.references_within(span) {
            if let Some(binding) = env.generics.values.get(&id) {
                captured.entry(id).or_insert_with(|| binding.clone());
            } else if self.staging.meta_parameters.contains(&id) {
                inputs.insert(id, id);
            } else if self.hir.definition(id).kind == lang_hir::DefinitionKind::Generic {
                captured.insert(id, GenericValue::Type(Ty::Param(id)));
            }
        }
        (!inputs.is_empty()).then(|| {
            Ty::Computed(Arc::new(ComputedType {
                file: env.ctx.file,
                scope: env.ctx.scope,
                source,
                inputs,
                application: None,
                captured,
            }))
        })
    }

    pub(super) fn type_block(&mut self, env: &Env, expr: ExprId) -> Option<Ty> {
        let node = self.ast(env.ctx.file).expr(expr);
        let span = node.span;
        let mut local = self.static_block_env(env, &Ty::TypeValue(None));
        if env.ctx.phase == Phase::Runtime {
            local.flags.static_boundary = Some(span);
        }
        let result = self.evaluate_static(&local, expr);
        match result {
            Ok(Value::Type(ty)) => {
                self.expr(&mut local, expr, Some(&Ty::TypeValue(None)));
                Some(*ty)
            }
            Ok(_) => None,
            Err(Signal::Dependent(_)) => {
                let Some(pending) = self.pending_type(env, ComputedTypeSource::Block(expr)) else {
                    // Erased indices may refine a known layout, but may not
                    // select between different underlying types.
                    return Some(self.eval_type_fn_symbolic(&mut local, expr, span));
                };
                local.flags.static_boundary = Some(span);
                self.expect(&mut local, expr, &Ty::TypeValue(None));
                Some(pending)
            }
            failure => {
                self.finish_eval_unrecorded(span, failure, true);
                Some(Ty::Unknown)
            }
        }
    }

    /// Reduce an argument in its defining scope. Pending inputs can be
    /// forwarded through another function, whose formal ids differ.
    pub(crate) fn reduce_computed_type(
        &mut self,
        block: &ComputedType,
        bindings: &HashMap<DefinitionId, GenericValue>,
        aliases: &BTreeMap<DefinitionId, DefinitionId>,
        span: Span,
    ) -> Ty {
        let mut local = Env::new(block.file, block.scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.error_span = Some(span);
        let mut pending = BTreeMap::new();
        for (&id, &key) in &block.inputs {
            if let Some(value @ GenericValue::Data(_)) = bindings.get(&key) {
                local.generics_mut().values.insert(id, value.clone());
            } else {
                pending.insert(id, aliases.get(&key).copied().unwrap_or(key));
            }
        }
        for (&id, value) in &block.captured {
            let value = match value {
                GenericValue::Type(ty) => {
                    GenericValue::Type(crate::subst::substitute(ty, bindings))
                }
                other => other.clone(),
            };
            local.generics_mut().values.insert(id, value);
        }
        if !pending.is_empty() {
            return Ty::Computed(Arc::new(ComputedType {
                inputs: pending,
                application: block
                    .application
                    .or_else(|| self.staging.meta_calls.contains_key(&span).then_some(span)),
                captured: local
                    .generics
                    .values
                    .iter()
                    .map(|(&k, v)| (k, v.clone()))
                    .collect(),
                ..block.clone()
            }));
        }
        local.flags.require_concrete_types = true;
        let expression = match block.source {
            ComputedTypeSource::Block(expression) => expression,
            ComputedTypeSource::MappedTuple(ty) => return self.type_expr(&mut local, ty),
        };
        match self.evaluate_static(&local, expression) {
            Ok(Value::Type(ty)) => *ty,
            Ok(_) => {
                self.error(Code::E0306, span, "static argument must evaluate to a type");
                Ty::Unknown
            }
            failure => {
                self.finish_eval_unrecorded(span, failure, true);
                Ty::Unknown
            }
        }
    }

    pub(crate) fn reduce_computed_types(
        &mut self,
        ty: &Ty,
        bindings: &HashMap<DefinitionId, GenericValue>,
        aliases: &BTreeMap<DefinitionId, DefinitionId>,
        span: Span,
    ) -> Ty {
        transform(ty, &mut |candidate| match candidate {
            Ty::Computed(block) => Some(self.reduce_computed_type(block, bindings, aliases, span)),
            _ => None,
        })
    }
}
