//! Static calls from compiler clients with an already resolved function and data arguments.

use lang_hir::{DefinitionId, DefinitionKind, ScopeId};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{Mode, StmtKind, TypeDefinition, TypeFnReturn, Visibility};

use super::{Budget, Eval, Frame, Signal};
use crate::{
    AdtKind, BoundExpr, GenericValue, MemberMode, Ty, TypeRefinement, TypedProgram, Value,
    check::{Checker, Env, Phase},
};

enum StaticCaller<'a> {
    External,
    Template { remaining: &'a mut u64 },
}

impl TypedProgram {
    /// Evaluate the actual predicates on macro generics, using only ordinary
    /// static data. No callable or executable template crosses this boundary.
    pub fn template_constraints<const N: usize>(
        &self,
        descriptor: DefinitionId,
        shapes: &[Value; N],
    ) -> Vec<(Span, [bool; N])> {
        let definition = self.hir.definition(descriptor);
        let owner = definition.name.span.file;
        let Some(StmtKind::Type(declaration)) = definition
            .stmt
            .map(|statement| &self.hir.file(owner).ast.stmt(statement).value.kind)
        else {
            return Vec::new();
        };
        let TypeDefinition::Data(body) = declaration.definition else {
            return Vec::new();
        };
        let mut checker = Checker::for_static_evaluation(self);
        let mut environment = Env::new(owner, definition.scope);
        environment.ctx.phase = Phase::TypeEval;
        let descriptor = checker.type_expr(&mut environment, body);
        if !checker.diagnostics.is_empty() {
            return Vec::new();
        }
        let mut decisions = std::collections::HashMap::new();
        let mut constraints = Vec::new();
        for (guard, predicate, scope) in self.hir.template_predicates() {
            let table = decisions.entry((predicate, scope)).or_insert_with(|| {
                self.template_predicate_table(guard, predicate, scope, &descriptor, shapes)
            });
            if let Some(accepted) = *table {
                constraints.push((guard, accepted));
            }
        }
        constraints
    }

    fn template_predicate_table<const N: usize>(
        &self,
        guard: Span,
        predicate: DefinitionId,
        scope: ScopeId,
        descriptor: &Ty,
        shapes: &[Value; N],
    ) -> Option<[bool; N]> {
        let definition = self.hir.definition(predicate);
        let owner = definition.name.span.file;
        let statement = definition.stmt?;
        let declaration = self.hir.file(owner).ast.stmt(statement);
        let StmtKind::Type(declaration) = &declaration.value.kind else {
            return None;
        };
        let TypeDefinition::Function(parameters, TypeFnReturn::Type(result), body) =
            &declaration.definition
        else {
            return None;
        };
        let [parameter] = parameters.as_slice() else {
            return None;
        };
        if !crate::forms::is_value_generic_param(parameter) {
            return None;
        }
        let mut checker = Checker::for_static_evaluation(self);
        let mut environment = Env::new(owner, definition.scope);
        environment.ctx.phase = Phase::TypeEval;
        environment.ctx.caller_scope = Some(scope);
        environment.ctx.error_span = Some(guard);
        environment.flags.require_concrete_types = true;
        checker.check_target_availability(&environment, predicate, guard, None);
        let domain = checker.value_generic_param_type(&mut environment, parameter)?;
        if !matches!(domain, Ty::Record(_, false))
            || !checker.equiv(&environment, &domain, descriptor)
            || checker.type_expr(&mut environment, *result) != Ty::Bool
            || !checker.diagnostics.is_empty()
        {
            return None;
        }
        let parameter_id = checker.resolve(parameter.name.span)?;
        let mut budget = Budget::new(checker.budget);
        let mut accepted = [false; N];
        for (shape, answer) in shapes.iter().zip(&mut accepted) {
            checker
                .check_static_data(self, shape, &domain, guard, &mut budget)
                .ok()?;
            let value = GenericValue::Data(shape.clone());
            let mut local = environment.clone();
            local
                .generics_mut()
                .values
                .insert(parameter_id, value.clone());
            local
                .generics_mut()
                .value_param_tys
                .insert(parameter_id, domain.clone());
            checker.validate_static_checks(&mut local, parameter, &value, guard);
            if !checker.diagnostics.is_empty() {
                return None;
            }
            checker.guards.stack.push(predicate);
            let evaluated = checker.evaluate(&mut local, &mut Frame::default(), *body, &mut budget);
            checker.guards.stack.pop();
            *answer = match evaluated {
                Ok(Value::Bool(value)) | Err(Signal::Return(Value::Bool(value))) => value,
                _ => return None,
            };
        }
        checker.diagnostics.is_empty().then_some(accepted)
    }

    /// Invoke an imported or local public module-level `meta fn` in this checked program.
    /// The caller supplies the resolved identity and a source location for diagnostics.
    /// The entry contract is deliberately first-order. Arguments are ordinary data,
    /// never syntax, runtime access paths, or references into the compiler.
    pub fn evaluate_meta_function(
        &self,
        caller: Span,
        function: DefinitionId,
        arguments: Vec<Value>,
    ) -> Result<Value, Vec<Diagnostic>> {
        self.evaluate_data_function(caller, function, arguments, StaticCaller::External)
    }

    /// Only a path that resolves in the template's own lexical scope can
    /// select a private helper. A data argument cannot choose the callee.
    pub fn evaluate_template_helper(
        &self,
        caller: Span,
        path: &lang_syntax::syntax::Path,
        arguments: Vec<Value>,
        remaining: &mut u64,
    ) -> Result<Value, Vec<Diagnostic>> {
        let Some(function) = self.hir.template_function(caller, path) else {
            return Err(vec![Diagnostic::error(
                Code::E0204,
                caller,
                "unresolved static helper",
            )]);
        };
        self.evaluate_data_function(
            caller,
            function,
            arguments,
            StaticCaller::Template { remaining },
        )
    }

    fn evaluate_data_function(
        &self,
        caller: Span,
        function: DefinitionId,
        arguments: Vec<Value>,
        origin: StaticCaller<'_>,
    ) -> Result<Value, Vec<Diagnostic>> {
        let reject = |code, message: &str| vec![Diagnostic::error(code, caller, message)];
        if !self.hir.files().any(|file| {
            file.id == caller.file && file.source_text().get(caller.start..caller.end).is_some()
        }) || self.hir.is_embedded_stdlib_file(caller.file)
        {
            return Err(reject(Code::E0814, "expected a call site in this program"));
        }
        let Some(signature) = self.callables.get(&function) else {
            return Err(reject(Code::E0810, "expected a checked static function"));
        };
        let definition = self.hir.definition(function);
        let owner = definition.name.span.file;
        let caller_scope = self.hir.module_scope(caller.file);
        if definition.kind != DefinitionKind::Function
            || (matches!(origin, StaticCaller::External)
                && (definition.visibility != Visibility::Public
                    || definition.scope != self.hir.module_scope(owner)))
            || !self.hir.is_module_level_fn(function)
        {
            return Err(reject(
                Code::E0201,
                "expected a public module-level function",
            ));
        }
        if matches!(origin, StaticCaller::External)
            && caller_scope != definition.scope
            && self.hir.resolve(caller).and_then(|item| item.definition()) != Some(function)
            && !self
                .hir
                .scope_entries(caller_scope)
                .iter()
                .any(|(_, item, _)| {
                    item.definition() == Some(function) || item.module() == Some(definition.scope)
                })
        {
            return Err(reject(
                Code::E0201,
                "static function is not imported by the caller",
            ));
        }
        let Some(StmtKind::Function(declaration)) = definition
            .stmt
            .map(|statement| &self.hir.file(owner).ast.stmt(statement).value.kind)
        else {
            return Err(reject(
                Code::E0810,
                "expected a static function declaration",
            ));
        };
        if !declaration.is_meta || declaration.body.is_none() {
            return Err(reject(Code::E0810, "expected a meta function with a body"));
        }
        if !declaration.generics.is_empty()
            || !declaration.signature.where_proofs.is_empty()
            || declaration.write_mode != Mode::Plain
            || signature.result_mode != Mode::Plain
            || signature
                .parameters
                .iter()
                .any(|parameter| parameter.mode != Mode::Plain || parameter.optional)
        {
            return Err(reject(
                Code::E0816,
                "static data call requires a plain, concrete signature",
            ));
        }
        if signature.parameters.len() != arguments.len() {
            return Err(reject(
                Code::E0314,
                "static function argument count mismatch",
            ));
        }

        let mut checker = Checker::for_static_evaluation(self);
        let mut environment = Env::new(caller.file, caller_scope);
        environment.ctx.phase = Phase::MetaValue;
        environment.flags.require_concrete_types = true;
        checker.check_target_availability(&environment, function, caller, None);
        if !checker.diagnostics.is_empty() {
            return Err(checker.diagnostics);
        }

        let mut budget = Budget::new(match &origin {
            StaticCaller::External => checker.budget,
            StaticCaller::Template { remaining } => (**remaining).min(checker.budget),
        });
        for (argument, parameter) in arguments.iter().zip(&signature.parameters) {
            if let Err(signal) =
                checker.check_static_data(self, argument, &parameter.ty, caller, &mut budget)
            {
                checker.finish_eval_unrecorded(caller, Err(signal), true);
                return Err(checker.diagnostics);
            }
        }
        if !checker.diagnostics.is_empty() {
            return Err(checker.diagnostics);
        }
        let result = checker.eval_function(
            &environment,
            function,
            super::call::StaticCallee::Bound(Default::default()),
            arguments
                .into_iter()
                .map(|argument| (None, argument))
                .collect(),
            caller,
            &mut budget,
        );
        let Some(value) = checker.finish_eval_unrecorded(caller, result, true) else {
            return Err(checker.diagnostics);
        };
        if let Err(signal) =
            checker.check_static_data(self, &value, &signature.result, caller, &mut budget)
        {
            checker.finish_eval_unrecorded(caller, Err(signal), true);
        }
        if let StaticCaller::Template { remaining } = origin {
            *remaining = budget.remaining;
        }
        if checker.diagnostics.is_empty() {
            Ok(value)
        } else {
            Err(checker.diagnostics)
        }
    }
}

impl Checker<'_> {
    // Values received from the host have no source expression to type-check. Walk
    // their actual shape against the checked signature and charge the same root budget.
    fn check_static_data(
        &mut self,
        program: &TypedProgram,
        value: &Value,
        ty: &Ty,
        caller: Span,
        budget: &mut Budget,
    ) -> Eval<()> {
        budget.step(caller)?;
        budget.with_call_frame(caller, |budget| {
            let mismatch = || {
                Signal::Error(
                    Code::E0301,
                    caller,
                    "static data has the wrong type or shape",
                )
            };
            let restricted = || {
                Signal::Error(
                    Code::E0816,
                    caller,
                    "expected plain, inspectable static data",
                )
            };
            match (ty, value) {
                (Ty::Unit, Value::Unit)
                | (Ty::Bool, Value::Bool(_))
                | (Ty::Int, Value::Int(_))
                | (Ty::F32, Value::F32(_))
                | (Ty::F64, Value::F64(_))
                | (Ty::Str, Value::Str(_))
                | (Ty::Bytes, Value::Bytes(_)) => {}
                (Ty::Refined(base, predicates), Value::Int(_)) if **base == Ty::Int => {
                    if !predicates.iter().all(|predicate| {
                        matches!(
                            predicate,
                            TypeRefinement::IntRange {
                                lo: None | Some(BoundExpr::Const(_)),
                                hi: None | Some(BoundExpr::Const(_)),
                                ..
                            }
                        )
                    }) {
                        return Err(restricted());
                    }
                    self.check_static_int_domain(ty, value, caller);
                }
                (Ty::Array(element), Value::Array(items)) => {
                    if element.mode != MemberMode::PLAIN {
                        return Err(restricted());
                    }
                    for item in items {
                        self.check_static_data(program, item, &element.ty, caller, budget)?;
                    }
                }
                (Ty::Tuple(fields), Value::Tuple(items)) if fields.len() == items.len() => {
                    for (field, item) in fields.iter().zip(items) {
                        if field.mode != MemberMode::PLAIN {
                            return Err(restricted());
                        }
                        self.check_static_data(program, item, &field.ty, caller, budget)?;
                    }
                }
                (Ty::Record(fields, false), Value::Record(items))
                    if fields.len() == items.len() =>
                {
                    for (name, field) in fields {
                        if field.mode != MemberMode::PLAIN {
                            return Err(restricted());
                        }
                        let item = items.get(name).ok_or_else(mismatch)?;
                        self.check_static_data(program, item, &field.ty, caller, budget)?;
                    }
                }
                (Ty::Adt(sum), Value::Tag(tag, items)) if sum.kind == AdtKind::Sum => {
                    if sum.is_sealed() || sum.visibility != Visibility::Public {
                        return Err(Signal::Error(
                            Code::E0308,
                            caller,
                            "static data cannot expose a sealed sum",
                        ));
                    }
                    if program.is_must_consume(ty) || program.sum_variant_has_live_slot(ty, tag) {
                        return Err(restricted());
                    }
                    let variants = program.sum_variants_ref(sum).ok_or_else(restricted)?;
                    let fields = variants.get(tag).ok_or_else(mismatch)?;
                    if fields.len() != items.len() {
                        return Err(mismatch());
                    }
                    for (field, item) in fields.iter().zip(items) {
                        self.check_static_data(program, item, field, caller, budget)?;
                    }
                }
                (
                    _,
                    Value::Type(_) | Value::TypeFnRef(_) | Value::Entity(_) | Value::Closure(_),
                ) => {
                    return Err(restricted());
                }
                _ => return Err(mismatch()),
            }
            Ok(())
        })
    }
}
