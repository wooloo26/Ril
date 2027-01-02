//! Static calls from compiler clients with an already resolved function and data arguments.

use std::collections::HashMap;

use lang_hir::{DefinitionId, DefinitionKind, ScopeId};
use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};
use lang_syntax::syntax::{
    Function, Mode, RefinementPred, StmtKind, TypeDefinition, TypeFnReturn, Visibility,
    WhereProofKind,
};

use super::{Budget, Eval, Frame, Signal};
use crate::{
    AdtKind, BoundExpr, GenericValue, Member, MemberMode, Ty, TypeRefinement, TypedProgram, Value,
    check::{Checker, Env, Phase},
};

enum StaticCaller<'a> {
    External,
    Template(&'a [Ty], Option<&'a lang_hir::File>),
}

impl TypedProgram {
    /// Bind only external locals from the lexical environment. Guards and
    /// operands share the same dependency tracking and static call policy.
    fn template_frame(
        &self,
        span: Span,
        lookup: &impl Fn(&str) -> Option<Value>,
        helpers: &mut std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
        slots: &mut Frame,
    ) -> Eval<()> {
        use lang_syntax::syntax::Expr;
        let file = self.hir.file(span.file);
        for (reference, id) in self.hir.references_within(span) {
            let definition = self.hir.definition(id);
            if definition.kind == DefinitionKind::Function
                && let Some(path) = file.ast.expressions().find_map(|expr| match &expr.value {
                    Expr::Path(path) if path.span == reference => Some(path),
                    _ => None,
                })
            {
                if !self.hir.is_embedded_stdlib_file(definition.name.span.file)
                    && let Some(statement) = definition.stmt
                    && let StmtKind::Function(function) = &self
                        .hir
                        .file(definition.name.span.file)
                        .ast
                        .stmt(statement)
                        .value
                        .kind
                    && !function.is_meta
                {
                    return Err(Signal::Error(
                        Code::E0810,
                        reference,
                        "expected a meta function with a body",
                    ));
                }
                helpers
                    .entry(file.token_source(reference))
                    .or_insert_with(|| path.clone());
            }
            if definition.kind == DefinitionKind::Local
                && !(span.start <= definition.name.span.start
                    && definition.name.span.end <= span.end)
                && let std::collections::hash_map::Entry::Vacant(slot) = slots.locals.entry(id)
            {
                let Some(value) = lookup(&definition.name.value) else {
                    return Err(Signal::Error(
                        Code::E0814,
                        reference,
                        "a static computation cannot read a runtime binding",
                    ));
                };
                slot.insert(value);
            }
        }
        Ok(())
    }

    /// The projected AST contains checked binding expressions and conditions.
    /// Never interpret a body obtained by stripping a quotation as data.
    pub fn evaluate_template_operand(
        &self,
        site: Span,
        id: lang_syntax::syntax::ExprId,
        lookup: impl Fn(&str) -> Option<Value>,
        helpers: &mut std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
        remaining: &mut u64,
    ) -> Result<Value, Diagnostic> {
        let ast = &self.hir.file(site.file).ast;
        let span = ast.expr(id).span;
        let mut checker = Checker::for_static_evaluation(self);
        let mut environment = Env::new(site.file, self.hir.module_scope(site.file));
        environment.ctx.phase = Phase::MetaValue;
        environment.flags.require_concrete_types = true;
        let limit = (*remaining).min(checker.budget);
        let mut fuel = Budget::new(limit);
        let mut slots = Frame::default();
        self.template_frame(span, &lookup, helpers, &mut slots)
            .map_err(|failure| failure.diagnostic(site))?;
        let result = checker.evaluate(&mut environment, &mut slots, id, &mut fuel);
        *remaining -= limit - fuel.remaining;
        if let Some(error) = checker.diagnostics.into_iter().next() {
            return Err(error);
        }
        result.map_err(|failure| failure.diagnostic(site))
    }

    /// Select one branch of an already checked data match. The template
    /// owns the branch bodies. We never evaluate the quoted program.
    pub fn select_template_arm(
        &self,
        site: Span,
        subject: Value,
        lookup: impl Fn(&str) -> Option<Value>,
        helpers: &mut std::collections::BTreeMap<Span, lang_syntax::syntax::Path>,
        remaining: &mut u64,
    ) -> Result<(usize, std::collections::BTreeMap<String, Value>), Diagnostic> {
        use lang_syntax::syntax::Expr;
        let file = self
            .hir
            .files()
            .find(|file| file.id == site.file)
            .ok_or_else(|| {
                Diagnostic::error(Code::E0810, site, "expected a match in this program")
            })?;
        let ast = &file.ast;
        let Some(arms) = ast.expressions().find_map(|node| match &node.value {
            Expr::Match { arms, .. } if file.token_source(node.span) == site => Some(arms),
            _ => None,
        }) else {
            return Err(Diagnostic::error(
                Code::E0810,
                site,
                "expected a checked data match",
            ));
        };
        let mut checker = Checker::for_static_evaluation(self);
        let mut environment = Env::new(site.file, self.hir.module_scope(site.file));
        environment.ctx.phase = Phase::MetaValue;
        environment.flags.require_concrete_types = true;
        let limit = (*remaining).min(checker.budget);
        let mut fuel = Budget::new(limit);
        let result = (|| -> Eval<_> {
            for (index, arm) in arms.iter().enumerate() {
                let Some((pattern, guard, body)) = arm.as_case() else {
                    return Err(Signal::Error(
                        Code::E0810,
                        site,
                        "expected an ordinary data pattern",
                    ));
                };
                let start = ast.pattern(pattern).span;
                fuel.step(start)?;
                let mut local = environment.clone();
                let mut slots = Frame::default();
                if !checker.value_pattern(&mut local, pattern, &subject, &mut slots.locals)? {
                    continue;
                }
                if let Some(guard) = guard {
                    self.template_frame(guard.span, &lookup, helpers, &mut slots)?;
                    if !checker.eval_condition(&mut local, &mut slots, guard, &mut fuel)? {
                        continue;
                    }
                }
                let end = ast.expr(body).span.start;
                let bindings = slots
                    .locals
                    .into_iter()
                    .filter_map(|(id, value)| {
                        let name = &self.hir.definition(id).name;
                        (name.span.file == site.file
                            && name.span.start >= start.start
                            && name.span.end <= end)
                            .then_some((name.value.clone(), value))
                    })
                    .collect();
                return Ok((index, bindings));
            }
            Err(Signal::Error(
                Code::E0303,
                site,
                "no matching static pattern",
            ))
        })();
        *remaining -= limit - fuel.remaining;
        if let Some(error) = checker.diagnostics.into_iter().next() {
            return Err(error);
        }
        result.map_err(|failure| failure.diagnostic(site))
    }

    /// Initial fuel for a root static evaluation in this program.
    pub fn static_budget(&self) -> u64 {
        self.staging.static_budget
    }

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
        let mut remaining = self.static_budget();
        self.evaluate_meta_function_metered(caller, function, arguments, &mut remaining)
    }

    /// Use the caller's budget for planning while preserving the same public
    /// data-only boundary as an independent static call.
    pub fn evaluate_meta_function_metered(
        &self,
        caller: Span,
        function: DefinitionId,
        arguments: Vec<Value>,
        remaining: &mut u64,
    ) -> Result<Value, Vec<Diagnostic>> {
        self.evaluate_data_function(
            caller,
            function,
            arguments,
            StaticCaller::External,
            remaining,
        )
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
        self.evaluate_template_helper_with_types(caller, path, &[], None, arguments, remaining)
    }

    /// The expander resolves explicit types in its own lexical environment.
    /// Remaining type parameters use inference from the checked data arguments.
    pub fn evaluate_template_helper_with_types(
        &self,
        caller: Span,
        path: &lang_syntax::syntax::Path,
        types: &[Ty],
        file: Option<&lang_hir::File>,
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
            StaticCaller::Template(types, file),
            remaining,
        )
    }

    fn evaluate_data_function(
        &self,
        caller: Span,
        function: DefinitionId,
        arguments: Vec<Value>,
        origin: StaticCaller<'_>,
        remaining: &mut u64,
    ) -> Result<Value, Vec<Diagnostic>> {
        let reject = |code, message: &str| vec![Diagnostic::error(code, caller, message)];
        if !self.hir.files().any(|file| {
            file.id == caller.file && file.source_text().get(caller.start..caller.end).is_some()
        }) || matches!(origin, StaticCaller::External)
            && self.hir.is_embedded_stdlib_file(caller.file)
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
        if matches!(origin, StaticCaller::External)
            && (!declaration.generics.is_empty() || !declaration.signature.where_proofs.is_empty())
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

        let limit = (*remaining).min(checker.budget);
        let mut budget = Budget::new(limit);
        let evaluate = || -> Eval<Option<Value>> {
            let mut generics = checker.call_argument_types(&mut environment, function, &[], caller);
            if let StaticCaller::Template(types, file) = origin {
                checker.staging.observation_file = file;
                if types.len() > declaration.generics.len() {
                    return Err(Signal::Error(
                        Code::E0340,
                        caller,
                        "too many generic arguments",
                    ));
                }
                for (parameter, ty) in declaration.generics.iter().zip(types) {
                    let Some(id) = checker.resolve(parameter.name.span) else {
                        return Err(Signal::Error(
                            Code::E0204,
                            caller,
                            "unresolved type parameter",
                        ));
                    };
                    if !matches!(generics.get(&id), Some(GenericValue::Type(_))) {
                        return Err(Signal::Error(
                            Code::E0306,
                            caller,
                            "expected a type parameter",
                        ));
                    }
                    generics.insert(id, GenericValue::Type(ty.clone()));
                }
            }
            if !generics.is_empty() {
                for (argument, formal) in arguments.iter().zip(&signature.parameters) {
                    let expected = checker.substitute_ty(&formal.ty, &generics);
                    if checker.contains_infer(&expected) {
                        let actual = checker.template_data_type(
                            &environment,
                            argument,
                            caller,
                            &mut budget,
                        )?;
                        checker.require(&environment, caller, &actual, &expected);
                    }
                }
                for generic in generics.values_mut() {
                    if let GenericValue::Type(ty) = generic {
                        *ty = checker.normalize(ty);
                        if checker.contains_infer(ty) {
                            return Err(Signal::Error(
                                Code::E0344,
                                caller,
                                "cannot infer the static helper's type argument",
                            ));
                        }
                    }
                }
                checker.validate_generic_uses(&environment, function, &generics, caller);
            }
            for (argument, parameter) in arguments.iter().zip(&signature.parameters) {
                let ty = checker.substitute_ty(&parameter.ty, &generics);
                if checker.staging.observation_file.is_some()
                    && matches!(argument, Value::Observation(_, Some(_)))
                {
                    let actual = checker.value_static_ty(&environment, argument);
                    checker.require(&environment, caller, &actual, &ty);
                } else {
                    checker.check_static_data(self, argument, &ty, caller, &mut budget)?;
                }
            }
            if !checker.diagnostics.is_empty() {
                return Ok(None);
            }
            checker.check_template_preconditions(
                function,
                declaration,
                &generics,
                &arguments,
                caller,
                &mut budget,
            )?;
            if !checker.diagnostics.is_empty() {
                return Ok(None);
            }
            let result_type = checker.substitute_ty(&signature.result, &generics);
            let value = checker.eval_function(
                &environment,
                function,
                super::call::StaticCallee::Bound(generics),
                arguments
                    .into_iter()
                    .map(|argument| (None, argument))
                    .collect(),
                caller,
                &mut budget,
            )?;
            checker.check_static_data(self, &value, &result_type, caller, &mut budget)?;
            Ok(Some(value))
        };
        let outcome = evaluate().transpose();
        *remaining -= limit - budget.remaining;
        if !checker.diagnostics.is_empty() {
            return Err(checker.diagnostics);
        }
        outcome
            .and_then(|result| checker.finish_eval_unrecorded(caller, result, true))
            .ok_or(checker.diagnostics)
    }
}

impl Checker<'_> {
    // Rebuild the structural types absent from the data-only wire format.
    // Empty arrays leave their element variable open for another argument.
    fn template_data_type(
        &mut self,
        environment: &Env,
        value: &Value,
        caller: Span,
        budget: &mut Budget,
    ) -> Eval<Ty> {
        budget.step(caller)?;
        budget.with_call_frame(caller, |budget| {
            let mut member = |value| {
                self.template_data_type(environment, value, caller, budget)
                    .map(Member::plain)
            };
            match value {
                Value::Array(items) => {
                    let element = self.fresh();
                    for item in items.iter() {
                        let actual = self.template_data_type(environment, &item, caller, budget)?;
                        self.require(environment, caller, &actual, &element);
                    }
                    Ok(Ty::Array(Box::new(Member::plain(self.normalize(&element)))))
                }
                Value::Tuple(items) => {
                    Ok(Ty::Tuple(items.iter().map(member).collect::<Eval<_>>()?))
                }
                Value::Record(items) => {
                    let fields = items
                        .iter()
                        .map(|(key, item)| Ok((key.clone(), member(item)?)))
                        .collect::<Eval<_>>()?;
                    Ok(Ty::Record(fields, false))
                }
                Value::Type(_) | Value::TypeFnRef(_) | Value::Entity(_) | Value::Closure(_) => {
                    Err(Signal::Error(
                        Code::E0816,
                        caller,
                        "expected plain, inspectable static data",
                    ))
                }
                _ => Ok(self.value_static_ty(environment, value)),
            }
        })
    }

    // There is no caller AST for data supplied by a template. Evaluate each
    // entry predicate in the declaration's frame before entering the body.
    fn check_template_preconditions(
        &mut self,
        function: DefinitionId,
        declaration: &Function,
        generics: &HashMap<DefinitionId, GenericValue>,
        arguments: &[Value],
        caller: Span,
        budget: &mut Budget,
    ) -> Eval<()> {
        if declaration.signature.where_proofs.is_empty() {
            return Ok(());
        }
        let definition = self.hir.definition(function);
        let mut local = Env::new(definition.name.span.file, definition.scope);
        local.ctx.phase = Phase::TypeEval;
        local.ctx.caller_scope = Some(self.hir.module_scope(caller.file));
        local.flags.require_concrete_types = true;
        local.generics_mut().values.clone_from(generics);
        let mut slots = Frame::default();
        for (parameter, value) in declaration.signature.params.iter().zip(arguments) {
            if let Some(id) = parameter
                .name
                .as_ref()
                .and_then(|name| self.resolve(name.span))
            {
                slots.locals.insert(id, value.clone());
                local
                    .generics_mut()
                    .values
                    .insert(id, GenericValue::Data(value.clone()));
            }
        }
        for proof in &declaration.signature.where_proofs {
            let WhereProofKind::Entry(predicate) = &proof.kind else {
                continue;
            };
            let answer = match predicate {
                RefinementPred::Expr(expr) => {
                    self.evaluate(&mut local, &mut slots, *expr, budget)?
                }
                RefinementPred::Named(path) => {
                    self.eval_path(&mut local, &mut slots, path, budget)?
                }
                _ => {
                    return Err(Signal::Error(
                        Code::E0365,
                        caller,
                        "invalid static helper precondition",
                    ));
                }
            };
            if answer != Value::Bool(true) {
                self.diagnostics.push(
                    Diagnostic::error(
                        Code::E0364,
                        caller,
                        "static helper precondition does not hold",
                    )
                    .with_label(proof.span, "required here"),
                );
                break;
            }
        }
        Ok(())
    }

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
                    if let Some(view) = items.token_view() {
                        view.check(|item| {
                            self.check_static_data(program, item, &element.ty, caller, budget)
                        })?;
                    } else {
                        for item in items.iter() {
                            self.check_static_data(program, &item, &element.ty, caller, budget)?;
                        }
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

// Structural expansion checks concrete annotations in the declaration's
// module. The temporary checker cannot publish a binding, fact or effect.
impl TypedProgram {
    /// A callback bound is declared in the template owner's lexical scope.
    /// A copied declaration has no resolution at its expansion coordinates.
    pub fn template_type_guard(
        &self,
        site: Span,
        guard: &lang_syntax::syntax::Path,
        argument: Ty,
    ) -> bool {
        let Some(check) = self.hir.template_function(site, guard) else {
            return false;
        };
        let mut checker = Checker::for_static_evaluation(self);
        let mut env = Env::new(site.file, self.hir.module_scope(site.file));
        env.ctx.phase = Phase::TypeEval;
        checker.apply_resolved_static_check(
            &mut env,
            check,
            guard,
            &GenericValue::Type(argument),
            site,
        );
        checker.diagnostics.is_empty()
    }

    /// Use only a fully determined type. Returning a provisional inference
    /// variable would leak its checker-local identity into another session.
    pub fn observed_input_type(&self, span: Span) -> Option<Ty> {
        let ty = self.types.get(&span)?;
        if crate::subst::any_ty(ty, &mut |ty| {
            matches!(
                ty,
                Ty::Unknown | Ty::Infer(_) | Ty::Param(_) | Ty::Projection(..) | Ty::Computed(_)
            )
        }) {
            return None;
        }
        Some(match ty {
            Ty::Literal(value) => Ty::literal_base(value),
            _ => ty.clone(),
        })
    }

    pub fn template_alias_type(
        &self,
        owner: lang_source::span::FileId,
        id: lang_syntax::syntax::TypeId,
    ) -> Option<Ty> {
        let mut checker = Checker::for_static_evaluation(self);
        let mut env = Env::new(owner, self.hir.module_scope(owner));
        env.ctx.phase = Phase::TypeEval;
        let ty = checker.type_expr(&mut env, id);
        (checker.diagnostics.is_empty() && !matches!(ty, Ty::Unknown)).then_some(ty)
    }

    pub fn template_accepts_value(&self, site: Span, ty: &Ty, value: &Value) -> bool {
        let mut checker = Checker::for_static_evaluation(self);
        let mut budget = Budget::new(checker.budget);
        checker
            .check_static_data(self, value, ty, site, &mut budget)
            .is_ok()
            && checker.diagnostics.is_empty()
    }
}
