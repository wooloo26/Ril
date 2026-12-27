use std::collections::HashSet;

use lang_source::diag::Code;
use lang_syntax::syntax::{
    Expr, Function, GenericParam, Name, Obligations, Parameter, Path, RepVisibility, Signature,
    StmtId, StmtKind, Storage, Type, TypeDefinition, Variant, Visibility,
};

use super::{Frame, SignatureBarrier, Walk};
use crate::DefinitionKind;

impl Walk<'_> {
    pub(super) fn statement(&mut self, id: StmtId) {
        let stmt = self.ast.stmt(id);
        let previous = self.exposure;
        self.exposure = stmt
            .value
            .visibility
            .min(self.program.scope(self.scope).cap);
        if !matches!(stmt.value.kind, StmtKind::Type(_)) {
            for &attr in &stmt.value.attrs {
                self.expr(attr);
            }
        }
        match &stmt.value.kind {
            StmtKind::Function(fun) => self.function(fun),
            StmtKind::Type(decl) => {
                self.frames.push(Frame::default());
                self.generics(&decl.generics);
                for &attr in &stmt.value.attrs {
                    self.expr(attr);
                }
                match &decl.definition {
                    TypeDefinition::Data(ty) => {
                        match decl.rep_vis {
                            RepVisibility::Transparent => {}
                            RepVisibility::Package => {
                                self.exposure = self.exposure.min(Visibility::Package);
                            }
                            RepVisibility::Sub => {
                                self.exposure = Visibility::Private;
                            }
                        }
                        self.ty(*ty);
                        let record_fields = match &self.ast.ty(*ty).value {
                            Type::Record { fields, .. } => Some(fields.as_slice()),
                            Type::Refined(Some(base), _) => match &self.ast.ty(*base).value {
                                Type::Record { fields, .. } => Some(fields.as_slice()),
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some(fields) = record_fields
                            && !decl.guards.is_empty()
                        {
                            self.frames.push(Frame {
                                synthetic_labels: true,
                                ..Frame::default()
                            });
                            for field in fields {
                                let id =
                                    self.declare(&field.name, DefinitionKind::Local, None, false);
                                if let Some(frame) = self.frames.last_mut() {
                                    frame.bound.insert(field.name.value.clone(), id);
                                }
                            }
                            for guard in &decl.guards {
                                self.guard_path(guard);
                            }
                            self.frames.pop();
                        } else {
                            for guard in &decl.guards {
                                self.guard_path(guard);
                            }
                        }
                    }
                    TypeDefinition::Sum(variants) => {
                        match decl.rep_vis {
                            RepVisibility::Transparent => {}
                            RepVisibility::Package => {
                                self.exposure = self.exposure.min(Visibility::Package);
                            }
                            RepVisibility::Sub => {
                                self.exposure = Visibility::Private;
                            }
                        }
                        for variant in variants {
                            match variant {
                                Variant::Constructor { payload, attrs, .. } => {
                                    for &attr in attrs {
                                        self.expr(attr);
                                    }
                                    for &ty in payload.iter().flatten() {
                                        self.ty(ty);
                                    }
                                }
                                Variant::Spread(ty) => self.ty(*ty),
                            }
                        }
                    }
                    TypeDefinition::Function(params, expr) => {
                        self.generics(params);
                        self.expr(*expr);
                        if let Some(owner_id) = self.definition_at(decl.name.span)
                            && let Expr::Block { helpers, .. } = &self.ast.expr(*expr).value
                        {
                            for &helper in helpers {
                                if let StmtKind::Type(inner_decl) =
                                    &self.ast.stmt(helper).value.kind
                                    && let Some(inner_id) = self.definition_at(inner_decl.name.span)
                                {
                                    self.program.type_where_owner.insert(inner_id, owner_id);
                                }
                            }
                        }
                    }
                    TypeDefinition::BuiltinFunction(params, ret) => {
                        self.generics(params);
                        self.ty(*ret);
                    }
                    TypeDefinition::Unit | TypeDefinition::Sealed => {}
                }
                self.frames.pop();
            }
            StmtKind::Effect {
                name,
                generics,
                operations,
                ..
            } => {
                let previous = self.scope;
                if let Some(id) = self.definition_at(name.span)
                    && let DefinitionKind::Effect(_) = self.program.definition(id).kind
                {
                    // Effect generics and operation signatures resolve in the
                    // declaring scope plus the effect's generic frame.
                    self.frames.push(Frame::default());
                    self.generics(generics);
                    for &op in operations {
                        let op_stmt = self.ast.stmt(op);
                        for &attr in &op_stmt.value.attrs {
                            self.expr(attr);
                        }
                        if let StmtKind::Function(fun) = &op_stmt.value.kind {
                            self.function(fun);
                        }
                    }
                    self.frames.pop();
                }
                self.scope = previous;
            }
            StmtKind::EffectAlias {
                generics, items, ..
            } => {
                self.frames.push(Frame::default());
                self.generics(generics);
                for item in items {
                    self.resolve_effect_atom(item, false, true);
                }
                self.frames.pop();
            }
            StmtKind::ModuleForbids(forbids) => {
                for forbid in forbids {
                    self.resolve_effect_atom(forbid, true, true);
                }
            }
            StmtKind::Sub { name, items } => {
                if let Some(id) = self.definition_at(name.span)
                    && let DefinitionKind::Namespace(scope) = self.program.definition(id).kind
                {
                    let previous = std::mem::replace(&mut self.scope, scope);
                    for &item in items {
                        self.statement(item);
                    }
                    self.scope = previous;
                }
            }
            StmtKind::ForeignUse { items, .. } => {
                // Match `eff`: inner `decl` items inherit the `decl` header's visibility exposure
                // and resolve signatures directly in the enclosing declaring scope.
                for &item in items {
                    let decl_stmt = self.ast.stmt(item);
                    for &attr in &decl_stmt.value.attrs {
                        self.expr(attr);
                    }
                    if let StmtKind::Function(fun) = &decl_stmt.value.kind {
                        self.function(fun);
                    }
                }
            }
            StmtKind::Binding(binding) => {
                if let Some(ty) = binding.ty {
                    self.ty(ty);
                }
                for guard in &binding.guards {
                    self.guard_path(guard);
                }
                self.exposure = Visibility::Private;
                if let Some(value) = binding.value {
                    self.expr(value);
                }
                if let Some(fallback) = binding.fallback {
                    self.expr(fallback);
                }
                self.bind_pattern(binding.pattern, false);
            }
            StmtKind::Defer { guard, body } => {
                if let Some(name) = guard {
                    self.resolve_name(name);
                }
                let prev_funcs = std::mem::take(&mut self.funcs);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_barrier += 1;
                self.expr(*body);
                self.in_barrier -= 1;
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.funcs = prev_funcs;
            }
            StmtKind::With(handlers) => {
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                for handler in handlers {
                    self.resolve_handler_operation(&handler.operation);
                    self.expr(handler.value);
                }
                self.fn_top_block = prev_top;
            }
            StmtKind::WithExpr { desugared, .. } => {
                self.expr(*desugared);
            }
            StmtKind::Expr(expr) => self.expr(*expr),
            StmtKind::Import(import) => {
                if !self.frames.is_empty() {
                    self.local_import(import);
                }
            }
            StmtKind::Resource(_) | StmtKind::Error => {}
        }
        self.exposure = previous;
    }

    pub(super) fn function(&mut self, function: &Function) {
        let previous_recurs = std::mem::take(&mut self.recurs);
        let previous_barrier = self.signature.take();
        let mut below = HashSet::new();
        if let Some(body) = function.body
            && let Expr::Block { helpers, .. } = &self.ast.expr(body).value
        {
            below.extend(
                helpers
                    .iter()
                    .filter_map(|&item| self.declaration_name(item).map(|name| name.value.clone())),
            );
        }
        self.funcs += 1;
        self.frames.push(Frame::default());
        self.generics(&function.generics);
        self.hoist(&function.helpers);
        self.signature = Some(SignatureBarrier {
            names: below.clone(),
            code: Code::E0705,
        });
        for &item in &function.helpers {
            if let Some(name) = self.declaration_name(item)
                && below.contains(&name.value)
            {
                self.report(
                    Code::E0203,
                    name.span,
                    "duplicate declaration across where scopes",
                );
            }
            self.statement(item);
        }
        self.signature = Some(SignatureBarrier {
            names: below,
            code: Code::E0706,
        });
        for parameter in &function.signature.params {
            if let Some(name) = &parameter.name {
                self.declare(name, DefinitionKind::Local, None, false);
            }
        }
        self.signature(&function.signature);
        self.signature = previous_barrier;
        self.exposure = Visibility::Private;
        if let Some(body) = function.body {
            let prev_top = std::mem::replace(&mut self.fn_top_block, true);
            let prev_barrier = std::mem::take(&mut self.in_barrier);
            self.expr(body);
            self.in_barrier = prev_barrier;
            self.fn_top_block = prev_top;
        }
        self.frames.pop();
        self.funcs -= 1;
        self.recurs = previous_recurs;
    }

    pub(super) fn refinement_pred(
        &mut self,
        pred: &lang_syntax::syntax::RefinementPred,
        is_pipe_guard: bool,
    ) {
        match pred {
            lang_syntax::syntax::RefinementPred::Named(path) => {
                if is_pipe_guard {
                    self.guard_path(path);
                } else {
                    self.path(path);
                }
            }
            lang_syntax::syntax::RefinementPred::Expr(expr) => self.expr(*expr),
            lang_syntax::syntax::RefinementPred::Lambda { param, body, .. } => {
                self.frames.push(Frame::default());
                let id = self.declare(param, DefinitionKind::Local, None, false);
                if let Some(frame) = self.frames.last_mut() {
                    frame.bound.insert(param.value.clone(), id);
                }
                self.expr(*body);
                self.frames.pop();
            }
            lang_syntax::syntax::RefinementPred::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
        }
    }

    pub(super) fn signature(&mut self, signature: &Signature) {
        let prev_owner = self.implicit_index_owner.replace(signature.arrow_span);
        let prev_in_ty = std::mem::replace(&mut self.in_type_expr, true);
        for parameter in &signature.params {
            self.parameter(parameter);
        }
        self.in_type_expr = false;
        self.obligations(&signature.obligations);
        self.in_type_expr = true;
        if let Some(result) = signature.result {
            self.ty(result);
        }
        for guard in &signature.guards {
            self.guard_path(guard);
        }
        self.in_type_expr = false;
        for wp in &signature.where_proofs {
            match &wp.kind {
                lang_syntax::syntax::WhereProofKind::Entry(pred)
                | lang_syntax::syntax::WhereProofKind::Exit(pred) => {
                    self.refinement_pred(pred, false);
                }
                lang_syntax::syntax::WhereProofKind::Recur(measures) => {
                    for &m in measures {
                        self.expr(m);
                    }
                }
            }
        }
        for source in &signature.result_sources {
            self.resolve_name(source);
        }
        self.in_type_expr = prev_in_ty;
        self.implicit_index_owner = prev_owner;
    }

    pub(super) fn parameter(&mut self, parameter: &Parameter) {
        if let Some(ty) = parameter.ty {
            self.ty(ty);
        }
        for guard in &parameter.guards {
            self.guard_path(guard);
        }
        if let Some(value) = parameter.default {
            let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
            self.expr(value);
            self.in_type_expr = prev_in_ty;
        }
    }

    pub(super) fn generics(&mut self, parameters: &[GenericParam]) {
        for param in parameters {
            let id = self.declare(&param.name, DefinitionKind::Generic, None, false);
            if param.is_effect {
                self.program.effect_params.insert(id, false);
            }
        }
        for param in parameters {
            for &bound in &param.bound {
                self.ty(bound);
            }
            for guard in &param.guards {
                self.guard_path(guard);
            }
            if let Some(default) = &param.default {
                let expects_value = param
                    .name
                    .value
                    .starts_with(|c: char| c.is_ascii_lowercase() || c == '_');
                self.argument_with_kind(default, Some(expects_value));
            }
        }
    }

    pub(super) fn resolve_handler_operation(&mut self, op: &Path) {
        let before = self.errors.len();
        self.path(op);
        if self.definition_at(op.span).is_none()
            && let [mod_seg, op_seg] = op.segments.as_slice()
            && let Some(crate::Resolution::Module(mod_scope)) =
                self.program.resolutions.get(&mod_seg.name.span).copied()
            && let Ok(crate::Target::Def(eff_def)) =
                self.program
                    .lookup(self.scope, mod_scope, &mod_seg.name, Code::E0209)
            && let DefinitionKind::Effect(eff_scope) = self.program.definition(eff_def).kind
            && let Ok(crate::Target::Def(op_def)) =
                self.program
                    .lookup(self.scope, eff_scope, &op_seg.name, Code::E0209)
        {
            self.errors.truncate(before);
            self.program
                .resolutions
                .insert(mod_seg.name.span, crate::Resolution::Definition(eff_def));
            self.program
                .resolutions
                .insert(op_seg.name.span, crate::Resolution::Definition(op_def));
            self.program
                .resolutions
                .insert(op.span, crate::Resolution::Definition(op_def));
        }
    }

    pub(super) fn resolve_effect_path(&mut self, effect: &Path) {
        self.resolve_effect_atom(effect, false, true);
    }

    pub(super) fn resolve_effect_atom(
        &mut self,
        effect: &Path,
        allow_all: bool,
        allow_behavior: bool,
    ) {
        if let [seg] = effect.segments.as_slice()
            && seg.arguments.is_empty()
            && (seg.name.value == "io"
                || (allow_all && seg.name.value == "all")
                || (allow_behavior
                    && lang_syntax::syntax::ForbiddenBehavior::from_name(&seg.name.value)
                        .is_some()))
        {
            return;
        }
        let before = self.errors.len();
        self.path(effect);
        if self.definition_at(effect.span).is_none()
            && let [seg] = effect.segments.as_slice()
            && let Some(crate::Resolution::Module(mod_scope)) =
                self.program.resolutions.get(&effect.span).copied()
            && let Ok(crate::Target::Def(def)) =
                self.program
                    .lookup(self.scope, mod_scope, &seg.name, Code::E0620)
            && matches!(
                self.program.definition(def).kind,
                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
            )
        {
            self.program
                .resolutions
                .insert(effect.span, crate::Resolution::Definition(def));
            self.program
                .resolutions
                .insert(seg.name.span, crate::Resolution::Definition(def));
        }
        if let Some(def) = self.definition_at(effect.span) {
            if !matches!(
                self.program.definition(def).kind,
                DefinitionKind::Effect(_) | DefinitionKind::EffectAlias
            ) && !self.program.is_effect_param(def)
            {
                self.report(
                    Code::E0620,
                    effect.span,
                    "effect label must name a declared effect, effect alias, or effect row parameter",
                );
            }
        } else if self.errors.len() == before
            || self
                .errors
                .get(before)
                .is_some_and(|diag| diag.code == Some(Code::E0204))
        {
            self.errors.truncate(before);
            self.report(
                Code::E0620,
                effect.span,
                "effect label must name a declared effect, effect alias, or effect row parameter",
            );
        }
    }

    pub(super) fn obligations(&mut self, obligations: &Obligations) {
        for effect in &obligations.effects {
            self.resolve_effect_atom(effect, false, true);
        }
        for forbid in &obligations.forbids {
            self.resolve_effect_atom(forbid, true, true);
        }
        for clause in &obligations.state {
            for (mode, binding) in &clause.bindings {
                self.storage(mode);
                if !binding.segments.is_empty() {
                    self.path(binding);
                }
            }
        }
    }

    pub(super) fn storage(&mut self, storage: &Storage) {
        if let Some(path) = &storage.slot_path {
            self.path(path);
        }
        if let Some(path) = &storage.mode_path {
            self.path(path);
        }
        if let Some(expr) = storage.slot_expr {
            self.expr(expr);
        }
        if let Some(expr) = storage.access_expr {
            self.expr(expr);
        }
    }

    pub(super) fn hoist(&mut self, helpers: &[StmtId]) {
        for &item in helpers {
            if let Some(name) = self.declaration_name(item).cloned() {
                let kind = match &self.ast.stmt(item).value.kind {
                    StmtKind::Function(_) => DefinitionKind::Function,
                    StmtKind::Type(declaration) => {
                        if let TypeDefinition::Sum(variants) = &declaration.definition {
                            self.hoist_sum(&name, item, variants);
                            continue;
                        }
                        DefinitionKind::Type
                    }
                    StmtKind::EffectAlias { .. } => DefinitionKind::EffectAlias,
                    StmtKind::Effect { operations, .. } => {
                        let namespace = self.program.child(self.scope, Visibility::Private, false);
                        let effect = self.declare(
                            &name,
                            DefinitionKind::Effect(namespace),
                            Some(item),
                            false,
                        );
                        self.program.local_effects.insert(effect);
                        for &operation in operations {
                            if let StmtKind::Function(function) =
                                &self.ast.stmt(operation).value.kind
                                && let Err(error) = self.program.register(
                                    namespace,
                                    function.name.clone(),
                                    DefinitionKind::Function,
                                    operation,
                                    Visibility::Public,
                                )
                            {
                                self.errors.push(error);
                            }
                        }
                        continue;
                    }
                    _ => DefinitionKind::Type,
                };
                let id = self.declare(&name, kind, Some(item), false);
                if kind == DefinitionKind::Type {
                    self.local_types.insert(id);
                }
            }
        }
    }

    fn hoist_sum(&mut self, name: &Name, item: StmtId, variants: &[Variant]) {
        let namespace = self.program.child(self.scope, Visibility::Private, false);
        let sum = self.declare(name, DefinitionKind::Sum(namespace), Some(item), false);
        self.local_types.insert(sum);
        for variant in variants {
            let Variant::Constructor { name, .. } = variant else {
                continue;
            };
            if let Err(error) = self.program.register(
                namespace,
                name.clone(),
                DefinitionKind::Variant(sum),
                item,
                Visibility::Public,
            ) {
                self.errors.push(error);
            }
        }
    }

    pub(super) fn block(&mut self, statements: &[StmtId], helpers: &[StmtId]) {
        let is_fn_top = std::mem::replace(&mut self.fn_top_block, false);
        self.frames.push(Frame::default());
        self.hoist(helpers);
        for &item in statements {
            if matches!(self.ast.stmt(item).value.kind, StmtKind::WithExpr { .. }) {
                break;
            }
            if let StmtKind::Binding(binding) = &self.ast.stmt(item).value.kind {
                self.reserve_pattern(binding.pattern);
            }
        }
        if !helpers.is_empty() {
            let mut available = self.frames.last().cloned().unwrap_or_default();
            available.bound.append(&mut available.future);
            let saved = self.frames.pop();
            self.frames.push(available);
            for &item in helpers {
                let prev = self.helper;
                self.helper = self
                    .declaration_name(item)
                    .and_then(|name| self.definition_at(name.span));
                self.statement(item);
                self.helper = prev;
            }
            self.frames.pop();
            if let Some(saved) = saved {
                self.frames.push(saved);
            }
        }
        let saved_funcs = self.funcs;
        let saved_recurs = self.recurs.clone();
        let saved_barrier = self.in_barrier;
        let mut entered_nested_ctl = false;
        for &item in statements {
            if let StmtKind::WithExpr { desugared, .. } = self.ast.stmt(item).value.kind {
                let target_call = match &self.ast.expr(desugared).value {
                    Expr::Unary { op, value } if op.value == "?" => *value,
                    _ => desugared,
                };
                if let Expr::Call { callee, args } = &self.ast.expr(target_call).value
                    && let Some((last_arg, init_args)) = args.split_last()
                    && let Expr::Closure { params, body, .. } = &self.ast.expr(last_arg.value).value
                {
                    let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                    self.expr(*callee);
                    for arg in init_args {
                        self.expr(arg.value);
                    }
                    self.fn_top_block = prev_top;
                    if is_fn_top {
                        let recurs = std::mem::take(&mut self.recurs);
                        self.funcs += 1;
                        self.frames.push(Frame::default());
                        for parameter in params {
                            self.parameter(parameter);
                            if let Some(pattern) = parameter.pattern {
                                self.bind_pattern(pattern, false);
                            } else if let Some(name) = &parameter.name {
                                self.declare(name, DefinitionKind::Local, None, false);
                            }
                        }
                        let prev_top = std::mem::replace(&mut self.fn_top_block, true);
                        self.expr(*body);
                        self.fn_top_block = prev_top;
                        self.frames.pop();
                        self.funcs -= 1;
                        self.recurs = recurs;
                    } else {
                        let prev_funcs = std::mem::take(&mut self.funcs);
                        let prev_recurs = std::mem::take(&mut self.recurs);
                        self.in_barrier += 1;
                        self.frames.push(Frame::default());
                        for parameter in params {
                            self.parameter(parameter);
                            if let Some(pattern) = parameter.pattern {
                                self.bind_pattern(pattern, false);
                            } else if let Some(name) = &parameter.name {
                                self.declare(name, DefinitionKind::Local, None, false);
                            }
                        }
                        let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                        self.expr(*body);
                        self.fn_top_block = prev_top;
                        self.frames.pop();
                        self.in_barrier -= 1;
                        self.funcs = prev_funcs;
                        self.recurs = prev_recurs;
                    }
                } else {
                    self.expr(desugared);
                }
                break;
            }
            if !is_fn_top
                && !entered_nested_ctl
                && matches!(
                    &self.ast.stmt(item).value.kind,
                    StmtKind::With(handlers) if handlers.iter().any(|h| h.is_ctl)
                )
            {
                self.statement(item);
                self.funcs = 0;
                self.recurs.clear();
                self.in_barrier += 1;
                entered_nested_ctl = true;
            } else {
                self.statement(item);
            }
        }
        self.funcs = saved_funcs;
        self.recurs = saved_recurs;
        self.in_barrier = saved_barrier;
        self.frames.pop();
    }
}
