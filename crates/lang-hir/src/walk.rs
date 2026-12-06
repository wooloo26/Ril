use std::{
    collections::{BTreeMap, HashMap, HashSet},
    sync::Arc,
};

use lang_source::{
    diag::{Code, Diagnostic},
    span::Span,
};

use lang_syntax::syntax::{
    Ast, Condition, Expr, ExprId, FieldTail, Function, GenericArg, GenericParam, Import,
    ImportTarget, Member, Name, Obligations, Parameter, Path, Pattern, PatternId, Signature,
    StmtId, StmtKind, Storage, StringPart, Transfer, Type, TypeDefinition, TypeId, TypeKind,
    Variant, Visibility,
};

use super::{DefinitionId, DefinitionKind, Program, Resolution, ScopeId, Target};

pub(super) fn check(program: &mut Program, errors: &mut Vec<Diagnostic>) {
    let units: Vec<_> = program
        .roots
        .iter()
        .map(|(&file, &scope)| (file, scope))
        .collect();
    for (file, scope) in units {
        let Some(ast) = program
            .files
            .get(&file)
            .map(|source| Arc::clone(&source.ast))
        else {
            continue;
        };
        let mut walk = Walk {
            ast: &ast,
            program,
            errors,
            scope,
            frames: Vec::new(),
            refs: HashMap::new(),
            local_types: HashSet::new(),
            helper: None,
            signature: None,
            exposure: Visibility::Private,
            funcs: 0,
            recurs: Vec::new(),
            in_barrier: 0,
            fn_top_block: false,
            field_default: false,
            implicit_index_owner: None,
            in_type_expr: false,
        };
        for &item in &ast.items {
            walk.statement(item);
        }
    }
}

#[derive(Clone, Default)]
struct Frame {
    bound: BTreeMap<String, DefinitionId>,
    future: BTreeMap<String, DefinitionId>,
    imported: BTreeMap<String, Target>,
    /// True for synthetic label frames (`Type::Record` field defaults and `Type::Callable` param names)
    /// which are field/parameter labels rather than value bindings shadowing outer/prelude names.
    synthetic_labels: bool,
}

struct SignatureBarrier {
    names: HashSet<String>,
    code: Code,
}

struct Walk<'a> {
    ast: &'a Ast,
    program: &'a mut Program,
    errors: &'a mut Vec<Diagnostic>,
    scope: ScopeId,
    frames: Vec<Frame>,
    refs: HashMap<DefinitionId, HashSet<DefinitionId>>,
    local_types: HashSet<DefinitionId>,
    helper: Option<DefinitionId>,
    signature: Option<SignatureBarrier>,
    exposure: Visibility,
    funcs: usize,
    recurs: Vec<Vec<(String, DefinitionId)>>,
    in_barrier: usize,
    fn_top_block: bool,
    field_default: bool,
    implicit_index_owner: Option<Span>,
    in_type_expr: bool,
}

impl Walk<'_> {
    fn report(&mut self, code: Code, span: Span, message: impl Into<String>) {
        self.errors.push(Diagnostic::error(code, span, message));
    }

    fn definition_at(&self, span: Span) -> Option<DefinitionId> {
        match self.program.resolve(span) {
            Some(Resolution::Definition(id)) => Some(id),
            _ => None,
        }
    }

    fn declaration_name(&self, item: StmtId) -> Option<&Name> {
        match &self.ast.stmt(item).value.kind {
            StmtKind::Function(fun) => Some(&fun.name),
            StmtKind::Type(decl) => Some(&decl.name),
            StmtKind::Effect { name, .. } | StmtKind::Sub { name, .. } => Some(name),
            _ => None,
        }
    }

    /// Checks whether declaring or importing `name` violates Ril's shadowing rule:
    /// only inner local variables (`DefinitionKind::Local`) may shadow outer local variables;
    /// all other shadowing (declarations, imports, prelude, module items) fails `E0203`.
    fn check_shadowing(&mut self, name: &Name, kind: DefinitionKind, is_import: bool) -> bool {
        if matches!(kind, DefinitionKind::Variant(_)) && !is_import {
            return true;
        }
        if matches!(name.value.as_str(), "Type" | "Super") {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate or protected name {}", name.value),
            );
            return false;
        }
        let Some(current) = self.frames.last() else {
            return true;
        };
        if current.bound.contains_key(&name.value)
            || current.future.contains_key(&name.value)
            || current.imported.contains_key(&name.value)
        {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate or protected name {}", name.value),
            );
            return false;
        }
        if current.synthetic_labels {
            return true;
        }
        let is_local_var = !is_import && kind == DefinitionKind::Local;
        // Check enclosing frames.
        for outer in self.frames.iter().rev().skip(1) {
            if outer.synthetic_labels {
                continue;
            }
            if outer.imported.contains_key(&name.value) {
                self.report(
                    Code::E0203,
                    name.span,
                    format!("name {} shadows an outer import", name.value),
                );
                return false;
            }
            if let Some(&id) = outer
                .bound
                .get(&name.value)
                .or_else(|| outer.future.get(&name.value))
            {
                let outer_is_local = self.program.definition(id).kind == DefinitionKind::Local;
                if !(is_local_var && outer_is_local) {
                    self.report(
                        Code::E0203,
                        name.span,
                        format!("name {} shadows an outer declaration", name.value),
                    );
                    return false;
                }
            }
        }
        // Check enclosing module/`sub` scope.
        if self
            .program
            .scope(self.scope)
            .names
            .contains_key(&name.value)
        {
            self.report(
                Code::E0203,
                name.span,
                format!("name {} shadows a module declaration", name.value),
            );
            return false;
        }
        // Check ambient prelude for non-stdlib files.
        let file = self.program.scope(self.scope).file;
        if !self.program.is_stdlib_file(file) && self.program.is_prelude_public_name(&name.value) {
            self.report(
                Code::E0203,
                name.span,
                format!("name {} shadows a prelude binding", name.value),
            );
            return false;
        }
        true
    }

    fn declare(
        &mut self,
        name: &Name,
        kind: DefinitionKind,
        stmt: Option<StmtId>,
        defer: bool,
    ) -> DefinitionId {
        if let Some(id) = self.definition_at(name.span) {
            return id;
        }
        let id = self
            .program
            .new_def(self.scope, name.clone(), kind, stmt, Visibility::Private);
        if name.value != "_"
            && !self.frames.is_empty()
            && self.check_shadowing(name, kind, false)
            && let Some(frame) = self.frames.last_mut()
        {
            if defer {
                frame.future.insert(name.value.clone(), id);
            } else {
                frame.bound.insert(name.value.clone(), id);
            }
        }
        id
    }

    fn statement(&mut self, id: StmtId) {
        let stmt = self.ast.stmt(id);
        let previous = self.exposure;
        self.exposure = stmt
            .value
            .visibility
            .min(self.program.scope(self.scope).cap);
        for &attr in &stmt.value.attrs {
            self.expr(attr);
        }
        match &stmt.value.kind {
            StmtKind::Function(fun) => self.function(fun),
            StmtKind::Type(decl) => {
                self.frames.push(Frame::default());
                self.generics(&decl.generics);
                match &decl.definition {
                    TypeDefinition::Data(ty) => {
                        if decl.kind == TypeKind::Opaque {
                            self.exposure = if decl.pkg_opaque {
                                self.exposure.min(Visibility::Package)
                            } else {
                                Visibility::Private
                            };
                        }
                        self.ty(*ty);
                        for guard in &decl.guards {
                            self.path(guard);
                        }
                    }
                    TypeDefinition::Sum(variants) => {
                        if decl.kind == TypeKind::Opaque {
                            self.exposure = if decl.pkg_opaque {
                                self.exposure.min(Visibility::Package)
                            } else {
                                Visibility::Private
                            };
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
                    }
                    TypeDefinition::BuiltinFunction(params, ret) => {
                        self.generics(params);
                        self.ty(*ret);
                    }
                    TypeDefinition::Opaque => {}
                }
                self.frames.pop();
            }
            StmtKind::Effect {
                name,
                generics,
                operations,
                spreads,
            } => {
                let previous = self.scope;
                if let Some(id) = self.definition_at(name.span)
                    && let DefinitionKind::Effect(_) = self.program.definition(id).kind
                {
                    // Effect generics, spreads, and operation signatures all resolve in the
                    // declaring scope plus the effect's generic frame.
                    self.frames.push(Frame::default());
                    self.generics(generics);
                    for &spread in spreads {
                        self.ty(spread);
                    }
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
            StmtKind::Binding {
                pattern,
                ty,
                guards,
                value,
                fallback,
                ..
            } => {
                if let Some(ty) = ty {
                    self.ty(*ty);
                }
                for guard in guards {
                    self.path(guard);
                }
                self.exposure = Visibility::Private;
                if let Some(value) = value {
                    self.expr(*value);
                }
                if let Some(fallback) = fallback {
                    self.expr(*fallback);
                }
                self.bind_pattern(*pattern, false);
            }
            StmtKind::Defer(expr) => {
                let prev_funcs = std::mem::take(&mut self.funcs);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_barrier += 1;
                self.expr(*expr);
                self.in_barrier -= 1;
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.funcs = prev_funcs;
            }
            StmtKind::With(handler) => {
                self.path(&handler.operation);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.expr(handler.value);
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

    fn function(&mut self, function: &Function) {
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

    fn refinement_pred(&mut self, pred: &lang_syntax::syntax::RefinementPred) {
        match pred {
            lang_syntax::syntax::RefinementPred::Named(path) => self.path(path),
            lang_syntax::syntax::RefinementPred::Expr(expr) => self.expr(*expr),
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

    fn signature(&mut self, signature: &Signature) {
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
            self.path(guard);
        }
        self.in_type_expr = false;
        for wp in &signature.where_proofs {
            self.refinement_pred(&wp.pred);
        }
        for source in &signature.result_sources {
            self.resolve_name(source);
        }
        self.in_type_expr = prev_in_ty;
        self.implicit_index_owner = prev_owner;
    }

    fn parameter(&mut self, parameter: &Parameter) {
        if let Some(ty) = parameter.ty {
            self.ty(ty);
        }
        for guard in &parameter.guards {
            self.path(guard);
        }
        if let Some(value) = parameter.default {
            let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
            self.expr(value);
            self.in_type_expr = prev_in_ty;
        }
    }

    fn generics(&mut self, parameters: &[GenericParam]) {
        for param in parameters {
            let id = self.declare(&param.name, DefinitionKind::Generic, None, false);
            if param.is_effect {
                self.program.effect_params.insert(id, param.direct_only);
            }
        }
        for param in parameters {
            for &bound in &param.bound {
                self.ty(bound);
            }
            for guard in &param.guards {
                self.path(guard);
            }
            if let Some(default) = &param.default {
                self.argument(default);
            }
        }
    }

    fn resolve_effect_path(&mut self, effect: &Path) {
        if !matches!(effect.segments.as_slice(), [seg] if seg.name.value == "io") {
            let before = self.errors.len();
            self.path(effect);
            if let Some(def) = self.definition_at(effect.span) {
                if !matches!(self.program.definition(def).kind, DefinitionKind::Effect(_))
                    && !self.program.is_effect_param(def)
                {
                    self.report(
                        Code::E0620,
                        effect.span,
                        "effect label must name a declared effect or effect row parameter",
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
                    "effect label must name a declared effect or effect row parameter",
                );
            }
        }
    }

    fn obligations(&mut self, obligations: &Obligations) {
        for effect in &obligations.effects {
            self.resolve_effect_path(effect);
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

    fn storage(&mut self, storage: &Storage) {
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

    fn hoist(&mut self, helpers: &[StmtId]) {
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

    fn block(&mut self, statements: &[StmtId], helpers: &[StmtId]) {
        let is_fn_top = std::mem::replace(&mut self.fn_top_block, false);
        self.frames.push(Frame::default());
        self.hoist(helpers);
        for &item in statements {
            if matches!(self.ast.stmt(item).value.kind, StmtKind::WithExpr { .. }) {
                break;
            }
            if let StmtKind::Binding { pattern, .. } = self.ast.stmt(item).value.kind {
                self.reserve_pattern(pattern);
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
                if let Expr::Call { callee, args } = &self.ast.expr(desugared).value
                    && let Some((last_arg, init_args)) = args.split_last()
                    && let Expr::Closure { body, .. } = &self.ast.expr(last_arg.value).value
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
                    StmtKind::With(handler) if handler.is_ctl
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

    fn expr(&mut self, id: ExprId) {
        let node = self.ast.expr(id);
        match &node.value {
            Expr::Path(path) => self.path(path),
            Expr::Block {
                statements,
                helpers,
            } => self.block(statements, helpers),
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                let has_ctl = handlers.iter().any(|handler| handler.is_ctl);
                for handler in handlers {
                    self.path(&handler.operation);
                    self.expr(handler.value);
                }
                if has_ctl {
                    let prev_funcs = std::mem::take(&mut self.funcs);
                    let prev_recurs = std::mem::take(&mut self.recurs);
                    self.in_barrier += 1;
                    self.block(statements, helpers);
                    self.in_barrier -= 1;
                    self.recurs = prev_recurs;
                    self.funcs = prev_funcs;
                } else {
                    self.block(statements, helpers);
                }
                self.fn_top_block = prev_top;
            }
            Expr::Unary { op, value } => {
                if op.value == "?" && self.funcs == 0 {
                    if self.in_barrier > 0 {
                        self.report(
                            Code::E0707,
                            op.span,
                            "propagation cannot escape a defer or ctl handler boundary",
                        );
                    } else {
                        self.report(
                            Code::E0205,
                            op.span,
                            "propagation requires an enclosing function",
                        );
                    }
                }
                self.expr(*value);
            }
            Expr::Binary { left, right, .. } => {
                self.expr(*left);
                self.expr(*right);
            }
            Expr::Cast { value, target } => {
                self.expr(*value);
                self.ty(*target);
            }
            Expr::Pipeline { value, target, .. } => {
                self.expr(*value);
                self.expr(*target);
            }
            Expr::In { value, target, .. } => {
                self.expr(*value);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(e) => self.expr(*e),
                }
            }
            Expr::Interpolated(parts) => {
                for part in parts {
                    if let StringPart::Interpolation(id) = part {
                        self.expr(*id);
                    }
                }
            }
            Expr::Member { base, member, .. } => {
                self.expr(*base);
                self.member(member);
            }
            Expr::Raw(base) => self.expr(*base),
            Expr::Index { base, index, .. } => {
                self.expr(*base);
                self.expr(*index);
            }
            Expr::Range { start, end, .. } => {
                for &id in start.iter().chain(end) {
                    self.expr(id);
                }
            }
            Expr::Call { callee, args } => {
                self.expr(*callee);
                for argument in args {
                    self.expr(argument.value);
                }
            }
            Expr::Wrap { path, args } => {
                self.path(path);
                for argument in args {
                    self.expr(argument.value);
                }
            }
            Expr::DynamicMember { path, member, args } => {
                self.path(path);
                self.expr(*member);
                for argument in args.iter().flatten() {
                    self.expr(argument.value);
                }
            }
            Expr::Record { name, fields } => {
                if let Some(name) = name {
                    self.path(name);
                }
                let mut names = HashSet::new();
                for field in fields {
                    if !names.insert(&field.name.value) {
                        self.report(Code::E0210, field.name.span, "duplicate record field");
                    }
                    self.storage(&field.storage);
                    if let Some(value) = field.value {
                        self.expr(value);
                    } else {
                        self.resolve_name(&field.name);
                    }
                }
            }
            Expr::MappedRecord {
                name,
                storage,
                pattern,
                iterable,
                value,
            } => {
                if let Some(name) = name {
                    self.path(name);
                }
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                self.expr(*value);
                self.frames.pop();
            }
            Expr::MappedTuple {
                pattern,
                iterable,
                value,
            } => {
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.expr(*value);
                self.frames.pop();
            }
            Expr::Array(values) | Expr::Tuple(values) => {
                for &value in values {
                    self.expr(value);
                }
            }
            Expr::Map(entries) => {
                for &(key, value) in entries {
                    self.expr(key);
                    self.expr(value);
                }
            }
            Expr::Quote(ty) => self.ty(*ty),
            Expr::Meta(inner) => {
                let prev_funcs = std::mem::take(&mut self.funcs);
                let prev_recurs = std::mem::take(&mut self.recurs);
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.in_barrier += 1;
                self.expr(*inner);
                self.in_barrier -= 1;
                self.fn_top_block = prev_top;
                self.recurs = prev_recurs;
                self.funcs = prev_funcs;
            }
            Expr::MetaBlock { deps, body } => {
                for dep in deps {
                    let path = lang_syntax::syntax::Path {
                        segments: vec![lang_syntax::syntax::Segment {
                            name: dep.clone(),
                            arguments: Vec::new(),
                        }],
                        span: dep.span,
                    };
                    self.path(&path);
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
            Expr::If {
                condition, yes, no, ..
            } => {
                self.condition(condition, *yes);
                if let Some(no) = no {
                    self.expr(*no);
                }
            }
            Expr::RecurLoop {
                inits,
                spec,
                body,
                exit,
            } => {
                for init in inits {
                    self.expr(init.value);
                }
                self.frames.push(Frame::default());
                let mut slot_names: Vec<(String, DefinitionId)> = Vec::new();
                for init in inits {
                    self.bind_pattern(init.pattern, false);
                    let collect_slot_name =
                        |pat_id: PatternId,
                         frames: &[Frame],
                         out: &mut Vec<(String, DefinitionId)>| {
                            let pat = match &self.ast.pattern(pat_id).value {
                                Pattern::Typed { pattern, .. } => &self.ast.pattern(*pattern).value,
                                other => other,
                            };
                            match pat {
                                Pattern::Binding(_, name) => {
                                    if let Some(&def) =
                                        frames.last().and_then(|f| f.bound.get(&name.value))
                                    {
                                        out.push((name.value.clone(), def));
                                    }
                                }
                                Pattern::RangeBind { lo, hi, .. } => {
                                    for n in [lo, hi] {
                                        if let Some(&def) =
                                            frames.last().and_then(|f| f.bound.get(&n.value))
                                        {
                                            out.push((n.value.clone(), def));
                                        }
                                    }
                                }
                                _ => {}
                            }
                        };
                    collect_slot_name(init.pattern, &self.frames, &mut slot_names);
                }
                self.hoist(&spec.helpers);
                for &helper in &spec.helpers {
                    self.statement(helper);
                }
                for inv in &spec.invariants {
                    self.refinement_pred(&inv.pred);
                }
                let prev_top = std::mem::replace(&mut self.fn_top_block, false);
                self.recurs.push(slot_names);
                self.expr(*body);
                self.recurs.pop();
                self.fn_top_block = prev_top;
                self.check_recur_tail(*body, true);
                if let Some(exit) = exit {
                    self.expr(*exit);
                }
                self.frames.pop();
            }
            Expr::RecurJump { args } => {
                if self.recurs.is_empty() {
                    self.report(
                        Code::E0707,
                        node.span,
                        "recur(...) has no enclosing recur loop",
                    );
                } else if args.iter().any(|a| a.name.is_some())
                    && let Some(slots) = self.recurs.last().cloned()
                {
                    let passed: HashSet<&str> = args
                        .iter()
                        .filter_map(|a| a.name.as_ref().map(|n| n.value.as_str()))
                        .collect();
                    for (slot_name, slot_def) in &slots {
                        if !passed.contains(slot_name.as_str()) {
                            let current = self
                                .frames
                                .iter()
                                .rev()
                                .find_map(|f| f.bound.get(slot_name).copied());
                            if current.is_some_and(|def| def != *slot_def) {
                                self.report(
                                    Code::E0203,
                                    node.span,
                                    format!(
                                        "omitted recur state binding '{slot_name}' is shadowed in this scope; pass '{slot_name}: ...' explicitly"
                                    ),
                                );
                            }
                        }
                    }
                }
                for arg in args {
                    self.recur_arg_expr(arg.value);
                }
            }
            Expr::Match { arms, value, .. } => {
                self.expr(*value);
                for arm in arms {
                    self.frames.push(Frame::default());
                    self.bind_pattern(arm.pattern, false);
                    if let Some(guard) = &arm.guard {
                        self.condition_items(guard);
                    }
                    self.expr(arm.body);
                    self.frames.pop();
                }
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                self.frames.push(Frame::default());
                self.hoist(helpers);
                for &helper in helpers {
                    self.statement(helper);
                }
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => self.expr(*body),
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.condition(condition, *body);
                        }
                    }
                }
                self.frames.pop();
            }
            Expr::Closure {
                params,
                obligations,
                body,
            } => {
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
                self.obligations(obligations);
                self.expr(*body);
                self.frames.pop();
                self.funcs -= 1;
                self.recurs = recurs;
            }
            Expr::Accessor(path) => {
                for (_, member) in path {
                    self.member(member);
                }
            }
            Expr::Transfer {
                kind: Transfer::Return,
                value,
            } => {
                if self.funcs == 0 {
                    self.report(Code::E0707, node.span, "control transfer has no target");
                }
                if let Some(value) = value {
                    self.expr(*value);
                }
            }
            Expr::Literal(_) | Expr::Unit | Expr::Hole => {}
        }
    }

    fn check_recur_tail_block(&mut self, statements: &[StmtId], helpers: &[StmtId], in_tail: bool) {
        let mut ctl_active = false;
        let last_idx = statements.len().saturating_sub(1);
        for (idx, &stmt_id) in statements.iter().enumerate() {
            let is_last = idx == last_idx;
            let tail_here = in_tail && !ctl_active;
            match &self.ast.stmt(stmt_id).value.kind {
                StmtKind::With(handler) => {
                    self.check_recur_tail(handler.value, false);
                    if handler.is_ctl {
                        ctl_active = true;
                    }
                }
                StmtKind::WithExpr { desugared, .. } => {
                    self.check_recur_tail(*desugared, false);
                    break;
                }
                StmtKind::Defer(expr) => {
                    // `defer` is already a barrier (`recurs == 0` emitted E0707), don't double-report.
                    let _ = expr;
                }
                StmtKind::Binding {
                    value, fallback, ..
                } => {
                    if let Some(v) = value {
                        self.check_recur_tail(*v, false);
                    }
                    if let Some(fb) = fallback {
                        self.check_recur_tail(*fb, tail_here);
                    }
                }
                StmtKind::Expr(expr) => {
                    if is_last {
                        self.check_recur_tail(*expr, tail_here);
                    } else if tail_here
                        && let Expr::If {
                            condition,
                            yes,
                            no: None,
                            ..
                        } = &self.ast.expr(*expr).value
                    {
                        self.check_recur_tail_condition(condition);
                        self.check_recur_tail(*yes, true);
                    } else {
                        self.check_recur_tail(*expr, false);
                    }
                }
                StmtKind::Function(_)
                | StmtKind::Type(_)
                | StmtKind::Effect { .. }
                | StmtKind::Sub { .. }
                | StmtKind::Import(_)
                | StmtKind::Resource(_)
                | StmtKind::Error => {}
            }
        }
        for &helper in helpers {
            if let StmtKind::Binding {
                value, fallback, ..
            } = &self.ast.stmt(helper).value.kind
            {
                if let Some(v) = value {
                    self.check_recur_tail(*v, false);
                }
                if let Some(fb) = fallback {
                    self.check_recur_tail(*fb, false);
                }
            }
        }
    }

    fn recur_arg_expr(&mut self, id: ExprId) {
        self.expr(id);
    }

    fn check_recur_tail(&mut self, id: ExprId, in_tail: bool) {
        let node = self.ast.expr(id);
        match &node.value {
            Expr::RecurJump { args } => {
                if !in_tail {
                    self.report(
                        Code::E0707,
                        node.span,
                        "recur(...) is only allowed in tail position of its enclosing recur loop",
                    );
                }
                for arg in args {
                    self.check_recur_tail(arg.value, false);
                }
            }
            Expr::RecurLoop { inits, exit, .. } => {
                for init in inits {
                    self.check_recur_tail(init.value, false);
                }
                if let Some(exit) = exit {
                    self.check_recur_tail(*exit, in_tail);
                }
                // Inner `RecurLoop` validates its own body.
            }
            Expr::Block {
                statements,
                helpers,
            } => self.check_recur_tail_block(statements, helpers, in_tail),
            Expr::With {
                handlers,
                statements,
                helpers,
            } => {
                let has_ctl = handlers.iter().any(|h| h.is_ctl);
                for h in handlers {
                    self.check_recur_tail(h.value, false);
                }
                if !has_ctl {
                    self.check_recur_tail_block(statements, helpers, in_tail);
                }
            }
            Expr::If {
                condition, yes, no, ..
            } => {
                self.check_recur_tail_condition(condition);
                self.check_recur_tail(*yes, in_tail);
                if let Some(no) = no {
                    self.check_recur_tail(*no, in_tail);
                }
            }
            Expr::Match { value, arms, .. } => {
                self.check_recur_tail(*value, false);
                for arm in arms {
                    if let Some(g) = &arm.guard {
                        self.check_recur_tail_condition(g);
                    }
                    self.check_recur_tail(arm.body, in_tail);
                }
            }
            Expr::GuardMatch { arms, helpers, .. } => {
                self.check_recur_tail_block(&[], helpers, false);
                for arm in arms {
                    match arm {
                        lang_syntax::syntax::GuardArm::Wildcard(body) => {
                            self.check_recur_tail(*body, in_tail);
                        }
                        lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                            self.check_recur_tail_condition(condition);
                            self.check_recur_tail(*body, in_tail);
                        }
                    }
                }
            }
            Expr::Unary { value, .. }
            | Expr::Raw(value)
            | Expr::Cast { value, .. }
            | Expr::Member { base: value, .. } => self.check_recur_tail(*value, false),
            Expr::Binary { left, right, .. } => {
                self.check_recur_tail(*left, false);
                self.check_recur_tail(*right, false);
            }
            Expr::Pipeline { value, target, .. } => {
                self.check_recur_tail(*value, false);
                self.check_recur_tail(*target, false);
            }
            Expr::Index { base, index, .. } => {
                self.check_recur_tail(*base, false);
                self.check_recur_tail(*index, false);
            }
            Expr::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.check_recur_tail(*s, false);
                }
                if let Some(e) = end {
                    self.check_recur_tail(*e, false);
                }
            }
            Expr::In { value, target, .. } => {
                self.check_recur_tail(*value, false);
                match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.check_recur_tail(*s, false);
                        }
                        if let Some(e) = end {
                            self.check_recur_tail(*e, false);
                        }
                    }
                    lang_syntax::syntax::InTarget::Expr(e) => {
                        self.check_recur_tail(*e, false);
                    }
                }
            }
            Expr::Call { callee, args } => {
                self.check_recur_tail(*callee, false);
                for arg in args {
                    self.check_recur_tail(arg.value, false);
                }
            }
            Expr::Wrap { args, .. } => {
                for arg in args {
                    self.check_recur_tail(arg.value, false);
                }
            }
            Expr::DynamicMember { member, args, .. } => {
                self.check_recur_tail(*member, false);
                for arg in args.iter().flatten() {
                    self.check_recur_tail(arg.value, false);
                }
            }
            Expr::MappedRecord {
                iterable, value, ..
            }
            | Expr::MappedTuple {
                iterable, value, ..
            } => {
                self.check_recur_tail(*iterable, false);
                self.check_recur_tail(*value, false);
            }
            Expr::Record { fields, .. } => {
                for f in fields {
                    if let Some(v) = f.value {
                        self.check_recur_tail(v, false);
                    }
                }
            }
            Expr::Array(items) | Expr::Tuple(items) => {
                for &e in items {
                    self.check_recur_tail(e, false);
                }
            }
            Expr::Map(entries) => {
                for &(k, v) in entries {
                    self.check_recur_tail(k, false);
                    self.check_recur_tail(v, false);
                }
            }
            Expr::Interpolated(parts) => {
                for p in parts {
                    if let StringPart::Interpolation(e) = p {
                        self.check_recur_tail(*e, false);
                    }
                }
            }
            Expr::Transfer { value: Some(v), .. } => self.check_recur_tail(*v, false),
            Expr::Closure { .. }
            | Expr::Meta(_)
            | Expr::MetaBlock { .. }
            | Expr::Path(_)
            | Expr::Quote(_)
            | Expr::Accessor(_)
            | Expr::Transfer { value: None, .. }
            | Expr::Literal(_)
            | Expr::Unit
            | Expr::Hole => {}
        }
    }

    fn check_recur_tail_condition(&mut self, condition: &Condition) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(expr)
                | lang_syntax::syntax::ConditionItem::Let { value: expr, .. } => {
                    self.check_recur_tail(*expr, false);
                }
            }
        }
    }

    fn condition_items(&mut self, condition: &Condition) {
        for item in &condition.items {
            match item {
                lang_syntax::syntax::ConditionItem::Expr(expr) => self.expr(*expr),
                lang_syntax::syntax::ConditionItem::Let { value, pattern, .. } => {
                    self.expr(*value);
                    self.bind_pattern(*pattern, false);
                }
            }
        }
    }

    fn condition(&mut self, condition: &Condition, body: ExprId) {
        self.frames.push(Frame::default());
        self.condition_items(condition);
        self.expr(body);
        self.frames.pop();
    }

    fn member(&mut self, member: &Member) {
        if let Member::Computed(expr) = member {
            self.expr(*expr);
        }
    }

    fn ty(&mut self, id: TypeId) {
        match &self.ast.ty(id).value {
            Type::Named(path) => self.path(path),
            Type::PatternBinding(name) => {
                self.declare(name, DefinitionKind::Generic, None, false);
            }
            Type::Tuple(items) => {
                for (mode, id) in items {
                    self.storage(mode);
                    self.ty(*id);
                }
            }
            Type::Array(mode, id) => {
                self.storage(mode);
                self.ty(*id);
            }
            Type::Map(key, mode, value) => {
                self.ty(*key);
                self.storage(mode);
                self.ty(*value);
            }
            Type::Result(ok, err) => {
                self.ty(*ok);
                self.ty(*err);
            }
            Type::Option(id) => self.ty(*id),
            Type::Record { fields, tail } => {
                let defaults = fields.iter().any(|field| field.default.is_some());
                if defaults {
                    self.frames.push(Frame {
                        synthetic_labels: true,
                        ..Frame::default()
                    });
                    for field in fields {
                        if !self
                            .frames
                            .last()
                            .is_some_and(|frame| frame.future.contains_key(&field.name.value))
                        {
                            self.declare(&field.name, DefinitionKind::Local, None, true);
                        }
                    }
                }
                let mut names = HashSet::new();
                for field in fields {
                    for &attr in &field.attrs {
                        self.expr(attr);
                    }
                    self.storage(&field.storage);
                    if !names.insert(&field.name.value) {
                        self.report(Code::E0210, field.name.span, "duplicate record field");
                    }
                    self.ty(field.ty);
                    if let Some(value) = field.default {
                        let previous = std::mem::replace(&mut self.field_default, true);
                        self.expr(value);
                        self.field_default = previous;
                    }
                    if defaults {
                        self.bind_name(&field.name, false);
                    }
                }
                if defaults {
                    self.frames.pop();
                }
                if let Some(FieldTail::Named(name)) = tail {
                    self.resolve_name(name);
                }
            }
            Type::Mapped {
                storage,
                pattern,
                iterable,
                field,
            } => {
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                self.ty(*field);
                self.frames.pop();
            }
            Type::MappedTuple {
                storage,
                pattern,
                iterable,
                elem,
            } => {
                self.expr(*iterable);
                self.frames.push(Frame::default());
                self.bind_pattern(*pattern, false);
                self.storage(storage);
                self.ty(*elem);
                self.frames.pop();
            }
            Type::Callable(signature) => {
                self.frames.push(Frame {
                    synthetic_labels: true,
                    ..Frame::default()
                });
                for parameter in &signature.params {
                    if let Some(name) = &parameter.name {
                        self.declare(name, DefinitionKind::Local, None, false);
                    }
                }
                self.signature(signature);
                self.frames.pop();
            }
            Type::TypeFn { params, result, .. } => {
                for &param in params {
                    self.ty(param);
                }
                self.ty(*result);
            }
            Type::Unquote(expr) => {
                let prev_in_ty = std::mem::replace(&mut self.in_type_expr, false);
                self.expr(*expr);
                self.in_type_expr = prev_in_ty;
            }
            Type::Project { base, field } => {
                self.ty(*base);
                self.member(field);
            }
            Type::Raw(base) => self.ty(*base),
            Type::NominalPattern { payload, .. } => self.ty(*payload),
            Type::SumPattern { variants, .. } => {
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.ty(ty);
                    }
                }
            }
            Type::TypeSet(members) => {
                for &m in members {
                    self.ty(m);
                }
            }
            Type::Refined(base, preds) => {
                if let Some(b) = base {
                    self.ty(*b);
                }
                for pred in preds {
                    self.refinement_pred(pred);
                }
            }
            Type::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Type::SizedArray { storage, len, elem } => {
                self.storage(storage);
                match len {
                    lang_syntax::syntax::ArrayLen::Expr(e) => self.expr(*e),
                    lang_syntax::syntax::ArrayLen::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::ArrayLen::PatternBinding(_)
                    | lang_syntax::syntax::ArrayLen::PatternWildcard => {}
                }
                self.ty(*elem);
            }
            Type::StaticExpr(expr) => self.expr(*expr),
            Type::Unit
            | Type::TupleAny
            | Type::PatternWildcard
            | Type::PatternLiteral(_)
            | Type::Literal(_)
            | Type::CallablePattern { .. } => {}
        }
    }

    fn bind_type_pattern_name(&mut self, name: &Name, alias: bool, seen: &mut HashSet<String>) {
        if name.value == "_" {
            return;
        }
        if alias {
            self.resolve_name(name);
            return;
        }
        if !seen.insert(name.value.clone()) {
            self.report(
                Code::E0203,
                name.span,
                format!("duplicate binding {}", name.value),
            );
            return;
        }
        self.declare(name, DefinitionKind::Generic, None, false);
    }

    fn ty_pattern_storage(&mut self, storage: &Storage, alias: bool, seen: &mut HashSet<String>) {
        if storage.bind_slot
            && let Some(path) = &storage.slot_path
            && let [seg] = path.segments.as_slice()
        {
            self.bind_type_pattern_name(&seg.name, alias, seen);
            if let Some(res) = self.program.resolve(seg.name.span) {
                self.program.resolutions.insert(path.span, res);
            }
        }
        if storage.bind_mode
            && let Some(path) = &storage.mode_path
            && let [seg] = path.segments.as_slice()
        {
            self.bind_type_pattern_name(&seg.name, alias, seen);
            if let Some(res) = self.program.resolve(seg.name.span) {
                self.program.resolutions.insert(path.span, res);
            }
        } else if !storage.bind_slot && !storage.bind_mode {
            self.storage(storage);
        }
    }

    fn ty_pattern(&mut self, id: TypeId, alias: bool, seen: &mut HashSet<String>) {
        match &self.ast.ty(id).value {
            Type::PatternBinding(name) => self.bind_type_pattern_name(name, alias, seen),
            Type::Named(path) => {
                // Resolve base path segments, then walk nested generic args as type patterns.
                let mut current = None;
                for (index, segment) in path.segments.iter().enumerate() {
                    for arg in &segment.arguments {
                        match arg {
                            GenericArg::Type(ty) => self.ty_pattern(*ty, alias, seen),
                            GenericArg::Value(expr) => self.expr(*expr),
                            GenericArg::Mode(storage) => {
                                self.ty_pattern_storage(storage, alias, seen);
                            }
                            GenericArg::Effect(paths, _) => {
                                for path in paths {
                                    self.resolve_effect_path(path);
                                }
                            }
                        }
                    }
                    let target = if let Some(prev) = current {
                        let Some(scope) = self.program.namespace(prev) else {
                            self.report(
                                Code::E0204,
                                segment.name.span,
                                format!("cannot access {} here", segment.name.value),
                            );
                            return;
                        };
                        match self
                            .program
                            .lookup(self.scope, scope, &segment.name, Code::E0204)
                        {
                            Ok(found) => found,
                            Err(err) => {
                                self.errors.push(err);
                                return;
                            }
                        }
                    } else if segment.name.value == "Super" {
                        let Some(parent) = self.program.scope(self.scope).parent else {
                            self.report(Code::E0204, segment.name.span, "no parent scope");
                            return;
                        };
                        Target::Module(parent)
                    } else {
                        let Some(found) = self.resolve_name(&segment.name) else {
                            return;
                        };
                        found
                    };
                    let res = match target {
                        Target::Def(def) => Resolution::Definition(def),
                        Target::Module(scope) => Resolution::Module(scope),
                        Target::TypeAndModule(def, scope) => Resolution::TypeAndModule(def, scope),
                    };
                    self.program.resolutions.insert(segment.name.span, res);
                    if index + 1 == path.segments.len() {
                        self.program.resolutions.insert(path.span, res);
                    }
                    current = Some(target);
                }
            }
            Type::Tuple(items) => {
                for (mode, id) in items {
                    self.ty_pattern_storage(mode, alias, seen);
                    self.ty_pattern(*id, alias, seen);
                }
            }
            Type::Array(mode, id) => {
                self.ty_pattern_storage(mode, alias, seen);
                self.ty_pattern(*id, alias, seen);
            }
            Type::SizedArray { storage, len, elem } => {
                self.ty_pattern_storage(storage, alias, seen);
                match len {
                    lang_syntax::syntax::ArrayLen::PatternBinding(name) => {
                        self.bind_type_pattern_name(name, alias, seen);
                    }
                    lang_syntax::syntax::ArrayLen::Expr(e) => self.expr(*e),
                    lang_syntax::syntax::ArrayLen::Range { start, end, .. } => {
                        if let Some(s) = start {
                            self.expr(*s);
                        }
                        if let Some(e) = end {
                            self.expr(*e);
                        }
                    }
                    lang_syntax::syntax::ArrayLen::PatternWildcard => {}
                }
                self.ty_pattern(*elem, alias, seen);
            }
            Type::Refined(base, preds) => {
                if let Some(b) = base {
                    self.ty_pattern(*b, alias, seen);
                }
                for pred in preds {
                    self.refinement_pred(pred);
                }
            }
            Type::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Type::StaticExpr(expr) => self.expr(*expr),
            Type::Literal(_) => {}
            Type::Map(key, mode, value) => {
                self.ty_pattern(*key, alias, seen);
                self.ty_pattern_storage(mode, alias, seen);
                self.ty_pattern(*value, alias, seen);
            }
            Type::Result(ok, err) => {
                self.ty_pattern(*ok, alias, seen);
                self.ty_pattern(*err, alias, seen);
            }
            Type::TypeSet(members) => {
                for &m in members {
                    self.ty_pattern(m, alias, seen);
                }
            }
            Type::Option(id) => self.ty_pattern(*id, alias, seen),
            Type::Record { fields, tail } => {
                for field in fields {
                    self.ty_pattern_storage(&field.storage, alias, seen);
                    self.ty_pattern(field.ty, alias, seen);
                }
                if let Some(FieldTail::Named(name)) = tail {
                    self.bind_type_pattern_name(name, alias, seen);
                }
            }
            Type::TypeFn { params, result, .. } => {
                for &ty in params {
                    self.ty_pattern(ty, alias, seen);
                }
                self.ty_pattern(*result, alias, seen);
            }
            Type::CallablePattern {
                params,
                obligations,
                result,
                ..
            } => {
                for (_, ty) in params {
                    self.ty_pattern(*ty, alias, seen);
                }
                self.obligations(obligations);
                self.ty_pattern(*result, alias, seen);
            }
            Type::NominalPattern { outer, payload } => {
                if let Some(name) = outer {
                    self.bind_type_pattern_name(name, alias, seen);
                }
                self.ty_pattern(*payload, alias, seen);
            }
            Type::SumPattern {
                outer, variants, ..
            } => {
                if let Some(name) = outer {
                    self.bind_type_pattern_name(name, alias, seen);
                }
                for variant in variants {
                    for &ty in variant.payload.iter().flatten() {
                        self.ty_pattern(ty, alias, seen);
                    }
                }
            }
            _ => self.ty(id),
        }
    }

    fn bind_pattern(&mut self, id: PatternId, alias: bool) {
        let mut seen = HashSet::new();
        self.bind_pattern_in(id, alias, &mut seen);
    }

    fn bind_pattern_in(&mut self, id: PatternId, alias: bool, seen: &mut HashSet<String>) {
        match &self.ast.pattern(id).value {
            Pattern::Binding(storage, name) => {
                self.storage(storage);
                self.bind_pattern_name(name, alias, seen);
            }
            Pattern::Rest(Some(name)) => self.bind_pattern_name(name, alias, seen),
            Pattern::Tuple(children)
            | Pattern::Slice {
                elements: children, ..
            } => {
                for &item in children {
                    self.bind_pattern_in(item, alias, seen);
                }
            }
            Pattern::Or(children) => {
                let mut combined = seen.clone();
                for (index, &item) in children.iter().enumerate() {
                    let mut branch = seen.clone();
                    self.bind_pattern_in(item, alias || index > 0, &mut branch);
                    combined.extend(branch);
                }
                *seen = combined;
            }
            Pattern::Constructor(path, args) => {
                self.path(path);
                for &arg in args.iter().flatten() {
                    self.bind_pattern_in(arg, alias, seen);
                }
            }
            Pattern::Wrap(path, args) => {
                self.path(path);
                for &arg in args {
                    self.bind_pattern_in(arg, alias, seen);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    self.storage(&field.storage);
                    if let Some(pattern) = field.pattern {
                        self.bind_pattern_in(pattern, alias, seen);
                    } else {
                        self.bind_pattern_name(&field.name, alias, seen);
                    }
                }
            }
            Pattern::Subset { ty, binding } => {
                self.ty(*ty);
                self.bind_pattern_in(*binding, alias, seen);
            }
            Pattern::Typed { pattern, ty } => {
                self.ty(*ty);
                self.bind_pattern_in(*pattern, alias, seen);
            }
            Pattern::Type(ty) => self.ty_pattern(*ty, alias, seen),
            Pattern::TypeBinding(name) => {
                self.declare(name, DefinitionKind::Generic, None, false);
            }
            Pattern::RangeBind { lo, hi, .. } => {
                self.bind_pattern_name(lo, alias, seen);
                self.bind_pattern_name(hi, alias, seen);
            }
            Pattern::Range { start, end, .. } => {
                if let Some(s) = start {
                    self.expr(*s);
                }
                if let Some(e) = end {
                    self.expr(*e);
                }
            }
            Pattern::Wildcard | Pattern::Unit | Pattern::Literal(_) | Pattern::Rest(None) => {}
        }
    }

    fn bind_pattern_name(&mut self, name: &Name, alias: bool, seen: &mut HashSet<String>) {
        if !seen.insert(name.value.clone()) {
            self.report(
                Code::E0347,
                name.span,
                format!("duplicate pattern binding {}", name.value),
            );
            return;
        }
        self.bind_name(name, alias);
    }

    fn bind_name(&mut self, name: &Name, alias: bool) {
        if let Some(frame) = self.frames.last_mut() {
            if let Some(id) = frame.future.remove(&name.value) {
                frame.bound.insert(name.value.clone(), id);
            }
            if alias && let Some(&id) = frame.bound.get(&name.value) {
                self.program
                    .resolutions
                    .insert(name.span, Resolution::Definition(id));
                return;
            }
        }
        self.declare(name, DefinitionKind::Local, None, false);
    }

    fn reserve_pattern(&mut self, id: PatternId) {
        let mut seen = HashSet::new();
        self.reserve_pattern_in(id, &mut seen);
    }

    fn reserve_pattern_in(&mut self, id: PatternId, seen: &mut HashSet<String>) {
        match &self.ast.pattern(id).value {
            Pattern::Binding(_, name) | Pattern::Rest(Some(name)) => {
                if seen.insert(name.value.clone()) {
                    self.declare(name, DefinitionKind::Local, None, true);
                }
            }
            Pattern::Tuple(children)
            | Pattern::Slice {
                elements: children, ..
            } => {
                for &item in children {
                    self.reserve_pattern_in(item, seen);
                }
            }
            Pattern::Or(children) => {
                if let Some(&item) = children.first() {
                    self.reserve_pattern_in(item, seen);
                }
            }
            Pattern::Constructor(_, args) => {
                for &arg in args.iter().flatten() {
                    self.reserve_pattern_in(arg, seen);
                }
            }
            Pattern::Wrap(_, args) => {
                for &arg in args {
                    self.reserve_pattern_in(arg, seen);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    if let Some(pattern) = field.pattern {
                        self.reserve_pattern_in(pattern, seen);
                    } else if seen.insert(field.name.value.clone()) {
                        self.declare(&field.name, DefinitionKind::Local, None, true);
                    }
                }
            }
            Pattern::Subset { binding, .. }
            | Pattern::Typed {
                pattern: binding, ..
            } => {
                self.reserve_pattern_in(*binding, seen);
            }
            _ => {}
        }
    }

    fn argument(&mut self, argument: &GenericArg) {
        match argument {
            GenericArg::Type(ty) => self.ty(*ty),
            GenericArg::Value(expr) => self.expr(*expr),
            GenericArg::Mode(mode) => self.storage(mode),
            GenericArg::Effect(paths, _) => {
                for path in paths {
                    self.resolve_effect_path(path);
                }
            }
        }
    }

    fn path(&mut self, path: &Path) {
        let mut parts = path.segments.iter();
        let Some(first) = parts.next() else { return };
        let mut target = if first.name.value == "Super" {
            self.super_scope(self.scope, &first.name)
                .map(Target::Module)
        } else {
            self.resolve_name(&first.name)
        };
        for argument in &first.arguments {
            self.argument(argument);
        }
        for segment in path.segments.iter().skip(1) {
            target = target.and_then(|current| {
                let Some(namespace) = self.program.namespace(current) else {
                    self.report(
                        Code::E0209,
                        segment.name.span,
                        "qualified name requires a module, sum, or effect",
                    );
                    return None;
                };
                if segment.name.value == "Super" {
                    self.super_scope(namespace, &segment.name)
                        .map(Target::Module)
                } else {
                    match self
                        .program
                        .lookup(self.scope, namespace, &segment.name, Code::E0209)
                    {
                        Ok(target) => {
                            self.record(&segment.name, target);
                            Some(target)
                        }
                        Err(err) => {
                            if self.program.defer_operation(
                                current,
                                self.scope,
                                &segment.name,
                                path,
                                &err,
                            ) {
                                return None;
                            }
                            self.errors.push(err);
                            None
                        }
                    }
                }
            });
            for argument in &segment.arguments {
                self.argument(argument);
            }
        }
        if let Some(target) = target {
            self.program.resolutions.insert(path.span, target.into());
        }
    }

    fn super_scope(&mut self, scope: ScopeId, name: &Name) -> Option<ScopeId> {
        let parent = self.program.scope(scope).parent;
        if parent.is_none() {
            self.report(Code::E0208, name.span, "Super has no enclosing scope");
        }
        parent
    }

    fn local_import(&mut self, import: &Import) {
        let mut namespace = self.scope;
        if let Some(parts) = &import.file {
            let path: std::path::PathBuf = parts.iter().map(|name| name.value.as_str()).collect();
            let anchor = parts
                .first()
                .unwrap_or_else(|| lang_source::ice!("empty import path"));
            let filename = parts.last().unwrap_or(anchor);
            let key = if anchor.value == "pkg" {
                let mut key = std::path::PathBuf::from(&self.program.scope(self.scope).package);
                key.extend(parts.iter().skip(1).map(|name| &name.value));
                key
            } else {
                path.clone()
            };
            let Some(&scope) = self.program.modules.get(&key) else {
                self.report(
                    Code::E0208,
                    filename.span,
                    format!("missing module {}", path.display()),
                );
                return;
            };
            if self.program.scope(scope).package != self.program.scope(self.scope).package
                && self.program.scope(scope).cap < Visibility::Public
            {
                self.report(Code::E0201, filename.span, "module has package visibility");
                return;
            }
            namespace = scope;
        }
        for (index, part) in import.modules.iter().enumerate() {
            if import.file.is_none() && part.value == "Super" {
                let Some(parent) = self.super_scope(namespace, part) else {
                    return;
                };
                namespace = parent;
                continue;
            }
            let target = if import.file.is_none() && index == 0 {
                let Some(target) = self.resolve_name(part) else {
                    return;
                };
                target
            } else {
                match self
                    .program
                    .lookup(self.scope, namespace, part, Code::E0209)
                {
                    Ok(target) => target,
                    Err(err) => {
                        self.errors.push(err);
                        return;
                    }
                }
            };
            let Some(next) = self.program.namespace(target) else {
                self.report(Code::E0208, part.span, "import path does not name a module");
                return;
            };
            namespace = next;
        }
        let import_span = import
            .modules
            .last()
            .or_else(|| import.file.as_ref().and_then(|parts| parts.last()))
            .map_or(Span::new(self.program.scope(self.scope).file, 0, 0), |n| {
                n.span
            });
        if namespace == self.scope
            || (import.file.is_some() && self.program.is_same_or_ancestor(namespace, self.scope))
        {
            self.report(Code::E0208, import_span, "module cannot import itself");
            return;
        }
        self.program
            .record_package_edge(self.scope, namespace, import_span);
        let mut entries: Vec<(Name, Target)> = Vec::new();
        match &import.target {
            ImportTarget::Module(alias) => {
                let name = if let Some(alias) = alias {
                    alias.clone()
                } else if let Some(name) = import.modules.last() {
                    name.clone()
                } else if let Some(filename) = import.file.as_ref().and_then(|parts| parts.last()) {
                    match super::collect::module_name(filename) {
                        Ok(name) => name,
                        Err(err) => {
                            self.errors.push(err);
                            return;
                        }
                    }
                } else {
                    return;
                };
                entries.push((name, Target::Module(namespace)));
            }
            ImportTarget::Items(items) => {
                for (name, alias) in items {
                    match self
                        .program
                        .lookup(self.scope, namespace, name, Code::E0209)
                    {
                        Ok(target) => {
                            if self.program.namespace(target) == Some(self.scope) {
                                self.report(Code::E0208, name.span, "module cannot import itself");
                                continue;
                            }
                            self.program.resolutions.insert(name.span, target.into());
                            entries.push((alias.as_ref().unwrap_or(name).clone(), target));
                        }
                        Err(err) => self.errors.push(err),
                    }
                }
            }
            ImportTarget::Glob => {
                let items: Vec<_> = self
                    .program
                    .scope(namespace)
                    .names
                    .iter()
                    .filter(|(_, entry)| {
                        self.program.namespace(entry.target) != Some(self.scope)
                            && self
                                .program
                                .visible(namespace, self.scope, entry.visibility)
                    })
                    .map(|(name, entry)| (name.clone(), entry.target))
                    .collect();
                let span = import
                    .modules
                    .last()
                    .or_else(|| import.file.as_ref()?.last())
                    .map_or(
                        lang_source::span::Span::new(self.program.scope(self.scope).file, 0, 0),
                        |n| n.span,
                    );
                for (name, target) in items {
                    entries.push((Name::new(name, span), target));
                }
            }
        }
        if !self.frames.is_empty() {
            for (name, target) in entries {
                if !self.check_shadowing(&name, DefinitionKind::Local, true) {
                    continue;
                }
                if let Some(frame) = self.frames.last_mut() {
                    match target {
                        Target::Def(def) => {
                            frame.bound.insert(name.value, def);
                        }
                        other => {
                            frame.imported.insert(name.value, other);
                        }
                    }
                }
            }
        }
    }

    fn resolve_name(&mut self, name: &Name) -> Option<Target> {
        let mut uninitialized = None;
        for frame in self.frames.iter().rev() {
            if let Some(&def) = frame.bound.get(&name.value) {
                let target = Target::Def(def);
                self.record(name, target);
                return Some(target);
            }
            if let Some(&target) = frame.imported.get(&name.value) {
                self.record(name, target);
                return Some(target);
            }
            uninitialized = uninitialized.or_else(|| frame.future.get(&name.value));
        }
        match self
            .program
            .lookup(self.scope, self.scope, name, Code::E0204)
        {
            Ok(target) => {
                self.record(name, target);
                return Some(target);
            }
            Err(err) if err.code != Some(Code::E0204) => {
                self.errors.push(err);
                return None;
            }
            Err(_) => {}
        }
        if let Ok(target) = self.program.lookup_prelude(self.scope, name) {
            self.record(name, target);
            return Some(target);
        }
        if let Some(owner) = self.implicit_index_owner
            && self.in_type_expr
            && uninitialized.is_none()
            && !self
                .signature
                .as_ref()
                .is_some_and(|b| b.names.contains(&name.value))
            && name.value.starts_with(|c: char| c.is_ascii_lowercase())
            && !lang_syntax::lexer::PRIMITIVES.contains(&name.value.as_str())
        {
            let id = self.declare(name, DefinitionKind::Generic, None, false);
            self.program.erased_indices.insert(id);
            self.program
                .signature_implicit_indices
                .entry(owner)
                .or_default()
                .push(id);
            let target = Target::Def(id);
            self.record(name, target);
            return Some(target);
        }
        if let Some(barrier) = &self.signature
            && barrier.names.contains(&name.value)
        {
            self.report(
                barrier.code,
                name.span,
                "signature cannot refer to a block where declaration",
            );
        } else if uninitialized.is_some() {
            self.report(
                if self.field_default {
                    Code::E0408
                } else {
                    Code::E0207
                },
                name.span,
                format!("{} is used before initialization", name.value),
            );
        } else if name.value == "_" {
            self.report(Code::E0322, name.span, "wildcard is not a value");
        } else {
            self.report(
                Code::E0204,
                name.span,
                format!("unresolved name {}", name.value),
            );
        }
        None
    }

    fn record(&mut self, name: &Name, target: Target) {
        self.program.resolutions.insert(name.span, target.into());
        if let Target::Def(def) | Target::TypeAndModule(def, _) = target {
            let kind = self.program.definition(def).kind;
            if self.exposure > self.program.definition(def).visibility
                && !matches!(kind, DefinitionKind::Generic | DefinitionKind::Local)
                && !(matches!(
                    kind,
                    DefinitionKind::Primitive(_) | DefinitionKind::Type | DefinitionKind::Function
                ) && self.program.is_stdlib_file(name.span.file))
                && !self.local_types.contains(&def)
            {
                self.report(
                    Code::E0910,
                    name.span,
                    format!("{} is less visible than this declaration", name.value),
                );
            }
            if let Some(helper) = self.helper {
                self.refs.entry(helper).or_default().insert(def);
            } else if self.refs.contains_key(&def) && self.captures_pending(def) {
                self.report(
                    Code::E0207,
                    name.span,
                    format!("{} captures a binding before it is initialized", name.value),
                );
            }
        }
    }

    fn captures_pending(&self, helper: DefinitionId) -> bool {
        let mut pending = vec![helper];
        let mut visited = HashSet::new();
        while let Some(def) = pending.pop() {
            if visited.insert(def) {
                if self
                    .frames
                    .iter()
                    .any(|frame| frame.future.values().any(|&local| local == def))
                {
                    return true;
                }
                pending.extend(self.refs.get(&def).into_iter().flatten().copied());
            }
        }
        false
    }
}
