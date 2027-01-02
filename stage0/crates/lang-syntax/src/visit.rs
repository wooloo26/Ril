//! Exhaustive read-only AST visitor with zero `_ => {}` wildcards.
//!
//! Adding a new variant to [`StmtKind`], [`Expr`], [`Type`], or [`Pattern`] produces a
//! compile-time exhaustiveness error here so every downstream pass that builds on
//! [`AstVisitor`] stays in sync automatically.

use crate::syntax::{
    AccessorStep, Argument, ArrayLen, Ast, Binding, Condition, ConditionItem, Expr, ExprId,
    Function, GenericArg, GenericParam, GuardArm, Handler, InTarget, LoopInit, LoopSpec, MatchArm,
    Member, Obligations, Parameter, Path, Pattern, PatternId, RecurArg, RefinementPred, Signature,
    StateClause, StmtId, StmtKind, Storage, StringPart, Type, TypeDecl, TypeDefinition, TypeId,
    Variant, WhereProof, WhereProofKind,
};

pub trait AstVisitor<'ast> {
    fn visit_ast(&mut self, ast: &'ast Ast) {
        walk_ast(self, ast);
    }

    fn visit_stmt_list(&mut self, ast: &'ast Ast, stmts: &'ast [StmtId]) {
        walk_stmt_list(self, ast, stmts);
    }

    fn visit_stmt(&mut self, ast: &'ast Ast, id: StmtId) {
        walk_stmt(self, ast, id);
    }

    fn visit_function(&mut self, ast: &'ast Ast, fun: &'ast Function) {
        walk_function(self, ast, fun);
    }

    fn visit_signature(&mut self, ast: &'ast Ast, sig: &'ast Signature) {
        walk_signature(self, ast, sig);
    }

    fn visit_type_decl(&mut self, ast: &'ast Ast, decl: &'ast TypeDecl) {
        walk_type_decl(self, ast, decl);
    }

    fn visit_binding(&mut self, ast: &'ast Ast, binding: &'ast Binding) {
        walk_binding(self, ast, binding);
    }

    fn visit_handler(&mut self, ast: &'ast Ast, handler: &'ast Handler) {
        walk_handler(self, ast, handler);
    }

    fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
        walk_expr(self, ast, id);
    }

    fn visit_ty(&mut self, ast: &'ast Ast, id: TypeId) {
        walk_ty(self, ast, id);
    }

    fn visit_pattern(&mut self, ast: &'ast Ast, id: PatternId) {
        walk_pattern(self, ast, id);
    }

    fn visit_path(&mut self, ast: &'ast Ast, path: &'ast Path) {
        walk_path(self, ast, path);
    }

    fn visit_storage(&mut self, ast: &'ast Ast, storage: &'ast Storage) {
        walk_storage(self, ast, storage);
    }

    fn visit_generic_param(&mut self, ast: &'ast Ast, param: &'ast GenericParam) {
        walk_generic_param(self, ast, param);
    }

    fn visit_generic_arg(&mut self, ast: &'ast Ast, arg: &'ast GenericArg) {
        walk_generic_arg(self, ast, arg);
    }

    fn visit_parameter(&mut self, ast: &'ast Ast, param: &'ast Parameter) {
        walk_parameter(self, ast, param);
    }

    fn visit_argument(&mut self, ast: &'ast Ast, arg: &'ast Argument) {
        walk_argument(self, ast, arg);
    }

    fn visit_obligations(&mut self, ast: &'ast Ast, obl: &'ast Obligations) {
        walk_obligations(self, ast, obl);
    }

    fn visit_state_clause(&mut self, ast: &'ast Ast, clause: &'ast StateClause) {
        walk_state_clause(self, ast, clause);
    }

    fn visit_condition(&mut self, ast: &'ast Ast, cond: &'ast Condition) {
        walk_condition(self, ast, cond);
    }

    fn visit_condition_item(&mut self, ast: &'ast Ast, item: &'ast ConditionItem) {
        walk_condition_item(self, ast, item);
    }

    fn visit_where_proof(&mut self, ast: &'ast Ast, proof: &'ast WhereProof) {
        walk_where_proof(self, ast, proof);
    }

    fn visit_refinement_pred(&mut self, ast: &'ast Ast, pred: &'ast RefinementPred) {
        walk_refinement_pred(self, ast, pred);
    }

    fn visit_loop_spec(&mut self, ast: &'ast Ast, spec: &'ast LoopSpec) {
        walk_loop_spec(self, ast, spec);
    }

    fn visit_member(&mut self, ast: &'ast Ast, member: &'ast Member) {
        walk_member(self, ast, member);
    }

    fn visit_match_arm(&mut self, ast: &'ast Ast, arm: &'ast MatchArm) {
        walk_match_arm(self, ast, arm);
    }

    fn visit_guard_arm(&mut self, ast: &'ast Ast, arm: &'ast GuardArm) {
        walk_guard_arm(self, ast, arm);
    }

    fn visit_loop_init(&mut self, ast: &'ast Ast, init: &'ast LoopInit) {
        walk_loop_init(self, ast, init);
    }

    fn visit_recur_arg(&mut self, ast: &'ast Ast, arg: &'ast RecurArg) {
        walk_recur_arg(self, ast, arg);
    }
}

pub fn walk_ast<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast) {
    v.visit_stmt_list(ast, &ast.items);
    for insertion in ast.macro_insertions() {
        v.visit_expr(ast, insertion.expression);
    }
}

pub fn walk_stmt_list<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    stmts: &'ast [StmtId],
) {
    for &stmt in stmts {
        v.visit_stmt(ast, stmt);
    }
}

pub fn walk_stmt<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast, id: StmtId) {
    let stmt = &ast.stmt(id).value;
    for &attr in &stmt.attrs {
        v.visit_expr(ast, attr);
    }
    match &stmt.kind {
        StmtKind::Function(fun) => v.visit_function(ast, fun),
        StmtKind::Type(decl) => v.visit_type_decl(ast, decl),
        StmtKind::Effect {
            name: _,
            rep_vis: _,
            is_ctl: _,
            generics,
            operations,
        } => {
            for param in generics {
                v.visit_generic_param(ast, param);
            }
            v.visit_stmt_list(ast, operations);
        }
        StmtKind::EffectAlias {
            name: _,
            generics,
            items,
        } => {
            for param in generics {
                v.visit_generic_param(ast, param);
            }
            for item in items {
                v.visit_path(ast, item);
            }
        }
        StmtKind::Sub { name: _, items } => {
            v.visit_stmt_list(ast, items);
        }
        StmtKind::ForeignUse {
            name: _,
            target: _,
            target_span: _,
            module_override: _,
            items,
        } => {
            v.visit_stmt_list(ast, items);
        }
        StmtKind::ModuleForbids(forbids) => {
            for forbid in forbids {
                v.visit_path(ast, forbid);
            }
        }
        StmtKind::Macro(definition) => {
            use crate::macro_syntax::MacroParameterType;
            for generic in &definition.generics {
                v.visit_generic_param(ast, generic);
            }
            for parameter in &definition.parameters {
                match &parameter.ty {
                    MacroParameterType::Input(input) => v.visit_ty(ast, input.ty),
                    MacroParameterType::Generator { inputs, result, .. } => {
                        for input in inputs {
                            v.visit_ty(ast, input.ty);
                        }
                        v.visit_ty(ast, *result);
                    }
                }
            }
            v.visit_ty(ast, definition.result);
        }
        StmtKind::Import(_) | StmtKind::Error => {}
        StmtKind::Binding(binding) => v.visit_binding(ast, binding),
        StmtKind::Defer { body, .. } => v.visit_expr(ast, *body),
        StmtKind::With(handlers) => {
            for handler in handlers {
                v.visit_handler(ast, handler);
            }
        }
        StmtKind::WithCall { call, binding } => {
            v.visit_expr(ast, *call);
            if let Some(pat) = binding {
                v.visit_pattern(ast, *pat);
            }
        }
        StmtKind::Expr(expr) => v.visit_expr(ast, *expr),
    }
}

pub fn walk_function<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    fun: &'ast Function,
) {
    for param in &fun.generics {
        v.visit_generic_param(ast, param);
    }
    v.visit_signature(ast, &fun.signature);
    v.visit_stmt_list(ast, &fun.helpers);
    if let Some(body) = fun.body {
        v.visit_expr(ast, body);
    }
}

pub fn walk_signature<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    sig: &'ast Signature,
) {
    for param in &sig.params {
        v.visit_parameter(ast, param);
    }
    v.visit_obligations(ast, &sig.obligations);
    if let Some(result) = sig.result {
        v.visit_ty(ast, result);
    }
    for proof in &sig.where_proofs {
        v.visit_where_proof(ast, proof);
    }
}

pub fn walk_type_decl<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    decl: &'ast TypeDecl,
) {
    for param in &decl.generics {
        v.visit_generic_param(ast, param);
    }
    match &decl.definition {
        TypeDefinition::Data(ty) => v.visit_ty(ast, *ty),
        TypeDefinition::Function(params, result, body) => {
            for param in params {
                v.visit_generic_param(ast, param);
            }
            if let crate::syntax::TypeFnReturn::Type(ret) = result {
                v.visit_ty(ast, *ret);
            }
            v.visit_expr(ast, *body);
        }
        TypeDefinition::BuiltinFunction(params, result) => {
            for param in params {
                v.visit_generic_param(ast, param);
            }
            if let crate::syntax::TypeFnReturn::Type(ret) = result {
                v.visit_ty(ast, *ret);
            }
        }
        TypeDefinition::Sum(variants) => {
            for variant in variants {
                match variant {
                    Variant::Constructor {
                        name: _,
                        payload,
                        result,
                        attrs,
                    } => {
                        for &attr in attrs {
                            v.visit_expr(ast, attr);
                        }
                        if let Some(tys) = payload {
                            for (storage, ty) in tys {
                                v.visit_storage(ast, storage);
                                v.visit_ty(ast, *ty);
                            }
                        }
                        if let Some(res) = result {
                            v.visit_ty(ast, *res);
                        }
                    }
                    Variant::Spread(ty) => v.visit_ty(ast, *ty),
                }
            }
        }
        TypeDefinition::Unit | TypeDefinition::Sealed => {}
    }
}

pub fn walk_binding<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    binding: &'ast Binding,
) {
    v.visit_storage(ast, &binding.storage);
    v.visit_pattern(ast, binding.pattern);
    if let Some(ty) = binding.ty {
        v.visit_ty(ast, ty);
    }
    if let Some(value) = binding.value {
        v.visit_expr(ast, value);
    }
    if let Some(fallback) = binding.fallback {
        v.visit_expr(ast, fallback);
    }
}

pub fn walk_handler<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    handler: &'ast Handler,
) {
    v.visit_path(ast, &handler.operation);
    v.visit_expr(ast, handler.value);
}

pub fn walk_expr<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast, id: ExprId) {
    match &ast.expr(id).value {
        Expr::Path(path) => v.visit_path(ast, path),
        Expr::Macro(expression) => {
            use crate::macro_syntax::MacroExpression;
            match expression.as_ref() {
                MacroExpression::Block(id) => v.visit_expr(ast, *id),
                MacroExpression::Call(call) => {
                    if let Some(locals) = &call.block {
                        v.visit_stmt_list(ast, locals);
                    }
                    v.visit_path(ast, &call.path);
                    for input in &call.arguments {
                        v.visit_expr(ast, input.argument.value);
                    }
                }
                MacroExpression::FunctionBody { path, .. } => v.visit_path(ast, path),
                MacroExpression::Template(_) | MacroExpression::Splice(_) => {}
            }
        }
        Expr::Unit | Expr::Literal(_) | Expr::Hole => {}
        Expr::Interpolated(parts) => {
            for part in parts {
                match part {
                    StringPart::Text(_) => {}
                    StringPart::Interpolation(expr) => v.visit_expr(ast, *expr),
                }
            }
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            v.visit_stmt_list(ast, statements);
            v.visit_stmt_list(ast, helpers);
        }
        Expr::Unary { op: _, value } => v.visit_expr(ast, *value),
        Expr::Binary { op: _, left, right } => {
            v.visit_expr(ast, *left);
            v.visit_expr(ast, *right);
        }
        Expr::Cast { value, target } => {
            v.visit_expr(ast, *value);
            v.visit_ty(ast, *target);
        }
        Expr::Pipeline {
            value,
            pipe_span: _,
            mode: _,
            mode_span: _,
            target,
            propagate: _,
        } => {
            v.visit_expr(ast, *value);
            v.visit_expr(ast, *target);
        }
        Expr::In {
            value,
            target,
            pipe_span: _,
        } => {
            v.visit_expr(ast, *value);
            match target {
                InTarget::Range {
                    start,
                    end,
                    inclusive: _,
                    span: _,
                } => {
                    if let Some(start) = start {
                        v.visit_expr(ast, *start);
                    }
                    if let Some(end) = end {
                        v.visit_expr(ast, *end);
                    }
                }
                InTarget::Expr(expr) => v.visit_expr(ast, *expr),
            }
        }
        Expr::Derive {
            base,
            draft: _,
            body,
            shorthand: _,
            pipe_span: _,
        } => {
            v.visit_expr(ast, *base);
            v.visit_expr(ast, *body);
        }
        Expr::Member {
            base,
            member,
            safe: _,
        } => {
            v.visit_expr(ast, *base);
            v.visit_member(ast, member);
        }
        Expr::Raw { base, safe: _ } => v.visit_expr(ast, *base),
        Expr::Index {
            base,
            index,
            safe: _,
        } => {
            v.visit_expr(ast, *base);
            v.visit_expr(ast, *index);
        }
        Expr::Range {
            start,
            end,
            inclusive: _,
        } => {
            if let Some(start) = start {
                v.visit_expr(ast, *start);
            }
            if let Some(end) = end {
                v.visit_expr(ast, *end);
            }
        }
        Expr::Call { callee, args } => {
            v.visit_expr(ast, *callee);
            for arg in args {
                v.visit_argument(ast, arg);
            }
        }
        Expr::Wrap { path, args } | Expr::TailJump { target: path, args } => {
            v.visit_path(ast, path);
            for arg in args {
                v.visit_argument(ast, arg);
            }
        }
        Expr::DynamicMember { path, member, args } => {
            v.visit_path(ast, path);
            v.visit_expr(ast, *member);
            if let Some(args) = args {
                for arg in args {
                    v.visit_argument(ast, arg);
                }
            }
        }
        Expr::Record {
            name,
            fields,
            spread,
        } => {
            if let Some(name) = name {
                v.visit_path(ast, name);
            }
            for field in fields {
                v.visit_storage(ast, &field.storage);
                if let Some(value) = field.explicit_value() {
                    v.visit_expr(ast, value);
                }
            }
            if let Some(spread) = spread {
                v.visit_expr(ast, *spread);
            }
        }
        Expr::MappedRecord {
            name,
            storage,
            pattern,
            iterable,
            key,
            value,
        } => {
            if let Some(name) = name {
                v.visit_path(ast, name);
            }
            v.visit_storage(ast, storage);
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *iterable);
            v.visit_expr(ast, *key);
            v.visit_expr(ast, *value);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &item in items {
                v.visit_expr(ast, item);
            }
        }
        Expr::ArrayComp {
            mode: _,
            mode_span: _,
            pattern,
            source,
            body,
        } => {
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *source);
            v.visit_expr(ast, *body);
        }
        Expr::MapComp {
            mode: _,
            mode_span: _,
            pattern,
            source,
            key,
            value,
        } => {
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *source);
            v.visit_expr(ast, *key);
            v.visit_expr(ast, *value);
        }
        Expr::MappedTuple {
            pattern,
            iterable,
            value,
        } => {
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *iterable);
            v.visit_expr(ast, *value);
        }
        Expr::Map(entries) => {
            for &(k, val) in entries {
                v.visit_expr(ast, k);
                v.visit_expr(ast, val);
            }
        }
        Expr::Quote(target) => match target {
            crate::syntax::QuoteTarget::Type(ty) => v.visit_ty(ast, *ty),
            crate::syntax::QuoteTarget::Effect(path) => v.visit_path(ast, path),
            crate::syntax::QuoteTarget::DynamicMember { path, member, .. } => {
                v.visit_path(ast, path);
                v.visit_expr(ast, *member);
            }
        },
        Expr::Meta(body) => v.visit_expr(ast, *body),
        Expr::If {
            is_meta: _,
            condition,
            yes,
            no,
        } => {
            v.visit_condition(ast, condition);
            v.visit_expr(ast, *yes);
            if let Some(no) = no {
                v.visit_expr(ast, *no);
            }
        }
        Expr::Per {
            source,
            pattern,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            v.visit_expr(ast, *source);
            v.visit_pattern(ast, *pattern);
            if let Some(state) = state {
                v.visit_loop_init(ast, state);
            }
            v.visit_loop_spec(ast, spec);
            v.visit_expr(ast, *body);
            if let Some(exit) = exit {
                v.visit_expr(ast, *exit);
            }
        }
        Expr::Loop {
            inits,
            spec,
            body,
            exit,
            ..
        } => {
            for init in inits {
                v.visit_loop_init(ast, init);
            }
            v.visit_loop_spec(ast, spec);
            v.visit_expr(ast, *body);
            if let Some(exit) = exit {
                v.visit_expr(ast, *exit);
            }
        }
        Expr::RecurJump { args } => {
            for arg in args {
                v.visit_recur_arg(ast, arg);
            }
        }
        Expr::Match {
            is_meta: _,
            mode: _,
            value,
            arms,
        } => {
            v.visit_expr(ast, *value);
            for arm in arms {
                v.visit_match_arm(ast, arm);
            }
        }
        Expr::GuardMatch { is_meta: _, arms } => {
            for arm in arms {
                v.visit_guard_arm(ast, arm);
            }
        }
        Expr::Closure {
            params,
            obligations,
            body,
        } => {
            for param in params {
                v.visit_parameter(ast, param);
            }
            v.visit_obligations(ast, obligations);
            v.visit_expr(ast, *body);
        }
        Expr::Accessor(steps) => {
            for (_, step) in steps {
                if let AccessorStep::Member(member) = step {
                    v.visit_member(ast, member);
                }
            }
        }
        Expr::Transfer { kind: _, value } => {
            if let Some(value) = value {
                v.visit_expr(ast, *value);
            }
        }
    }
}

fn walk_sum_literal<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    items: &'ast [crate::syntax::SumLiteralItem],
) {
    for item in items {
        match item {
            crate::syntax::SumLiteralItem::Static(variant) => match variant {
                Variant::Constructor {
                    name: _,
                    payload,
                    result,
                    attrs,
                } => {
                    for &attr in attrs {
                        v.visit_expr(ast, attr);
                    }
                    if let Some(tys) = payload {
                        for (storage, ty) in tys {
                            v.visit_storage(ast, storage);
                            v.visit_ty(ast, *ty);
                        }
                    }
                    if let Some(res) = result {
                        v.visit_ty(ast, *res);
                    }
                }
                Variant::Spread(ty) => v.visit_ty(ast, *ty),
            },
            crate::syntax::SumLiteralItem::Expansion(expansion) => match expansion {
                crate::syntax::TemplateExpansion::Each {
                    pattern,
                    source,
                    items,
                    ..
                } => {
                    v.visit_expr(ast, *source);
                    v.visit_pattern(ast, *pattern);
                    walk_sum_literal(v, ast, items);
                }
                crate::syntax::TemplateExpansion::Select {
                    condition, yes, no, ..
                } => {
                    v.visit_condition(ast, condition);
                    walk_sum_literal(v, ast, yes);
                    walk_sum_literal(v, ast, no);
                }
            },
            crate::syntax::SumLiteralItem::Generated { tag, payload } => {
                v.visit_expr(ast, *tag);
                if let Some(tys) = payload {
                    for (storage, ty) in tys {
                        v.visit_storage(ast, storage);
                        v.visit_ty(ast, *ty);
                    }
                }
            }
        }
    }
}

pub fn walk_ty<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast, id: TypeId) {
    match &ast.ty(id).value {
        Type::PatternBinding(_)
        | Type::PatternWildcard
        | Type::PatternLiteral(_)
        | Type::Unit
        | Type::TupleAny
        | Type::Literal(_) => {}
        Type::Named(path) => v.visit_path(ast, path),
        Type::Tuple(items) => {
            for (storage, ty) in items {
                v.visit_storage(ast, storage);
                v.visit_ty(ast, *ty);
            }
        }
        Type::Array(storage, elem) => {
            v.visit_storage(ast, storage);
            v.visit_ty(ast, *elem);
        }
        Type::Map(key, storage, val) => {
            v.visit_ty(ast, *key);
            v.visit_storage(ast, storage);
            v.visit_ty(ast, *val);
        }
        Type::Result(ok, err) => {
            v.visit_ty(ast, *ok);
            v.visit_ty(ast, *err);
        }
        Type::Option(inner) | Type::Raw(inner) => v.visit_ty(ast, *inner),
        Type::Record { fields, tail: _ } => {
            for field in fields {
                for &attr in &field.attrs {
                    v.visit_expr(ast, attr);
                }
                v.visit_storage(ast, &field.storage);
                v.visit_ty(ast, field.ty);
                if let Some(default) = field.default {
                    v.visit_expr(ast, default);
                }
            }
        }
        Type::Mapped {
            storage,
            pattern,
            iterable,
            key,
            field,
        } => {
            v.visit_storage(ast, storage);
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *iterable);
            v.visit_expr(ast, *key);
            v.visit_ty(ast, *field);
        }
        Type::MappedTuple {
            storage,
            pattern,
            iterable,
            elem,
        } => {
            v.visit_storage(ast, storage);
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *iterable);
            v.visit_ty(ast, *elem);
        }
        Type::Callable(sig) => v.visit_signature(ast, sig),
        Type::TypeFn {
            any_params: _,
            params,
            result,
        } => {
            for &param in params {
                v.visit_ty(ast, param);
            }
            v.visit_ty(ast, *result);
        }
        Type::TypeValue(inner) => {
            if let Some(inner) = inner {
                v.visit_ty(ast, *inner);
            }
        }
        Type::SumLiteral(items) => walk_sum_literal(v, ast, items),
        Type::CallablePattern {
            any_params: _,
            params,
            obligations,
            result_mode: _,
            result,
        } => {
            for &(_, param) in params {
                v.visit_ty(ast, param);
            }
            v.visit_obligations(ast, obligations);
            v.visit_ty(ast, *result);
        }
        Type::StaticExpr(expr) | Type::Macro(expr) => v.visit_expr(ast, *expr),
        Type::Project { base, field } => {
            v.visit_ty(ast, *base);
            v.visit_member(ast, field);
        }
        Type::NominalPattern { outer: _, payload } => v.visit_ty(ast, *payload),
        Type::SumPattern {
            outer: _,
            variants,
            rest: _,
        } => {
            for variant in variants {
                if let Some(payload) = &variant.payload {
                    for &ty in payload {
                        v.visit_ty(ast, ty);
                    }
                }
            }
        }
        Type::TypeSet(items) => {
            for &ty in items {
                v.visit_ty(ast, ty);
            }
        }
        Type::Refined(base, preds) => {
            if let Some(base) = base {
                v.visit_ty(ast, *base);
            }
            for pred in preds {
                v.visit_refinement_pred(ast, pred);
            }
        }
        Type::Range {
            start,
            end,
            inclusive: _,
        } => {
            if let Some(start) = start {
                v.visit_expr(ast, *start);
            }
            if let Some(end) = end {
                v.visit_expr(ast, *end);
            }
        }
        Type::SizedArray { storage, len, elem } => {
            v.visit_storage(ast, storage);
            match len {
                ArrayLen::Expr(expr) => v.visit_expr(ast, *expr),
                ArrayLen::Range {
                    start,
                    end,
                    inclusive: _,
                } => {
                    if let Some(start) = start {
                        v.visit_expr(ast, *start);
                    }
                    if let Some(end) = end {
                        v.visit_expr(ast, *end);
                    }
                }
                ArrayLen::PatternBinding(_) | ArrayLen::PatternWildcard => {}
            }
            v.visit_ty(ast, *elem);
        }
    }
}

pub fn walk_pattern<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast, id: PatternId) {
    match &ast.pattern(id).value {
        Pattern::Macro(call) => v.visit_expr(ast, *call),
        Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Literal(_)
        | Pattern::Rest(_)
        | Pattern::RangeBind { .. }
        | Pattern::TypeBinding(_) => {}
        Pattern::Binding(storage, _) => v.visit_storage(ast, storage),
        Pattern::Or(items)
        | Pattern::Tuple(items)
        | Pattern::Slice {
            text: _,
            elements: items,
        } => {
            for &item in items {
                v.visit_pattern(ast, item);
            }
        }
        Pattern::Constructor(path, args) => {
            v.visit_path(ast, path);
            if let Some(args) = args {
                for &arg in args {
                    v.visit_pattern(ast, arg);
                }
            }
        }
        Pattern::DynamicConstructor { path, tag, payload } => {
            v.visit_path(ast, path);
            v.visit_expr(ast, *tag);
            if let Some(payload) = payload {
                v.visit_pattern(ast, *payload);
            }
        }
        Pattern::Wrap(path, args) => {
            v.visit_path(ast, path);
            for &arg in args {
                v.visit_pattern(ast, arg);
            }
        }
        Pattern::Record { fields, rest: _ } => {
            for field in fields {
                v.visit_storage(ast, &field.storage);
                if let Some(pat) = field.pattern {
                    v.visit_pattern(ast, pat);
                }
            }
        }
        Pattern::Range {
            start,
            end,
            inclusive: _,
        } => {
            if let Some(start) = start {
                v.visit_expr(ast, *start);
            }
            if let Some(end) = end {
                v.visit_expr(ast, *end);
            }
        }
        Pattern::Subset { ty, binding } => {
            v.visit_ty(ast, *ty);
            v.visit_pattern(ast, *binding);
        }
        Pattern::Typed { pattern, ty } => {
            v.visit_pattern(ast, *pattern);
            v.visit_ty(ast, *ty);
        }
        Pattern::Type(ty) => v.visit_ty(ast, *ty),
    }
}

pub fn walk_path<'ast, V: AstVisitor<'ast> + ?Sized>(v: &mut V, ast: &'ast Ast, path: &'ast Path) {
    for seg in &path.segments {
        for arg in &seg.arguments {
            v.visit_generic_arg(ast, arg);
        }
    }
}

pub fn walk_storage<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    storage: &'ast Storage,
) {
    if let Some(path) = &storage.slot_path {
        v.visit_path(ast, path);
    }
    if let Some(path) = &storage.mode_path {
        v.visit_path(ast, path);
    }
    if let Some(expr) = storage.slot_expr {
        v.visit_expr(ast, expr);
    }
    if let Some(expr) = storage.access_expr {
        v.visit_expr(ast, expr);
    }
}

pub fn walk_generic_param<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    param: &'ast GenericParam,
) {
    for &ty in &param.bound {
        v.visit_ty(ast, ty);
    }
    if let Some(default) = &param.default {
        v.visit_generic_arg(ast, default);
    }
}

pub fn walk_generic_arg<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    arg: &'ast GenericArg,
) {
    match arg {
        GenericArg::Type(ty) => v.visit_ty(ast, *ty),
        GenericArg::Value(expr) => v.visit_expr(ast, *expr),
        GenericArg::Mode(storage) => v.visit_storage(ast, storage),
        GenericArg::Effect(paths, _) => {
            for path in paths {
                v.visit_path(ast, path);
            }
        }
    }
}

pub fn walk_parameter<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    param: &'ast Parameter,
) {
    if let Some(pat) = param.pattern {
        v.visit_pattern(ast, pat);
    }
    if let Some(ty) = param.ty {
        v.visit_ty(ast, ty);
    }
    if let Some(default) = param.default {
        v.visit_expr(ast, default);
    }
}

pub fn walk_argument<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    arg: &'ast Argument,
) {
    v.visit_expr(ast, arg.value);
}

pub fn walk_obligations<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    obl: &'ast Obligations,
) {
    for eff in &obl.effects {
        v.visit_path(ast, eff);
    }
    for forbid in &obl.forbids {
        v.visit_path(ast, forbid);
    }
    for with_eff in &obl.with_effects {
        v.visit_path(ast, with_eff);
    }
    for clause in &obl.state {
        v.visit_state_clause(ast, clause);
    }
}

pub fn walk_state_clause<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    clause: &'ast StateClause,
) {
    for (storage, path) in &clause.bindings {
        v.visit_storage(ast, storage);
        v.visit_path(ast, path);
    }
}

pub fn walk_condition<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    cond: &'ast Condition,
) {
    for item in &cond.items {
        v.visit_condition_item(ast, item);
    }
}

pub fn walk_condition_item<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    item: &'ast ConditionItem,
) {
    match item {
        ConditionItem::Expr(expr) => v.visit_expr(ast, *expr),
        ConditionItem::Let {
            mode: _,
            pattern,
            value,
            span: _,
        } => {
            v.visit_pattern(ast, *pattern);
            v.visit_expr(ast, *value);
        }
    }
}

pub fn walk_where_proof<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    proof: &'ast WhereProof,
) {
    match &proof.kind {
        WhereProofKind::Entry(pred) | WhereProofKind::Exit(pred) => {
            v.visit_refinement_pred(ast, pred);
        }
        WhereProofKind::Recur(measures) => {
            for &expr in measures {
                v.visit_expr(ast, expr);
            }
        }
    }
}

pub fn walk_refinement_pred<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    pred: &'ast RefinementPred,
) {
    match pred {
        RefinementPred::Named(path) => v.visit_path(ast, path),
        RefinementPred::Expr(expr) => v.visit_expr(ast, *expr),
        RefinementPred::Lambda { body, .. } => v.visit_expr(ast, *body),
        RefinementPred::Range {
            start,
            end,
            inclusive: _,
            span: _,
        } => {
            if let Some(start) = start {
                v.visit_expr(ast, *start);
            }
            if let Some(end) = end {
                v.visit_expr(ast, *end);
            }
        }
        RefinementPred::In { target, .. } => match target {
            crate::syntax::InTarget::Range { start, end, .. } => {
                if let Some(start) = start {
                    v.visit_expr(ast, *start);
                }
                if let Some(end) = end {
                    v.visit_expr(ast, *end);
                }
            }
            crate::syntax::InTarget::Expr(expr) => v.visit_expr(ast, *expr),
        },
    }
}

pub fn walk_loop_spec<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    spec: &'ast LoopSpec,
) {
    for inv in &spec.invariants {
        v.visit_where_proof(ast, inv);
    }
    v.visit_stmt_list(ast, &spec.helpers);
}

pub fn walk_member<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    member: &'ast Member,
) {
    match member {
        Member::Name(_) | Member::Index(_) => {}
        Member::Computed(expr) => v.visit_expr(ast, *expr),
    }
}

pub fn walk_match_arm<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    arm: &'ast MatchArm,
) {
    match arm {
        MatchArm::Case {
            pattern,
            guard,
            body,
        } => {
            v.visit_pattern(ast, *pattern);
            if let Some(guard) = guard {
                v.visit_condition(ast, guard);
            }
            v.visit_expr(ast, *body);
        }
        MatchArm::Expansion(crate::syntax::TemplateExpansion::Each {
            pattern,
            source,
            items: arms,
            ..
        }) => {
            v.visit_expr(ast, *source);
            v.visit_pattern(ast, *pattern);
            for inner in arms {
                v.visit_match_arm(ast, inner);
            }
        }
        MatchArm::Expansion(crate::syntax::TemplateExpansion::Select {
            condition,
            yes,
            no,
            ..
        }) => {
            v.visit_condition(ast, condition);
            for inner in yes {
                v.visit_match_arm(ast, inner);
            }
            for inner in no {
                v.visit_match_arm(ast, inner);
            }
        }
    }
}

pub fn walk_guard_arm<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    arm: &'ast GuardArm,
) {
    match arm {
        GuardArm::Wildcard(body) => v.visit_expr(ast, *body),
        GuardArm::Cond { condition, body } => {
            v.visit_condition(ast, condition);
            v.visit_expr(ast, *body);
        }
    }
}

pub fn walk_loop_init<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    init: &'ast LoopInit,
) {
    v.visit_expr(ast, init.value);
    v.visit_pattern(ast, init.pattern);
}

pub fn walk_recur_arg<'ast, V: AstVisitor<'ast> + ?Sized>(
    v: &mut V,
    ast: &'ast Ast,
    arg: &'ast RecurArg,
) {
    v.visit_expr(ast, arg.value);
}
