use lang_source::span::{FileId, Span};
use lang_syntax::syntax::{Ast, Expr, ExprId, LiteralKind, Mode, Pattern, StmtKind, StringPart};
use lang_ty::{GenericValue, Ty, TypedProgram};

use super::match_idioms::is_ctor_path_name;

pub(super) fn unwrap_refined_ty(mut ty: &Ty) -> &Ty {
    while let Ty::Refined(inner, _) = ty {
        ty = inner;
    }
    ty
}

pub(super) fn unwrap_single_block_expr(ast: &Ast, id: ExprId) -> ExprId {
    single_block_expr(ast, id).unwrap_or(id)
}

pub(super) fn is_stdlib_non_test_file(
    typed: &TypedProgram,
    file_id: FileId,
    file_path: &str,
) -> bool {
    if typed.hir.is_stdlib_file(file_id) {
        return true;
    }
    let under_std = file_path.starts_with("std/") || file_path.contains("/std/");
    let under_std_tests = file_path.starts_with("std/tests/") || file_path.contains("/std/tests/");
    under_std && !under_std_tests
}

pub(super) fn is_simple_place(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Path(_) => true,
        Expr::Member {
            base, safe: false, ..
        } => is_simple_place(ast, *base),
        _ => false,
    }
}

pub(super) fn is_pure_syntactic(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Path(_) | Expr::Literal(_) | Expr::Unit => true,
        Expr::Member {
            base, safe: false, ..
        } => is_pure_syntactic(ast, *base),
        _ => false,
    }
}

/// Strictly pure and non-panicking condition check for safe `if` branch simplification.
pub(super) fn is_pure_non_panicking_cond(typed: &TypedProgram, ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Path(_) | Expr::Literal(_) | Expr::Unit => true,
        Expr::Member {
            base, safe: false, ..
        }
        | Expr::Raw { base, safe: false } => is_pure_non_panicking_cond(typed, ast, *base),
        Expr::Unary { op, value } => {
            matches!(op.value.as_str(), "!" | "-") && is_pure_non_panicking_cond(typed, ast, *value)
        }
        Expr::Binary { op, left, right } => {
            matches!(
                op.value.as_str(),
                "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "+" | "-" | "*"
            ) && is_pure_non_panicking_cond(typed, ast, *left)
                && is_pure_non_panicking_cond(typed, ast, *right)
        }
        Expr::In { value, target, .. } => {
            is_pure_non_panicking_cond(typed, ast, *value)
                && match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        start.is_none_or(|e| is_pure_non_panicking_cond(typed, ast, e))
                            && end.is_none_or(|e| is_pure_non_panicking_cond(typed, ast, e))
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => is_pure_syntactic(ast, *t),
                }
        }
        Expr::Call { callee, args } if args.len() == 1 => {
            if let Expr::Path(p) = &ast.expr(*callee).value
                && let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition())
                && typed.hir.intrinsic(def_id) == Some(lang_hir::Intrinsic::Len)
                && let Some(arg0) = args.first()
            {
                is_pure_non_panicking_cond(typed, ast, arg0.value)
            } else {
                false
            }
        }
        _ => false,
    }
}

/// Computes the source span covering `: Type` (including spaces before `:`) for safe removal,
/// returning `None` if a comment sits inside the removed range or `:` cannot be located.
pub(super) fn colon_type_removal_span(
    src: &str,
    file_id: FileId,
    ty_span: lang_source::span::Span,
) -> Option<lang_source::span::Span> {
    let bytes = src.as_bytes();
    let mut pos = ty_span.start;
    while pos > 0 && matches!(bytes.get(pos - 1), Some(b' ' | b'\t' | b'\n' | b'\r')) {
        pos -= 1;
    }
    if pos == 0 || bytes.get(pos - 1) != Some(&b':') {
        return None;
    }
    let mut colon_start = pos - 1;
    while colon_start > 0 && matches!(bytes.get(colon_start - 1), Some(b' ' | b'\t')) {
        colon_start -= 1;
    }
    let removed = src.get(colon_start..ty_span.end)?;
    if removed.contains("--") {
        return None;
    }
    Some(lang_source::span::Span::new(
        file_id,
        colon_start,
        ty_span.end,
    ))
}

pub(super) fn is_zero_int(ast: &Ast, id: ExprId) -> bool {
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Int && l.text == "0")
}

pub(super) fn is_one_int(ast: &Ast, id: ExprId) -> bool {
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Int && l.text == "1")
}

pub(super) fn is_bool_lit(ast: &Ast, id: ExprId, expected: bool) -> bool {
    let want = if expected { "true" } else { "false" };
    matches!(&ast.expr(id).value, Expr::Literal(l) if l.kind == LiteralKind::Bool && l.text == want)
}

pub(super) fn single_block_expr(ast: &Ast, id: ExprId) -> Option<ExprId> {
    match &ast.expr(id).value {
        Expr::Block {
            statements,
            helpers,
        } if helpers.is_empty() && statements.len() == 1 => {
            if let StmtKind::Expr(e) = ast.stmt(*statements.first()?).value.kind {
                Some(e)
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn extract_accessor_chain(
    ast: &Ast,
    expr_id: ExprId,
    param_name: &str,
) -> Option<String> {
    let mut parts = Vec::new();
    let mut cur = expr_id;
    loop {
        match &ast.expr(cur).value {
            Expr::Member { base, member, safe } => {
                let op = if *safe { "?." } else { "." };
                let seg = match member {
                    lang_syntax::syntax::Member::Name(n)
                    | lang_syntax::syntax::Member::Index(n) => {
                        format!("{op}{}", n.value)
                    }
                    lang_syntax::syntax::Member::Computed(_) => return None,
                };
                parts.push(seg);
                cur = *base;
            }
            Expr::Path(p)
                if p.segments.len() == 1
                    && p.segments
                        .first()
                        .is_some_and(|s| s.name.value == param_name) =>
            {
                if parts.is_empty() {
                    return None;
                }
                parts.reverse();
                return Some(parts.concat());
            }
            _ => return None,
        }
    }
}

pub(super) fn can_forward_callable(
    typed: &TypedProgram,
    definition: lang_hir::DefinitionId,
    path: &lang_syntax::syntax::Path,
    callee: Span,
    closure: Span,
    arity: usize,
) -> bool {
    let signature = match typed.hir.definition(definition).kind {
        lang_hir::DefinitionKind::Function => {
            let explicit = path
                .segments
                .last()
                .is_some_and(|segment| !segment.arguments.is_empty());
            if !typed.hir.is_module_level_fn(definition)
                || typed.hir.operation_effect(definition).is_some()
                || needs_forwarding_closure(typed, definition, explicit)
            {
                return false;
            }
            let Some(signature) = typed.callables.get(&definition) else {
                return false;
            };
            signature
        }
        lang_hir::DefinitionKind::Variant(parent) => {
            let (Some(Ty::Callable(constructor)), Some(Ty::Callable(wrapper))) =
                (typed.types.get(&callee), typed.types.get(&closure))
            else {
                return false;
            };
            // A bare constructor must retain the exact input and output types.
            // Leave generic inference, tuple packing and payload conversions alone.
            let Ty::Adt(result) = &constructor.result else {
                return false;
            };
            if result.definition != parent
                || !result.arguments.is_empty()
                || result.is_linear
                || wrapper.result != constructor.result
                // A generic mapper can infer `via` for an immutable result.
                // With plain inputs and no live return path this is a plain value.
                || !(wrapper.result_mode == Mode::Plain
                    || wrapper.result_mode == Mode::Via
                        && typed.is_writable(&wrapper.result) == Some(false))
                || !wrapper.return_contained.is_empty()
                || wrapper.parameters.len() != arity
                || wrapper.parameters.iter().zip(&constructor.parameters).any(
                    |(parameter, payload)| {
                        parameter.mode != Mode::Plain || parameter.ty != payload.ty
                    },
                )
            {
                return false;
            }
            constructor
        }
        _ => return false,
    };
    signature.parameters.len() == arity
        && signature.parameters.iter().all(|parameter| {
            parameter.mode == Mode::Plain && !parameter.is_meta && !parameter.optional
        })
        && signature.result_mode == Mode::Plain
        && signature.return_contained.is_empty()
        && signature.preconditions.is_empty()
        && !signature.is_with
        && !signature.is_linear
}

fn needs_forwarding_closure(
    typed: &TypedProgram,
    def_id: lang_hir::DefinitionId,
    explicit_args: bool,
) -> bool {
    // A foreign declaration is lowered at direct call sites. Its forwarding
    // closure supplies the Ril callable entry point needed for indirect calls.
    if typed.hir.is_decl_fn(def_id) {
        return true;
    }
    let def = typed.hir.definition(def_id);
    let Some(stmt_id) = def.stmt else {
        return false;
    };
    let ast = &typed.hir.file(def.name.span.file).ast;
    match &ast.stmt(stmt_id).value.kind {
        StmtKind::Function(fun) => {
            // Bare generic names lose the instantiation supplied by the call.
            fun.is_meta
                || (!fun.generics.is_empty() && !explicit_args)
                || fun.signature.is_ctl
                || !fun.signature.where_proofs.is_empty()
                || fun.signature.params.iter().any(|p| {
                    p.default.is_some()
                        || p.ty
                            .is_some_and(|t| !ast.refined_named_guards(t).is_empty())
                })
        }
        _ => true,
    }
}

pub(super) fn is_ctor_name(ast: &Ast, pat_id: lang_syntax::syntax::PatternId, name: &str) -> bool {
    matches!(
        &ast.pattern(pat_id).value,
        Pattern::Constructor(p, _) if p.segments.last().is_some_and(|s| s.name.value == name)
    )
}

pub(super) fn single_ctor_binding_name(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    ctor_name: &str,
) -> Option<String> {
    let Pattern::Constructor(p, Some(args)) = &ast.pattern(pat_id).value else {
        return None;
    };
    if !p.segments.last().is_some_and(|s| s.name.value == ctor_name) || args.len() != 1 {
        return None;
    }
    if let Pattern::Binding(_, n) = &ast.pattern(*args.first()?).value {
        Some(n.value.clone())
    } else {
        None
    }
}

pub(super) fn is_ctor_name_with_single_binding(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    ctor_name: &str,
    body_id: ExprId,
) -> bool {
    let Some(bound) = single_ctor_binding_name(ast, pat_id, ctor_name) else {
        return false;
    };
    is_path_name(ast, body_id, &bound)
}

pub(super) fn is_path_name(ast: &Ast, expr_id: ExprId, name: &str) -> bool {
    matches!(
        &ast.expr(expr_id).value,
        Expr::Path(p) if p.segments.len() == 1 && p.segments.first().is_some_and(|s| s.name.value == name)
    )
}

pub(super) fn is_unit_expr(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Unit => true,
        Expr::Block {
            statements,
            helpers,
        } => statements.is_empty() && helpers.is_empty(),
        _ => false,
    }
}

pub(super) fn contains_control_transfer(ast: &Ast, id: ExprId) -> bool {
    match &ast.expr(id).value {
        Expr::Transfer { .. } | Expr::TailJump { .. } | Expr::RecurJump { .. } => true,
        Expr::Unary { op, value } => op.value == "^" || contains_control_transfer(ast, *value),
        Expr::Binary { left, right, .. } => {
            contains_control_transfer(ast, *left) || contains_control_transfer(ast, *right)
        }
        Expr::Pipeline {
            value,
            target,
            propagate,
            ..
        } => {
            propagate.is_some()
                || contains_control_transfer(ast, *value)
                || contains_control_transfer(ast, *target)
        }
        Expr::Call { callee, args } => {
            contains_control_transfer(ast, *callee)
                || args.iter().any(|a| contains_control_transfer(ast, a.value))
        }
        Expr::Wrap { args, .. } => args.iter().any(|a| contains_control_transfer(ast, a.value)),
        Expr::Raw { base: e, .. } | Expr::Cast { value: e, .. } | Expr::Member { base: e, .. } => {
            contains_control_transfer(ast, *e)
        }
        Expr::Index { base, index, .. } => {
            contains_control_transfer(ast, *base) || contains_control_transfer(ast, *index)
        }
        Expr::Range { start, end, .. } => {
            start.is_some_and(|e| contains_control_transfer(ast, e))
                || end.is_some_and(|e| contains_control_transfer(ast, e))
        }
        Expr::In { value, target, .. } => {
            contains_control_transfer(ast, *value)
                || match target {
                    lang_syntax::syntax::InTarget::Range { start, end, .. } => {
                        start.is_some_and(|e| contains_control_transfer(ast, e))
                            || end.is_some_and(|e| contains_control_transfer(ast, e))
                    }
                    lang_syntax::syntax::InTarget::Expr(t) => contains_control_transfer(ast, *t),
                }
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            items.iter().any(|&e| contains_control_transfer(ast, e))
        }
        Expr::Map(entries) => entries
            .iter()
            .any(|&(k, v)| contains_control_transfer(ast, k) || contains_control_transfer(ast, v)),
        Expr::ArrayComp { source, body, .. } => {
            contains_control_transfer(ast, *source) || contains_control_transfer(ast, *body)
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            contains_control_transfer(ast, *source)
                || contains_control_transfer(ast, *key)
                || contains_control_transfer(ast, *value)
        }
        Expr::Record { fields, .. } => fields.iter().any(|f| {
            f.explicit_value()
                .is_some_and(|v| contains_control_transfer(ast, v))
        }),
        Expr::Interpolated(parts) => parts.iter().any(
            |p| matches!(p, StringPart::Interpolation(e) if contains_control_transfer(ast, *e)),
        ),
        Expr::Derive { base, body, .. } => {
            contains_control_transfer(ast, *base) || contains_control_transfer(ast, *body)
        }
        Expr::Block { statements, .. } => {
            statements.iter().any(|&s| match &ast.stmt(s).value.kind {
                StmtKind::Expr(e) | StmtKind::Defer { body: e, .. } => {
                    contains_control_transfer(ast, *e)
                }
                StmtKind::Binding(binding) => {
                    binding
                        .value
                        .is_some_and(|e| contains_control_transfer(ast, e))
                        || binding
                            .fallback
                            .is_some_and(|e| contains_control_transfer(ast, e))
                }
                _ => false,
            })
        }
        Expr::If {
            condition, yes, no, ..
        } => {
            let cond_has = condition.items.iter().any(|item| match item {
                lang_syntax::syntax::ConditionItem::Expr(e)
                | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                    contains_control_transfer(ast, *e)
                }
            });
            cond_has
                || contains_control_transfer(ast, *yes)
                || no.is_some_and(|n| contains_control_transfer(ast, n))
        }
        Expr::Match { value, arms, .. } => {
            contains_control_transfer(ast, *value)
                || arms
                    .iter()
                    .any(|a| a.any_expr(&mut |e| contains_control_transfer(ast, e)))
        }
        Expr::GuardMatch { arms, .. } => arms.iter().any(|a| match a {
            lang_syntax::syntax::GuardArm::Cond { condition, body } => {
                condition.items.iter().any(|item| match item {
                    lang_syntax::syntax::ConditionItem::Expr(e)
                    | lang_syntax::syntax::ConditionItem::Let { value: e, .. } => {
                        contains_control_transfer(ast, *e)
                    }
                }) || contains_control_transfer(ast, *body)
            }
            lang_syntax::syntax::GuardArm::Wildcard(body) => contains_control_transfer(ast, *body),
        }),
        _ => false,
    }
}

pub(super) fn pattern_has_bindings(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, _) | Pattern::TypeBinding(_) => true,
        Pattern::Rest(Some(_)) => true,
        Pattern::Or(ps) | Pattern::Tuple(ps) | Pattern::Wrap(_, ps) => {
            ps.iter().any(|&p| pattern_has_bindings(ast, p))
        }
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => pattern_has_bindings(ast, *p),
        Pattern::Constructor(_, Some(ps)) => ps.iter().any(|&p| pattern_has_bindings(ast, p)),
        Pattern::Slice { elements, .. } => elements.iter().any(|&p| pattern_has_bindings(ast, p)),
        Pattern::Record { fields, .. } => !fields.is_empty(),
        _ => false,
    }
}

pub(super) fn pattern_binds_any_name(ast: &Ast, pat_id: lang_syntax::syntax::PatternId) -> bool {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(..)
        | Pattern::RangeBind { .. }
        | Pattern::Rest(Some(_))
        | Pattern::TypeBinding(_) => true,
        Pattern::Tuple(ps) | Pattern::Or(ps) | Pattern::Wrap(_, ps) => {
            ps.iter().any(|&p| pattern_binds_any_name(ast, p))
        }
        Pattern::Slice { elements, .. } => elements.iter().any(|&p| pattern_binds_any_name(ast, p)),
        Pattern::DynamicConstructor { payload, .. } => {
            payload.is_some_and(|p| pattern_binds_any_name(ast, p))
        }
        Pattern::Constructor(_, Some(ps)) => ps.iter().any(|&p| pattern_binds_any_name(ast, p)),
        Pattern::Record { fields, .. } => fields
            .iter()
            .any(|f| f.pattern.is_none_or(|p| pattern_binds_any_name(ast, p))),
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => pattern_binds_any_name(ast, *binding),
        Pattern::Macro(_)
        | Pattern::Wildcard
        | Pattern::Unit
        | Pattern::Literal(_)
        | Pattern::Range { .. }
        | Pattern::Constructor(_, None)
        | Pattern::Rest(None)
        | Pattern::Type(_) => false,
    }
}

pub(super) fn may_contain_f64(ty: &Ty) -> bool {
    match ty {
        Ty::F32
        | Ty::F64
        | Ty::Param(_)
        | Ty::Projection(_, _)
        | Ty::Computed(_)
        | Ty::Infer(_)
        | Ty::Unknown => true,
        Ty::Domain(members) => members.iter().any(may_contain_f64),
        Ty::Tuple(members) => members.iter().any(|m| may_contain_f64(&m.ty)),
        Ty::Record(fields, _) => fields.values().any(|m| may_contain_f64(&m.ty)),
        Ty::Array(member) => may_contain_f64(&member.ty),
        Ty::Map(k, v) => may_contain_f64(k) || may_contain_f64(&v.ty),
        Ty::Set(e) => may_contain_f64(e),
        Ty::Adt(adt) => adt
            .arguments
            .iter()
            .any(|arg| matches!(arg, GenericValue::Type(t) if may_contain_f64(t))),
        Ty::Refined(inner, _) => may_contain_f64(inner),
        Ty::Unit
        | Ty::Bool
        | Ty::Int
        | Ty::Str
        | Ty::Bytes
        | Ty::Never
        | Ty::Literal(_)
        | Ty::Callable(_)
        | Ty::TypeFn { .. }
        | Ty::TypeValue(_)
        | Ty::Fragment(..)
        | Ty::SumSpec(_)
        | Ty::Entity(_) => false,
    }
}

pub(super) fn is_ctor_identity_arm(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    body_id: ExprId,
    ctor_name: &str,
) -> bool {
    let Some(bound) = single_ctor_binding_name(ast, pat_id, ctor_name) else {
        return false;
    };
    let body = unwrap_single_block_expr(ast, body_id);
    if let Expr::Call { callee, args } = &ast.expr(body).value
        && is_ctor_path_name(ast, *callee, ctor_name)
        && args.len() == 1
        && let Some(arg0) = args.first()
        && arg0.name.is_none()
        && arg0.mode == Mode::Plain
        && is_path_name(ast, arg0.value, &bound)
    {
        return true;
    }
    false
}

pub(super) fn collect_pattern_binding_names(
    ast: &Ast,
    pat_id: lang_syntax::syntax::PatternId,
    out: &mut std::collections::HashSet<String>,
) {
    match &ast.pattern(pat_id).value {
        Pattern::Binding(_, name) | Pattern::Rest(Some(name)) => {
            if name.value != "_" {
                out.insert(name.value.clone());
            }
        }
        Pattern::RangeBind { lo, hi, .. } => {
            out.insert(lo.value.clone());
            out.insert(hi.value.clone());
        }
        Pattern::Tuple(items)
        | Pattern::Or(items)
        | Pattern::Wrap(_, items)
        | Pattern::Slice {
            elements: items, ..
        } => {
            for &it in items {
                collect_pattern_binding_names(ast, it, out);
            }
        }
        Pattern::DynamicConstructor {
            payload: Some(p), ..
        } => {
            collect_pattern_binding_names(ast, *p, out);
        }
        Pattern::Constructor(_, Some(items)) => {
            for &it in items {
                collect_pattern_binding_names(ast, it, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for f in fields {
                if let Some(p) = f.pattern {
                    collect_pattern_binding_names(ast, p, out);
                } else {
                    out.insert(f.name.value.clone());
                }
            }
        }
        Pattern::Subset { binding, .. }
        | Pattern::Typed {
            pattern: binding, ..
        } => collect_pattern_binding_names(ast, *binding, out),
        _ => {}
    }
}

pub(super) fn expr_references_any_name(
    ast: &Ast,
    expr_id: ExprId,
    names: &std::collections::HashSet<String>,
) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Path(p) => p
            .segments
            .first()
            .is_some_and(|s| p.segments.len() == 1 && names.contains(&s.name.value)),
        Expr::Member { base, .. } | Expr::Raw { base, .. } | Expr::Unary { value: base, .. } => {
            expr_references_any_name(ast, *base, names)
        }
        Expr::Index { base, index, .. } => {
            expr_references_any_name(ast, *base, names)
                || expr_references_any_name(ast, *index, names)
        }
        Expr::Binary { left, right, .. } => {
            expr_references_any_name(ast, *left, names)
                || expr_references_any_name(ast, *right, names)
        }
        Expr::Tuple(items) | Expr::Array(items) => items
            .iter()
            .any(|&it| expr_references_any_name(ast, it, names)),
        _ => false,
    }
}

pub(super) fn format_condition_for_chain(
    ast: &Ast,
    src: &str,
    cond: &lang_syntax::syntax::Condition,
) -> String {
    if let Some(single) = cond.as_single_expr() {
        let s = ast.expr(single).span;
        let raw = src.get(s.start..s.end).unwrap_or("").trim();
        let needs_parens = matches!(
            &ast.expr(single).value,
            Expr::Binary { op, .. } if op.value == "||"
        );
        if needs_parens {
            format!("({raw})")
        } else {
            raw.to_owned()
        }
    } else {
        src.get(cond.span.start..cond.span.end)
            .unwrap_or("")
            .trim()
            .to_owned()
    }
}

pub(super) fn needs_range_bound_parens(ast: &Ast, expr_id: ExprId) -> bool {
    match &ast.expr(expr_id).value {
        Expr::Binary { op, .. } => matches!(
            op.value.as_str(),
            "&&" | "||" | "??" | "==" | "!=" | "<" | "<=" | ">" | ">="
        ),
        Expr::If { .. } | Expr::Match { .. } | Expr::GuardMatch { .. } | Expr::Closure { .. } => {
            true
        }
        _ => false,
    }
}
