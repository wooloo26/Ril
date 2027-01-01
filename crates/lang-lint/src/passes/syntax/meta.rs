use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::{
    lexer::{Kind, Kw, Token, Word, word_kind},
    syntax::{
        Condition, ConditionItem, Expr, ExprId, GenericArg, GuardArm, InTarget, MatchArm, Member,
        Parameter, Pattern, QuoteTarget, RefinementPred, StmtId, StmtKind, StringPart,
        SumLiteralItem, Type, TypeDefinition, TypeFnReturn, TypeId, Variant,
    },
};

use crate::{LintContext, passes::util::SyntaxEnv, registry};

pub(super) fn check_redundant_meta(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>) {
    if !ctx.may_fire(&registry::REDUNDANT_META) {
        return;
    }
    for &item in &env.ast.items {
        walk_stmt(ctx, env, item, false);
    }
}

pub(in crate::passes) fn check_redundant_meta_in_expr(
    ctx: &mut LintContext<'_>,
    env: SyntaxEnv<'_>,
    expr_id: ExprId,
) {
    if !ctx.may_fire(&registry::REDUNDANT_META) {
        return;
    }
    walk_expr(ctx, env, expr_id, true);
}

fn find_leading_meta_prefix(
    tokens: &[Token],
    start_min: usize,
    span_end: usize,
    expected_next: Kind,
) -> Option<(Span, Span)> {
    let mut i = tokens.partition_point(|t| t.span.start < start_min);
    while let Some(tok) = tokens.get(i) {
        if tok.span.end > span_end {
            break;
        }
        if tok.kind == Kind::Newline {
            i += 1;
            continue;
        }
        if tok.kind == Kind::Keyword(Kw::Meta) {
            let mut j = i + 1;
            while tokens.get(j).is_some_and(|t| t.kind == Kind::Newline) {
                j += 1;
            }
            let next = tokens.get(j)?;
            if next.kind == expected_next {
                return Some((tok.span, next.span));
            }
            if next.kind == Kind::LBracket {
                // Skip leading `meta[...]` attribute before checking the declaration/statement.
                let mut depth = 1usize;
                j += 1;
                while let Some(t) = tokens.get(j) {
                    match t.kind {
                        Kind::LBracket => depth += 1,
                        Kind::RBracket => {
                            depth -= 1;
                            if depth == 0 {
                                j += 1;
                                break;
                            }
                        }
                        _ => {}
                    }
                    j += 1;
                }
                i = j;
                continue;
            }
            break;
        }
        break;
    }
    None
}

fn find_param_meta_prefix(tokens: &[Token], anchor_start: usize) -> Option<(Span, Span)> {
    let idx = tokens.partition_point(|t| t.span.start < anchor_start);
    let next_tok = tokens.get(idx)?;
    let mut i = idx;
    while i > 0 {
        i -= 1;
        let tok = tokens.get(i)?;
        if tok.kind == Kind::Newline {
            continue;
        }
        if tok.kind == Kind::Keyword(Kw::Meta) {
            return Some((tok.span, next_tok.span));
        }
        break;
    }
    None
}

fn param_anchor_start(env: SyntaxEnv<'_>, p: &Parameter) -> Option<usize> {
    p.mode_span
        .map(|s| s.start)
        .or_else(|| p.pattern.map(|id| env.ast.pattern(id).span.start))
        .or_else(|| p.name.as_ref().map(|n| n.span.start))
        .or_else(|| p.ty.map(|id| env.ast.ty(id).span.start))
}

fn report_redundant_meta(
    ctx: &mut LintContext<'_>,
    env: SyntaxEnv<'_>,
    meta_span: Span,
    next_span: Span,
    label: &str,
    allow_fix: bool,
    custom_help: Option<&str>,
) {
    let mut builder = ctx.report(
        &registry::REDUNDANT_META,
        meta_span,
        format!("redundant `meta` prefix on `{label}` inside a compile-time context"),
    );
    builder = builder.with_help(custom_help.map_or_else(
        || format!("remove `meta` — `{label}` is already evaluated at compile time here"),
        str::to_owned,
    ));
    if allow_fix
        && env
            .src
            .get(meta_span.end..next_span.start)
            .is_some_and(|gap| !gap.contains("--"))
    {
        let rm_span = Span::new(env.file_id, meta_span.start, next_span.start);
        builder = builder.with_fix(Fix {
            id: format!("redundant_meta:{}:{}", env.file_id.0, meta_span.start),
            title: "Remove redundant `meta`".to_owned(),
            safety: FixSafety::Safe,
            kind: FixKind::Lint,
            is_preferred: true,
            is_organize_imports: false,
            edits: vec![TextEdit::new(rm_span, "")],
            delta: None,
        });
    }
    let _ = builder;
}

fn walk_stmt(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, stmt_id: StmtId, in_meta: bool) {
    let spanned = env.ast.stmt(stmt_id);
    let stmt = &spanned.value;
    for &attr in &stmt.attrs {
        walk_expr(ctx, env, attr, true);
    }
    match &stmt.kind {
        StmtKind::Function(fun) => {
            let fn_meta = fun.is_meta;
            for g in &fun.generics {
                for &b in &g.bound {
                    walk_type(ctx, env, b);
                }
            }
            for p in &fun.signature.params {
                if fn_meta
                    && p.is_meta
                    && let Some(anchor) = param_anchor_start(env, p)
                    && let Some((meta_span, next_span)) = find_param_meta_prefix(env.tokens, anchor)
                {
                    report_redundant_meta(
                        ctx,
                        env,
                        meta_span,
                        next_span,
                        "parameter",
                        true,
                        Some(
                            "remove `meta` — every parameter of a `meta fn` is already compile-time",
                        ),
                    );
                }
                if let Some(ty) = p.ty {
                    walk_type(ctx, env, ty);
                }
                if let Some(def) = p.default {
                    walk_expr(ctx, env, def, fn_meta || p.is_meta);
                }
            }
            if let Some(res) = fun.signature.result {
                walk_type(ctx, env, res);
            }
            for &h in &fun.helpers {
                walk_stmt(ctx, env, h, false);
            }
            if let Some(body) = fun.body {
                walk_expr(ctx, env, body, fn_meta);
            }
        }
        StmtKind::Type(decl) => {
            for g in &decl.generics {
                for &b in &g.bound {
                    walk_type(ctx, env, b);
                }
            }
            match &decl.definition {
                TypeDefinition::Data(ty) => walk_type(ctx, env, *ty),
                TypeDefinition::Function(params, ret, body) => {
                    for g in params {
                        for &b in &g.bound {
                            walk_type(ctx, env, b);
                        }
                    }
                    if let TypeFnReturn::Type(ret_ty) = ret {
                        walk_type(ctx, env, *ret_ty);
                    }
                    walk_expr(ctx, env, *body, true);
                }
                TypeDefinition::BuiltinFunction(params, ret) => {
                    for g in params {
                        for &b in &g.bound {
                            walk_type(ctx, env, b);
                        }
                    }
                    if let TypeFnReturn::Type(ret_ty) = ret {
                        walk_type(ctx, env, *ret_ty);
                    }
                }
                TypeDefinition::Sum(variants) => {
                    for v in variants {
                        walk_variant(ctx, env, v);
                    }
                }
                TypeDefinition::Unit | TypeDefinition::Sealed => {}
            }
        }
        StmtKind::Effect {
            generics,
            operations,
            ..
        } => {
            for g in generics {
                for &b in &g.bound {
                    walk_type(ctx, env, b);
                }
            }
            for &op in operations {
                walk_stmt(ctx, env, op, false);
            }
        }
        StmtKind::EffectAlias { generics, .. } => {
            for g in generics {
                for &b in &g.bound {
                    walk_type(ctx, env, b);
                }
            }
        }
        StmtKind::Sub { items, .. } | StmtKind::ForeignUse { items, .. } => {
            for &item in items {
                walk_stmt(ctx, env, item, false);
            }
        }
        StmtKind::Binding(binding) => {
            if binding.is_meta
                && in_meta
                && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                    env.tokens,
                    spanned.span.start,
                    spanned.span.end,
                    Kind::Keyword(Kw::Let),
                )
            {
                let is_pascal = matches!(
                    &env.ast.pattern(binding.pattern).value,
                    Pattern::Binding(_, name) if word_kind(&name.value) == Some(Word::Pascal)
                );
                let custom_help = is_pascal.then_some(
                    "rename to a lowercase identifier and remove `meta` (uppercase names parse as constructors after plain `let`)",
                );
                report_redundant_meta(
                    ctx,
                    env,
                    meta_span,
                    next_span,
                    "let",
                    !is_pascal,
                    custom_help,
                );
            }
            if let Some(ty) = binding.ty {
                walk_type(ctx, env, ty);
            }
            if let Some(val) = binding.value {
                walk_expr(ctx, env, val, in_meta || binding.is_meta);
            }
            if let Some(fb) = binding.fallback {
                walk_expr(ctx, env, fb, in_meta);
            }
        }
        StmtKind::Defer { body, .. } => walk_expr(ctx, env, *body, in_meta),
        StmtKind::With(handlers) => {
            for h in handlers {
                walk_expr(ctx, env, h.value, in_meta);
            }
        }
        StmtKind::WithCall { call, .. } => walk_expr(ctx, env, *call, in_meta),
        StmtKind::Expr(e) => walk_expr(ctx, env, *e, in_meta),
        StmtKind::Import(_) | StmtKind::ModuleForbids(_) | StmtKind::Macro(_) | StmtKind::Error => {
        }
    }
}

fn walk_variant(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, variant: &Variant) {
    match variant {
        Variant::Constructor {
            payload,
            result,
            attrs,
            ..
        } => {
            for &attr in attrs {
                walk_expr(ctx, env, attr, true);
            }
            if let Some(tys) = payload {
                for &(_, ty) in tys {
                    walk_type(ctx, env, ty);
                }
            }
            if let Some(res) = result {
                walk_type(ctx, env, *res);
            }
        }
        Variant::Spread(ty) => walk_type(ctx, env, *ty),
    }
}

fn walk_type(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, ty_id: TypeId) {
    match &env.ast.ty(ty_id).value {
        Type::Named(path) => {
            for seg in &path.segments {
                for arg in &seg.arguments {
                    match arg {
                        GenericArg::Type(t) => walk_type(ctx, env, *t),
                        GenericArg::Value(e) => walk_expr(ctx, env, *e, true),
                        GenericArg::Effect(..) | GenericArg::Mode(_) => {}
                    }
                }
            }
        }
        Type::TypeValue(Some(inner))
        | Type::Array(_, inner)
        | Type::Option(inner)
        | Type::Raw(inner) => walk_type(ctx, env, *inner),
        Type::Tuple(elems) => {
            for &(_, ty) in elems {
                walk_type(ctx, env, ty);
            }
        }
        Type::Map(k, _, v) | Type::Result(k, v) => {
            walk_type(ctx, env, *k);
            walk_type(ctx, env, *v);
        }
        Type::Record { fields, .. } => {
            for f in fields {
                for &attr in &f.attrs {
                    walk_expr(ctx, env, attr, true);
                }
                walk_type(ctx, env, f.ty);
                if let Some(def) = f.default {
                    walk_expr(ctx, env, def, false);
                }
            }
        }
        Type::Mapped {
            iterable,
            key,
            field,
            ..
        } => {
            walk_expr(ctx, env, *iterable, true);
            walk_expr(ctx, env, *key, true);
            walk_type(ctx, env, *field);
        }
        Type::MappedTuple { iterable, elem, .. } => {
            walk_expr(ctx, env, *iterable, true);
            walk_type(ctx, env, *elem);
        }
        Type::SumLiteral(items) => {
            for item in items {
                match item {
                    SumLiteralItem::Static(v) => walk_variant(ctx, env, v),
                    SumLiteralItem::Mapped {
                        iterable,
                        tag,
                        payload,
                        ..
                    } => {
                        walk_expr(ctx, env, *iterable, true);
                        walk_expr(ctx, env, *tag, true);
                        if let Some(tys) = payload {
                            for &(_, ty) in tys {
                                walk_type(ctx, env, ty);
                            }
                        }
                    }
                }
            }
        }
        Type::Callable(sig) => {
            for p in &sig.params {
                if let Some(t) = p.ty {
                    walk_type(ctx, env, t);
                }
            }
            if let Some(res) = sig.result {
                walk_type(ctx, env, res);
            }
        }
        Type::TypeFn { params, result, .. } => {
            for &p in params {
                walk_type(ctx, env, p);
            }
            walk_type(ctx, env, *result);
        }
        Type::Refined(base, preds) => {
            if let Some(b) = base {
                walk_type(ctx, env, *b);
            }
            for pred in preds {
                match pred {
                    RefinementPred::Named(path) => {
                        for seg in &path.segments {
                            for arg in &seg.arguments {
                                match arg {
                                    GenericArg::Type(t) => walk_type(ctx, env, *t),
                                    GenericArg::Value(e) => walk_expr(ctx, env, *e, true),
                                    GenericArg::Effect(..) | GenericArg::Mode(_) => {}
                                }
                            }
                        }
                    }
                    RefinementPred::Expr(e) | RefinementPred::Lambda { body: e, .. } => {
                        walk_expr(ctx, env, *e, true);
                    }
                    RefinementPred::Range { start, end, .. } => {
                        for &b in start.iter().chain(end) {
                            walk_expr(ctx, env, b, true);
                        }
                    }
                    RefinementPred::In { target, .. } => walk_in_target(ctx, env, target, true),
                }
            }
        }
        Type::SizedArray { elem, .. } => walk_type(ctx, env, *elem),
        Type::Project { base, field } => {
            walk_type(ctx, env, *base);
            if let Member::Computed(e) = field {
                walk_expr(ctx, env, *e, true);
            }
        }
        Type::TypeSet(members) => {
            for &m in members {
                walk_type(ctx, env, m);
            }
        }
        Type::StaticExpr(e) => walk_expr(ctx, env, *e, true),
        Type::Range { start, end, .. } => {
            for &b in start.iter().chain(end) {
                walk_expr(ctx, env, b, true);
            }
        }
        _ => {}
    }
}

fn walk_condition(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, cond: &Condition, in_meta: bool) {
    for item in &cond.items {
        match item {
            ConditionItem::Expr(e) | ConditionItem::Let { value: e, .. } => {
                walk_expr(ctx, env, *e, in_meta);
            }
        }
    }
}

fn walk_in_target(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, target: &InTarget, in_meta: bool) {
    match target {
        InTarget::Range { start, end, .. } => {
            for &b in start.iter().chain(end) {
                walk_expr(ctx, env, b, in_meta);
            }
        }
        InTarget::Expr(e) => walk_expr(ctx, env, *e, in_meta),
    }
}

fn walk_match_arms(
    ctx: &mut LintContext<'_>,
    env: SyntaxEnv<'_>,
    arms: &[MatchArm],
    in_meta: bool,
) {
    for arm in arms {
        match arm {
            MatchArm::Case { guard, body, .. } => {
                if let Some(g) = guard {
                    walk_condition(ctx, env, g, in_meta);
                }
                walk_expr(ctx, env, *body, in_meta);
            }
            MatchArm::MetaPer {
                is_meta,
                source,
                arms,
                span,
                ..
            } => {
                if *is_meta
                    && in_meta
                    && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                        env.tokens,
                        span.start,
                        span.end,
                        Kind::Keyword(Kw::Per),
                    )
                {
                    report_redundant_meta(ctx, env, meta_span, next_span, "per", true, None);
                }
                walk_expr(ctx, env, *source, true);
                walk_match_arms(ctx, env, arms, in_meta);
            }
            MatchArm::MetaIf {
                is_meta,
                condition,
                yes,
                no,
                span,
            } => {
                if *is_meta
                    && in_meta
                    && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                        env.tokens,
                        span.start,
                        span.end,
                        Kind::Keyword(Kw::If),
                    )
                {
                    report_redundant_meta(ctx, env, meta_span, next_span, "if", true, None);
                }
                walk_condition(ctx, env, condition, true);
                walk_match_arms(ctx, env, yes, in_meta);
                walk_match_arms(ctx, env, no, in_meta);
            }
        }
    }
}

fn walk_expr(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>, expr_id: ExprId, in_meta: bool) {
    let spanned = env.ast.expr(expr_id);
    let span = spanned.span;
    match &spanned.value {
        Expr::Meta(inner) => {
            // Do not flag outer `Expr::Meta` here: nested `meta(expr)` is a compiler error (`E0810`).
            walk_expr(ctx, env, *inner, true);
        }
        Expr::If {
            is_meta,
            condition,
            yes,
            no,
        } => {
            if *is_meta
                && in_meta
                && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                    env.tokens,
                    span.start,
                    span.end,
                    Kind::Keyword(Kw::If),
                )
            {
                report_redundant_meta(ctx, env, meta_span, next_span, "if", true, None);
            }
            walk_condition(ctx, env, condition, in_meta || *is_meta);
            // Do NOT promote `in_meta` into runtime `meta if` branches!
            walk_expr(ctx, env, *yes, in_meta);
            if let Some(n) = no {
                walk_expr(ctx, env, *n, in_meta);
            }
        }
        Expr::Match {
            is_meta,
            value,
            arms,
            ..
        } => {
            if *is_meta
                && in_meta
                && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                    env.tokens,
                    span.start,
                    span.end,
                    Kind::Keyword(Kw::Match),
                )
            {
                report_redundant_meta(ctx, env, meta_span, next_span, "match", true, None);
            }
            walk_expr(ctx, env, *value, in_meta || *is_meta);
            walk_match_arms(ctx, env, arms, in_meta);
        }
        Expr::GuardMatch { is_meta, arms } => {
            if *is_meta
                && in_meta
                && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                    env.tokens,
                    span.start,
                    span.end,
                    Kind::Keyword(Kw::Match),
                )
            {
                report_redundant_meta(ctx, env, meta_span, next_span, "match", true, None);
            }
            for arm in arms {
                match arm {
                    GuardArm::Cond { condition, body } => {
                        walk_condition(ctx, env, condition, in_meta || *is_meta);
                        walk_expr(ctx, env, *body, in_meta);
                    }
                    GuardArm::Wildcard(body) => walk_expr(ctx, env, *body, in_meta),
                }
            }
        }
        Expr::Per {
            is_meta,
            source,
            state,
            spec,
            body,
            exit,
            ..
        } => {
            if *is_meta
                && in_meta
                && let Some((meta_span, next_span)) = find_leading_meta_prefix(
                    env.tokens,
                    span.start,
                    span.end,
                    Kind::Keyword(Kw::Per),
                )
            {
                report_redundant_meta(ctx, env, meta_span, next_span, "per", true, None);
            }
            walk_expr(ctx, env, *source, in_meta || *is_meta);
            if let Some(st) = state {
                walk_expr(ctx, env, st.value, in_meta);
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false);
            }
            walk_expr(ctx, env, *body, in_meta);
            if let Some(ex) = exit {
                walk_expr(ctx, env, *ex, in_meta);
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
                walk_expr(ctx, env, init.value, in_meta);
            }
            for &h in &spec.helpers {
                walk_stmt(ctx, env, h, false);
            }
            walk_expr(ctx, env, *body, in_meta);
            if let Some(ex) = exit {
                walk_expr(ctx, env, *ex, in_meta);
            }
        }
        Expr::Block {
            statements,
            helpers,
        } => {
            for &s in statements {
                walk_stmt(ctx, env, s, in_meta);
            }
            for &h in helpers {
                walk_stmt(ctx, env, h, false);
            }
        }
        Expr::Interpolated(parts) => {
            for part in parts {
                if let StringPart::Interpolation(e) = part {
                    walk_expr(ctx, env, *e, in_meta);
                }
            }
        }
        Expr::Unary { value, .. }
        | Expr::Raw { base: value, .. }
        | Expr::Transfer {
            value: Some(value), ..
        } => walk_expr(ctx, env, *value, in_meta),
        Expr::Binary { left, right, .. }
        | Expr::Pipeline {
            value: left,
            target: right,
            ..
        }
        | Expr::Index {
            base: left,
            index: right,
            ..
        } => {
            walk_expr(ctx, env, *left, in_meta);
            walk_expr(ctx, env, *right, in_meta);
        }
        Expr::Cast { value, target } => {
            walk_expr(ctx, env, *value, in_meta);
            walk_type(ctx, env, *target);
        }
        Expr::In { value, target, .. } => {
            walk_expr(ctx, env, *value, in_meta);
            walk_in_target(ctx, env, target, in_meta);
        }
        Expr::Derive { base, body, .. } => {
            walk_expr(ctx, env, *base, in_meta);
            walk_expr(ctx, env, *body, in_meta);
        }
        Expr::Member { base, member, .. } => {
            walk_expr(ctx, env, *base, in_meta);
            if let Member::Computed(e) = member {
                walk_expr(ctx, env, *e, in_meta);
            }
        }
        Expr::Range { start, end, .. } => {
            for &b in start.iter().chain(end) {
                walk_expr(ctx, env, b, in_meta);
            }
        }
        Expr::Call { callee, args } => {
            walk_expr(ctx, env, *callee, in_meta);
            for a in args {
                walk_expr(ctx, env, a.value, in_meta);
            }
        }
        Expr::Wrap { args, .. } | Expr::TailJump { args, .. } => {
            for a in args {
                walk_expr(ctx, env, a.value, in_meta);
            }
        }
        Expr::RecurJump { args } => {
            for a in args {
                walk_expr(ctx, env, a.value, in_meta);
            }
        }
        Expr::DynamicMember { member, args, .. } => {
            walk_expr(ctx, env, *member, true);
            if let Some(args) = args {
                for a in args {
                    walk_expr(ctx, env, a.value, in_meta);
                }
            }
        }
        Expr::Record { fields, spread, .. } => {
            for f in fields {
                if let Some(v) = f.explicit_value() {
                    walk_expr(ctx, env, v, in_meta);
                }
            }
            if let Some(sp) = spread {
                walk_expr(ctx, env, *sp, in_meta);
            }
        }
        Expr::MappedRecord {
            iterable,
            key,
            value,
            ..
        } => {
            walk_expr(ctx, env, *iterable, true);
            walk_expr(ctx, env, *key, true);
            walk_expr(ctx, env, *value, in_meta);
        }
        Expr::MappedTuple {
            iterable, value, ..
        } => {
            walk_expr(ctx, env, *iterable, true);
            walk_expr(ctx, env, *value, in_meta);
        }
        Expr::Array(items) | Expr::Tuple(items) => {
            for &e in items {
                walk_expr(ctx, env, e, in_meta);
            }
        }
        Expr::ArrayComp { source, body, .. } => {
            walk_expr(ctx, env, *source, in_meta);
            walk_expr(ctx, env, *body, in_meta);
        }
        Expr::MapComp {
            source, key, value, ..
        } => {
            walk_expr(ctx, env, *source, in_meta);
            walk_expr(ctx, env, *key, in_meta);
            walk_expr(ctx, env, *value, in_meta);
        }
        Expr::Map(entries) => {
            for &(k, v) in entries {
                walk_expr(ctx, env, k, in_meta);
                walk_expr(ctx, env, v, in_meta);
            }
        }
        Expr::Quote(target) => match target {
            QuoteTarget::Type(ty) => walk_type(ctx, env, *ty),
            QuoteTarget::DynamicMember { member, .. } => walk_expr(ctx, env, *member, true),
            QuoteTarget::Effect(_) => {}
        },
        Expr::Closure { params, body, .. } => {
            for p in params {
                if let Some(t) = p.ty {
                    walk_type(ctx, env, t);
                }
                if let Some(def) = p.default {
                    walk_expr(ctx, env, def, in_meta || p.is_meta);
                }
            }
            walk_expr(ctx, env, *body, in_meta);
        }
        Expr::Path(path) => {
            for seg in &path.segments {
                for arg in &seg.arguments {
                    match arg {
                        GenericArg::Type(t) => walk_type(ctx, env, *t),
                        GenericArg::Value(e) => walk_expr(ctx, env, *e, true),
                        GenericArg::Effect(..) | GenericArg::Mode(_) => {}
                    }
                }
            }
        }
        Expr::Unit
        | Expr::Literal(_)
        | Expr::Accessor(_)
        | Expr::Transfer { value: None, .. }
        | Expr::Macro(_)
        | Expr::Hole => {}
    }
}
