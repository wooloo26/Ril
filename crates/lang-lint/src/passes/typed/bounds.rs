//! Opt-in review of numeric bounds and lossy range checks. Neither rule can
//! choose a new input domain or error policy on the programmer's behalf.

use lang_hir::Resolution;
use lang_syntax::{
    syntax::{
        ArrayLen, Ast, Expr, ExprId, InTarget, LiteralKind, Member, RefinementPred, Type, TypeId,
    },
    visit::{self, AstVisitor},
};

use super::{
    proofs::{ConstIntBound, extract_const_int_bound},
    util::unwrap_single_block_expr,
};
use crate::{LintContext, passes::util::TypedEnv, registry};

fn same_place(env: TypedEnv<'_>, a: ExprId, b: ExprId) -> bool {
    let ast = env.ast;
    match (&ast.expr(a).value, &ast.expr(b).value) {
        (Expr::Path(x), Expr::Path(y)) => {
            let resolve = |p| env.typed.hir.resolve(p).and_then(Resolution::definition);
            resolve(x.span).is_some_and(|id| resolve(y.span) == Some(id))
        }
        (
            Expr::Raw {
                base: x,
                safe: false,
            },
            Expr::Raw {
                base: y,
                safe: false,
            },
        ) => same_place(env, *x, *y),
        (
            Expr::Member {
                base: x,
                member: mx,
                safe: false,
            },
            Expr::Member {
                base: y,
                member: my,
                safe: false,
            },
        ) => {
            matches!((mx, my),
                (Member::Name(l), Member::Name(r)) | (Member::Index(l), Member::Index(r))
                    if l.value == r.value)
                && same_place(env, *x, *y)
        }
        _ => false,
    }
}

pub(super) fn check_fallback(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    guard: ExprId,
    yes: ExprId,
    no: ExprId,
) {
    let ast = env.ast;
    let condition = ast.expr(guard);
    if env
        .typed
        .proofs
        .proved_conditions
        .contains_key(&condition.span)
    {
        // A redundant check already has an exact, safe simplification.
        return;
    }
    let (test, yes, no) = match &condition.value {
        Expr::Unary { op, value } if op.value == "!" => (&ast.expr(*value).value, no, yes),
        other => (other, yes, no),
    };
    let yes = unwrap_single_block_expr(ast, yes);
    let no = unwrap_single_block_expr(ast, no);
    let bound = |id| extract_const_int_bound(env.typed, ast, env.src, id);
    let (value, replacement) = match test {
        Expr::In {
            value,
            target:
                InTarget::Range {
                    start,
                    end,
                    inclusive,
                    ..
                },
            ..
        } if same_place(env, *value, yes) => {
            let Some(ConstIntBound::Lit(n)) = bound(no) else {
                return;
            };
            // A one-sided guard may implement saturation at the endpoint.
            if end.is_none()
                && matches!(start.and_then(bound), Some(ConstIntBound::Lit(l)) if l == n)
                || start.is_none()
                    && matches!(end.and_then(bound), Some(ConstIntBound::Lit(h)) if h.checked_sub(i128::from(!inclusive)) == Some(n))
            {
                return;
            }
            (*value, no)
        }
        Expr::Binary { op, left, right }
            if matches!(op.value.as_str(), "<" | "<=" | ">" | ">=") =>
        {
            let (keep, replacement, n) = match (bound(yes), bound(no)) {
                (None, Some(ConstIntBound::Lit(n))) => (yes, no, n),
                (Some(ConstIntBound::Lit(n)), None) => (no, yes, n),
                _ => return,
            };
            let on_left = same_place(env, *left, keep);
            let limit = if on_left {
                bound(*right)
            } else if same_place(env, *right, keep) {
                bound(*left)
            } else {
                return;
            };
            match limit {
                // x <= k and x > k separate k from k+1. Either is a valid
                // saturation point. x < k and x >= k instead separate k-1 from k.
                Some(ConstIntBound::Lit(edge)) => {
                    let plus_one = matches!(op.value.as_str(), "<=" | ">") == on_left;
                    let adjacent = edge.checked_add(if plus_one { 1 } else { -1 });
                    if edge == n || adjacent == Some(n) {
                        return;
                    }
                }
                Some(ConstIntBound::Const(_)) => {}
                None => return,
            }
            (keep, replacement)
        }
        _ => return,
    };
    let checked = ast.expr(value).span;
    let fallback = ast.expr(replacement).span;
    let name = env.src.get(checked.start..checked.end).unwrap_or("value");
    let number = env
        .src
        .get(fallback.start..fallback.end)
        .unwrap_or("literal");
    ctx.report(
        &registry::SILENT_RANGE_FALLBACK,
        fallback,
        format!("range check silently replaces `{name}` with `{number}`"),
    )
    .with_label(condition.span, "this condition changes which value is returned")
    .with_help("carry the validated range in a field, return type or `where` clause, or return an explicit error for invalid input")
    .with_note("if substitution is intentional, document the fallback and test the first value outside the range");
}

pub(super) fn check_large_bounds(ctx: &mut LintContext<'_>, env: TypedEnv<'_>) {
    if ctx.may_fire(&registry::UNNAMED_LARGE_BOUND) && !env.typed.hir.is_core_file(env.file_id) {
        BoundVisitor(ctx).visit_ast(env.ast);
    }
}

struct BoundVisitor<'ctx, 'a>(&'ctx mut LintContext<'a>);

impl BoundVisitor<'_, '_> {
    fn check(&mut self, ast: &Ast, id: ExprId) {
        let node = ast.expr(id);
        let (literal, negated) = match &node.value {
            Expr::Binary { op, left, right } if matches!(op.value.as_str(), "+" | "-") => {
                self.check(ast, *left);
                self.check(ast, *right);
                return;
            }
            Expr::Unary { op, value } if op.value == "-" => (&ast.expr(*value).value, true),
            other => (other, false),
        };
        let Expr::Literal(lit) = literal else { return };
        // A negative type literal includes the sign. In an expression it is a unary operator.
        let negative = negated != lit.text.starts_with('-');
        let text = lit.text.strip_prefix('-').unwrap_or(&lit.text);
        if lit.kind != LiteralKind::Int
            || !text.bytes().all(|c| c.is_ascii_digit() || c == b'_')
            || self.0.is_in_pruned_meta_branch(node.span)
        {
            return;
        }
        // A review threshold, not an integer representation limit. Ignore masks,
        // ordinary small ranges, test vectors and constants at their definition.
        let digits = text.replace('_', "");
        if digits.parse::<u16>().is_ok() {
            return;
        }
        let value = digits
            .parse::<i128>()
            .ok()
            .map(|v| if negative { -v } else { v });
        let name = [
            (i128::from(i32::MIN), "I32_MIN"),
            (i128::from(i32::MAX), "I32_MAX"),
            (i128::from(u32::MAX), "U32_MAX"),
            ((1_i128 << 62) - 1, "U62_MAX"),
            (i128::from(i64::MIN), "I64_MIN"),
            (i128::from(i64::MAX), "I64_MAX"),
            (i128::from(u64::MAX), "U64_MAX"),
        ]
        .into_iter()
        .find(|(n, _)| Some(*n) == value);
        let help = if let Some((_, name)) = name {
            format!("use `Int::{name}` for the machine limit or a refined integer type")
        } else {
            "derive the bound from the input length, field width or unit, or name and explain the domain limit with `meta let`".to_owned()
        };
        self.0
            .report(
                &registry::UNNAMED_LARGE_BOUND,
                node.span,
                "large decimal bound has no stated origin",
            )
            .with_help(help);
    }

    fn range(&mut self, ast: &Ast, start: &Option<ExprId>, end: &Option<ExprId>) {
        for &id in start.iter().chain(end) {
            self.check(ast, id);
        }
    }
}

impl<'ast> AstVisitor<'ast> for BoundVisitor<'_, '_> {
    fn visit_ty(&mut self, ast: &'ast Ast, id: TypeId) {
        match &ast.ty(id).value {
            Type::Range { start, end, .. }
            | Type::SizedArray {
                len: ArrayLen::Range { start, end, .. },
                ..
            } => self.range(ast, start, end),
            _ => {}
        }
        visit::walk_ty(self, ast, id);
    }

    fn visit_refinement_pred(&mut self, ast: &'ast Ast, pred: &'ast RefinementPred) {
        match pred {
            RefinementPred::Range { start, end, .. }
            | RefinementPred::In {
                target: InTarget::Range { start, end, .. },
                ..
            } => self.range(ast, start, end),
            _ => {}
        }
        visit::walk_refinement_pred(self, ast, pred);
    }

    fn visit_expr(&mut self, ast: &'ast Ast, id: ExprId) {
        match &ast.expr(id).value {
            Expr::In {
                target: InTarget::Range { start, end, .. },
                ..
            } => self.range(ast, start, end),
            Expr::Binary { op, left, right }
                if matches!(op.value.as_str(), "<" | "<=" | ">" | ">=") =>
            {
                self.check(ast, *left);
                self.check(ast, *right);
            }
            _ => {}
        }
        visit::walk_expr(self, ast, id);
    }
}
