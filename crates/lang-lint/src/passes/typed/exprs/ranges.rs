use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Expr, ExprId, LiteralKind, Mode};
use lang_ty::Ty;

use crate::{LintContext, passes::util::TypedEnv, registry};

use super::super::util::{
    is_pure_non_panicking_cond, is_pure_syntactic, is_simple_place, needs_range_bound_parens,
    unwrap_refined_ty,
};

fn rightmost_in_chain(ast: &lang_syntax::syntax::Ast, mut id: ExprId, chain_op: &str) -> ExprId {
    while let Expr::Binary { op, right, .. } = &ast.expr(id).value {
        if op.value == chain_op && !ast.is_grouped(id) {
            id = *right;
        } else {
            break;
        }
    }
    id
}

fn is_pure_range_subject(ast: &lang_syntax::syntax::Ast, id: ExprId) -> bool {
    if is_simple_place(ast, id) && is_pure_syntactic(ast, id) {
        return true;
    }
    if let Expr::Binary { op, left, right } = &ast.expr(id).value
        && matches!(op.value.as_str(), "+" | "-")
    {
        return (is_simple_place(ast, *left)
            && matches!(
                &ast.expr(*right).value,
                Expr::Literal(l) if l.kind == LiteralKind::Int
            ))
            || (op.value == "+"
                && is_simple_place(ast, *right)
                && matches!(
                    &ast.expr(*left).value,
                    Expr::Literal(l) if l.kind == LiteralKind::Int
                ));
    }
    false
}

pub(in crate::passes::typed) fn check_prefer_in_range(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    chain_op: &str,
    left: ExprId,
    right: ExprId,
    file_path: &str,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if file_path.ends_with("std/core.ril") {
        return;
    }
    let lhs_cmp = rightmost_in_chain(ast, left, chain_op);
    let rhs_cmp = right;
    let Expr::Binary {
        op: lop,
        left: l1,
        right: r1,
    } = &ast.expr(lhs_cmp).value
    else {
        return;
    };
    let Expr::Binary {
        op: rop,
        left: l2,
        right: r2,
    } = &ast.expr(rhs_cmp).value
    else {
        return;
    };

    let negated = chain_op == "||";
    // Each entry: (var, is_lo, inclusive_bound_in_range, bound_expr).
    // For `&&`: `x >= lo` => (x, lo, inc=true), `x < hi` => (x, hi, inc=false), `x <= hi` => (x, hi, inc=true).
    // For `||` (`!in(x, lo..hi)` / `!in(x, lo..=hi)`): `x < lo` => lo, `x >= hi` => hi (exc), `x > hi` => hi (inc).
    let candidates = |op: &str, a: ExprId, b: ExprId| -> Vec<(ExprId, bool, bool, ExprId)> {
        if !negated {
            match op {
                ">=" => vec![(a, true, true, b), (b, false, true, a)],
                "<=" => vec![(b, true, true, a), (a, false, true, b)],
                "<" => vec![(a, false, false, b)],
                ">" => vec![(b, false, false, a)],
                _ => Vec::new(),
            }
        } else {
            match op {
                "<" => vec![(a, true, true, b), (b, false, true, a)],
                ">" => vec![(b, true, true, a), (a, false, true, b)],
                ">=" => vec![(a, false, false, b)],
                "<=" => vec![(b, false, false, a)],
                _ => Vec::new(),
            }
        }
    };

    let lhs_span = ast.expr(lhs_cmp).span;
    let rhs_span = ast.expr(rhs_cmp).span;
    let pair_span = Span::new(file_id, lhs_span.start, rhs_span.end);
    if src
        .get(pair_span.start..pair_span.end)
        .is_some_and(|s| s.contains("--"))
    {
        return;
    }

    let c1s = candidates(&lop.value, *l1, *r1);
    let c2s = candidates(&rop.value, *l2, *r2);
    for (v1, is_lo1, inc1, b1) in &c1s {
        for (v2, is_lo2, inc2, b2) in &c2s {
            if is_lo1 == is_lo2 {
                continue;
            }
            let (var_expr, lo_expr, hi_expr, hi_inc) = if *is_lo1 {
                if !*inc1 {
                    continue;
                }
                (*v1, *b1, *b2, *inc2)
            } else {
                if !*inc2 {
                    continue;
                }
                (*v2, *b2, *b1, *inc1)
            };
            let v1_span = ast.expr(*v1).span;
            let v2_span = ast.expr(*v2).span;
            let v1_txt = src.get(v1_span.start..v1_span.end).unwrap_or("").trim();
            let v2_txt = src.get(v2_span.start..v2_span.end).unwrap_or("").trim();
            if v1_txt.is_empty() || v1_txt != v2_txt {
                continue;
            }
            // Membership computes its subject once and both bounds eagerly.
            // The comparison chain can skip one bound, and may read the same
            // mutable path on opposite sides of that computation.
            if !is_pure_range_subject(ast, var_expr)
                || !is_pure_non_panicking_cond(typed, ast, lo_expr)
                || !is_pure_non_panicking_cond(typed, ast, hi_expr)
                || typed
                    .hir
                    .references_within(pair_span)
                    .any(|(_, definition)| typed.live_mode_defs.contains(&definition))
            {
                continue;
            }
            let var_ty = typed.types.get(&v1_span).map(unwrap_refined_ty);
            // Negated `||` → `!in(...)` is ONLY sound on `int` (on `f64`, NaN flips truth value).
            if negated {
                if !matches!(var_ty, Some(Ty::Int)) {
                    continue;
                }
            } else if !matches!(var_ty, Some(Ty::Int | Ty::F32 | Ty::F64)) {
                continue;
            }
            let lo_span = ast.expr(lo_expr).span;
            let hi_span = ast.expr(hi_expr).span;
            let Some(lo_raw) = src.get(lo_span.start..lo_span.end).map(str::trim) else {
                continue;
            };
            let Some(hi_raw) = src.get(hi_span.start..hi_span.end).map(str::trim) else {
                continue;
            };
            let lo_txt = if needs_range_bound_parens(ast, lo_expr) {
                format!("({lo_raw})")
            } else {
                lo_raw.to_owned()
            };
            let hi_txt = if needs_range_bound_parens(ast, hi_expr) {
                format!("({hi_raw})")
            } else {
                hi_raw.to_owned()
            };
            let dots = if hi_inc { "..=" } else { ".." };
            let prefix = if negated { "!" } else { "" };
            let repl = format!("{prefix}in({v1_txt}, {lo_txt}{dots}{hi_txt})");
            ctx.report(
                &registry::PREFER_IN_RANGE,
                pair_span,
                format!("range comparison can be written as `{repl}`"),
            )
            .with_help(format!("use `{repl}`"))
            .with_fix(Fix {
                id: format!("prefer_in_range:{}:{}", file_id.0, pair_span.start),
                title: format!("Replace with `{repl}`"),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: false,
                edits: vec![TextEdit::new(pair_span, repl)],
                delta: None,
            });
            return;
        }
    }
}

pub(in crate::passes::typed) fn is_array_concat_of_place(
    typed: &lang_ty::TypedProgram,
    ast: &lang_syntax::syntax::Ast,
    rhs: ExprId,
    target_txt: &str,
    src: &str,
) -> bool {
    let Expr::Call { callee, args } = &ast.expr(rhs).value else {
        return false;
    };
    if args.len() != 2 {
        return false;
    }
    let Expr::Path(p) = &ast.expr(*callee).value else {
        return false;
    };
    let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
        return false;
    };
    let def = typed.hir.definition(def_id);
    if def.name.value != "concat"
        || !typed
            .hir
            .file(def.name.span.file)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/array.ril")
    {
        return false;
    }
    args.first().is_some_and(|a| {
        let sp = ast.expr(a.value).span;
        src.get(sp.start..sp.end).map(str::trim) == Some(target_txt)
    })
}

pub(super) fn check_manual_clone_via_extend(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    block_span: Span,
    statements: &[lang_syntax::syntax::StmtId],
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        src,
    } = env;
    if statements.len() != 3 {
        return;
    }
    let (Some(&s0), Some(&s1), Some(&s2)) =
        (statements.first(), statements.get(1), statements.get(2))
    else {
        return;
    };
    let lang_syntax::syntax::StmtKind::Binding(b) = &ast.stmt(s0).value.kind else {
        return;
    };
    if b.storage.mode != Mode::Mut || b.storage.variable {
        return;
    }
    let lang_syntax::syntax::Pattern::Binding(_, tmp_name) = &ast.pattern(b.pattern).value else {
        return;
    };
    let Some(init_id) = b.value else {
        return;
    };
    let Expr::Array(elems) = &ast.expr(init_id).value else {
        return;
    };
    if !elems.is_empty() {
        return;
    }
    let Some(tmp_def) = typed.hir.def_by_name_span(tmp_name.span) else {
        return;
    };
    let lang_syntax::syntax::StmtKind::Expr(call_id) = &ast.stmt(s1).value.kind else {
        return;
    };
    let Expr::Call { callee, args } = &ast.expr(*call_id).value else {
        return;
    };
    if args.len() != 2 {
        return;
    }
    let Expr::Path(cp) = &ast.expr(*callee).value else {
        return;
    };
    let Some(cdef_id) = typed.hir.resolve(cp.span).and_then(|r| r.definition()) else {
        return;
    };
    let cdef = typed.hir.definition(cdef_id);
    if cdef.name.value != "extend"
        || !typed
            .hir
            .file(cdef.name.span.file)
            .path
            .to_string_lossy()
            .replace('\\', "/")
            .ends_with("std/array.ril")
    {
        return;
    }
    let (Some(a0), Some(a1)) = (args.first(), args.get(1)) else {
        return;
    };
    let dst_matches = matches!(
        &ast.expr(a0.value).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(tmp_def)
    );
    if !dst_matches {
        return;
    }
    let lang_syntax::syntax::StmtKind::Expr(ret_id) = &ast.stmt(s2).value.kind else {
        return;
    };
    let ret_matches = matches!(
        &ast.expr(*ret_id).value,
        Expr::Path(p) if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(tmp_def)
    );
    if !ret_matches {
        return;
    }
    let a1_span = ast.expr(a1.value).span;
    let Some(src_expr_txt) = src.get(a1_span.start..a1_span.end).map(str::trim) else {
        return;
    };
    if src
        .get(block_span.start..block_span.end)
        .is_some_and(|s| s.contains("--"))
    {
        return;
    }
    let repl = match a1.mode {
        Mode::Ref => format!("clone(ref {src_expr_txt})"),
        Mode::Plain => format!("clone({src_expr_txt})"),
        _ => return,
    };
    ctx.report(
        &registry::MANUAL_CLONE_VIA_EXTEND,
        block_span,
        format!("manual array copy via `Array::extend` can be written as `{repl}`"),
    )
    .with_help(format!("replace block with `{repl}`"))
    .with_fix(Fix {
        id: format!("manual_clone_via_extend:{}:{}", file_id.0, block_span.start),
        title: format!("Replace with `{repl}`"),
        safety: FixSafety::Safe,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(block_span, repl)],
        delta: None,
    });
}

fn is_bytes_indexed_expr(
    typed: &lang_ty::TypedProgram,
    ast: &lang_syntax::syntax::Ast,
    id: ExprId,
) -> bool {
    match &ast.expr(id).value {
        Expr::Index {
            base, safe: false, ..
        } => matches!(
            typed
                .types
                .get(&ast.expr(*base).span)
                .map(unwrap_refined_ty),
            Some(Ty::Bytes)
        ),
        Expr::Path(p) => {
            let Some(def_id) = typed.hir.resolve(p.span).and_then(|r| r.definition()) else {
                return false;
            };
            let def = typed.hir.definition(def_id);
            let Some(stmt_id) = def.stmt else {
                return false;
            };
            if def.name.span.file != p.span.file {
                return false;
            }
            let lang_syntax::syntax::StmtKind::Binding(b) = &ast.stmt(stmt_id).value.kind else {
                return false;
            };
            b.value.is_some_and(|val| match &ast.expr(val).value {
                Expr::Index {
                    base, safe: false, ..
                } => matches!(
                    typed
                        .types
                        .get(&ast.expr(*base).span)
                        .map(unwrap_refined_ty),
                    Some(Ty::Bytes)
                ),
                _ => false,
            })
        }
        _ => false,
    }
}

fn ascii_char_literal(raw_int: &str) -> Option<String> {
    if raw_int.starts_with("0x")
        || raw_int.starts_with("0X")
        || raw_int.starts_with("0b")
        || raw_int.starts_with("0o")
    {
        return None;
    }
    let val: u32 = raw_int.parse().ok()?;
    match val {
        9 => Some("'\\t'".to_owned()),
        10 => Some("'\\n'".to_owned()),
        13 => Some("'\\r'".to_owned()),
        39 => Some("'\\''".to_owned()),
        92 => Some("'\\\\'".to_owned()),
        32..=126 => char::from_u32(val).map(|c| format!("'{c}'")),
        _ => None,
    }
}

pub(super) fn check_prefer_char_literal(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    left: ExprId,
    right: ExprId,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        ..
    } = env;
    let check_pair = |val_id: ExprId, lit_id: ExprId| -> Option<(Span, String, String)> {
        if !is_bytes_indexed_expr(typed, ast, val_id) {
            return None;
        }
        let Expr::Literal(lit) = &ast.expr(lit_id).value else {
            return None;
        };
        if lit.kind != LiteralKind::Int {
            return None;
        }
        let ch = ascii_char_literal(&lit.text)?;
        Some((ast.expr(lit_id).span, lit.text.clone(), ch))
    };
    let found = check_pair(left, right).or_else(|| check_pair(right, left));
    let Some((lit_span, raw, ch)) = found else {
        return;
    };
    ctx.report(
        &registry::PREFER_CHAR_LITERAL,
        lit_span,
        format!("byte comparison with raw ASCII code `{raw}` can use character literal `{ch}`"),
    )
    .with_help(format!("use `{ch}`"))
    .with_fix(Fix {
        id: format!("prefer_char_literal:{}:{}", file_id.0, lit_span.start),
        title: format!("Replace `{raw}` with `{ch}`"),
        safety: FixSafety::Assist,
        kind: FixKind::Lint,
        is_preferred: true,
        is_organize_imports: false,
        edits: vec![TextEdit::new(lit_span, ch)],
        delta: None,
    });
}

pub(super) fn check_prefer_char_literal_match(
    ctx: &mut LintContext<'_>,
    env: TypedEnv<'_>,
    scrutinee: ExprId,
    arms: &[lang_syntax::syntax::MatchArm],
    byte_iter_def: Option<lang_hir::DefinitionId>,
) {
    let TypedEnv {
        typed,
        file_id,
        ast,
        ..
    } = env;
    let is_byte_iter_path = byte_iter_def.is_some_and(|bdef| {
        matches!(
            &ast.expr(scrutinee).value,
            Expr::Path(p)
                if typed.hir.resolve(p.span).and_then(|r| r.definition()) == Some(bdef)
        )
    });
    if !is_byte_iter_path && !is_bytes_indexed_expr(typed, ast, scrutinee) {
        return;
    }
    fn check_pat(
        ctx: &mut LintContext<'_>,
        file_id: lang_source::span::FileId,
        ast: &lang_syntax::syntax::Ast,
        pat_id: lang_syntax::syntax::PatternId,
    ) {
        match &ast.pattern(pat_id).value {
            lang_syntax::syntax::Pattern::Literal(lit) if lit.kind == LiteralKind::Int => {
                if let Some(ch) = ascii_char_literal(&lit.text) {
                    let pat_span = ast.pattern(pat_id).span;
                    let raw = lit.text.as_str();
                    ctx.report(
                        &registry::PREFER_CHAR_LITERAL,
                        pat_span,
                        format!(
                            "byte pattern with raw ASCII code `{raw}` can use character literal `{ch}`"
                        ),
                    )
                    .with_help(format!("use `{ch}`"))
                    .with_fix(Fix {
                        id: format!("prefer_char_literal:{}:{}", file_id.0, pat_span.start),
                        title: format!("Replace `{raw}` with `{ch}`"),
                        safety: FixSafety::Assist,
                        kind: FixKind::Lint,
                        is_preferred: true,
                        is_organize_imports: false,
                        edits: vec![TextEdit::new(pat_span, ch)],
                        delta: None,
                    });
                }
            }
            lang_syntax::syntax::Pattern::Or(items) => {
                for &p in items {
                    check_pat(ctx, file_id, ast, p);
                }
            }
            _ => {}
        }
    }
    for arm in arms {
        arm.for_each_case(&mut |pat, _, _| check_pat(ctx, file_id, ast, pat));
    }
}
