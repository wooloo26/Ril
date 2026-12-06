use lang_source::{
    fix::{Fix, FixKind, FixSafety, TextEdit},
    span::Span,
};
use lang_syntax::syntax::{Import, StmtId, StmtKind, Visibility};

use crate::{LintContext, passes::util::SyntaxEnv, registry};

pub(super) fn check_import_order(ctx: &mut LintContext<'_>, env: SyntaxEnv<'_>) {
    let SyntaxEnv {
        file_id, ast, src, ..
    } = env;
    if !ctx.may_fire(&registry::IMPORT_ORDER) {
        return;
    }
    // Check contiguous runs of top-level `use` statements of identical visibility that have no
    // intervening blank lines or section comments.
    let mut run: Vec<(StmtId, Span, Import, Visibility)> = Vec::new();
    let flush_run = |ctx: &mut LintContext<'_>,
                     run: &mut Vec<(StmtId, Span, Import, Visibility)>| {
        if run.len() < 2 {
            run.clear();
            return;
        }
        let keys: Vec<(u8, String)> = run
            .iter()
            .map(|(_, _, imp, _)| import_sort_key(imp))
            .collect();
        let mut sorted_indices: Vec<usize> = (0..run.len()).collect();
        sorted_indices.sort_by(|&a, &b| keys.get(a).cmp(&keys.get(b)));
        if sorted_indices.iter().enumerate().any(|(i, &idx)| i != idx)
            && let (Some(first), Some(last)) = (run.first(), run.last())
        {
            let full_span = first.1.join(last.1);
            let mut reordered = String::new();
            for (pos, &idx) in sorted_indices.iter().enumerate() {
                if pos > 0 {
                    reordered.push('\n');
                }
                if let Some((_, sp, _, _)) = run.get(idx)
                    && let Some(line) = src.get(sp.start..sp.end)
                {
                    reordered.push_str(line);
                }
            }
            let fix = Fix {
                id: format!("import_order:{}:{}", file_id.0, full_span.start),
                title: "Sort `use` imports canonically".to_owned(),
                safety: FixSafety::Safe,
                kind: FixKind::Lint,
                is_preferred: true,
                is_organize_imports: true,
                edits: vec![TextEdit::new(full_span, reordered)],
                delta: None,
            };
            ctx.report(
                &registry::IMPORT_ORDER,
                full_span,
                "top-level `use` imports are not canonically ordered (`std/` → deps → `pkg/`)",
            )
            .with_fix(fix);
        }
        run.clear();
    };

    for &stmt_id in &ast.items {
        let spanned = ast.stmt(stmt_id);
        if let StmtKind::Import(imp) = &spanned.value.kind
            && spanned.value.attrs.is_empty()
        {
            let can_continue = run.last().is_some_and(|(_, prev_span, _, prev_vis)| {
                *prev_vis == spanned.value.visibility
                    && !has_blank_or_comment(src, prev_span.end, spanned.span.start)
            });
            if !can_continue {
                flush_run(ctx, &mut run);
            }
            run.push((stmt_id, spanned.span, imp.clone(), spanned.value.visibility));
        } else {
            flush_run(ctx, &mut run);
        }
    }
    flush_run(ctx, &mut run);
}

fn import_sort_key(imp: &Import) -> (u8, String) {
    let mut path = String::new();
    let group = if let Some(file) = &imp.file {
        for (i, seg) in file.iter().enumerate() {
            if i > 0 {
                path.push('/');
            }
            path.push_str(&seg.value);
        }
        match file.first().map(|s| s.value.as_str()) {
            Some("std") => 0,
            Some("pkg") => 2,
            _ => 1,
        }
    } else {
        3
    };
    for m in &imp.modules {
        if !path.is_empty() {
            path.push_str("::");
        }
        path.push_str(&m.value);
    }
    (group, path)
}

fn has_blank_or_comment(src: &str, start: usize, end: usize) -> bool {
    let Some(between) = src.get(start..end) else {
        return true;
    };
    if between.contains("--") {
        return true;
    }
    between.bytes().filter(|&b| b == b'\n').count() >= 2
}
